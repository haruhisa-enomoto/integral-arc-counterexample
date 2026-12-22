/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.DiagLift
public import IntegralARC.Crossing.DrinDiagQI
public import IntegralARC.Crossing.EvalDual
public import IntegralARC.Crossing.DiagLiftProof

/-! # Existence of `P1DiagDualLift R` from `P1EvalDualQI` (Proposition 4.8, Step 2b)

Over an arbitrary commutative ring `(R : Type) [CommRing R]`, given `L : P1DiagLift R` and the
assumption `P1EvalDualQI R L` that the dual evaluation pairing
`p1EvalDual R L : TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) → TwistCol.module (p1DiagResDualDataBT R)`
is a degreewise quasi-isomorphism, proves `exists_p1DiagDualLift_of_evalDualQI : Nonempty (P1DiagDualLift R)`:

1. **Exact `.inl 5` splitting and `Q₅^∨` subcomplex:**
   Because `(p1DiagResData R).δ s (.inl 5) = 0`, the dual differential never lands in `.inl 5`,
   so the zero-`.inl 5` entries form subcomplexes `Q5X` and `Q5Y`. By `L.κ_vert5`, the `.inl 5`
   component of `p1EvalDual R L` admits an explicit `R`-linear projection `p1Proj5` and right
   inverse `p1Sec5` (a strict isomorphism on the quotient), so an elementary 5-lemma deduces that
   `p1EvalDual R L` restricts to a quasi-isomorphism `Q5X → Q5Y` from `P1EvalDualQI R L` alone.
2. **Inductive lift on `s ≠ .inl 5` in `Q₅^∨`:**
   Inducts on `p1DualRank s := 4 - p1DiagRank s` (`0..4`) for `s ≠ .inl 5`. At `s = .inr p1PinIdx`,
   fixes `κ (.inr p1PinIdx) := TwistBim.single ... .h .e (TwistCol.gen _ (.inr p1PinIdx))` with
   zero homotopy `h = 0` (using `p1DiagResData_delta_eta_zero` and `L.κ_eta_proj`). At all other
   `s ≠ .inl 5`, lifts across `Q5X → Q5Y` via `exists_lift_of_quasiIso` and cuts by
   `ρ (e_{p1DiagRightV s})` on the left and `ρ (e_{p1DiagLeftV s})` on the right.
3. **Adjoining `s = .inl 5`:**
   Sets `κ (.inl 5) := κ5_base + c₅'`, where `κ5_base := single .h .h (gen (.inl 5))` and `c₅' ∈ Q5X`
   is lifted via `exists_lift_of_quasiIso` on `Q5X → Q5Y` and cut by `ρ (e_5)`.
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

local instance (priority := high) ddlAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) ddlModModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) ddlModRModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module A.Aᵐᵒᵖ M.M := M.rmodule

/-! ## Section 1: Public specialization and basic `P1` dual helpers -/

section Setup

variable (R : Type) [CommRing R]

/-- The 1-coordinate localization inclusion typed directly on `(p1PinFD R).toDGA`. -/
abbrev p1DualLocU : (p1PinFD R).toDGA.Hom (p1LocU R true) :=
  p1LocUHom R true

/-- The 1-coordinate successor action typed directly on `(p1PinFD R).toDGA`. -/
abbrev p1DualRho : (p1PinFD R).toDGA.Hom (TwistEnd.dga (p1SuccDataU R true)) :=
  (p1SuccHom R true).comp (p1LocVHom R true)

/-- Pushforward of `p1DiagResDualData R` along `envMap (p1DualRho R)`. -/
abbrev p1DiagResDualDataBT :
    TwistCol.Data (E (TwistEnd.dga (p1SuccDataU R true))) P1DiagIdx :=
  TwistCol.push (envMap (p1DualRho R)) (p1DiagResDualData R)

/-- Dual evaluation map specialized to a `P1DiagLift R`. -/
def p1EvalDual (L : P1DiagLift R) (m : ℤ) :
    TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) m →ₗ[R]
      (TwistCol.module (p1DiagResDualDataBT R)).M :=
  evalDual (ψ := p1DualLocU R) L.toLift (p1DiagResData_f R) m

/-- Quasi-isomorphism hypothesis on `p1EvalDual R L`. -/
def P1EvalDualQI (L : P1DiagLift R) : Prop :=
  EvalDualQI (ψ := p1DualLocU R) L.toLift (p1DiagResData_f R)

private lemma ddl_evalDual_d (L : P1DiagLift R) {m : ℤ}
    (G : TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) m) :
    (TwistCol.module (p1DiagResDualDataBT R)).d (p1EvalDual R L m G) =
      p1EvalDual R L (m + 1) (TwistBim.d G) :=
  evalDual_d (ψ := p1DualLocU R) L.toLift (p1DiagResData_f R) G

private lemma ddl_evalDual_envAct (L : P1DiagLift R) {m de : ℤ}
    (G : TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) m)
    {e : (E (TwistEnd.dga (p1SuccDataU R true))).A}
    (he : e ∈ (E (TwistEnd.dga (p1SuccDataU R true))).grading de) :
    p1EvalDual R L (m + de) (TwistBim.envAct (p1SuccDataU R true) _ G he) = op e • p1EvalDual R L m G :=
  evalDual_envAct (ψ := p1DualLocU R) L.toLift (p1DiagResData_f R) G he

private lemma ddl_hQI_surj (L : P1DiagLift R) (hQI : P1EvalDualQI R L) (m : ℤ)
    (y : (TwistCol.module (p1DiagResDualDataBT R)).M)
    (hy_m : y ∈ (TwistCol.module (p1DiagResDualDataBT R)).grading m)
    (hy_d : (TwistCol.module (p1DiagResDualDataBT R)).d y = 0) :
    ∃ (x : TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) m)
      (h : (TwistCol.module (p1DiagResDualDataBT R)).M),
      TwistBim.d x = 0 ∧
      h ∈ (TwistCol.module (p1DiagResDualDataBT R)).grading (m - 1) ∧
      (TwistCol.module (p1DiagResDualDataBT R)).d h = p1EvalDual R L m x - y :=
  hQI.1 m y hy_m hy_d

private lemma ddl_hQI_inj (L : P1DiagLift R) (hQI : P1EvalDualQI R L) (m : ℤ)
    (x : TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) (m + 1))
    (y : (TwistCol.module (p1DiagResDualDataBT R)).M)
    (hx : TwistBim.d x = 0)
    (hy_m : y ∈ (TwistCol.module (p1DiagResDualDataBT R)).grading m)
    (hy_d : (TwistCol.module (p1DiagResDualDataBT R)).d y = p1EvalDual R L (m + 1) x) :
    ∃ u : TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) m,
      TwistBim.d u = x :=
  hQI.2 m x y hx hy_m hy_d

private lemma ddl_d_add {m : ℤ}
    (x y : TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) m) :
    TwistBim.d (x + y) = TwistBim.d x + TwistBim.d y :=
  map_add (TwistBim.dLin (data := p1SuccDataU R true)
    (M := TwistCol.module (p1DiagResDualDataUT R)) m) x y

private lemma ddl_d_sub {m : ℤ}
    (x y : TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) m) :
    TwistBim.d (x - y) = TwistBim.d x - TwistBim.d y :=
  map_sub (TwistBim.dLin (data := p1SuccDataU R true)
    (M := TwistCol.module (p1DiagResDualDataUT R)) m) x y

/-- Reversed rank on `P1DiagIdx` for `p1DiagResDualData R`. -/
def p1DualRank (s : P1DiagIdx) : ℕ := 4 - p1DiagRank s

private lemma ddl_succDelta_e_h :
    (∀ j : SuccIdx, (p1SuccDataU R true).δ j .e = 0) ∧
    (∀ j : SuccIdx, (p1SuccDataU R true).δ .e j = 0) ∧
    (∀ j : SuccIdx, (p1SuccDataU R true).δ j .h = 0) ∧
    (∀ j : SuccIdx, (p1SuccDataU R true).δ .h j = 0) :=
  ⟨fun j ↦ by
    change (p1LocUHom R true).toAlgebraHom (p1SuccDelta R true j .e) = 0
    cases j <;> exact map_zero _,
   fun j ↦ by
    change (p1LocUHom R true).toAlgebraHom (p1SuccDelta R true .e j) = 0
    cases j <;> exact map_zero _,
   fun j ↦ by
    change (p1LocUHom R true).toAlgebraHom (p1SuccDelta R true j .h) = 0
    cases j <;> exact map_zero _,
   fun j ↦ by
    change (p1LocUHom R true).toAlgebraHom (p1SuccDelta R true .h j) = 0
    cases j <;> exact map_zero _⟩

private lemma ddl_rho_e4 (j l : SuccIdx) :
    TwistEnd.val (p1SuccDataU R true) ((p1DualRho R).toAlgebraHom ((p1PinFD R).idem (4 : Fin 8))) j l =
      if j = .e ∧ l = .e then (p1SuccDataU R true).f .e else 0 := by
  have h := p1SuccHom_idem R true 4 j l
  change TwistEnd.val (p1SuccDataU R true) ((p1DualRho R).toAlgebraHom ((p1PinFD R).idem (4 : Fin 8))) j l =
      if j = l ∧ j.vert = 4 then (p1SuccDataU R true).f j else 0 at h
  rw [h]; cases j <;> cases l <;> simp [SuccIdx.vert]

private lemma ddl_rho_e5 (j l : SuccIdx) :
    TwistEnd.val (p1SuccDataU R true) ((p1DualRho R).toAlgebraHom ((p1PinFD R).idem (5 : Fin 8))) j l =
      if j = .h ∧ l = .h then (p1SuccDataU R true).f .h else 0 := by
  have h := p1SuccHom_idem R true 5 j l
  change TwistEnd.val (p1SuccDataU R true) ((p1DualRho R).toAlgebraHom ((p1PinFD R).idem (5 : Fin 8))) j l =
      if j = l ∧ j.vert = 5 then (p1SuccDataU R true).f j else 0 at h
  rw [h]; cases j <;> cases l <;> simp [SuccIdx.vert]

private lemma ddl_rho_e5_eq_single :
    (p1DualRho R).toAlgebraHom ((p1PinFD R).idem (5 : Fin 8)) =
      TwistEnd.single (p1SuccDataU R true) .h .h ((p1SuccDataU R true).f .h) :=
  TwistEnd.ext _ fun j l ↦ by
    rw [ddl_rho_e5, ed_te_val_single, (p1SuccDataU R true).f_idem, (p1SuccDataU R true).f_idem]

private lemma ddl_rho_e4_eq_single :
    (p1DualRho R).toAlgebraHom ((p1PinFD R).idem (4 : Fin 8)) =
      TwistEnd.single (p1SuccDataU R true) .e .e ((p1SuccDataU R true).f .e) :=
  TwistEnd.ext _ fun j l ↦ by
    rw [ddl_rho_e4, ed_te_val_single, (p1SuccDataU R true).f_idem, (p1SuccDataU R true).f_idem]

private lemma ddl_data_f_e :
    (p1SuccDataU R true).f .e = (p1DualLocU R).toAlgebraHom ((p1PinFD R).idem (4 : Fin 8)) := rfl

private lemma ddl_data_f_h :
    (p1SuccDataU R true).f .h = (p1DualLocU R).toAlgebraHom ((p1PinFD R).idem (5 : Fin 8)) := rfl

private lemma ddl_envMap_dual_f (s : P1DiagIdx) :
    (envMap (p1DualLocU R)).toAlgebraHom ((p1DiagResDualData R).f s) =
      pt (p1LocU R true) ((p1DualLocU R).toAlgebraHom ((p1PinFD R).idem (p1DiagRightV s)))
        ((p1DualLocU R).toAlgebraHom ((p1PinFD R).idem (p1DiagLeftV s))) :=
  (congrArg _ (p1DiagResDualData_f R s)).trans (dlp_envMap_pt (p1DualLocU R) _ _)

private lemma ddl_envMap_rho_dual_f (s : P1DiagIdx) :
    (envMap (p1DualRho R)).toAlgebraHom ((p1DiagResDualData R).f s) =
      pt (TwistEnd.dga (p1SuccDataU R true))
        ((p1DualRho R).toAlgebraHom ((p1PinFD R).idem (p1DiagRightV s)))
        ((p1DualRho R).toAlgebraHom ((p1PinFD R).idem (p1DiagLeftV s))) :=
  (congrArg _ (p1DiagResDualData_f R s)).trans (dlp_envMap_pt (p1DualRho R) _ _)

private lemma ddl_dual_f_UT_5 :
    (p1DiagResDualDataUT R).f (.inl 5) =
      pt (p1LocU R true) ((p1SuccDataU R true).f .h) ((p1SuccDataU R true).f .h) :=
  ddl_envMap_dual_f R (.inl 5)

private lemma ddl_dual_f_UT_eta :
    (p1DiagResDualDataUT R).f (.inr p1PinIdx) =
      pt (p1LocU R true) ((p1SuccDataU R true).f .h) ((p1SuccDataU R true).f .e) :=
  ddl_envMap_dual_f R (.inr p1PinIdx)

private lemma ddl_res_f_UT_5 :
    (p1DiagResDataUT R).f (.inl 5) =
      pt (p1LocU R true) ((p1SuccDataU R true).f .h) ((p1SuccDataU R true).f .h) :=
  (congrArg _ (p1DiagResData_f R (.inl 5))).trans (dlp_envMap_pt (p1DualLocU R) _ _)

private lemma ddl_res_f_UT_eta :
    (p1DiagResDataUT R).f (.inr p1PinIdx) =
      pt (p1LocU R true) ((p1SuccDataU R true).f .e) ((p1SuccDataU R true).f .h) :=
  (congrArg _ (p1DiagResData_f R (.inr p1PinIdx))).trans (dlp_envMap_pt (p1DualLocU R) _ _)

private lemma ddl_dual_δ_5_left (s : P1DiagIdx) :
    (p1DiagResDualData R).δ (.inl 5) s = 0 := by
  rw [p1DiagResDualData, ed_bimDual_δ, p1DiagResData_delta_vert, map_zero, smul_zero, neg_zero]

private lemma ddl_dual_δ_eta_right (s : P1DiagIdx) :
    (p1DiagResDualData R).δ s (.inr p1PinIdx) = 0 := by
  rw [p1DiagResDualData, ed_bimDual_δ, p1DiagResData_delta_eta_zero, map_zero, smul_zero, neg_zero]

private lemma ddl_dual_δ_rank (s t : P1DiagIdx) (h : (p1DiagResDualData R).δ s t ≠ 0) :
    p1DualRank s < p1DualRank t := by
  have h' : (p1DiagResData R).δ t s ≠ 0 := fun h0 ↦ h (by
    rw [p1DiagResDualData, ed_bimDual_δ, h0, map_zero, smul_zero, neg_zero])
  have hlt := p1DiagResData_delta_rank R t s h'
  have hb := p1DiagRank_le_four s
  simp only [p1DualRank]; omega

private lemma ddl_single_val_gen (a b : SuccIdx) (s : P1DiagIdx)
    (hf : (p1DiagResDualDataUT R).f s = pt (p1LocU R true) ((p1SuccDataU R true).f a) ((p1SuccDataU R true).f b))
    {m : ℤ} (hm : TwistCol.gen (p1DiagResDualDataUT R) s ∈
      (TwistCol.module (p1DiagResDualDataUT R)).grading (m + (p1SuccDataU R true).deg b - (p1SuccDataU R true).deg a))
    (j l : SuccIdx) :
    (TwistBim.single (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) a b
      (TwistCol.gen (p1DiagResDualDataUT R) s) hm).val j l =
      if j = a ∧ l = b then TwistCol.gen (p1DiagResDualDataUT R) s else 0 := by
  dsimp only [TwistBim.single]
  split_ifs with h
  · rw [← hf]; exact (TwistCol.basis (p1DiagResDualDataUT R)).gen_f s
  · rfl

private lemma ddl_d_gen (T : TwistCol.Data (E (TwistEnd.dga (p1SuccDataU R true))) P1DiagIdx)
    (s : P1DiagIdx) :
    (TwistCol.module T).d (TwistCol.gen T s) =
      ∑ r : P1DiagIdx, op (T.δ r s) • TwistCol.gen T r := by
  refine TwistCol.ent_ext T (funext fun r ↦ ?_)
  rw [TwistCol.ent_d, TwistCol.ent_sum, Finset.sum_apply, TwistCol.ent_gen]
  have h1 : ∑ i : P1DiagIdx, T.δ r i * Pi.single (M := fun _ ↦ (E (TwistEnd.dga (p1SuccDataU R true))).A) s (T.f s) i = T.δ r s := by
    rw [Finset.sum_eq_single s (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, mul_zero]) (by simp),
      Pi.single_eq_same, T.δ_right]
  have h2 : (E (TwistEnd.dga (p1SuccDataU R true))).d (Pi.single (M := fun _ ↦ (E (TwistEnd.dga (p1SuccDataU R true))).A) s (T.f s) r) = 0 := by
    by_cases h : r = s
    · subst h; rw [Pi.single_eq_same, T.f_d]
    · rw [Pi.single_eq_of_ne h, map_zero]
  have h3 : ∑ i : P1DiagIdx, TwistCol.ent T (op (T.δ i s) • TwistCol.gen T i) r = T.δ r s := by
    simp_rw [TwistCol.ent_smul, TwistCol.ent_gen]
    rw [Finset.sum_eq_single r (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi.symm, zero_mul]) (by simp),
      Pi.single_eq_same, T.δ_left]
  rw [h1, h2, smul_zero, add_zero, h3]

/-! ## Section 2: Exact `.inl 5` splitting and `Q₅^∨` quasi-isomorphism -/

private def p1Proj5 (c d : SuccIdx) :
    (E (TwistEnd.dga (p1SuccDataU R true))).A →ₗ[R] (E (p1LocU R true)).A :=
  let data := p1SuccDataU R true
  liftE (TwistEnd.dga data)
    { toFun := fun P ↦
        { toFun := fun Q ↦ pt (p1LocU R true) (TwistEnd.val data P c .h) (TwistEnd.val data Q .h d)
          map_add' := fun Q₁ Q₂ ↦ by
            change pt (p1LocU R true) _ (TwistEnd.val data Q₁ .h d + TwistEnd.val data Q₂ .h d) = _
            exact pt_add_right (p1LocU R true) _ _ _
          map_smul' := fun k Q ↦ by
            change pt (p1LocU R true) _ (k • TwistEnd.val data Q .h d) = _
            rw [RingHom.id_apply, pt_smul_right (p1LocU R true)] }
      map_add' := fun P₁ P₂ ↦ LinearMap.ext fun Q ↦ by
        change pt (p1LocU R true) (TwistEnd.val data P₁ c .h + TwistEnd.val data P₂ c .h) _ = _
        exact pt_add_left (p1LocU R true) _ _ _
      map_smul' := fun k P ↦ LinearMap.ext fun Q ↦ by
        change pt (p1LocU R true) (k • TwistEnd.val data P c .h) _ = _
        rw [LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, pt_smul_left (p1LocU R true)] }

private lemma p1Proj5_pt (c d : SuccIdx) (P Q : (TwistEnd.dga (p1SuccDataU R true)).A) :
    p1Proj5 R c d (pt _ P Q) =
      pt (p1LocU R true) (TwistEnd.val (p1SuccDataU R true) P c .h)
        (TwistEnd.val (p1SuccDataU R true) Q .h d) := by
  simp only [p1Proj5, liftE_pt, LinearMap.coe_mk, AddHom.coe_mk]

private lemma p1Proj5_mem (c d : SuccIdx) {m : ℤ}
    {z : (E (TwistEnd.dga (p1SuccDataU R true))).A}
    (hz : z ∈ (E (TwistEnd.dga (p1SuccDataU R true))).grading m) :
    p1Proj5 R c d z ∈ (E (p1LocU R true)).grading
      (m + (p1SuccDataU R true).deg d - (p1SuccDataU R true).deg c) := by
  refine ed_induction_pt_mem (TwistEnd.dga (p1SuccDataU R true))
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun k _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ k h₁)
    (fun p q P Q hP hQ hpq ↦ ?_) hz
  rw [p1Proj5_pt]
  have hpt := pt_mem (p1LocU R true) (hP c .h) (hQ .h d)
  convert hpt using 2; omega

private def p1Sec5 {m : ℤ} (z : (E (TwistEnd.dga (p1SuccDataU R true))).A)
    (hz : z ∈ (E (TwistEnd.dga (p1SuccDataU R true))).grading m) :
    TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) m where
  val c d := TwistCol.single (p1DiagResDualDataUT R) (.inl 5) (p1Proj5 R c d z)
  mem c d := by
    have h := TwistCol.single_mem (p1DiagResDualDataUT R) (.inl 5) (p1Proj5_mem R c d hz)
    rwa [show (p1DiagResDualDataUT R).deg (.inl 5) = 0 from rfl, add_zero] at h
  cut c d := by
    let data := p1SuccDataU R true
    let TUd := p1DiagResDualDataUT R
    refine TwistCol.ent_ext TUd (funext fun i ↦ ?_)
    rw [TwistCol.ent_smul]
    by_cases hi : i = .inl 5
    · subst hi
      have hs : TwistCol.ent TUd (TwistCol.single TUd (.inl 5) (p1Proj5 R c d z)) (.inl 5) =
          TUd.f (.inl 5) * p1Proj5 R c d z := by
        change (Pi.single (.inl 5) (TUd.f (.inl 5) * p1Proj5 R c d z) : P1DiagIdx → (E (p1LocU R true)).A) (.inl 5) = _
        exact Pi.single_eq_same (Sum.inl 5) _
      rw [hs, mul_assoc]
      congr 1
      clear hz hs
      induction z using induction_pt (TwistEnd.dga data) with
      | h0 => simp [map_zero, zero_mul]
      | hadd x y hx hy => rw [map_add, add_mul, hx, hy]
      | hpt _ _ P Q _ _ =>
        rw [p1Proj5_pt, pt_mul_pt_zero (p1LocU R true) _ _ (data.f_mem c) (data.f_mem d),
          (P.cut c .h).1, (Q.cut .h d).2]
    · have hs : TwistCol.ent TUd (TwistCol.single TUd (.inl 5) (p1Proj5 R c d z)) i = 0 := by
        change (Pi.single (.inl 5) (TUd.f (.inl 5) * p1Proj5 R c d z) : P1DiagIdx → (E (p1LocU R true)).A) i = _
        exact Pi.single_eq_of_ne hi _
      rw [hs, zero_mul]

private lemma ddl_evalDual_ent_five (L : P1DiagLift R) {m : ℤ}
    (G : TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) m) :
    TwistCol.ent (p1DiagResDualDataBT R) (p1EvalDual R L m G) (.inl 5) =
      ∑ c : SuccIdx, ∑ d : SuccIdx,
        evalDualPairE (p1SuccDataU R true) 0 0 .h .h c d
          (pt (p1LocU R true) ((p1SuccDataU R true).f .h) ((p1SuccDataU R true).f .h))
          (TwistCol.ent (p1DiagResDualDataUT R) (G.val c d) (.inl 5)) := by
  let data := p1SuccDataU R true
  let TU := p1DiagResDataUT R
  let TUd := p1DiagResDualDataUT R
  change evalDualMat data (p1LocUHom R true) (p1DiagResData R) 0 m (L.toLift.κ (.inl 5)) G = _
  unfold evalDualMat
  have hk5 : ∀ a b i, TwistCol.ent TU ((L.toLift.κ (.inl 5)).val a b) i =
      if a = .h ∧ b = .h ∧ i = .inl 5 then
        pt (p1LocU R true) (data.f .h) (data.f .h) else 0 := fun a b i ↦ by
    rw [L.κ_vert5]
    dsimp only [TwistBim.single]
    by_cases hab : a = .h ∧ b = .h
    · rcases hab with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩, ← ddl_res_f_UT_5, TwistCol.ent_smul, TwistCol.ent_gen]
      by_cases hi : i = .inl 5
      · subst hi; rw [Pi.single_eq_same, ite_eq_left ⟨rfl, rfl, rfl⟩, TU.f_idem, ddl_res_f_UT_5]
      · rw [Pi.single_eq_of_ne hi, zero_mul, ite_eq_right (fun h ↦ hi h.2.2)]
    · rw [ite_eq_right hab, ite_eq_right (fun h ↦ hab ⟨h.1, h.2.1⟩)]; rfl
  rw [Finset.sum_eq_single .h (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun i _ ↦ by
        rw [hk5 a b i, ite_eq_right (fun h ↦ ha h.1), map_zero, LinearMap.zero_apply]) (by simp),
    Finset.sum_eq_single .h (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun i _ ↦ by
        rw [hk5 .h b i, ite_eq_right (fun h ↦ hb h.2.1), map_zero, LinearMap.zero_apply]) (by simp)]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_eq_single (.inl 5) (fun i _ hi ↦ by
      rw [hk5 .h .h i, ite_eq_right (fun h ↦ hi h.2.2), map_zero, LinearMap.zero_apply]) (by simp),
    hk5 .h .h (.inl 5), ite_eq_left ⟨rfl, rfl, rfl⟩]
  rfl

private lemma ddl_proj5_evalDual (L : P1DiagLift R) {m : ℤ}
    (G : TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) m)
    (c' d' : SuccIdx) :
    p1Proj5 R c' d' (TwistCol.ent (p1DiagResDualDataBT R) (p1EvalDual R L m G) (.inl 5)) =
      TwistCol.ent (p1DiagResDualDataUT R) (G.val c' d') (.inl 5) := by
  let data := p1SuccDataU R true
  let TUd := p1DiagResDualDataUT R
  rw [ddl_evalDual_ent_five, map_sum]
  simp_rw [map_sum]
  have hterm : ∀ c d (v : (E (p1LocU R true)).A),
      p1Proj5 R c' d' (evalDualPairE data 0 0 .h .h c d (pt _ (data.f .h) (data.f .h)) v) =
        if c' = c ∧ d' = d then
          TUd.f (.inl 5) * v * pt _ (data.f c) (data.f d) else 0 := fun c d v ↦ by
    induction v using induction_pt (p1LocU R true) with
    | h0 => simp [map_zero, mul_zero, zero_mul]
    | hadd x y hx hy => rw [map_add, map_add, hx, hy]; split_ifs <;> simp [mul_add, add_mul]
    | hpt _ _ v₁ v₂ _ _ =>
      rw [evalDualPairE_pt, show (data.deg .h + 0) * (1 + 0) + data.deg c * 0 = 0 from by
            change (0 + 0) * (1 + 0) + data.deg c * 0 = 0; ring,
        Int.negOnePow_zero, Units.val_one, one_zsmul, zero_add,
        tw_of_mem (p1LocU R true) _ (data.f_mem .h), zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul,
        show tw (p1LocU R true) 0 = LinearMap.id from ite_eq_left ⟨0, rfl⟩, LinearMap.id_apply,
        p1Proj5_pt, ed_te_val_single, ed_te_val_single, ddl_dual_f_UT_5,
        pt_mul_of_zero _ (data.f_mem .h) (data.f_mem .h),
        pt_mul_pt_zero _ _ _ (data.f_mem c) (data.f_mem d)]
      by_cases hc : c' = c <;> by_cases hd : d' = d
      · subst hc; subst hd
        dsimp only [data]
        simp only [and_self, ite_true, mul_assoc, (p1SuccDataU R true).f_idem]
        rw [← mul_assoc ((p1SuccDataU R true).f .h), (p1SuccDataU R true).f_idem]
      · simp [hc, hd, pt_zero_left, pt_zero_right]
      · simp [hc, hd, pt_zero_left, pt_zero_right]
      · simp [hc, hd, pt_zero_left, pt_zero_right]
  rw [Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ hterm c d _]
  rw [Finset.sum_eq_single c' (fun c _ hc ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (fun h ↦ hc h.1.symm)) (by simp),
    Finset.sum_eq_single d' (fun d _ hd ↦ ite_eq_right (fun h ↦ hd h.2.symm)) (by simp),
    ite_eq_left ⟨rfl, rfl⟩, TwistCol.f_ent]
  exact congrArg (fun x ↦ TwistCol.ent TUd x (.inl 5)) (G.cut c' d')

private lemma ddl_evalDual_sec5 (L : P1DiagLift R) {m : ℤ}
    {z : (E (TwistEnd.dga (p1SuccDataU R true))).A}
    (hz : z ∈ (E (TwistEnd.dga (p1SuccDataU R true))).grading m) :
    TwistCol.ent (p1DiagResDualDataBT R) (p1EvalDual R L m (p1Sec5 R z hz)) (.inl 5) =
      (p1DiagResDualDataBT R).f (.inl 5) * z := by
  let data := p1SuccDataU R true
  let B := TwistEnd.dga data
  let TUd := p1DiagResDualDataUT R
  rw [ddl_evalDual_ent_five]
  have hfB5 : (p1DiagResDualDataBT R).f (.inl 5) =
      pt B (TwistEnd.single data .h .h (data.f .h)) (TwistEnd.single data .h .h (data.f .h)) := by
    change (envMap (p1DualRho R)).toAlgebraHom ((p1DiagResDualData R).f (.inl 5)) = _
    rw [ddl_envMap_rho_dual_f R (.inl 5)]
    exact congrArg₂ (pt B) (ddl_rho_e5_eq_single R) (ddl_rho_e5_eq_single R)
  have hf_sing : TwistEnd.single data .h .h (data.f .h) ∈ B.grading 0 := by
    have h := TwistEnd.single_mem data .h .h (data.f_mem .h)
    rwa [show (0 : ℤ) - data.deg .h + data.deg .h = 0 from by ring] at h
  rw [hfB5]
  have hent : ∀ c d, TwistCol.ent TUd ((p1Sec5 R z hz).val c d) (.inl 5) =
      TUd.f (.inl 5) * p1Proj5 R c d z := fun c d ↦ by
    change (Pi.single (.inl 5) (TUd.f (.inl 5) * p1Proj5 R c d z) : P1DiagIdx → (E (p1LocU R true)).A) (.inl 5) = _
    exact Pi.single_eq_same (Sum.inl 5) _
  rw [Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ congrArg _ (hent c d)]
  clear hent hz
  induction z using induction_pt B with
  | h0 => simp [map_zero, mul_zero]
  | hadd x y hx hy => simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy]
  | hpt _ _ P Q _ _ =>
    rw [pt_mul_of_zero B hf_sing hf_sing]
    have hterm : ∀ c d,
        evalDualPairE data 0 0 .h .h c d (pt _ (data.f .h) (data.f .h))
          (TUd.f (.inl 5) * p1Proj5 R c d (pt B P Q)) =
        pt B (TwistEnd.single data c .h (TwistEnd.val data P c .h))
          (TwistEnd.single data .h d (TwistEnd.val data Q .h d)) := fun c d ↦ by
      rw [p1Proj5_pt, ddl_dual_f_UT_5, pt_mul_of_zero _ (data.f_mem .h) (data.f_mem .h),
        evalDualPairE_pt, show (data.deg .h + 0) * (1 + 0) + data.deg c * 0 = 0 from by
          change (0 + 0) * (1 + 0) + data.deg c * 0 = 0; ring,
        Int.negOnePow_zero, Units.val_one, one_zsmul, zero_add,
        tw_of_mem (p1LocU R true) _ (data.f_mem .h), zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul,
        show tw (p1LocU R true) 0 = LinearMap.id from ite_eq_left ⟨0, rfl⟩, LinearMap.id_apply,
        (P.cut c .h).2, (Q.cut .h d).1, (P.cut c .h).2, (Q.cut .h d).1]
    rw [Finset.sum_congr rfl fun c _ ↦ (Finset.sum_congr rfl fun d _ ↦ hterm c d).trans (pt_sum_right B _ _ _).symm,
      ← pt_sum_left B]
    refine congrArg₂ (pt B) ?_ ?_
    · rw [ed_te_mul_single_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [(P.cut c .h).2]
    · rw [ed_te_single_mul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by rw [(Q.cut .h d).1]

private lemma ddl_ent_d_five (y : (TwistCol.module (p1DiagResDualDataBT R)).M) :
    TwistCol.ent (p1DiagResDualDataBT R) ((TwistCol.module (p1DiagResDualDataBT R)).d y) (.inl 5) =
      (E (TwistEnd.dga (p1SuccDataU R true))).d (TwistCol.ent (p1DiagResDualDataBT R) y (.inl 5)) := by
  rw [TwistCol.ent_d]
  have hz : ∑ i : P1DiagIdx, (p1DiagResDualDataBT R).δ (.inl 5) i * TwistCol.ent _ y i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      change (envMap (p1DualRho R)).toAlgebraHom ((p1DiagResDualData R).δ (.inl 5) i) * _ = 0
      rw [ddl_dual_δ_5_left, map_zero, zero_mul]
  rw [hz, zero_add]
  change ((0 : ℤ).negOnePow : ℤ) • _ = _
  rw [Int.negOnePow_zero, Units.val_one, one_zsmul]

private def Q5X (m : ℤ) :
    Submodule R (TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) m) where
  carrier := { G | ∀ c d, TwistCol.ent (p1DiagResDualDataUT R) (G.val c d) (.inl 5) = 0 }
  add_mem' ha hb c d := by rw [TwistBim.val_add, TwistCol.ent_add, Pi.add_apply, ha, hb, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' k G ha c d := by
    rw [TwistBim.val_smul]
    change k • TwistCol.ent (p1DiagResDualDataUT R) (G.val c d) (.inl 5) = (0 : (E (p1LocU R true)).A)
    rw [ha c d, smul_zero]

private def Q5Y (m : ℤ) : Submodule R (TwistCol.module (p1DiagResDualDataBT R)).M where
  carrier := { y | y ∈ (TwistCol.module (p1DiagResDualDataBT R)).grading m ∧
    TwistCol.ent (p1DiagResDualDataBT R) y (.inl 5) = 0 }
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, by rw [TwistCol.ent_add, Pi.add_apply, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem _, rfl⟩
  smul_mem' k y ha := ⟨Submodule.smul_mem _ k ha.1, by
    change k • TwistCol.ent (p1DiagResDualDataBT R) y (.inl 5) = (0 : (E (TwistEnd.dga (p1SuccDataU R true))).A)
    rw [ha.2, smul_zero]⟩

private lemma ddl_d_mem_Q5X {m : ℤ} {G : TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) m}
    (hG : G ∈ Q5X R m) : TwistBim.d G ∈ Q5X R (m + 1) := fun c d ↦ by
  let data := p1SuccDataU R true
  let TUd := p1DiagResDualDataUT R
  dsimp only [TwistBim.d]
  rw [ed_ent_sub, TwistCol.ent_add, Pi.add_apply,
    TwistCol.ent_sum, Finset.sum_apply, TwistCol.ent_zsmul, Pi.smul_apply,
    TwistCol.ent_d, TwistCol.ent_zsmul, Pi.smul_apply, TwistCol.ent_sum, Finset.sum_apply]
  have h1 : ∑ i, TwistCol.ent TUd (bimLMul (TwistCol.module TUd) (m + data.deg d - data.deg i) (data.δ c i) (G.val i d)) (.inl 5) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [ed_bimLMul_twistCol TUd (data.δ_mem c i), hG i d,
        zero_mul (pt (p1LocU R true) (data.δ c i) 1), smul_zero]
  have h2 : ∑ i, TUd.δ (.inl 5) i * TwistCol.ent TUd (G.val c d) i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      change (envMap (p1LocUHom R true)).toAlgebraHom ((p1DiagResDualData R).δ (.inl 5) i) * _ = 0
      rw [ddl_dual_δ_5_left, map_zero, zero_mul]
  have h3 : ∑ i, TwistCol.ent TUd (bimRMul (TwistCol.module TUd) (G.val c i) (data.δ i d)) (.inl 5) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [ed_bimRMul_twistCol TUd, hG c i, zero_mul]
  rw [h1, h2, hG c d, map_zero, smul_zero, add_zero, smul_zero, add_zero, h3, smul_zero, sub_self]

private lemma ddl_evalDual_mem_Q5Y (L : P1DiagLift R) {m : ℤ}
    {G : TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) m}
    (hG : G ∈ Q5X R m) : p1EvalDual R L m G ∈ Q5Y R m :=
  ⟨evalDual_mem _ _ G, by
    rw [ddl_evalDual_ent_five]
    exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by rw [hG c d, map_zero]⟩

private lemma ddl_q5X_of_ent_five_zero (L : P1DiagLift R) {m : ℤ}
    {G : TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) m}
    (h : TwistCol.ent (p1DiagResDualDataBT R) (p1EvalDual R L m G) (.inl 5) = 0) :
    G ∈ Q5X R m := fun c d ↦ by
  rw [← ddl_proj5_evalDual R L G c d, h, map_zero]

private lemma ddl_d_mem_Q5Y {m : ℤ} {y : (TwistCol.module (p1DiagResDualDataBT R)).M}
    (hy : y ∈ Q5Y R m) : (TwistCol.module (p1DiagResDualDataBT R)).d y ∈ Q5Y R (m + 1) :=
  ⟨(TwistCol.module _).d_mem m y hy.1, by rw [ddl_ent_d_five, hy.2, map_zero]⟩

private def q5DX (m : ℤ) : Q5X R m →ₗ[R] Q5X R (m + 1) where
  toFun G := ⟨TwistBim.d G.1, ddl_d_mem_Q5X R G.2⟩
  map_add' G₁ G₂ := Subtype.ext (map_add (TwistBim.dLin (data := p1SuccDataU R true)
    (M := TwistCol.module (p1DiagResDualDataUT R)) m) G₁.1 G₂.1)
  map_smul' k G := Subtype.ext (map_smul (TwistBim.dLin (data := p1SuccDataU R true)
    (M := TwistCol.module (p1DiagResDualDataUT R)) m) k G.1)

private def q5DY (m : ℤ) : Q5Y R m →ₗ[R] Q5Y R (m + 1) where
  toFun y := ⟨(TwistCol.module (p1DiagResDualDataBT R)).d y.1, ddl_d_mem_Q5Y R y.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private def q5Ev (L : P1DiagLift R) (m : ℤ) : Q5X R m →ₗ[R] Q5Y R m where
  toFun G := ⟨p1EvalDual R L m G.1, ddl_evalDual_mem_Q5Y R L G.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private lemma ddl_q5X_d_eq_zero {m : ℤ}
    {x : TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) m}
    (hx : x ∈ Q5X R m) (hd : TwistBim.d x = 0) : q5DX R m ⟨x, hx⟩ = 0 :=
  Subtype.ext hd

private lemma ddl_cast_d_val {m : ℤ} (h : Q5Y R (m - 1)) :
    (cast (congrArg (fun k ↦ ↥(Q5Y R k)) (sub_add_cancel m 1)) (q5DY R (m - 1) h)).1 =
      (TwistCol.module (p1DiagResDualDataBT R)).d h.1 := by
  have aux : ∀ {a b : ℤ} (hab : a = b) (z : Q5Y R a),
      (cast (congrArg (fun k ↦ ↥(Q5Y R k)) hab) z).1 = z.1 := by rintro a _ rfl _; rfl
  exact aux (sub_add_cancel m 1) (q5DY R (m - 1) h)

private lemma ddl_q5_surj (L : P1DiagLift R) (hQI : P1EvalDualQI R L)
    (m : ℤ) (y : Q5Y R m) (hy : q5DY R m y = 0) :
    ∃ (x : Q5X R m) (h : Q5Y R (m - 1)), q5DX R m x = 0 ∧
      cast (congrArg (fun k ↦ ↥(Q5Y R k)) (sub_add_cancel m 1)) (q5DY R (m - 1) h) = q5Ev R L m x - y := by
  let data := p1SuccDataU R true
  let TUdM := TwistCol.module (p1DiagResDualDataUT R)
  let TBd := p1DiagResDualDataBT R
  obtain ⟨x₀, h₀, hx₀, hh₀_m, hh₀_d⟩ := ddl_hQI_surj R L hQI m y.1 y.2.1 (congrArg Subtype.val hy)
  have hh5_m : TwistCol.ent TBd h₀ (.inl 5) ∈ (E (TwistEnd.dga data)).grading (m - 1) := by
    have h := hh₀_m (.inl 5); change _ ∈ (E (TwistEnd.dga data)).grading (m - 1 - 0) at h; rwa [sub_zero] at h
  let w := p1Sec5 R (TwistCol.ent TBd h₀ (.inl 5)) hh5_m
  let w' : TwistBim data TUdM m := TwistBim.castDeg (sub_add_cancel m 1) (TwistBim.d w)
  have hcast_d : ∀ {a b : ℤ} (hab : a = b) (Z : TwistBim data TUdM a),
      TwistBim.d Z = 0 → TwistBim.d (TwistBim.castDeg hab Z) = 0 := by rintro a _ rfl _ h; exact h
  have hcast_ev : ∀ {a b : ℤ} (hab : a = b) (Z : TwistBim data TUdM a),
      p1EvalDual R L b (TwistBim.castDeg hab Z) = p1EvalDual R L a Z := by rintro a _ rfl _; rfl
  have hev_w' : p1EvalDual R L m w' = (TwistCol.module TBd).d (p1EvalDual R L (m - 1) w) := by
    rw [hcast_ev, ← ddl_evalDual_d]
  have hdh5 : (E (TwistEnd.dga data)).d (TwistCol.ent TBd h₀ (.inl 5)) =
      TwistCol.ent TBd (p1EvalDual R L m x₀) (.inl 5) := by
    rw [← ddl_ent_d_five, hh₀_d, ed_ent_sub, y.2.2, sub_zero]
  have hw5 : TwistCol.ent TBd (p1EvalDual R L (m - 1) w) (.inl 5) = TwistCol.ent TBd h₀ (.inl 5) := by
    rw [ddl_evalDual_sec5, TwistCol.f_ent]
  have hx'_mem : x₀ - w' ∈ Q5X R m := ddl_q5X_of_ent_five_zero R L (by
    rw [map_sub, ed_ent_sub, hev_w', ddl_ent_d_five, hw5, hdh5, sub_self])
  have hh'_mem : h₀ - p1EvalDual R L (m - 1) w ∈ Q5Y R (m - 1) :=
    ⟨sub_mem hh₀_m (evalDual_mem _ _ w), by
      rw [ed_ent_sub, hw5, sub_self]⟩
  refine ⟨⟨x₀ - w', hx'_mem⟩, ⟨h₀ - p1EvalDual R L (m - 1) w, hh'_mem⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · change TwistBim.d (x₀ - w') = 0
    have hd_w' : TwistBim.d w' = 0 := hcast_d (sub_add_cancel m 1) (TwistBim.d w) (TwistBim.d_d w)
    exact (ddl_d_sub R x₀ w').trans (by rw [hx₀, hd_w', sub_self])
  · rw [ddl_cast_d_val]
    change (TwistCol.module TBd).d (h₀ - p1EvalDual R L (m - 1) w) = p1EvalDual R L m (x₀ - w') - y.1
    rw [map_sub, hh₀_d, map_sub, hev_w']
    abel

private lemma ddl_q5_inj (L : P1DiagLift R) (hQI : P1EvalDualQI R L)
    (m : ℤ) (x : Q5X R (m + 1)) (y : Q5Y R m)
    (hx : q5DX R (m + 1) x = 0) (hy : q5DY R m y = q5Ev R L (m + 1) x) :
    ∃ u : Q5X R m, q5DX R m u = x := by
  let data := p1SuccDataU R true
  let TUdM := TwistCol.module (p1DiagResDualDataUT R)
  let TBd := p1DiagResDualDataBT R
  obtain ⟨u₀, hu₀⟩ := ddl_hQI_inj R L hQI m x.1 y.1 (congrArg Subtype.val hx) y.2.1 (congrArg Subtype.val hy)
  have hdiff_m : p1EvalDual R L m u₀ - y.1 ∈ (TwistCol.module TBd).grading m :=
    sub_mem (evalDual_mem _ _ u₀) y.2.1
  have hdiff_d : (TwistCol.module TBd).d (p1EvalDual R L m u₀ - y.1) = 0 := by
    have hy_d : (TwistCol.module TBd).d y.1 = p1EvalDual R L (m + 1) x.1 := congrArg Subtype.val hy
    rw [map_sub, ddl_evalDual_d, hu₀, hy_d, sub_self]
  obtain ⟨z, k, hz, hk_m, hk_d⟩ := ddl_hQI_surj R L hQI m (p1EvalDual R L m u₀ - y.1) hdiff_m hdiff_d
  have hk5_m : TwistCol.ent TBd k (.inl 5) ∈ (E (TwistEnd.dga data)).grading (m - 1) := by
    have h := hk_m (.inl 5); change _ ∈ (E (TwistEnd.dga data)).grading (m - 1 - 0) at h; rwa [sub_zero] at h
  let w := p1Sec5 R (TwistCol.ent TBd k (.inl 5)) hk5_m
  let w' : TwistBim data TUdM m := TwistBim.castDeg (sub_add_cancel m 1) (TwistBim.d w)
  have hcast_d : ∀ {a b : ℤ} (hab : a = b) (Z : TwistBim data TUdM a),
      TwistBim.d Z = 0 → TwistBim.d (TwistBim.castDeg hab Z) = 0 := by rintro a _ rfl _ h; exact h
  have hcast_ev : ∀ {a b : ℤ} (hab : a = b) (Z : TwistBim data TUdM a),
      p1EvalDual R L b (TwistBim.castDeg hab Z) = p1EvalDual R L a Z := by rintro a _ rfl _; rfl
  have hu'_mem : u₀ - z + w' ∈ Q5X R m := ddl_q5X_of_ent_five_zero R L (by
    rw [map_add, map_sub, TwistCol.ent_add, Pi.add_apply, ed_ent_sub,
      hcast_ev, ← ddl_evalDual_d, ddl_ent_d_five, ddl_evalDual_sec5, TwistCol.f_ent,
      ← ddl_ent_d_five, hk_d, ed_ent_sub, ed_ent_sub,
      y.2.2]
    abel)
  refine ⟨⟨u₀ - z + w', hu'_mem⟩, Subtype.ext ?_⟩
  change TwistBim.d (u₀ - z + w') = x.1
  have hd_w' : TwistBim.d w' = 0 := hcast_d (sub_add_cancel m 1) (TwistBim.d w) (TwistBim.d_d w)
  exact ((ddl_d_add R (u₀ - z) w').trans (congrArg₂ (· + ·) (ddl_d_sub R u₀ z) rfl)).trans
    (by rw [hu₀, hz, hd_w', sub_zero, add_zero])

private lemma ddl_evalDual_eta (L : P1DiagLift R)
    (hm : TwistCol.gen (p1DiagResDualDataUT R) (.inr p1PinIdx) ∈
      (TwistCol.module (p1DiagResDualDataUT R)).grading
        ((p1DiagResDualData R).deg (.inr p1PinIdx) + 0 - 0)) :
    p1EvalDual R L ((p1DiagResDualData R).deg (.inr p1PinIdx))
      (TwistBim.single (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) .h .e
        (TwistCol.gen (p1DiagResDualDataUT R) (.inr p1PinIdx)) hm) =
      TwistCol.gen (p1DiagResDualDataBT R) (.inr p1PinIdx) := by
  let data := p1SuccDataU R true
  let TU := p1DiagResDataUT R
  let TUd := p1DiagResDualDataUT R
  let TBd := p1DiagResDualDataBT R
  refine TwistCol.ent_ext TBd (funext fun j ↦ ?_)
  rw [TwistCol.ent_gen]
  change ∑ a : SuccIdx, ∑ b : SuccIdx, ∑ c : SuccIdx, ∑ d : SuccIdx, ∑ i : P1DiagIdx,
      evalDualPairE data ((p1DiagResData R).deg j) ((p1DiagResData R).deg i) a b c d
        (TwistCol.ent TU ((L.toLift.κ j).val a b) i)
        (TwistCol.ent TUd ((TwistBim.single data (TwistCol.module TUd) .h .e
          (TwistCol.gen TUd (.inr p1PinIdx)) hm).val c d) i) = _
  have hv : ∀ c d i, TwistCol.ent TUd
      ((TwistBim.single data (TwistCol.module TUd) .h .e (TwistCol.gen TUd (.inr p1PinIdx)) hm).val c d) i =
      if c = .h ∧ d = .e ∧ i = .inr p1PinIdx then pt _ (data.f .h) (data.f .e) else 0 := fun c d i ↦ by
    rw [ddl_single_val_gen R .h .e (.inr p1PinIdx) (ddl_dual_f_UT_eta R)]
    by_cases hcd : c = .h ∧ d = .e
    · rcases hcd with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩, TwistCol.ent_gen]
      by_cases hi : i = .inr p1PinIdx
      · subst hi; rw [Pi.single_eq_same, ite_eq_left ⟨rfl, rfl, rfl⟩, ddl_dual_f_UT_eta]
      · rw [Pi.single_eq_of_ne hi, ite_eq_right (fun h ↦ hi h.2.2)]
    · rw [ite_eq_right hcd, ite_eq_right (fun h ↦ hcd ⟨h.1, h.2.1⟩)]; rfl
  rw [Finset.sum_eq_single .e (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦
      Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun i _ ↦ by
        rw [hv c d i]
        by_cases hi : i = .inr p1PinIdx
        · subst hi; rw [L.κ_eta_proj, ite_eq_right (fun h ↦ ha h.2.1), map_zero, LinearMap.zero_apply]
        · rw [ite_eq_right (fun h ↦ hi h.2.2), map_zero]) (by simp),
    Finset.sum_eq_single .h (fun b _ hb ↦ Finset.sum_eq_zero fun c _ ↦
      Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun i _ ↦ by
        rw [hv c d i]
        by_cases hi : i = .inr p1PinIdx
        · subst hi; rw [L.κ_eta_proj, ite_eq_right (fun h ↦ hb h.2.2), map_zero, LinearMap.zero_apply]
        · rw [ite_eq_right (fun h ↦ hi h.2.2), map_zero]) (by simp),
    Finset.sum_eq_single .h (fun c _ hc ↦ Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun i _ ↦ by
        rw [hv c d i, ite_eq_right (fun h ↦ hc h.1), map_zero]) (by simp),
    Finset.sum_eq_single .e (fun d _ hd ↦ Finset.sum_eq_zero fun i _ ↦ by
        rw [hv .h d i, ite_eq_right (fun h ↦ hd h.2.1), map_zero]) (by simp),
    Finset.sum_eq_single (.inr p1PinIdx) (fun i _ hi ↦ by
        rw [hv .h .e i, ite_eq_right (fun h ↦ hi h.2.2), map_zero]) (by simp)]
  rw [hv .h .e (.inr p1PinIdx), ite_eq_left ⟨rfl, rfl, rfl⟩, L.κ_eta_proj]
  by_cases hj : j = .inr p1PinIdx
  · subst hj
    rw [ite_eq_left ⟨rfl, rfl, rfl⟩, Pi.single_eq_same, ddl_res_f_UT_eta, evalDualPairE_pt,
      p1DiagResData_deg_eta,
      show (data.deg .e + -2) * (1 + -2) + data.deg .h * -2 = 2 from rfl,
      show ((2 : ℤ).negOnePow : ℤ) = 1 from rfl, one_zsmul,
      tw_of_mem _ _ (data.f_mem .h), tw_of_mem _ _ (data.f_mem .e),
      zero_mul, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, one_zsmul,
      data.f_idem, data.f_idem]
    change pt _ _ _ = (envMap (p1DualRho R)).toAlgebraHom ((p1DiagResDualData R).f (.inr p1PinIdx))
    rw [ddl_envMap_rho_dual_f R (.inr p1PinIdx)]
    exact congrArg₂ (pt _) (ddl_rho_e5_eq_single R).symm (ddl_rho_e4_eq_single R).symm
  · rw [ite_eq_right (fun h ↦ hj h.1), Pi.single_eq_of_ne hj, map_zero, LinearMap.zero_apply]

/-! ## Section 3: Rank induction on `Q₅^∨` and adjoining `.inl 5` -/

private structure PartialDualLift (L : P1DiagLift R) (n : ℕ) where
  κ : ∀ s : P1DiagIdx, TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R))
    ((p1DiagResDualData R).deg s)
  h : ∀ s : P1DiagIdx, (TwistCol.module (p1DiagResDualDataBT R)).M
  κ_q5 : ∀ s, κ s ∈ Q5X R ((p1DiagResDualData R).deg s)
  h_q5 : ∀ s, h s ∈ Q5Y R ((p1DiagResDualData R).deg s - 1)
  κ_left : ∀ s, s ≠ .inl 5 → p1DualRank s < n →
    TwistBim.lmul0 _ _ ((p1DualRho R).map_grading 0 _ ((p1PinFD R).idem_deg0 (p1DiagRightV s))) (κ s) = κ s
  κ_right : ∀ s, s ≠ .inl 5 → p1DualRank s < n →
    TwistBim.rmul0 _ _ (κ s) ((p1DualRho R).map_grading 0 _ ((p1PinFD R).idem_deg0 (p1DiagLeftV s))) = κ s
  κ_d : ∀ s, s ≠ .inl 5 → p1DualRank s < n → ∀ j l,
    (TwistBim.d (κ s)).val j l =
      ∑ r : P1DiagIdx, TwistBim.envActEntry _ _ (κ r) j l
        ((envMap (p1DualRho R)).toAlgebraHom ((p1DiagResDualData R).δ r s))
  h_d : ∀ s, s ≠ .inl 5 → p1DualRank s < n →
    (TwistCol.module (p1DiagResDualDataBT R)).d (h s) =
      TwistCol.gen (p1DiagResDualDataBT R) s -
      p1EvalDual R L ((p1DiagResDualData R).deg s) (κ s) -
      ∑ r : P1DiagIdx, op ((p1DiagResDualDataBT R).δ r s) • h r
  fixEta : p1DualRank (.inr p1PinIdx) < n →
    κ (.inr p1PinIdx) =
      TwistBim.single (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) .h .e
        (TwistCol.gen (p1DiagResDualDataUT R) (.inr p1PinIdx))
        (by
          change TwistCol.gen (p1DiagResDualDataUT R) (Sum.inr p1PinIdx) ∈
            (TwistCol.module (p1DiagResDualDataUT R)).grading ((p1DiagResDualData R).deg (Sum.inr p1PinIdx) + 0 - 0)
          rw [add_zero, sub_zero]; exact (TwistCol.basis (p1DiagResDualDataUT R)).gen_mem (Sum.inr p1PinIdx))

private lemma ddl_envAct_mem_Q5X {m de : ℤ}
    {G : TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) m}
    (hG : G ∈ Q5X R m) {e : (E (TwistEnd.dga (p1SuccDataU R true))).A}
    (he : e ∈ (E (TwistEnd.dga (p1SuccDataU R true))).grading de) :
    TwistBim.envAct (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) G he ∈ Q5X R (m + de) := fun c d ↦ by
  let data := p1SuccDataU R true
  let TUd := p1DiagResDualDataUT R
  change TwistCol.ent TUd (TwistBim.envActEntry data (TwistCol.module TUd) G c d e) (.inl 5) = 0
  clear he
  induction e using induction_pt (TwistEnd.dga data) with
  | h0 => rw [map_zero]; rfl
  | hadd x y hx hy => rw [map_add, TwistCol.ent_add, Pi.add_apply, hx, hy, add_zero]
  | hpt p _ P Q hP _ =>
    rw [TwistBim.envActEntry_pt, tw_of_mem _ m hP, TwistCol.ent_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [TwistCol.ent_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [dlp_twistEnd_val_zsmul, bimLMul_zsmul_left, bimRMul_zsmul_left,
      TwistCol.ent_zsmul, Pi.smul_apply, ed_bimRMul_twistCol, ed_bimLMul_twistCol TUd (hP c a),
      hG a b, zero_mul, smul_zero, zero_mul, smul_zero]

private lemma ddl_lmul0_rmul0_mem_Q5X {m : ℤ}
    {G : TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) m}
    (hG : G ∈ Q5X R m) {P Q : (TwistEnd.dga (p1SuccDataU R true)).A}
    (hP : P ∈ (TwistEnd.dga (p1SuccDataU R true)).grading 0)
    (hQ : Q ∈ (TwistEnd.dga (p1SuccDataU R true)).grading 0) :
    TwistBim.lmul0 _ _ hP (TwistBim.rmul0 _ _ G hQ) ∈ Q5X R m := fun c d ↦ by
  rw [TwistBim.lmul0_rmul0_eq_envAct]
  exact ddl_envAct_mem_Q5X R hG (by simpa using pt_mem (TwistEnd.dga _) hP hQ : pt _ P Q ∈ (E _).grading 0) c d

private lemma ddl_smul_mem_Q5Y {m de : ℤ}
    {y : (TwistCol.module (p1DiagResDualDataBT R)).M} (hy : y ∈ Q5Y R m)
    {e : (E (TwistEnd.dga (p1SuccDataU R true))).A}
    (he : e ∈ (E (TwistEnd.dga (p1SuccDataU R true))).grading de) :
    op e • y ∈ Q5Y R (m + de) :=
  ⟨(TwistCol.module _).smul_mem m de y e hy.1 he, by rw [TwistCol.ent_smul, hy.2, zero_mul]⟩

private lemma ddl_gen_mem_Q5Y {s : P1DiagIdx} (hs : s ≠ .inl 5) :
    TwistCol.gen (p1DiagResDualDataBT R) s ∈ Q5Y R ((p1DiagResDualData R).deg s) :=
  ⟨(TwistCol.basis _).gen_mem s, by rw [TwistCol.ent_gen, Pi.single_eq_of_ne hs.symm]⟩

private lemma ddl_single_cut_eh (a b : SuccIdx) (vL vR : Fin 8)
    (hL : ∀ j i, TwistEnd.val (p1SuccDataU R true) ((p1DualRho R).toAlgebraHom ((p1PinFD R).idem vL)) j i =
      if j = a ∧ i = a then (p1SuccDataU R true).f a else 0)
    (hR : ∀ i l, TwistEnd.val (p1SuccDataU R true) ((p1DualRho R).toAlgebraHom ((p1PinFD R).idem vR)) i l =
      if i = b ∧ l = b then (p1SuccDataU R true).f b else 0)
    {m : ℤ} (X : TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) m)
    (g : (TwistCol.module (p1DiagResDualDataUT R)).M)
    (hg : ∀ j l, X.val j l = if j = a ∧ l = b then g else 0) :
    TwistBim.lmul0 _ _ ((p1DualRho R).map_grading 0 _ ((p1PinFD R).idem_deg0 vL)) X = X ∧
    TwistBim.rmul0 _ _ X ((p1DualRho R).map_grading 0 _ ((p1PinFD R).idem_deg0 vR)) = X := by
  let data := p1SuccDataU R true
  let TUdM := TwistCol.module (p1DiagResDualDataUT R)
  constructor
  · refine TwistBim.ext fun j l ↦ ?_
    dsimp only [TwistBim.lmul0]
    rw [Finset.sum_eq_single a (fun i _ hi ↦ by
        rw [hL j i, ite_eq_right (fun h ↦ hi h.2), bimLMul_zero_left]) (by simp), hL j a]
    by_cases hj : j = a
    · subst hj; rw [ite_eq_left ⟨rfl, rfl⟩]; exact X.cut_left _ j l
    · rw [ite_eq_right (fun h ↦ hj h.1), bimLMul_zero_left, hg j l, ite_eq_right (fun h ↦ hj h.1)]
  · refine TwistBim.ext fun j l ↦ ?_
    dsimp only [TwistBim.rmul0]
    rw [Finset.sum_eq_single b (fun i _ hi ↦ by
        rw [hR i l, ite_eq_right (fun h ↦ hi h.1), bimRMul_zero_right]) (by simp), hR b l]
    by_cases hl : l = b
    · subst hl; rw [ite_eq_left ⟨rfl, rfl⟩]; exact X.cut_right j l
    · rw [ite_eq_right (fun h ↦ hl h.2), bimRMul_zero_right, hg j l, ite_eq_right (fun h ↦ hl h.2)]

private lemma ddl_castDeg_val {m₁ m₂ : ℤ} (h : m₁ = m₂)
    (G : TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) m₁)
    (j l : SuccIdx) : (TwistBim.castDeg h G).val j l = G.val j l := by subst h; rfl

private lemma ddl_castDeg_d_val {m₁ m₂ : ℤ} (h : m₁ = m₂)
    (G : TwistBim (p1SuccDataU R true) (TwistCol.module (p1DiagResDualDataUT R)) m₁)
    (j l : SuccIdx) : (TwistBim.d (TwistBim.castDeg h G)).val j l = (TwistBim.d G).val j l := by
  subst h; rfl

private lemma ddl_mc_B (q s : P1DiagIdx) :
    (∑ r : P1DiagIdx, (p1DiagResDualDataBT R).δ q r * (p1DiagResDualDataBT R).δ r s) +
      (((p1DiagResDualData R).deg q).negOnePow : ℤ) •
        (E (TwistEnd.dga (p1SuccDataU R true))).d ((p1DiagResDualDataBT R).δ q s) = 0 :=
  (p1DiagResDualDataBT R).mc q s

private lemma ddl_d_α_src (L : P1DiagLift R) {n : ℕ} (P : PartialDualLift R L n)
    (s : P1DiagIdx) (hs : p1DualRank s = n) :
    let data := p1SuccDataU R true
    let TUdM := TwistCol.module (p1DiagResDualDataUT R)
    let TBd := p1DiagResDualDataBT R
    let Td := p1DiagResDualData R
    let α : TwistBim data TUdM (Td.deg s + 1) :=
      ∑ r : P1DiagIdx, TwistBim.castDeg (by dsimp only [TBd, Td, p1DiagResDualDataBT, TwistCol.push]; ring)
        (TwistBim.envAct data TUdM (P.κ r) (TBd.δ_mem r s))
    α ∈ Q5X R (Td.deg s + 1) ∧ TwistBim.d α = 0 ∧
      (∀ s', s' = s → (TwistCol.module TBd).d
        (TwistCol.gen TBd s - ∑ r : P1DiagIdx, op (TBd.δ r s) • P.h r) =
        p1EvalDual R L (Td.deg s + 1) α) := by
  let data := p1SuccDataU R true
  let TUdM := TwistCol.module (p1DiagResDualDataUT R)
  let TBd := p1DiagResDualDataBT R
  let Td := p1DiagResDualData R
  let αTerm : P1DiagIdx → TwistBim data TUdM (Td.deg s + 1) := fun r ↦
    TwistBim.castDeg (by dsimp only [TBd, Td, p1DiagResDualDataBT, TwistCol.push]; ring)
      (TwistBim.envAct data TUdM (P.κ r) (TBd.δ_mem r s))
  refine ⟨?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun r _ c d ↦ ?_
    rw [ddl_castDeg_val]
    exact ddl_envAct_mem_Q5X R (P.κ_q5 r) (TBd.δ_mem r s) c d
  · refine TwistBim.ext fun j l ↦ ?_
    rw [TwistBim.d_sum_val]
    have hterm : ∀ r : P1DiagIdx, (TwistBim.d (αTerm r)).val j l =
        (∑ q : P1DiagIdx, TwistBim.envActEntry data TUdM (P.κ q) j l (TBd.δ q r * TBd.δ r s)) +
        ((Td.deg r).negOnePow : ℤ) • TwistBim.envActEntry data TUdM (P.κ r) j l ((E (TwistEnd.dga data)).d (TBd.δ r s)) := fun r ↦ by
      dsimp only [αTerm]
      rw [ddl_castDeg_d_val, TwistBim.envAct_d]
      refine congrArg₂ (· + ·) ?_ rfl
      by_cases hδ : Td.δ r s = 0
      · have hδB : TBd.δ r s = 0 := by change (envMap (p1DualRho R)).toAlgebraHom (Td.δ r s) = 0; rw [hδ, map_zero]
        rw [hδB, map_zero]
        exact (Finset.sum_eq_zero fun _ _ ↦ by rw [mul_zero, map_zero]).symm
      · have hrn : p1DualRank r < n := hs ▸ ddl_dual_δ_rank R r s hδ
        have hr5 : r ≠ .inl 5 := fun hr ↦ hδ (hr ▸ ddl_dual_δ_5_left R s)
        have hdk : TwistBim.d (P.κ r) = ∑ q : P1DiagIdx,
            TwistBim.castDeg (by dsimp only [TBd, Td, p1DiagResDualDataBT, TwistCol.push]; ring)
              (TwistBim.envAct data TUdM (P.κ q) (TBd.δ_mem q r)) :=
          TwistBim.ext fun a b ↦ by rw [TwistBim.val_sum]; exact P.κ_d r hr5 hrn a b
        rw [hdk, TwistBim.envActEntry_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [TwistBim.envActEntry_castDeg, TwistBim.envActEntry_mul data TUdM (P.κ q) (TBd.δ_mem q r) (TBd.δ_mem r s)]
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_add_distrib,
      Finset.sum_comm (f := fun r q ↦ TwistBim.envActEntry data TUdM (P.κ q) j l (TBd.δ q r * TBd.δ r s)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun q _ ↦ by rw [← map_sum, ← map_zsmul, ← map_add, ddl_mc_B R q s, map_zero]
  · intro _ _
    rw [map_sub, ddl_d_gen, map_sum, map_sum]
    have hcast_ev : ∀ r, p1EvalDual R L (Td.deg s + 1) (αTerm r) =
        op (TBd.δ r s) • p1EvalDual R L (Td.deg r) (P.κ r) := fun r ↦ by
      have hc : ∀ {a b : ℤ} (hab : a = b) (Z : TwistBim data TUdM a),
          p1EvalDual R L b (TwistBim.castDeg hab Z) = p1EvalDual R L a Z := by rintro a _ rfl _; rfl
      exact (hc _ _).trans (ddl_evalDual_envAct R L (P.κ r) (TBd.δ_mem r s))
    rw [Finset.sum_congr rfl fun r _ ↦ hcast_ev r]
    have hdh : ∀ r : P1DiagIdx, (TwistCol.module TBd).d (op (TBd.δ r s) • P.h r) =
        op (TBd.δ r s) • TwistCol.gen TBd r -
        op (TBd.δ r s) • p1EvalDual R L (Td.deg r) (P.κ r) -
        (∑ q : P1DiagIdx, op (TBd.δ q r * TBd.δ r s) • P.h q) -
        ((Td.deg r).negOnePow : ℤ) • (op ((E (TwistEnd.dga data)).d (TBd.δ r s)) • P.h r) := fun r ↦ by
      rw [(TwistCol.module TBd).leibniz (Td.deg r - 1) (Td.deg s - Td.deg r + 1) (P.h r) (TBd.δ r s)
        (P.h_q5 r).1 (TBd.δ_mem r s)]
      have hsgn : ((Td.deg r - 1).negOnePow : ℤ) = -((Td.deg r).negOnePow : ℤ) := by
        have h1 := dlp_negOnePow_add (Td.deg r - 1) 1
        rw [sub_add_cancel] at h1; rw [h1, show ((1 : ℤ).negOnePow : ℤ) = -1 from rfl]; ring
      rw [hsgn, neg_smul, ← sub_eq_add_neg]
      congr 1
      by_cases hδ : Td.δ r s = 0
      · have hδB : TBd.δ r s = 0 := by change (envMap (p1DualRho R)).toAlgebraHom (Td.δ r s) = 0; rw [hδ, map_zero]
        simp [hδB, mul_zero, zero_smul]
      · have hrn : p1DualRank r < n := hs ▸ ddl_dual_δ_rank R r s hδ
        have hr5 : r ≠ .inl 5 := fun hr ↦ hδ (hr ▸ ddl_dual_δ_5_left R s)
        rw [P.h_d r hr5 hrn, smul_sub, smul_sub, Finset.smul_sum]
        congr 1
        exact Finset.sum_congr rfl fun q _ ↦ by rw [smul_smul, ← op_mul]
    rw [Finset.sum_congr rfl fun r _ ↦ hdh r, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib]
    have hmc : (∑ r, ∑ q, op (TBd.δ q r * TBd.δ r s) • P.h q) +
        (∑ r, ((Td.deg r).negOnePow : ℤ) • (op ((E (TwistEnd.dga data)).d (TBd.δ r s)) • P.h r)) = 0 := by
      rw [Finset.sum_comm (f := fun r q ↦ op (TBd.δ q r * TBd.δ r s) • P.h q), ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hlin : (∑ r, op (TBd.δ q r * TBd.δ r s) • P.h q) +
          ((Td.deg q).negOnePow : ℤ) • (op ((E (TwistEnd.dga data)).d (TBd.δ q s)) • P.h q) =
          op ((∑ r, TBd.δ q r * TBd.δ r s) + ((Td.deg q).negOnePow : ℤ) • (E (TwistEnd.dga data)).d (TBd.δ q s)) • P.h q := by
        rw [MulOpposite.op_add, add_smul, ← Finset.sum_smul,
          show (∑ i : P1DiagIdx, op (TBd.δ q i * TBd.δ i s)) = op (∑ r : P1DiagIdx, TBd.δ q r * TBd.δ r s) from
            (map_sum (MulOpposite.opAddEquiv (α := (E (TwistEnd.dga data)).A)) _ _).symm,
          show ∀ (c : ℤ) (a : (E _).A),
          c • (op a • P.h q) = op (c • a) • P.h q from fun c a ↦ (smul_assoc c (op a) (P.h q)).symm]
      rw [hlin, ddl_mc_B R q s, op_zero, zero_smul]
    exact sub_eq_zero.mp (by rw [← hmc]; abel)

private lemma exists_partialDualLift_step (L : P1DiagLift R) (hQI : P1EvalDualQI R L)
    (n : ℕ) (P : PartialDualLift R L n) : Nonempty (PartialDualLift R L (n + 1)) := by
  let data := p1SuccDataU R true
  let TUd := p1DiagResDualDataUT R
  let TUdM := TwistCol.module TUd
  let TBd := p1DiagResDualDataBT R
  let TBdM := TwistCol.module TBd
  let Td := p1DiagResDualData R
  let ρ := p1DualRho R
  have hρ_m : ∀ v : Fin 8, ρ.toAlgebraHom ((p1PinFD R).idem v) ∈ (TwistEnd.dga data).grading 0 :=
    fun v ↦ ρ.map_grading 0 _ ((p1PinFD R).idem_deg0 v)
  have hρ_id : ∀ v : Fin 8, ρ.toAlgebraHom ((p1PinFD R).idem v) * ρ.toAlgebraHom ((p1PinFD R).idem v) =
      ρ.toAlgebraHom ((p1PinFD R).idem v) := fun v ↦ by rw [← map_mul, (p1PinFD R).idem_self v]
  have hρ_d : ∀ v : Fin 8, (TwistEnd.dga data).d (ρ.toAlgebraHom ((p1PinFD R).idem v)) = 0 :=
    fun v ↦ by rw [← ρ.map_d, (p1PinFD R).idem_d v, map_zero]
  have hm_eta : TwistCol.gen TUd (.inr p1PinIdx) ∈ TUdM.grading (Td.deg (.inr p1PinIdx) + 0 - 0) := by
    rw [add_zero, sub_zero]; exact (TwistCol.basis TUd).gen_mem (.inr p1PinIdx)
  have hchoice : ∀ s : P1DiagIdx, ∃ (X : TwistBim data TUdM (Td.deg s)) (H : TBdM.M),
      X ∈ Q5X R (Td.deg s) ∧ H ∈ Q5Y R (Td.deg s - 1) ∧
      (s ≠ .inl 5 → p1DualRank s = n →
        TwistBim.lmul0 data TUdM (hρ_m (p1DiagRightV s)) X = X ∧
        TwistBim.rmul0 data TUdM X (hρ_m (p1DiagLeftV s)) = X ∧
        (∀ j l, (TwistBim.d X).val j l = ∑ r, TwistBim.envActEntry data TUdM (P.κ r) j l (TBd.δ r s)) ∧
        TBdM.d H = TwistCol.gen TBd s - p1EvalDual R L (Td.deg s) X - ∑ r, op (TBd.δ r s) • P.h r ∧
        (∀ he : s = .inr p1PinIdx, X = TwistBim.castDeg (congrArg Td.deg he.symm)
          (TwistBim.single data TUdM .h .e (TwistCol.gen TUd (.inr p1PinIdx)) hm_eta))) := by
    intro s
    by_cases hsn : s ≠ .inl 5 ∧ p1DualRank s = n
    · rcases hsn with ⟨hs5, hsr⟩
      by_cases hseta : s = .inr p1PinIdx
      · subst hseta
        let κE := TwistBim.single data TUdM .h .e (TwistCol.gen TUd (.inr p1PinIdx)) hm_eta
        have hval : ∀ j l, κE.val j l = if j = .h ∧ l = .e then TwistCol.gen TUd (.inr p1PinIdx) else 0 :=
          ddl_single_val_gen R .h .e (.inr p1PinIdx) (ddl_dual_f_UT_eta R) hm_eta
        have hq5 : κE ∈ Q5X R (Td.deg (.inr p1PinIdx)) := fun c d ↦ by
          rw [hval]; split_ifs
          · rw [TwistCol.ent_gen, Pi.single_eq_of_ne (by decide)]
          · rfl
        have hcut := ddl_single_cut_eh R .h .e 5 4 (ddl_rho_e5 R) (ddl_rho_e4 R) κE _ hval
        have hd0 : ∀ j l, (TwistBim.d κE).val j l = 0 := fun j l ↦ by
          dsimp only [TwistBim.d]
          have h1 : ∑ i, bimLMul TUdM (Td.deg (.inr p1PinIdx) + data.deg l - data.deg i) (data.δ j i) (κE.val i l) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              rw [hval]; split_ifs with h
              · rw [h.1, (ddl_succDelta_e_h R).2.2.1 j, bimLMul_zero_left]
              · exact bimLMul_zero_right TUdM _ _
          have h2 : TUdM.d (κE.val j l) = 0 := by
            rw [hval]; split_ifs
            · refine TwistCol.ent_ext TUd (funext fun r ↦ ?_)
              rw [TwistCol.ent_d, TwistCol.ent_gen]
              rw [Finset.sum_eq_single (.inr p1PinIdx) (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, mul_zero]) (by simp),
                Pi.single_eq_same, TUd.δ_right]
              have hδ0 : TUd.δ r (.inr p1PinIdx) = 0 := by
                change (envMap (p1LocUHom R true)).toAlgebraHom (Td.δ r (.inr p1PinIdx)) = 0
                rw [ddl_dual_δ_eta_right, map_zero]
              have hfd : (E (p1LocU R true)).d (Pi.single (M := fun _ ↦ (E (p1LocU R true)).A) (.inr p1PinIdx) (TUd.f (.inr p1PinIdx)) r) = 0 := by
                by_cases h : r = .inr p1PinIdx
                · subst h; rw [Pi.single_eq_same, TUd.f_d]
                · rw [Pi.single_eq_of_ne h, map_zero]
              rw [hδ0, hfd, smul_zero, add_zero]; rfl
            · exact map_zero _
          have h3 : ∑ i, bimRMul TUdM (κE.val j i) (data.δ i l) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              rw [hval]; split_ifs with h
              · rw [h.2, (ddl_succDelta_e_h R).2.1 l, bimRMul_zero_right]
              · exact bimRMul_zero_left _ _
          rw [h1, h2, smul_zero, add_zero, h3, smul_zero, sub_self]
        refine ⟨κE, 0, hq5, Submodule.zero_mem _, fun _ _ ↦ ⟨hcut.1, hcut.2,
          fun j l ↦ by
            rw [hd0]
            exact (Finset.sum_eq_zero fun r _ ↦ by
              have h0 : TBd.δ r (.inr p1PinIdx) = 0 := by
                change (envMap ρ).toAlgebraHom (Td.δ r (.inr p1PinIdx)) = 0
                rw [ddl_dual_δ_eta_right, map_zero]
              rw [h0, map_zero]).symm,
          by
            rw [map_zero, ddl_evalDual_eta R L hm_eta, sub_self, zero_sub]
            exact (neg_eq_zero.mpr (Finset.sum_eq_zero fun r _ ↦ by
              have h0 : TBd.δ r (.inr p1PinIdx) = 0 := by
                change (envMap ρ).toAlgebraHom (Td.δ r (.inr p1PinIdx)) = 0
                rw [ddl_dual_δ_eta_right, map_zero]
              rw [h0, op_zero, zero_smul])).symm,
          fun _ ↦ rfl⟩⟩
      · -- General `s ≠ .inl 5, s ≠ .inr p1PinIdx`
        let α : TwistBim data TUdM (Td.deg s + 1) :=
          ∑ r : P1DiagIdx, TwistBim.castDeg (by dsimp only [TBd, Td, p1DiagResDualDataBT, TwistCol.push]; ring)
            (TwistBim.envAct data TUdM (P.κ r) (TBd.δ_mem r s))
        let β : TBdM.M := TwistCol.gen TBd s - ∑ r : P1DiagIdx, op (TBd.δ r s) • P.h r
        have hα := ddl_d_α_src R L P s hsr
        have hα_q5 : α ∈ Q5X R (Td.deg s + 1) := hα.1
        have hα_d : TwistBim.d α = 0 := hα.2.1
        have hβ_d : TBdM.d β = p1EvalDual R L (Td.deg s + 1) α := hα.2.2 s rfl
        have hβ_q5 : β ∈ Q5Y R (Td.deg s) :=
          sub_mem (ddl_gen_mem_Q5Y R hs5) (Submodule.sum_mem _ fun r _ ↦ by
            have h := ddl_smul_mem_Q5Y R (P.h_q5 r) (TBd.δ_mem r s)
            rwa [show (p1DiagResDualData R).deg r - 1 + (TBd.deg s - TBd.deg r + 1) = Td.deg s from by
              dsimp only [TBd, Td, p1DiagResDualDataBT, TwistCol.push]; ring] at h)
        have hα_d' : q5DX R (Td.deg s + 1) ⟨α, hα_q5⟩ = 0 := ddl_q5X_d_eq_zero R hα_q5 hα_d
        have hβ_d' : q5DY R (Td.deg s) ⟨β, hβ_q5⟩ = q5Ev R L (Td.deg s + 1) ⟨α, hα_q5⟩ := Subtype.ext hβ_d
        obtain ⟨X₀, H₀, hdX₀, hdH₀⟩ := exists_lift_of_quasiIso
          (q5DX R) (q5DY R) (q5Ev R L)
          (fun _ G ↦ Subtype.ext (ddl_evalDual_d R L G.1))
          (ddl_q5_surj R L hQI) (ddl_q5_inj R L hQI)
          (Td.deg s) ⟨α, hα_q5⟩ ⟨β, hβ_q5⟩ hα_d' hβ_d'
        let vL := p1DiagRightV s
        let vR := p1DiagLeftV s
        let X := TwistBim.lmul0 data TUdM (hρ_m vL) (TwistBim.rmul0 data TUdM X₀.1 (hρ_m vR))
        let H := op (TBd.f s) • H₀.1
        have hf_eq : TBd.f s = pt _ (ρ.toAlgebraHom ((p1PinFD R).idem vL)) (ρ.toAlgebraHom ((p1PinFD R).idem vR)) :=
          ddl_envMap_rho_dual_f R s
        have hf_m : TBd.f s ∈ (E (TwistEnd.dga data)).grading 0 := TBd.f_mem s
        have hα_cut : TwistBim.lmul0 data TUdM (hρ_m vL) (TwistBim.rmul0 data TUdM α (hρ_m vR)) = α :=
          TwistBim.ext fun j l ↦ by
            rw [TwistBim.lmul0_rmul0_eq_envAct, TwistBim.envActEntry_sum, TwistBim.val_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [TwistBim.envActEntry_castDeg, TwistBim.envActEntry_mul data TUdM (P.κ r) (TBd.δ_mem r s)
              (by simpa using pt_mem (TwistEnd.dga data) (hρ_m vL) (hρ_m vR)),
              ← hf_eq, TBd.δ_right]; rfl
        have hβ_cut : op (TBd.f s) • β = β := by
          have hgf : op (TBd.f s) • TwistCol.gen TBd s = TwistCol.gen TBd s := (TwistCol.basis TBd).gen_f s
          rw [smul_sub, hgf, Finset.smul_sum]
          congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [smul_smul, ← op_mul, TBd.δ_right]
        have hH_m : op (TBd.f s) • H₀.1 ∈ Q5Y R (Td.deg s - 1) := by
          have h := ddl_smul_mem_Q5Y R H₀.2 hf_m; convert h using 2; ring
        refine ⟨X, H, ddl_lmul0_rmul0_mem_Q5X R X₀.2 (hρ_m vL) (hρ_m vR), hH_m, fun _ _ ↦ ⟨
          TwistBim.lmul0_idem data TUdM _ (hρ_m vL) (hρ_id vL),
          by rw [TwistBim.lmul0_rmul0_comm, TwistBim.rmul0_idem data TUdM _ (hρ_m vR) (hρ_id vR)],
          fun j l ↦ by
            have hdX₀' : TwistBim.d X₀.1 = α := congrArg Subtype.val hdX₀
            have h1 : (TwistBim.d X).val j l =
                (TwistBim.lmul0 data TUdM (hρ_m vL) (TwistBim.rmul0 data TUdM (TwistBim.d X₀.1) (hρ_m vR))).val j l := by
              rw [TwistBim.lmul0_d data TUdM _ (hρ_m vL) (hρ_d vL),
                TwistBim.rmul0_d data TUdM _ (hρ_m vR) (hρ_d vR)]
            have h2 := congrArg (fun Z : TwistBim data TUdM (Td.deg s + 1) ↦
              (TwistBim.lmul0 data TUdM (hρ_m vL) (TwistBim.rmul0 data TUdM Z (hρ_m vR))).val j l) hdX₀'
            have h3 : (TwistBim.lmul0 data TUdM (hρ_m vL) (TwistBim.rmul0 data TUdM α (hρ_m vR))).val j l =
                ∑ r, TwistBim.envActEntry data TUdM (P.κ r) j l (TBd.δ r s) := by
              rw [congrArg (fun Z : TwistBim data TUdM (Td.deg s + 1) ↦ Z.val j l) hα_cut, TwistBim.val_sum]
              exact Finset.sum_congr rfl fun r _ ↦ ddl_castDeg_val R _ _ j l
            rw [h1, h2]; exact h3,
          by
            rw [TBdM.leibniz (Td.deg s - 1) 0 H₀.1 (TBd.f s) H₀.2.1 hf_m, TBd.f_d,
              op_zero, zero_smul, smul_zero, add_zero]
            have hh_eq := congrArg Subtype.val hdH₀.symm
            rw [ddl_cast_d_val] at hh_eq
            change op (TBd.f s) • TBdM.d H₀.1 = _
            rw [hh_eq]
            change op (TBd.f s) • (β - p1EvalDual R L (Td.deg s) X₀.1) = _
            rw [smul_sub, hβ_cut]
            have hX_ev : op (TBd.f s) • p1EvalDual R L (Td.deg s) X₀.1 = p1EvalDual R L (Td.deg s) X := by
              have hpt_m : pt (TwistEnd.dga data) (ρ.toAlgebraHom ((p1PinFD R).idem vL))
                  (ρ.toAlgebraHom ((p1PinFD R).idem vR)) ∈ (E (TwistEnd.dga data)).grading 0 := by
                simpa using pt_mem (TwistEnd.dga data) (hρ_m vL) (hρ_m vR)
              have hX_eq : X = TwistBim.castDeg (add_zero (Td.deg s))
                  (TwistBim.envAct data TUdM X₀.1 hpt_m) :=
                TwistBim.ext fun j l ↦ (TwistBim.lmul0_rmul0_eq_envAct data TUdM X₀.1 (hρ_m vL) (hρ_m vR) j l).trans
                  (ddl_castDeg_val R (add_zero (Td.deg s)) (TwistBim.envAct data TUdM X₀.1 hpt_m) j l).symm
              have hc : ∀ {a b : ℤ} (hab : a = b) (Z : TwistBim data TUdM a),
                  p1EvalDual R L b (TwistBim.castDeg hab Z) = p1EvalDual R L a Z := by rintro a _ rfl _; rfl
              rw [hX_eq, hc, ddl_evalDual_envAct, ← hf_eq]
            rw [hX_ev, sub_right_comm],
          fun he ↦ absurd he hseta⟩⟩
    · refine ⟨0, 0, Submodule.zero_mem _, Submodule.zero_mem _, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hsn⟩
  choose κnew hnew hspec using hchoice
  classical
  let κ' : ∀ s, TwistBim data TUdM (Td.deg s) := fun s ↦
    if s ≠ .inl 5 ∧ p1DualRank s = n then κnew s else P.κ s
  let h' : ∀ s, TBdM.M := fun s ↦
    if s ≠ .inl 5 ∧ p1DualRank s = n then hnew s else P.h s
  have hκ_eq : ∀ s, s ≠ .inl 5 → p1DualRank s = n → κ' s = κnew s := fun s h1 h2 ↦ ite_eq_left ⟨h1, h2⟩
  have hκ_ne : ∀ s, p1DualRank s < n → κ' s = P.κ s := fun s h ↦ ite_eq_right (fun hh ↦ by omega)
  have hh_eq : ∀ s, s ≠ .inl 5 → p1DualRank s = n → h' s = hnew s := fun s h1 h2 ↦ ite_eq_left ⟨h1, h2⟩
  have hh_ne : ∀ s, p1DualRank s < n → h' s = P.h s := fun s h ↦ ite_eq_right (fun hh ↦ by omega)
  refine ⟨{
    κ := κ'
    h := h'
    κ_q5 := fun s ↦ by dsimp only [κ']; split_ifs; exact (hspec s).1; exact P.κ_q5 s
    h_q5 := fun s ↦ by dsimp only [h']; split_ifs; exact (hspec s).2.1; exact P.h_q5 s
    κ_left := fun s hs5 hsn ↦ by
      by_cases heq : p1DualRank s = n
      · rw [hκ_eq s hs5 heq]; exact ((hspec s).2.2 hs5 heq).1
      · rw [hκ_ne s (by omega)]; exact P.κ_left s hs5 (by omega)
    κ_right := fun s hs5 hsn ↦ by
      by_cases heq : p1DualRank s = n
      · rw [hκ_eq s hs5 heq]; exact ((hspec s).2.2 hs5 heq).2.1
      · rw [hκ_ne s (by omega)]; exact P.κ_right s hs5 (by omega)
    κ_d := fun s hs5 hsn j l ↦ by
      have hsum : ∀ r, TwistBim.envActEntry data TUdM (κ' r) j l ((envMap ρ).toAlgebraHom (Td.δ r s)) =
          TwistBim.envActEntry data TUdM (P.κ r) j l ((envMap ρ).toAlgebraHom (Td.δ r s)) := fun r ↦ by
        by_cases hδ : Td.δ r s = 0
        · rw [hδ, map_zero, map_zero, map_zero]
        · rw [hκ_ne r (by have := ddl_dual_δ_rank R r s hδ; omega)]
      rw [Finset.sum_congr rfl fun r _ ↦ hsum r]
      by_cases heq : p1DualRank s = n
      · rw [hκ_eq s hs5 heq]; exact ((hspec s).2.2 hs5 heq).2.2.1 j l
      · rw [hκ_ne s (by omega)]; exact P.κ_d s hs5 (by omega) j l
    h_d := fun s hs5 hsn ↦ by
      have hsum : ∀ r, op (TBd.δ r s) • h' r = op (TBd.δ r s) • P.h r := fun r ↦ by
        by_cases hδ : Td.δ r s = 0
        · have h0 : TBd.δ r s = 0 := by change (envMap ρ).toAlgebraHom (Td.δ r s) = 0; rw [hδ, map_zero]
          rw [h0, op_zero, zero_smul, zero_smul]
        · rw [hh_ne r (by have := ddl_dual_δ_rank R r s hδ; omega)]
      rw [Finset.sum_congr rfl fun r _ ↦ hsum r]
      by_cases heq : p1DualRank s = n
      · rw [hκ_eq s hs5 heq, hh_eq s hs5 heq]; exact ((hspec s).2.2 hs5 heq).2.2.2.1
      · rw [hκ_ne s (by omega), hh_ne s (by omega)]; exact P.h_d s hs5 (by omega)
    fixEta := fun hn ↦ by
      by_cases heq : p1DualRank (.inr p1PinIdx) = n
      · rw [hκ_eq (.inr p1PinIdx) (by decide) heq]
        exact ((hspec (.inr p1PinIdx)).2.2 (by decide) heq).2.2.2.2 rfl
      · rw [hκ_ne (.inr p1PinIdx) (by omega)]; exact P.fixEta (by omega) }⟩

private lemma exists_partialDualLift_five (L : P1DiagLift R) (hQI : P1EvalDualQI R L) :
    Nonempty (PartialDualLift R L 5) := by
  have h0 : Nonempty (PartialDualLift R L 0) :=
    ⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ Submodule.zero_mem _, fun _ ↦ Submodule.zero_mem _,
      fun _ _ h ↦ absurd h (by omega), fun _ _ h ↦ absurd h (by omega),
      fun _ _ h ↦ absurd h (by omega), fun _ _ h ↦ absurd h (by omega),
      fun h ↦ absurd h (by omega)⟩⟩
  obtain ⟨P0⟩ := h0
  obtain ⟨P1⟩ := exists_partialDualLift_step R L hQI 0 P0
  obtain ⟨P2⟩ := exists_partialDualLift_step R L hQI 1 P1
  obtain ⟨P3⟩ := exists_partialDualLift_step R L hQI 2 P2
  obtain ⟨P4⟩ := exists_partialDualLift_step R L hQI 3 P3
  exact exists_partialDualLift_step R L hQI 4 P4

/-- **Existence of `P1DiagDualLift R`** together with its `p1EvalDual`-homotopy witnessing
`p1EvalDual R L ∘ twistColLiftMap Lv ≃ id` on generators. -/
theorem exists_p1DiagDualLift_with_homotopy (L : P1DiagLift R) (hQI : P1EvalDualQI R L) :
    ∃ (Lv : P1DiagDualLift R) (h : P1DiagIdx → (TwistCol.module (p1DiagResDualDataBT R)).M),
      (∀ s, h s ∈ (TwistCol.module (p1DiagResDualDataBT R)).grading ((p1DiagResDualData R).deg s - 1)) ∧
      (∀ s, (TwistCol.module (p1DiagResDualDataBT R)).d (h s) =
        TwistCol.gen (p1DiagResDualDataBT R) s -
        p1EvalDual R L ((p1DiagResDualData R).deg s) (Lv.toLift.κ s) -
        ∑ r : P1DiagIdx, op ((p1DiagResDualDataBT R).δ r s) • h r) := by
  let data := p1SuccDataU R true
  let TUd := p1DiagResDualDataUT R
  let TUdM := TwistCol.module TUd
  let TBd := p1DiagResDualDataBT R
  let TBdM := TwistCol.module TBd
  let Td := p1DiagResDualData R
  let ρ := p1DualRho R
  obtain ⟨P⟩ := exists_partialDualLift_five R L hQI
  have hρ_m : ∀ v : Fin 8, ρ.toAlgebraHom ((p1PinFD R).idem v) ∈ (TwistEnd.dga data).grading 0 :=
    fun v ↦ ρ.map_grading 0 _ ((p1PinFD R).idem_deg0 v)
  have hρ_id : ∀ v : Fin 8, ρ.toAlgebraHom ((p1PinFD R).idem v) * ρ.toAlgebraHom ((p1PinFD R).idem v) =
      ρ.toAlgebraHom ((p1PinFD R).idem v) := fun v ↦ by rw [← map_mul, (p1PinFD R).idem_self v]
  have hρ_d : ∀ v : Fin 8, (TwistEnd.dga data).d (ρ.toAlgebraHom ((p1PinFD R).idem v)) = 0 :=
    fun v ↦ by rw [← ρ.map_d, (p1PinFD R).idem_d v, map_zero]
  have hm5 : TwistCol.gen TUd (.inl 5) ∈ TUdM.grading ((0 : ℤ) + data.deg .h - data.deg .h) := by
    change TwistCol.gen TUd (.inl 5) ∈ TUdM.grading (0 + 0 - 0)
    rw [add_zero, sub_zero]; exact (TwistCol.basis TUd).gen_mem (.inl 5)
  let κ5₀ : TwistBim data TUdM 0 := TwistBim.single data TUdM .h .h (TwistCol.gen TUd (.inl 5)) hm5
  have hκ5₀_val : ∀ j l, κ5₀.val j l = if j = .h ∧ l = .h then TwistCol.gen TUd (.inl 5) else 0 :=
    ddl_single_val_gen R .h .h (.inl 5) (ddl_dual_f_UT_5 R) hm5
  have hκ5₀_cut := ddl_single_cut_eh R .h .h 5 5 (ddl_rho_e5 R) (ddl_rho_e5 R) κ5₀ _ hκ5₀_val
  have hκ5₀_d_q5 : TwistBim.d κ5₀ ∈ Q5X R 1 := fun c d ↦ by
    dsimp only [TwistBim.d]
    rw [ed_ent_sub, TwistCol.ent_add, Pi.add_apply,
      TwistCol.ent_sum, Finset.sum_apply, TwistCol.ent_zsmul, Pi.smul_apply,
      TwistCol.ent_d, TwistCol.ent_zsmul, Pi.smul_apply, TwistCol.ent_sum, Finset.sum_apply]
    have h1 : ∑ i, TwistCol.ent TUd (bimLMul TUdM ((0 : ℤ) + data.deg d - data.deg i) (data.δ c i) (κ5₀.val i d)) (.inl 5) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [hκ5₀_val i d]; split_ifs with h
        · rw [h.1, (ddl_succDelta_e_h R).2.2.1 c, bimLMul_zero_left]; rfl
        · rw [bimLMul_zero_right]; rfl
    have h2 : ∑ i, TUd.δ (.inl 5) i * TwistCol.ent TUd (κ5₀.val c d) i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        change (envMap (p1DualLocU R)).toAlgebraHom (Td.δ (.inl 5) i) * _ = 0
        rw [ddl_dual_δ_5_left, map_zero, zero_mul]
    have h3 : (E (p1LocU R true)).d (TwistCol.ent TUd (κ5₀.val c d) (.inl 5)) = 0 := by
      rw [hκ5₀_val c d]; split_ifs
      · rw [TwistCol.ent_gen, Pi.single_eq_same, TUd.f_d]
      · exact map_zero _
    have h4 : ∑ i, TwistCol.ent TUd (bimRMul TUdM (κ5₀.val c i) (data.δ i d)) (.inl 5) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [hκ5₀_val c i]; split_ifs with h
        · rw [h.2, (ddl_succDelta_e_h R).2.2.2 d, bimRMul_zero_right]; rfl
        · rw [bimRMul_zero_left]; rfl
    rw [h1, h2, h3, smul_zero, add_zero, smul_zero, add_zero, h4, smul_zero, sub_self]
  have hκ5₀_ev5 : TwistCol.ent TBd (p1EvalDual R L 0 κ5₀) (.inl 5) = TBd.f (.inl 5) := by
    rw [ddl_evalDual_ent_five]
    rw [Finset.sum_eq_single .h (fun c _ hc ↦ Finset.sum_eq_zero fun d _ ↦ by
        rw [hκ5₀_val c d, ite_eq_right (fun h ↦ hc h.1)]; exact map_zero _) (by simp),
      Finset.sum_eq_single .h (fun d _ hd ↦ by
        rw [hκ5₀_val .h d, ite_eq_right (fun h ↦ hd h.2)]; exact map_zero _) (by simp),
      hκ5₀_val .h .h, ite_eq_left ⟨rfl, rfl⟩, TwistCol.ent_gen, Pi.single_eq_same, ddl_dual_f_UT_5,
      evalDualPairE_pt, show (data.deg .h + 0) * (1 + 0) + data.deg .h * 0 = 0 from rfl,
      Int.negOnePow_zero, Units.val_one, one_zsmul]
    have htw0 : tw (p1LocU R true) (0 + 0) (data.f .h) * data.f .h = data.f .h := by
      rw [tw_of_mem (p1LocU R true) _ (data.f_mem .h), zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, data.f_idem]
    have htw1 : tw (p1LocU R true) (1 + 0 + 0) (data.f .h) * data.f .h = data.f .h := by
      rw [tw_of_mem (p1LocU R true) _ (data.f_mem .h), zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, data.f_idem]
    refine (congrArg₂ (fun x y ↦ pt (TwistEnd.dga data) (TwistEnd.single data .h .h x) (TwistEnd.single data .h .h y)) htw0 htw1).trans ?_
    change pt _ _ _ = (envMap ρ).toAlgebraHom (Td.f (.inl 5))
    rw [ddl_envMap_rho_dual_f R (.inl 5)]
    exact congrArg₂ (pt _) (ddl_rho_e5_eq_single R).symm (ddl_rho_e5_eq_single R).symm
  let αSum : TwistBim data TUdM 1 :=
    ∑ r : P1DiagIdx, TwistBim.castDeg (by
        dsimp only [TBd, p1DiagResDualDataBT, TwistCol.push]
        change (p1DiagResDualData R).deg r + (0 - (p1DiagResDualData R).deg r + 1) = 1; ring)
      (TwistBim.envAct data TUdM (P.κ r) (TBd.δ_mem r (.inl 5)))
  have hα_pre : αSum ∈ Q5X R 1 ∧ TwistBim.d αSum = 0 ∧
      TBdM.d (TwistCol.gen TBd (.inl 5) - ∑ r, op (TBd.δ r (.inl 5)) • P.h r) =
        p1EvalDual R L 1 αSum := by
    let P' : PartialDualLift R L 4 :=
      { κ := P.κ, h := P.h, κ_q5 := P.κ_q5, h_q5 := P.h_q5
        κ_left := fun s hs h ↦ P.κ_left s hs (by omega)
        κ_right := fun s hs h ↦ P.κ_right s hs (by omega)
        κ_d := fun s hs h ↦ P.κ_d s hs (by omega)
        h_d := fun s hs h ↦ P.h_d s hs (by omega)
        fixEta := fun h ↦ P.fixEta (by omega) }
    have h := ddl_d_α_src R L P' (.inl 5) rfl
    exact ⟨h.1, h.2.1, h.2.2 (.inl 5) rfl⟩
  let dκ5₀ : TwistBim data TUdM 1 := TwistBim.d κ5₀
  let α5 : TwistBim data TUdM 1 := αSum - dκ5₀
  let β5 : TBdM.M := TwistCol.gen TBd (.inl 5) - ∑ r, op (TBd.δ r (.inl 5)) • P.h r - p1EvalDual R L 0 κ5₀
  have hα5_q5 : α5 ∈ Q5X R 1 := sub_mem hα_pre.1 hκ5₀_d_q5
  have hα5_d : TwistBim.d α5 = 0 := by
    rw [show TwistBim.d α5 = TwistBim.d αSum - TwistBim.d dκ5₀ from
      map_sub (TwistBim.dLin (data := data) (M := TUdM) 1) αSum dκ5₀,
      hα_pre.2.1, show TwistBim.d dκ5₀ = 0 from TwistBim.d_d κ5₀, sub_self]
  have hβ5_q5 : β5 ∈ Q5Y R 0 := by
    have hsum_q5 : (∑ r, op (TBd.δ r (.inl 5)) • P.h r) ∈ Q5Y R 0 :=
      Submodule.sum_mem _ fun r _ ↦ by
        have h := ddl_smul_mem_Q5Y R (P.h_q5 r) (TBd.δ_mem r (.inl 5))
        rwa [show (p1DiagResDualData R).deg r - 1 + (TBd.deg (.inl 5) - TBd.deg r + 1) = 0 from by
          dsimp only [TBd, p1DiagResDualDataBT, TwistCol.push]
          change (p1DiagResDualData R).deg r - 1 + (0 - (p1DiagResDualData R).deg r + 1) = 0; ring] at h
    refine ⟨sub_mem (sub_mem ((TwistCol.basis TBd).gen_mem (.inl 5)) hsum_q5.1) (evalDual_mem _ _ κ5₀), ?_⟩
    rw [ed_ent_sub, ed_ent_sub,
      TwistCol.ent_gen, Pi.single_eq_same, hsum_q5.2, sub_zero, hκ5₀_ev5, sub_self]
  have hβ5_d : TBdM.d β5 = p1EvalDual R L 1 α5 := by
    rw [map_sub, hα_pre.2.2, ddl_evalDual_d]
    change p1EvalDual R L 1 αSum - p1EvalDual R L 1 dκ5₀ = p1EvalDual R L 1 (αSum - dκ5₀)
    exact (map_sub (p1EvalDual R L 1) αSum dκ5₀).symm
  obtain ⟨c₅, h₅, hdc₅, hβc₅⟩ := exists_lift_of_quasiIso
    (q5DX R) (q5DY R) (q5Ev R L)
    (fun _ G ↦ Subtype.ext (ddl_evalDual_d R L G.1))
    (ddl_q5_surj R L hQI) (ddl_q5_inj R L hQI)
    0 ⟨α5, hα5_q5⟩ ⟨β5, hβ5_q5⟩ (Subtype.ext hα5_d) (Subtype.ext hβ5_d)
  let c₅' : TwistBim data TUdM 0 := TwistBim.lmul0 data TUdM (hρ_m 5) (TwistBim.rmul0 data TUdM c₅.1 (hρ_m 5))
  have hc₅'_q5 : c₅' ∈ Q5X R 0 := ddl_lmul0_rmul0_mem_Q5X R c₅.2 (hρ_m 5) (hρ_m 5)
  have hf5_eq : TBd.f (.inl 5) = pt _ (ρ.toAlgebraHom ((p1PinFD R).idem (5 : Fin 8))) (ρ.toAlgebraHom ((p1PinFD R).idem (5 : Fin 8))) :=
    ddl_envMap_rho_dual_f R (.inl 5)
  have hαSum_cut : TwistBim.lmul0 data TUdM (hρ_m 5) (TwistBim.rmul0 data TUdM αSum (hρ_m 5)) = αSum :=
    TwistBim.ext fun j l ↦ by
      rw [TwistBim.lmul0_rmul0_eq_envAct, TwistBim.envActEntry_sum, TwistBim.val_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [TwistBim.envActEntry_castDeg, TwistBim.envActEntry_mul data TUdM (P.κ r) (TBd.δ_mem r (.inl 5))
        (by simpa using pt_mem (TwistEnd.dga data) (hρ_m 5) (hρ_m 5)),
        ← hf5_eq, TBd.δ_right]; rfl
  have hdc₅' : TwistBim.d c₅' = α5 := by
    rw [TwistBim.lmul0_d data TUdM _ (hρ_m 5) (hρ_d 5),
      TwistBim.rmul0_d data TUdM _ (hρ_m 5) (hρ_d 5)]
    refine (congrArg (fun Z ↦ TwistBim.lmul0 data TUdM (hρ_m 5) (TwistBim.rmul0 data TUdM Z (hρ_m 5)))
      (congrArg Subtype.val hdc₅)).trans ?_
    have hsub : TwistBim.lmul0 data TUdM (hρ_m 5) (TwistBim.rmul0 data TUdM (αSum - dκ5₀) (hρ_m 5)) =
        TwistBim.lmul0 data TUdM (hρ_m 5) (TwistBim.rmul0 data TUdM αSum (hρ_m 5)) -
        TwistBim.lmul0 data TUdM (hρ_m 5) (TwistBim.rmul0 data TUdM dκ5₀ (hρ_m 5)) :=
      TwistBim.ext fun j l ↦ by
        dsimp only [TwistBim.lmul0, TwistBim.rmul0]
        simp_rw [TwistBim.val_sub, dlp_bimRMul_sub_left, Finset.sum_sub_distrib,
          dlp_bimLMul_sub_right]
        rw [Finset.sum_sub_distrib]
    refine hsub.trans ?_
    have hdκ_cut : TwistBim.lmul0 data TUdM (hρ_m 5) (TwistBim.rmul0 data TUdM dκ5₀ (hρ_m 5)) = dκ5₀ := by
      change TwistBim.lmul0 data TUdM (hρ_m 5) (TwistBim.rmul0 data TUdM (TwistBim.d κ5₀) (hρ_m 5)) = TwistBim.d κ5₀
      rw [← TwistBim.rmul0_d data TUdM κ5₀ (hρ_m 5) (hρ_d 5),
        ← TwistBim.lmul0_d data TUdM _ (hρ_m 5) (hρ_d 5), hκ5₀_cut.2, hκ5₀_cut.1]
    exact congrArg₂ (· - ·) hαSum_cut hdκ_cut
  let κ5 : TwistBim data TUdM 0 := κ5₀ + c₅'
  classical
  let κ : ∀ s : P1DiagIdx, TwistBim data TUdM (Td.deg s) := fun s ↦
    if hs : s = .inl 5 then TwistBim.castDeg (congrArg Td.deg hs.symm) κ5 else P.κ s
  have hκ_5 : κ (.inl 5) = κ5 := by dsimp only [κ]; simp only [dite_true]; rfl
  have hκ_ne5 : ∀ s, s ≠ .inl 5 → κ s = P.κ s := fun s hs ↦ by dsimp only [κ]; exact dite_eq_right hs
  let h5' : TBdM.M := op (TBd.f (.inl 5)) • h₅.1
  let h : P1DiagIdx → TBdM.M := fun s ↦ if s = .inl 5 then h5' else P.h s
  have hh_5 : h (.inl 5) = h5' := ite_eq_left rfl
  have hh_ne5 : ∀ s, s ≠ .inl 5 → h s = P.h s := fun s hs ↦ ite_eq_right hs
  have hf5_m : TBd.f (.inl 5) ∈ (E (TwistEnd.dga data)).grading 0 := TBd.f_mem (.inl 5)
  have hh5_mem : h5' ∈ TBdM.grading ((0 : ℤ) - 1) := by
    have hm := TBdM.smul_mem ((0 : ℤ) - 1) 0 h₅.1 (TBd.f (.inl 5)) h₅.2.1 hf5_m
    rwa [add_zero] at hm
  have hpt5_m : pt (TwistEnd.dga data) (ρ.toAlgebraHom ((p1PinFD R).idem (5 : Fin 8)))
      (ρ.toAlgebraHom ((p1PinFD R).idem (5 : Fin 8))) ∈ (E (TwistEnd.dga data)).grading 0 := by
    simpa using pt_mem (TwistEnd.dga data) (hρ_m 5) (hρ_m 5)
  have hβ5_cut : op (TBd.f (.inl 5)) • β5 = β5 := by
    dsimp only [β5]
    have hgf5 : op (TBd.f (.inl 5)) • TwistCol.gen TBd (.inl 5) = TwistCol.gen TBd (.inl 5) :=
      (TwistCol.basis TBd).gen_f (.inl 5)
    rw [smul_sub, smul_sub, hgf5, Finset.smul_sum]
    have hsum_c : ∑ r, op (TBd.f (.inl 5)) • op (TBd.δ r (.inl 5)) • P.h r =
        ∑ r, op (TBd.δ r (.inl 5)) • P.h r := Finset.sum_congr rfl fun r _ ↦ by
      rw [smul_smul, ← op_mul, TBd.δ_right]
    have hκ5₀_lr : κ5₀ = TwistBim.lmul0 data TUdM (hρ_m 5) (TwistBim.rmul0 data TUdM κ5₀ (hρ_m 5)) := by
      rw [hκ5₀_cut.2, hκ5₀_cut.1]
    have hκ5₀_eq : κ5₀ = TwistBim.castDeg (add_zero (0 : ℤ)) (TwistBim.envAct data TUdM κ5₀ hpt5_m) :=
      TwistBim.ext fun j l ↦
        (congrArg (fun Z : TwistBim data TUdM 0 ↦ Z.val j l) hκ5₀_lr).trans
        ((TwistBim.lmul0_rmul0_eq_envAct data TUdM κ5₀ (hρ_m 5) (hρ_m 5) j l).trans
          (ddl_castDeg_val R (add_zero (0 : ℤ)) (TwistBim.envAct data TUdM κ5₀ hpt5_m) j l).symm)
    have hev5₀ : op (TBd.f (.inl 5)) • p1EvalDual R L 0 κ5₀ = p1EvalDual R L 0 κ5₀ := by
      have hc : ∀ {a b : ℤ} (hab : a = b) (Z : TwistBim data TUdM a),
          p1EvalDual R L b (TwistBim.castDeg hab Z) = p1EvalDual R L a Z := by rintro a _ rfl _; rfl
      rw [hf5_eq, ← ddl_evalDual_envAct (R := R) (L := L) (he := hpt5_m), ← hc (add_zero (0 : ℤ)), ← hκ5₀_eq]
    rw [hsum_c, hev5₀]
  have hh5_d : TBdM.d h5' = TwistCol.gen TBd (.inl 5) - p1EvalDual R L 0 κ5 -
      ∑ r, op (TBd.δ r (.inl 5)) • P.h r := by
    rw [TBdM.leibniz ((0 : ℤ) - 1) 0 h₅.1 (TBd.f (.inl 5)) h₅.2.1 hf5_m, TBd.f_d,
      op_zero, zero_smul, smul_zero, add_zero]
    have hh_eq := congrArg Subtype.val hβc₅.symm
    rw [ddl_cast_d_val] at hh_eq
    change op (TBd.f (.inl 5)) • TBdM.d h₅.1 = _
    rw [hh_eq]
    change op (TBd.f (.inl 5)) • (β5 - p1EvalDual R L 0 c₅.1) = _
    rw [smul_sub, hβ5_cut]
    have hc₅_ev : op (TBd.f (.inl 5)) • p1EvalDual R L 0 c₅.1 = p1EvalDual R L 0 c₅' := by
      have hc_eq : c₅' = TwistBim.castDeg (add_zero (0 : ℤ)) (TwistBim.envAct data TUdM c₅.1 hpt5_m) :=
        TwistBim.ext fun j l ↦ (TwistBim.lmul0_rmul0_eq_envAct data TUdM c₅.1 (hρ_m 5) (hρ_m 5) j l).trans
          (ddl_castDeg_val R (add_zero (0 : ℤ)) (TwistBim.envAct data TUdM c₅.1 hpt5_m) j l).symm
      have hc : ∀ {a b : ℤ} (hab : a = b) (Z : TwistBim data TUdM a),
          p1EvalDual R L b (TwistBim.castDeg hab Z) = p1EvalDual R L a Z := by rintro a _ rfl _; rfl
      rw [hc_eq, hc, ddl_evalDual_envAct, ← hf5_eq]
    rw [hc₅_ev]
    dsimp only [κ5, β5]
    rw [map_add]
    abel
  refine ⟨{
    toLift :=
      { κ := κ
        κ_left := fun s ↦ by
          by_cases hs : s = .inl 5
          · subst hs; rw [hκ_5]
            refine TwistBim.ext fun j l ↦ ?_
            have hadd : (TwistBim.lmul0 data TUdM (hρ_m 5) (κ5₀ + c₅')).val j l =
                (TwistBim.lmul0 data TUdM (hρ_m 5) κ5₀).val j l +
                (TwistBim.lmul0 data TUdM (hρ_m 5) c₅').val j l := by
              dsimp only [TwistBim.lmul0]
              simp_rw [TwistBim.val_add, bimLMul_add_right, Finset.sum_add_distrib]
            exact hadd.trans (congrArg₂ (· + ·) (congrArg (fun Z ↦ Z.val j l) hκ5₀_cut.1)
              (congrArg (fun Z ↦ Z.val j l) (TwistBim.lmul0_idem data TUdM (TwistBim.rmul0 data TUdM c₅.1 (hρ_m 5)) (hρ_m 5) (hρ_id 5))))
          · rw [hκ_ne5 s hs]; exact P.κ_left s hs (by simp only [p1DualRank]; omega)
        κ_right := fun s ↦ by
          by_cases hs : s = .inl 5
          · subst hs; rw [hκ_5]
            refine TwistBim.ext fun j l ↦ ?_
            have hadd : (TwistBim.rmul0 data TUdM (κ5₀ + c₅') (hρ_m 5)).val j l =
                (TwistBim.rmul0 data TUdM κ5₀ (hρ_m 5)).val j l +
                (TwistBim.rmul0 data TUdM c₅' (hρ_m 5)).val j l := by
              dsimp only [TwistBim.rmul0]
              simp_rw [TwistBim.val_add, bimRMul_add_left, Finset.sum_add_distrib]
            have hc_r : TwistBim.rmul0 data TUdM c₅' (hρ_m 5) = c₅' := by
              dsimp only [c₅']
              rw [TwistBim.lmul0_rmul0_comm, TwistBim.rmul0_idem data TUdM _ (hρ_m 5) (hρ_id 5)]
            exact hadd.trans (congrArg₂ (· + ·) (congrArg (fun Z ↦ Z.val j l) hκ5₀_cut.2)
              (congrArg (fun Z ↦ Z.val j l) hc_r))
          · rw [hκ_ne5 s hs]; exact P.κ_right s hs (by simp only [p1DualRank]; omega)
        κ_d := fun s j l ↦ by
          have hsum : ∀ r, TwistBim.envActEntry data TUdM (κ r) j l ((envMap ρ).toAlgebraHom (Td.δ r s)) =
              TwistBim.envActEntry data TUdM (P.κ r) j l ((envMap ρ).toAlgebraHom (Td.δ r s)) := fun r ↦ by
            by_cases hr : r = .inl 5
            · subst hr; rw [ddl_dual_δ_5_left, map_zero, map_zero, map_zero]
            · rw [hκ_ne5 r hr]
          change (TwistBim.d (κ s)).val j l =
            ∑ r, TwistBim.envActEntry data TUdM (κ r) j l ((envMap ρ).toAlgebraHom (Td.δ r s))
          rw [Finset.sum_congr rfl fun r _ ↦ hsum r]
          by_cases hs : s = .inl 5
          · subst hs; rw [hκ_5]
            have hd5 : TwistBim.d (κ5₀ + c₅') = αSum := by
              rw [show TwistBim.d (κ5₀ + c₅') = TwistBim.d κ5₀ + TwistBim.d c₅' from
                map_add (TwistBim.dLin (data := data) (M := TUdM) 0) κ5₀ c₅', hdc₅']
              exact add_sub_cancel dκ5₀ αSum
            rw [hd5, TwistBim.val_sum]
            exact Finset.sum_congr rfl fun r _ ↦ ddl_castDeg_val R _ _ j l
          · rw [hκ_ne5 s hs]; exact P.κ_d s hs (by simp only [p1DualRank]; omega) j l }
    κ_eta := by
      dsimp only
      rw [hκ_ne5 (.inr p1PinIdx) (by decide)]
      exact P.fixEta (by decide)
    κ_vert5_proj := fun s j l ↦ by
      dsimp only
      by_cases hs : s = .inl 5
      · subst hs; rw [hκ_5, TwistBim.val_add, TwistCol.ent_add, Pi.add_apply, hc₅'_q5 j l, add_zero,
          hκ5₀_val]
        by_cases hjl : j = .h ∧ l = .h
        · rw [ite_eq_left hjl, ite_eq_left ⟨rfl, hjl⟩, TwistCol.ent_gen, Pi.single_eq_same]
        · rw [ite_eq_right hjl, ite_eq_right (fun hh ↦ hjl hh.2)]; rfl
      · rw [hκ_ne5 s hs, P.κ_q5 s j l, ite_eq_right (fun hh ↦ hs hh.1)] }, h,
    fun s ↦ by
      by_cases hs : s = .inl 5
      · subst hs; rw [hh_5]; exact hh5_mem
      · rw [hh_ne5 s hs]; exact (P.h_q5 s).1,
    fun s ↦ by
      have hsum : ∀ r, op (TBd.δ r s) • h r = op (TBd.δ r s) • P.h r := fun r ↦ by
        by_cases hr : r = .inl 5
        · subst hr
          have h0 : TBd.δ (.inl 5) s = 0 := by change (envMap ρ).toAlgebraHom (Td.δ (.inl 5) s) = 0; rw [ddl_dual_δ_5_left, map_zero]
          rw [h0, op_zero, zero_smul, zero_smul]
        · rw [hh_ne5 r hr]
      rw [Finset.sum_congr rfl fun r _ ↦ hsum r]
      by_cases hs : s = .inl 5
      · subst hs; rw [hh_5]
        change TBdM.d h5' = TwistCol.gen TBd (.inl 5) - p1EvalDual R L 0 (κ (.inl 5)) - ∑ r, op (TBd.δ r (.inl 5)) • P.h r
        rw [hκ_5]; exact hh5_d
      · rw [hh_ne5 s hs]
        change TBdM.d (P.h s) = TwistCol.gen TBd s - p1EvalDual R L (Td.deg s) (κ s) - ∑ r, op (TBd.δ r s) • P.h r
        rw [hκ_ne5 s hs]; exact P.h_d s hs (by simp only [p1DualRank]; omega)⟩

/-- **Existence of `P1DiagDualLift R`** from a single `L : P1DiagLift R` and `P1EvalDualQI R L`. -/
theorem exists_p1DiagDualLift_of_evalDualQI (L : P1DiagLift R) (hQI : P1EvalDualQI R L) :
    Nonempty (P1DiagDualLift R) :=
  let ⟨Lv, _, _, _⟩ := exists_p1DiagDualLift_with_homotopy R L hQI
  ⟨Lv⟩

/-- **Existence of `P1DiagDualLift R`** assuming `P1EvalDualQI R L` for every `L : P1DiagLift R`
(combines `exists_p1DiagLift R` with `exists_p1DiagDualLift_of_evalDualQI R`). -/
theorem exists_p1DiagDualLift_of_all_evalDualQI
    (hQI : ∀ L : P1DiagLift R, P1EvalDualQI R L) : Nonempty (P1DiagDualLift R) :=
  let ⟨L⟩ := exists_p1DiagLift R
  exists_p1DiagDualLift_of_evalDualQI R L (hQI L)

end Setup

end IntegralARC.Crossing
