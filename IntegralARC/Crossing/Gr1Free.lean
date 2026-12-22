/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.ExtendCore
public import IntegralARC.Crossing.Gr1Lift

/-! # Words of length one in a free twisted extension

For `F : FreeExtData S BS.idem ι` the map `genLin : module F.K → freeExtDGA BS F`,
`x ↦ Σ s, envAct (gen s) (ent x s)`, identifies the twisted bimodule `F.K` with the words of
length one. It is compatible with gradings, with the two-sided action of `S`, and with the
differential modulo words of length zero.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Lift IntegralARC.Kernel
  IntegralARC.Lift.FiniteDirectedDGA IntegralARC.Kernel.Env TauCeti
open scoped TensorProduct DirectSum BigOperators

variable {R : Type} [CommRing R]

section GenLin

variable {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {β ι : Type}
  [Fintype ι] [DecidableEq ι] (BS : GradedVertexBasis S n β) (F : FreeExtData S BS.idem ι)

/-- The evaluation of a column over `Env.E S` at the generators. -/
def genLin : (TwistCol.module F.K).M →ₗ[R] (freeExtDGA BS F).A :=
  ∑ s, ((envAct (freeExtDGA BS F) (F.K.deg s) (freeExtGen BS F s)).comp
    (envMap (freeExtIncl BS F)).toAlgebraHom.toLinearMap).comp (TwistCol.coord F.K s)

lemma genLin_apply (x : (TwistCol.module F.K).M) : genLin BS F x =
    ∑ s, envAct (freeExtDGA BS F) (F.K.deg s) (freeExtGen BS F s)
      ((envMap (freeExtIncl BS F)).toAlgebraHom (TwistCol.ent F.K x s)) := by
  rw [genLin, LinearMap.sum_apply]; rfl

lemma genLin_mem {m : ℤ} {x : (TwistCol.module F.K).M} (hx : x ∈ (TwistCol.module F.K).grading m) :
    genLin BS F x ∈ (freeExtDGA BS F).grading m := by
  rw [genLin_apply]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  have h := envAct_mem (freeExtDGA BS F) (freeExtGen_mem BS F s)
    ((envMap (freeExtIncl BS F)).map_grading _ _ (hx s))
  rwa [add_sub_cancel] at h

lemma genLin_smul {q : ℤ} {x : (TwistCol.module F.K).M} (hx : x ∈ (TwistCol.module F.K).grading q)
    (v : (E S).A) : genLin BS F (op v • x) =
      envAct (freeExtDGA BS F) q (genLin BS F x) ((envMap (freeExtIncl BS F)).toAlgebraHom v) := by
  rw [genLin_apply, genLin_apply, envAct_sum_w]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hxt : TwistCol.ent F.K x t ∈ (E S).grading (q - F.K.deg t) := hx t
  have ht := (envMap (freeExtIncl BS F)).map_grading _ _ hxt
  rw [TwistCol.ent_smul, map_mul, envAct_mul _ _ _ ht, add_sub_cancel]

lemma genLin_bimLMul {p q : ℤ} {u : S.A} (hu : u ∈ S.grading p) {x : (TwistCol.module F.K).M}
    (hx : x ∈ (TwistCol.module F.K).grading q) :
    genLin BS F (bimLMul _ q u x) = (freeExtIncl BS F).toAlgebraHom u * genLin BS F x := by
  rw [bimLMul_of_mem _ hu, map_zsmul, genLin_smul BS F hx, envMap_pt,
    envAct_pt_of_mem _ _ _ ((freeExtIncl BS F).map_grading p _ hu), map_one, mul_one, smul_smul,
    mul_comm p q, MCtx.sgn_sq, one_smul]

lemma genLin_bimRMul {q : ℤ} (v : S.A) {x : (TwistCol.module F.K).M}
    (hx : x ∈ (TwistCol.module F.K).grading q) :
    genLin BS F (bimRMul _ x v) = genLin BS F x * (freeExtIncl BS F).toAlgebraHom v := by
  rw [bimRMul, genLin_smul BS F hx, envMap_pt,
    envAct_pt_of_mem _ _ _ ((freeExtIncl BS F).map_grading 0 _ (SetLike.one_mem_graded _)),
    map_one, one_mul, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]

/-- The base letter of a word of length zero, and `0` otherwise. -/
def baseOf : ∀ {u v : Fin n}, ExtWord BS F u v → S.A
  | _, _, .base b => BS.basis b
  | _, _, .cons .. => 0

lemma baseOf_left {u v : Fin n} (w : ExtWord BS F u v) : BS.idem u * baseOf BS F w = baseOf BS F w := by
  cases w with
  | base b => exact BS.basis_left b
  | cons => exact mul_zero _

/-- The column with one entry `f i * u`. -/
def colS (i : ι) : (E S).A →ₗ[R] (TwistCol.module F.K).M where
  toFun u := TwistCol.single F.K i u
  map_add' x y := TwistCol.ent_ext _ (funext fun j ↦ by
    change (Pi.single i (F.K.f i * (x + y)) : ι → (E S).A) j =
      (Pi.single i (F.K.f i * x) : ι → (E S).A) j + (Pi.single i (F.K.f i * y) : ι → (E S).A) j
    rw [mul_add, Pi.single_add, Pi.add_apply])
  map_smul' c x := TwistCol.ent_ext _ (funext fun j ↦ by
    change (Pi.single i (F.K.f i * (c • x)) : ι → (E S).A) j =
      c • (Pi.single i (F.K.f i * x) : ι → (E S).A) j
    rw [mul_smul_comm, Pi.single_smul, Pi.smul_apply])

/-- The column of a word of length one, and `0` otherwise. -/
def genInvWord : ∀ {u v : Fin n}, ExtWord BS F u v → (TwistCol.module F.K).M
  | _, _, .base _ => 0
  | _, _, .cons b i _ rest => ((BS.bDeg b * F.K.deg i).negOnePow : ℤ) •
      colS BS F i (pt S (BS.basis b) (baseOf BS F rest))

/-- The inverse of `genLin` on words of length one. -/
def genInv : (freeExtDGA BS F).A →ₗ[R] (TwistCol.module F.K).M :=
  freeExtLiftWord BS F fun w ↦ genInvWord BS F w.2.2

/-- A word as an element of the extension. -/
def wordD (w : ExtIdx BS F) : (freeExtDGA BS F).A := freeExtOfWord BS F w

/-- The projection onto words of length one. -/
def proj1 : (freeExtDGA BS F).A →ₗ[R] (freeExtDGA BS F).A := lenProj BS F 1

lemma genInv_ofWord (w : ExtIdx BS F) : genInv BS F (wordD BS F w) = genInvWord BS F w.2.2 :=
  freeExtLiftWord_ofWord BS F _ w

variable {BS F}

lemma ent_single (i : ι) (u : (E S).A) (j : ι) :
    TwistCol.ent F.K (colS BS F i u) j =
      if j = i then F.K.f i * u else 0 := by
  change (Pi.single i (F.K.f i * u) : ι → (E S).A) j = _
  rw [Pi.single_apply]

lemma f_mul_pt (i : ι) (a b : S.A) :
    F.K.f i * pt S a b = pt S (a * BS.idem (F.vL i)) (BS.idem (F.vR i) * b) := by
  rw [F.f_eq, pt_mul_of_zero S (BS.idem_mem _) (BS.idem_mem _)]

lemma single_pt_mem (i : ι) {p q : ℤ} {a b : S.A} (ha : a ∈ S.grading p) (hb : b ∈ S.grading q) :
    colS BS F i (pt S a b) ∈
      (TwistCol.module F.K).grading (p + F.K.deg i + q) :=
  (TwistCol.module F.K).mem_grading_congr (by ring) (TwistCol.single_mem F.K i (pt_mem S ha hb))

variable (BS F)

lemma baseOf_mem {u v : Fin n} (w : ExtWord BS F u v) : baseOf BS F w ∈ S.grading w.deg := by
  cases w with
  | base b => exact BS.basis_mem b
  | cons => exact Submodule.zero_mem _

lemma genInv_mem {m : ℤ} {y : (freeExtDGA BS F).A} (hy : y ∈ (freeExtDGA BS F).grading m) :
    genInv BS F y ∈ (TwistCol.module F.K).grading m := by
  let y' : ExtCarrier BS F := y
  have hsum : y = ∑ w ∈ y'.support, y' w • wordD BS F w := by
    refine (Finsupp.sum_single y').symm.trans (Finset.sum_congr rfl fun w _ ↦ ?_)
    exact (Finsupp.smul_single_one w (y' w)).symm
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [map_smul, genInv_ofWord]
  refine Submodule.smul_mem _ _ ?_
  have hdeg : w.2.2.deg = m := hy w hw
  rw [← hdeg]
  obtain ⟨u, v, w⟩ := w
  cases w with
  | base b => exact Submodule.zero_mem _
  | cons b i hb rest =>
    exact zsmul_mem (single_pt_mem i (BS.basis_mem b) (baseOf_mem BS F rest)) _

/-- `freeExtConsSingle` as an element of the extension. -/
def consD (i : ι) (b : β) (w : ExtIdx BS F) : (freeExtDGA BS F).A := freeExtConsSingle BS F i b w

lemma genInv_consD (i : ι) (b : β) {u v : Fin n} (rest : ExtWord BS F u v) :
    genInv BS F (consD BS F i b ⟨u, v, rest⟩) =
      ((BS.bDeg b * F.K.deg i).negOnePow : ℤ) • colS BS F i (pt S (BS.basis b) (baseOf BS F rest)) := by
  have hzero : BS.bRight b ≠ F.vL i ∨ u ≠ F.vR i →
      colS BS F i (pt S (BS.basis b) (baseOf BS F rest)) = 0 := fun h ↦
    TwistCol.ent_ext _ (funext fun j ↦ by
      rw [ent_single]
      split_ifs
      · rw [f_mul_pt]
        rcases h with h | h
        · rw [BS.basis_mul_idem, if_neg h, pt_zero_left]; rfl
        · rw [← baseOf_left BS F rest, ← mul_assoc, BS.idem_ne_mul (Ne.symm h), zero_mul,
            pt_zero_right]; rfl
      · rfl)
  by_cases hb : BS.bRight b = F.vL i
  · by_cases hu : u = F.vR i
    · subst hu
      have h : consD BS F i b ⟨F.vR i, v, rest⟩ = wordD BS F ⟨_, _, .cons b i hb rest⟩ :=
        (dif_pos hb).trans (dif_pos rfl)
      rw [h]
      exact genInv_ofWord BS F ⟨_, _, .cons b i hb rest⟩
    · have h : consD BS F i b ⟨u, v, rest⟩ = 0 := (dif_pos hb).trans (dif_neg hu)
      rw [h, hzero (Or.inr hu), map_zero, smul_zero]
  · have h : consD BS F i b ⟨u, v, rest⟩ = 0 := dif_neg hb
    rw [h, hzero (Or.inl hb), map_zero, smul_zero]

lemma env_linear_ext {M : Type*} [AddCommGroup M] [Module R M] {f g : (E S).A →ₗ[R] M}
    (h : ∀ a b, f (pt S (BS.basis a) (BS.basis b)) = g (pt S (BS.basis a) (BS.basis b))) : f = g := by
  refine LinearMap.ext fun u ↦ ?_
  induction u using Env.induction_pt S with
  | h0 => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hpt _ _ r s _ _ =>
    refine BS.linear_ext (f := f.comp ((Env.ptL S).flip s)) (g := g.comp ((Env.ptL S).flip s))
      (fun a ↦ ?_) r
    exact BS.linear_ext (f := f.comp (Env.ptL S (BS.basis a))) (g := g.comp (Env.ptL S (BS.basis a)))
      (fun b ↦ h a b) s

lemma envAct_gen_basis (i : ι) (a b : β) :
    envAct (freeExtDGA BS F) (F.K.deg i) (freeExtGen BS F i)
      ((envMap (freeExtIncl BS F)).toAlgebraHom (pt S (BS.basis a) (BS.basis b))) =
    ((BS.bDeg a * F.K.deg i).negOnePow : ℤ) •
      consD BS F i a ⟨BS.bLeft b, BS.bRight b, .base b⟩ := by
  rw [envMap_pt, envAct_pt_of_mem _ _ _ ((freeExtIncl BS F).map_grading _ _ (BS.basis_mem a))]
  refine congrArg _ ?_
  have h := freeExtConsS_eq_mul BS F i (BS.basis a) (freeExtOfS BS F (BS.basis b))
  rw [freeExtOfS_basis b, freeExtConsS_basis_ofWord, ← freeExtOfS_basis b] at h
  exact h.symm

lemma genInv_envAct (i : ι) (u : (E S).A) :
    genInv BS F (envAct (freeExtDGA BS F) (F.K.deg i) (freeExtGen BS F i)
      ((envMap (freeExtIncl BS F)).toAlgebraHom u)) = colS BS F i u := by
  refine LinearMap.congr_fun (f := (genInv BS F).comp ((envAct (freeExtDGA BS F) (F.K.deg i)
    (freeExtGen BS F i)).comp (envMap (freeExtIncl BS F)).toAlgebraHom.toLinearMap)) (g := colS BS F i)
    (env_linear_ext BS fun a b ↦ ?_) u
  change genInv BS F (envAct (freeExtDGA BS F) (F.K.deg i) (freeExtGen BS F i)
    ((envMap (freeExtIncl BS F)).toAlgebraHom (pt S (BS.basis a) (BS.basis b)))) = _
  rw [envAct_gen_basis, map_zsmul, genInv_consD, smul_smul, MCtx.sgn_sq, one_smul]
  rfl

lemma genInv_genLin (x : (TwistCol.module F.K).M) : genInv BS F (genLin BS F x) = x := by
  rw [genLin_apply, map_sum, Finset.sum_congr rfl fun s _ ↦ genInv_envAct BS F s (TwistCol.ent F.K x s)]
  refine TwistCol.ent_ext _ (funext fun j ↦ ?_)
  rw [TwistCol.ent_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · rw [ent_single, if_pos rfl, TwistCol.f_ent]
  · intro s _ hs; rw [ent_single, if_neg (Ne.symm hs)]
  · simp

lemma genLin_injective : Function.Injective (genLin BS F) :=
  Function.LeftInverse.injective (genInv_genLin BS F)

lemma genLin_single (i : ι) (u : (E S).A) :
    genLin BS F (colS BS F i u) = envAct (freeExtDGA BS F) (F.K.deg i) (freeExtGen BS F i)
      ((envMap (freeExtIncl BS F)).toAlgebraHom u) := by
  have hf : envAct (freeExtDGA BS F) (F.K.deg i) (freeExtGen BS F i)
      ((envMap (freeExtIncl BS F)).toAlgebraHom (F.K.f i)) = freeExtGen BS F i := by
    rw [F.f_eq, envMap_pt,
      envAct_pt_of_mem _ _ _ ((freeExtIncl BS F).map_grading 0 _ (BS.idem_mem _)), zero_mul,
      Int.negOnePow_zero, Units.val_one, one_zsmul, freeExtGen_left, freeExtGen_right]
  rw [genLin_apply, Finset.sum_eq_single i]
  · rw [ent_single, if_pos rfl, map_mul,
      envAct_mul _ _ _ ((envMap (freeExtIncl BS F)).map_grading _ _ (F.K.f_mem i)), hf, add_zero]
  · intro j _ hj
    rw [ent_single, if_neg hj, map_zero, map_zero]
  · simp

lemma proj1_word (w : ExtIdx BS F) :
    proj1 BS F (wordD BS F w) = if extIdxLen w = 1 then wordD BS F w else 0 :=
  wtProj_ofWord (fun _ ↦ 0) 1 w

lemma consD_word {v : Fin n} (b : β) (i : ι) (hb : BS.bRight b = F.vL i)
    (rest : ExtWord BS F (F.vR i) v) :
    consD BS F i b ⟨F.vR i, v, rest⟩ = wordD BS F ⟨_, _, .cons b i hb rest⟩ :=
  (dif_pos hb).trans (dif_pos rfl)

lemma proj1_consD (i : ι) (b : β) {u v : Fin n} (rest : ExtWord BS F u v) :
    proj1 BS F (consD BS F i b ⟨u, v, rest⟩) =
      if rest.weight (fun _ ↦ 0) = 0 then consD BS F i b ⟨u, v, rest⟩ else 0 := by
  by_cases hb : BS.bRight b = F.vL i
  · by_cases hu : u = F.vR i
    · subst hu
      rw [consD_word BS F b i hb, proj1_word]
      refine if_congr ?_ rfl rfl
      change 0 + 1 + rest.weight (fun _ ↦ 0) = 1 ↔ _
      omega
    · rw [show consD BS F i b ⟨u, v, rest⟩ = 0 from (dif_pos hb).trans (dif_neg hu), map_zero, ite_self]
  · rw [show consD BS F i b ⟨u, v, rest⟩ = 0 from dif_neg hb, map_zero, ite_self]

lemma genLin_genInv_consD (i : ι) (b : β) {u v : Fin n} (rest : ExtWord BS F u v) :
    genLin BS F (genInv BS F (consD BS F i b ⟨u, v, rest⟩)) = proj1 BS F (consD BS F i b ⟨u, v, rest⟩) := by
  rw [genInv_consD, map_zsmul, genLin_single, proj1_consD]
  cases rest with
  | base c =>
    rw [if_pos (show ExtWord.weight (fun _ ↦ 0) (ExtWord.base (B := BS) (F := F) c) = 0 from rfl),
      show baseOf BS F (.base c) = BS.basis c from rfl, envAct_gen_basis, smul_smul,
      MCtx.sgn_sq, one_smul]
  | cons c j hc rest =>
    rw [if_neg (by change ¬(0 + 1 + _ = 0); omega), show baseOf BS F (.cons c j hc rest) = 0 from rfl,
      pt_zero_right, map_zero, map_zero, smul_zero]

lemma extD_ext {M : Type*} [AddCommGroup M] [Module R M] {f g : (freeExtDGA BS F).A →ₗ[R] M}
    (h : ∀ w, f (wordD BS F w) = g (wordD BS F w)) : f = g :=
  freeExtCarrier_ext h

lemma genLin_genInv (y : (freeExtDGA BS F).A) : genLin BS F (genInv BS F y) = proj1 BS F y := by
  refine LinearMap.congr_fun (f := (genLin BS F).comp (genInv BS F)) (g := proj1 BS F)
    (extD_ext BS F fun w ↦ ?_) y
  rw [LinearMap.comp_apply]
  obtain ⟨u, v, w⟩ := w
  cases w with
  | base b =>
    rw [genInv_ofWord, proj1_word, show genInvWord BS F (.base b) = 0 from rfl, map_zero,
      if_neg (by change ¬(0 = 1); omega)]
  | cons b i hb rest => rw [← consD_word BS F b i hb, genLin_genInv_consD]

lemma proj1_genLin (x : (TwistCol.module F.K).M) : proj1 BS F (genLin BS F x) = genLin BS F x := by
  rw [← genLin_genInv, genInv_genLin]

lemma proj1_incl (s : S.A) : proj1 BS F ((freeExtIncl BS F).toAlgebraHom s) = 0 :=
  wtProj_eq_zero fun w hw ↦ by
    rw [support_freeExtOfS_weight (BS := BS) (F := F) (fun _ ↦ 0) s w hw]; omega

/-- `genLin` commutes with the differentials modulo words of length zero. -/
lemma proj1_d_genLin (x : (TwistCol.module F.K).M) :
    proj1 BS F ((freeExtDGA BS F).d (genLin BS F x)) = genLin BS F ((TwistCol.module F.K).d x) := by
  let D := freeExtDGA BS F
  let φ := (envMap (freeExtIncl BS F)).toAlgebraHom
  have hω : ∀ s (u : (E S).A), ∃ a : S.A, envAct D (F.K.deg s + 1)
      ((freeExtIncl BS F).toAlgebraHom (F.ω s)) (φ u) = (freeExtIncl BS F).toAlgebraHom a :=
    fun s u ↦ ⟨envAct S (F.K.deg s + 1) (F.ω s) u, (envAct_map _ _ _ _).symm⟩
  choose a ha using hω
  have hterm : ∀ s, D.d (envAct D (F.K.deg s) (freeExtGen BS F s) (φ (TwistCol.ent F.K x s))) =
      (freeExtIncl BS F).toAlgebraHom (a s (TwistCol.ent F.K x s)) +
      (∑ j, envAct D (F.K.deg j) (freeExtGen BS F j) (φ (F.K.δ j s * TwistCol.ent F.K x s)) +
        TwistCol.sgn F.K s • envAct D (F.K.deg s) (freeExtGen BS F s)
          (φ ((E S).d (TwistCol.ent F.K x s)))) := fun s ↦ by
    rw [envAct_d D (freeExtGen_mem BS F s), freeExtGen_d, envAct_add_w, ha, envAct_sum_w, add_assoc,
      (envMap (freeExtIncl BS F)).map_d]
    refine congrArg _ (congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ ?_))
    rw [map_mul, envAct_mul _ _ _ ((envMap (freeExtIncl BS F)).map_grading _ _ (F.K.δ_mem j s))]
    congr 2; ring
  have hd : D.d (genLin BS F x) = (freeExtIncl BS F).toAlgebraHom (∑ s, a s (TwistCol.ent F.K x s)) +
      genLin BS F ((TwistCol.module F.K).d x) := by
    rw [genLin_apply, map_sum, Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_add_distrib, map_sum,
      genLin_apply]
    refine congrArg _ ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TwistCol.ent_d, map_add, map_add, map_sum, map_sum, map_zsmul, map_zsmul]
  rw [show (freeExtDGA BS F).d (genLin BS F x) = _ from hd, map_add, proj1_genLin, proj1_incl, zero_add]

end GenLin

end IntegralARC.Crossing
