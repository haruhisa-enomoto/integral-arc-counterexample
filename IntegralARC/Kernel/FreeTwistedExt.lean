/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.Env
public import IntegralARC.Kernel.TwistColOps
public import IntegralARC.Kernel.EvaluationBimodule
public import IntegralARC.Line.SquareZeroExt
public import IntegralARC.Lift.FiniteDirected

/-! # Quotient-free twisted free tensor-algebra extension `T_S(K)`

Given a DG `R`-algebra `S` equipped with a homogeneous vertex-cut `R`-basis
`B : GradedVertexBasis S n β` (where `β` need not be finite) and a finite set of free bimodule
generators `ι` packaged as `F : FreeExtData S B.idem ι` — consisting of a `TwistCol.Data (Env.E S) ι`
whose idempotents are `Env.pt S (idem (vL i)) (idem (vR i))` together with a twisting term
`ω : ι → S.A` — this file constructs the quotient-free twisted free tensor-algebra extension
`freeExtDGA B F = T_S(K)` directly as a free `R`-module on composable alternating words
`b₀ · g_{i₁} · b₁ · … · g_{i_r} · b_r` (`ExtIdx B F →₀ R`, no quotient).

Each generator `g_i` has degree `F.K.deg i`, satisfies
`idem (F.vL i) * g_i = g_i = g_i * idem (F.vR i)`, and has differential
```
d(g_i) = ω i + ∑ j, envAct (F.K.deg j) g_j (F.K.δ j i),
```
where `envAct S d w (pt r s) = (-1)^{|r| * d} r * w * s` is the signed sandwich action of
`Env.E S = Sᵒᵖ ⊗ S` matching `bimOf (TwistCol.module K)`.

Main definitions and results:
1. `GradedVertexBasis` and `GradedVertexBasis.ofFD`.
2. `envMap`, `envActAlong`, `envAct`, with multiplication, differential, grading, and pushforward
   identities.
3. `FreeExtData`, `FreeExtData.push`, `ExtWord`, `ExtIdx`, `ExtCarrier`, and `freeExtDGA`.
4. `freeExtIncl`, `freeExtGen`, `freeExtBasis`, universal property `freeExtLift`, and
   extensionality `freeExtHom_ext`.
5. `sqzLift` and `sqzToFreeExt`, mapping any twisted square-zero extension
   `SquareZeroExtCarrier C (bimOf (TwistCol.module K_C))` with differential
   `d(c, k) = (d c + ωMap k, d_K k)` into a target DG algebra or `freeExtDGA` whenever
   `K_C` squares to zero in the target.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Lift IntegralARC.Line
open scoped BigOperators DirectSum

/-! ## Section 1: Homogeneous vertex-cut graded bases -/

section GradedVertexBasis

variable {R : Type} [CommRing R]

/-- A homogeneous, vertex-cut `R`-basis on a DG `R`-algebra `S` with `n` orthogonal closed
degree-zero vertex idempotents summing to `1`. The index type `β` need not be finite. -/
structure GradedVertexBasis (S : DifferentialGradedAlgebra.{0, 0} R) (n : ℕ) (β : Type) where
  /-- Orthogonal closed degree-zero vertex idempotents. -/
  idem : Fin n → S.A
  idem_mem : ∀ v, idem v ∈ S.grading 0
  idem_mul : ∀ u v, idem u * idem v = if u = v then idem u else 0
  idem_d : ∀ v, S.d (idem v) = 0
  idem_sum : ∑ v, idem v = 1
  /-- The underlying `R`-basis of `S.A`. -/
  basis : Module.Basis β R S.A
  bDeg : β → ℤ
  bLeft : β → Fin n
  bRight : β → Fin n
  basis_mem : ∀ b, basis b ∈ S.grading (bDeg b)
  basis_left : ∀ b, idem (bLeft b) * basis b = basis b
  basis_right : ∀ b, basis b * idem (bRight b) = basis b

namespace GradedVertexBasis

variable {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {β : Type}
  (B : GradedVertexBasis S n β)

lemma idem_self (v : Fin n) : B.idem v * B.idem v = B.idem v := by
  simpa using B.idem_mul v v

lemma idem_ne_mul {u v : Fin n} (h : u ≠ v) : B.idem u * B.idem v = 0 := by
  simpa [h] using B.idem_mul u v

lemma idem_mul_basis (u : Fin n) (b : β) :
    B.idem u * B.basis b = if u = B.bLeft b then B.basis b else 0 := by
  conv_lhs => rw [← B.basis_left b]
  rw [← mul_assoc, B.idem_mul]
  split_ifs with h
  · rw [h, B.basis_left b]
  · rw [zero_mul]

lemma basis_mul_idem (b : β) (v : Fin n) :
    B.basis b * B.idem v = if B.bRight b = v then B.basis b else 0 := by
  conv_lhs => rw [← B.basis_right b]
  rw [mul_assoc, B.idem_mul]
  split_ifs with h
  · exact B.basis_right b
  · rw [mul_zero]

lemma mul_eq_zero_of_ne_vert {a b : β} (h : B.bRight a ≠ B.bLeft b) :
    B.basis a * B.basis b = 0 := by
  rw [← B.basis_right a, ← B.basis_left b, mul_assoc, ← mul_assoc (B.idem (B.bRight a)),
    B.idem_ne_mul h, zero_mul, mul_zero]

lemma mul_eq_zero_of_idem_ne {u v : Fin n} (h : u ≠ v) {x y : S.A}
    (hx : x * B.idem u = x) (hy : B.idem v * y = y) : x * y = 0 := by
  rw [← hx, ← hy, mul_assoc, ← mul_assoc (B.idem u), B.idem_ne_mul h, zero_mul, mul_zero]

lemma sum_repr_support (x : S.A) :
    ∑ b ∈ (B.basis.repr x).support, B.basis.repr x b • B.basis b = x := by
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using B.basis.linearCombination_repr x

lemma linear_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : S.A →ₗ[R] M} (h : ∀ b, f (B.basis b) = g (B.basis b)) (x : S.A) :
    f x = g x :=
  LinearMap.congr_fun (B.basis.ext h) x

lemma finsupp_sum_apply {κ α M : Type*} [AddCommMonoid M]
    (s : Finset κ) (f : κ → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi]

lemma repr_mem_grading {m : ℤ} {x : S.A} (hx : x ∈ S.grading m)
    {b₀ : β} (hb₀ : B.basis.repr x b₀ ≠ 0) : B.bDeg b₀ = m := by
  classical
  by_contra hne
  let k := B.bDeg b₀
  let proj : S.A →ₗ[R] S.A :=
    ((S.grading k).subtype.comp (DirectSum.component R ℤ (fun i ↦ S.grading i) k)).comp
      (DirectSum.decomposeLinearEquiv S.grading).toLinearMap
  have hproj_mem : ∀ (j : ℤ) (a : S.A), a ∈ S.grading j → proj a = if j = k then a else 0 := by
    intro j a ha
    change ((DirectSum.decompose S.grading a k : S.grading k) : S.A) = _
    by_cases hjk : j = k
    · subst hjk; rw [ite_eq_left rfl, DirectSum.decompose_of_mem_same S.grading ha]
    · rw [ite_eq_right hjk, DirectSum.decompose_of_mem_ne S.grading ha hjk]
  have hzero : proj x = 0 := by rw [hproj_mem m x hx, ite_eq_right (Ne.symm hne)]
  have hexp : proj x = ∑ b ∈ (B.basis.repr x).support,
      if B.bDeg b = k then B.basis.repr x b • B.basis b else 0 := by
    conv_lhs => rw [← B.sum_repr_support x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, hproj_mem (B.bDeg b) (B.basis b) (B.basis_mem b)]
    split_ifs <;> simp
  rw [hzero] at hexp
  have hc := congrArg (fun z ↦ B.basis.repr z b₀) hexp.symm
  rw [map_sum, map_zero, Finsupp.zero_apply, finsupp_sum_apply] at hc
  have ht : ∀ b ∈ (B.basis.repr x).support,
      B.basis.repr (if B.bDeg b = k then B.basis.repr x b • B.basis b else 0) b₀ =
        if b = b₀ then B.basis.repr x b₀ else 0 := fun b _ ↦ by
    by_cases hbb : b = b₀
    · subst hbb; simp [k]
    · rw [ite_eq_right hbb]
      split_ifs
      · simp [B.basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hbb)]
      · simp
  rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq',
    ite_eq_left (Finsupp.mem_support_iff.mpr hb₀)] at hc
  exact hb₀ hc

lemma mem_grading_iff (m : ℤ) (x : S.A) :
    x ∈ S.grading m ↔ ∀ b, B.basis.repr x b ≠ 0 → B.bDeg b = m := by
  refine ⟨fun hx _ hb ↦ B.repr_mem_grading hx hb, fun h ↦ ?_⟩
  rw [← B.sum_repr_support x]
  refine Submodule.sum_mem _ fun b hb ↦ ?_
  have hdeg : B.bDeg b = m := h b (Finsupp.mem_support_iff.mp hb)
  exact Submodule.smul_mem _ _ (hdeg ▸ B.basis_mem b)

lemma repr_idem_mul (u : Fin n) (x : S.A) (b₀ : β) :
    B.basis.repr (B.idem u * x) b₀ = if u = B.bLeft b₀ then B.basis.repr x b₀ else 0 := by
  classical
  conv_lhs => rw [← B.sum_repr_support x]
  rw [Finset.mul_sum, map_sum, finsupp_sum_apply]
  have ht : ∀ b ∈ (B.basis.repr x).support,
      B.basis.repr (B.idem u * (B.basis.repr x b • B.basis b)) b₀ =
        if b = b₀ then (if u = B.bLeft b₀ then B.basis.repr x b₀ else 0) else 0 := fun b _ ↦ by
    rw [mul_smul_comm, B.idem_mul_basis]
    by_cases hbb : b = b₀
    · subst hbb; rw [ite_eq_left rfl]; split_ifs <;> simp [B.basis.repr_self]
    · rw [ite_eq_right hbb]; split_ifs
      · simp [B.basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hbb)]
      · simp
  rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq']
  by_cases hm : b₀ ∈ (B.basis.repr x).support
  · rw [ite_eq_left hm]
  · rw [ite_eq_right hm]
    have h0 : B.basis.repr x b₀ = 0 := Finsupp.notMem_support_iff.mp hm
    simp [h0]

lemma repr_mul_idem (x : S.A) (v : Fin n) (b₀ : β) :
    B.basis.repr (x * B.idem v) b₀ = if B.bRight b₀ = v then B.basis.repr x b₀ else 0 := by
  classical
  conv_lhs => rw [← B.sum_repr_support x]
  rw [Finset.sum_mul, map_sum, finsupp_sum_apply]
  have ht : ∀ b ∈ (B.basis.repr x).support,
      B.basis.repr (B.basis.repr x b • B.basis b * B.idem v) b₀ =
        if b = b₀ then (if B.bRight b₀ = v then B.basis.repr x b₀ else 0) else 0 := fun b _ ↦ by
    rw [smul_mul_assoc, B.basis_mul_idem]
    by_cases hbb : b = b₀
    · subst hbb; rw [ite_eq_left rfl]; split_ifs <;> simp [B.basis.repr_self]
    · rw [ite_eq_right hbb]; split_ifs
      · simp [B.basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hbb)]
      · simp
  rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq']
  by_cases hm : b₀ ∈ (B.basis.repr x).support
  · rw [ite_eq_left hm]
  · rw [ite_eq_right hm]
    have h0 : B.basis.repr x b₀ = 0 := Finsupp.notMem_support_iff.mp hm
    simp [h0]

lemma repr_left_eq_of_idem_mul {u : Fin n} {x : S.A} (hx : B.idem u * x = x)
    {b : β} (hb : B.basis.repr x b ≠ 0) : B.bLeft b = u := by
  have h := B.repr_idem_mul u x b
  rw [hx] at h
  split_ifs at h with hu
  · exact hu.symm
  · exact absurd h hb

lemma repr_right_eq_of_mul_idem {v : Fin n} {x : S.A} (hx : x * B.idem v = x)
    {b : β} (hb : B.basis.repr x b ≠ 0) : B.bRight b = v := by
  have h := B.repr_mul_idem x v b
  rw [hx] at h
  split_ifs at h with hv
  · exact hv
  · exact absurd h hb

/-- Every `x ∈ S.A` cut on the left by `idem u` and on the right by `idem v` expands purely over
basis elements `b` with `bLeft b = u` and `bRight b = v`. -/
lemma decomp_left_right {u v : Fin n} {x : S.A}
    (hl : B.idem u * x = x) (hr : x * B.idem v = x)
    {b : β} (hb : B.basis.repr x b ≠ 0) : B.bLeft b = u ∧ B.bRight b = v :=
  ⟨B.repr_left_eq_of_idem_mul hl hb, B.repr_right_eq_of_mul_idem hr hb⟩

lemma repr_mul_left_ne_zero {a b : β} {x : S.A}
    (h : B.basis.repr (B.basis a * x) b ≠ 0) : B.bLeft b = B.bLeft a :=
  B.repr_left_eq_of_idem_mul (by rw [← mul_assoc, B.basis_left]) h

lemma repr_mul_right_ne_zero {x : S.A} {a b : β}
    (h : B.basis.repr (x * B.basis a) b ≠ 0) : B.bRight b = B.bRight a :=
  B.repr_right_eq_of_mul_idem (by rw [mul_assoc, B.basis_right]) h

lemma d_idem_mul (u : Fin n) (x : S.A) : S.d (B.idem u * x) = B.idem u * S.d x := by
  induction x using DirectSum.Decomposition.inductionOn S.grading with
  | zero => simp
  | add x y hx hy => simp [mul_add, map_add, hx, hy]
  | @homogeneous m x =>
    rw [S.leibniz 0 m (B.idem u) x.1 (B.idem_mem u) x.2, B.idem_d, zero_mul, zero_add,
      Int.negOnePow_zero, Units.val_one, one_zsmul]

lemma d_mul_idem (x : S.A) (v : Fin n) : S.d (x * B.idem v) = S.d x * B.idem v := by
  induction x using DirectSum.Decomposition.inductionOn S.grading with
  | zero => simp
  | add x y hx hy => simp [add_mul, map_add, hx, hy]
  | @homogeneous m x =>
    rw [S.leibniz m 0 x.1 (B.idem v) x.2 (B.idem_mem v), B.idem_d, mul_zero, zsmul_zero, add_zero]

lemma repr_d_basis_ne_zero {a b : β} (h : B.basis.repr (S.d (B.basis a)) b ≠ 0) :
    B.bLeft b = B.bLeft a ∧ B.bRight b = B.bRight a ∧ B.bDeg b = B.bDeg a + 1 := by
  have hl : B.idem (B.bLeft a) * S.d (B.basis a) = S.d (B.basis a) := by
    rw [← B.d_idem_mul, B.basis_left]
  have hr : S.d (B.basis a) * B.idem (B.bRight a) = S.d (B.basis a) := by
    rw [← B.d_mul_idem, B.basis_right]
  exact ⟨B.repr_left_eq_of_idem_mul hl h, B.repr_right_eq_of_mul_idem hr h,
    B.repr_mem_grading (S.d_mem _ _ (B.basis_mem a)) h⟩

/-- Every `FiniteDirectedDGA R` yields a `GradedVertexBasis`. -/
def ofFD (F : FiniteDirectedDGA R) : GradedVertexBasis F.toDGA F.numVertices (Fin F.dim) where
  idem := F.idem
  idem_mem := F.idem_deg0
  idem_mul := F.idem_mul
  idem_d := F.idem_d
  idem_sum := F.sum_idem
  basis := F.basis
  bDeg := F.basisDeg
  bLeft := F.basisSrc
  bRight := F.basisTgt
  basis_mem := F.basis_mem
  basis_left α := by
    conv_lhs => rw [← F.basis_idem α]
    rw [← mul_assoc, ← mul_assoc, F.idem_self, F.basis_idem α]
  basis_right α := by
    conv_lhs => rw [← F.basis_idem α]
    rw [mul_assoc, F.idem_self, F.basis_idem α]

end GradedVertexBasis

end GradedVertexBasis

/-! ## Section 2: Enveloping-algebra pushforward and signed sandwich action -/

section EnvAction

variable {R : Type} [CommRing R]

lemma env_negOnePow_val_eq {a b : ℤ} (h : Even (a - b)) :
    (a.negOnePow : ℤ) = (b.negOnePow : ℤ) :=
  congrArg Units.val ((Int.negOnePow_eq_iff a b).mpr h)

lemma env_tw_one (S : DifferentialGradedAlgebra.{0, 0} R) (d : ℤ) :
    Env.tw S d 1 = 1 := by
  rw [Env.tw_of_mem S d (SetLike.one_mem_graded S.grading), zero_mul, Int.negOnePow_zero,
    Units.val_one, one_zsmul]

lemma env_tw_of_even (S : DifferentialGradedAlgebra.{0, 0} R) {d : ℤ} (hd : Even d) (r : S.A) :
    Env.tw S d r = r := by
  simp [Env.tw, hd]

lemma env_tw_map {S E : DifferentialGradedAlgebra.{0, 0} R} (φ : S.Hom E) (d : ℤ) (r : S.A) :
    φ.toAlgebraHom (Env.tw S d r) = Env.tw E d (φ.toAlgebraHom r) := by
  induction r using DirectSum.Decomposition.inductionOn S.grading with
  | zero => simp [map_zero]
  | add x y hx hy => simp [map_add, hx, hy]
  | @homogeneous p r =>
    rw [Env.tw_of_mem S d r.2, map_zsmul, Env.tw_of_mem E d (φ.map_grading p r.1 r.2)]

lemma env_tw_mul_left_zero (S : DifferentialGradedAlgebra.{0, 0} R) (d : ℤ)
    {e : S.A} (he : e ∈ S.grading 0) (r : S.A) :
    Env.tw S d (e * r) = e * Env.tw S d r := by
  induction r using DirectSum.Decomposition.inductionOn S.grading with
  | zero => simp [mul_zero, map_zero]
  | add x y hx hy => simp [mul_add, map_add, hx, hy]
  | @homogeneous p r =>
    have h := SetLike.mul_mem_graded he r.2
    rw [zero_add] at h
    rw [Env.tw_of_mem S d h, Env.tw_of_mem S d r.2, mul_smul_comm]

/-- Functoriality of the enveloping DG algebra `Env.E` along a DG algebra homomorphism
`φ : S.Hom E`, sending `pt S r s ↦ pt E (φ r) (φ s)`. -/
def envMap {S E : DifferentialGradedAlgebra.{0, 0} R} (φ : S.Hom E) :
    (Env.E S).Hom (Env.E E) where
  toAlgebraHom :=
    AlgHom.ofLinearMap
      (Env.liftE S ((Env.ptL E).compl₁₂ φ.toAlgebraHom.toLinearMap φ.toAlgebraHom.toLinearMap))
      (by
        rw [← Env.pt_one_one S, Env.liftE_pt]
        change Env.pt E (φ.toAlgebraHom 1) (φ.toAlgebraHom 1) = 1
        rw [map_one, Env.pt_one_one])
      (fun u v ↦ by
        induction u using Env.induction_pt S generalizing v with
        | h0 => simp [map_zero, zero_mul]
        | hadd u₁ u₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
        | hpt p₁ q₁ r₁ s₁ hr₁ hs₁ =>
        induction v using Env.induction_pt S with
        | h0 => simp [map_zero, mul_zero]
        | hadd v₁ v₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
        | hpt p₂ q₂ r₂ s₂ hr₂ hs₂ =>
          rw [Env.pt_mul S hr₁ hs₁ hr₂ hs₂, Units.smul_def, map_zsmul,
            Env.liftE_pt, Env.liftE_pt, Env.liftE_pt]
          change ((q₁ * p₂ + p₁ * p₂).negOnePow : ℤ) •
              Env.pt E (φ.toAlgebraHom (r₂ * r₁)) (φ.toAlgebraHom (s₁ * s₂)) =
            Env.pt E (φ.toAlgebraHom r₁) (φ.toAlgebraHom s₁) *
              Env.pt E (φ.toAlgebraHom r₂) (φ.toAlgebraHom s₂)
          rw [map_mul, map_mul, Env.pt_mul E (φ.map_grading _ _ hr₁) (φ.map_grading _ _ hs₁)
            (φ.map_grading _ _ hr₂) (φ.map_grading _ _ hs₂), Units.smul_def])
  map_grading m u hu := by
    change u ∈ DifferentialGradedAlgebra.tensorProductGrading (oppAlgebra S) S m at hu
    refine Submodule.span_induction
      (p := fun z _ ↦ Env.liftE S
        ((Env.ptL E).compl₁₂ φ.toAlgebraHom.toLinearMap φ.toAlgebraHom.toLinearMap) z ∈
          (Env.E E).grading m)
      ?_ (by simp)
      (fun z₁ z₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
      (fun c z _ hz ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hz) hu
    rintro _ ⟨p, q, r', s, hr', hs, rfl, rfl⟩
    obtain ⟨r, rfl⟩ := (Env.lo S).surjective r'
    have hr : r ∈ S.grading p := by
      have := ((opposite R S).mem_grading_iff p (Env.lo S r)).mp hr'
      rwa [Env.equiv_lo] at this
    change Env.liftE S
      ((Env.ptL E).compl₁₂ φ.toAlgebraHom.toLinearMap φ.toAlgebraHom.toLinearMap) (Env.pt S r s) ∈ _
    rw [Env.liftE_pt]
    exact Env.pt_mem E (φ.map_grading _ _ hr) (φ.map_grading _ _ hs)
  map_d u := by
    induction u using Env.induction_pt S with
    | h0 => simp [map_zero]
    | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | hpt p q r s hr _ =>
      change Env.liftE S
          ((Env.ptL E).compl₁₂ φ.toAlgebraHom.toLinearMap φ.toAlgebraHom.toLinearMap)
          ((Env.E S).d (Env.pt S r s)) =
        (Env.E E).d (Env.liftE S
          ((Env.ptL E).compl₁₂ φ.toAlgebraHom.toLinearMap φ.toAlgebraHom.toLinearMap)
          (Env.pt S r s))
      rw [Env.pt_d S hr s, map_add, map_zsmul, Env.liftE_pt, Env.liftE_pt, Env.liftE_pt]
      change Env.pt E (φ.toAlgebraHom (S.d r)) (φ.toAlgebraHom s) +
          (p.negOnePow : ℤ) • Env.pt E (φ.toAlgebraHom r) (φ.toAlgebraHom (S.d s)) =
        (Env.E E).d (Env.pt E (φ.toAlgebraHom r) (φ.toAlgebraHom s))
      rw [φ.map_d, φ.map_d, Env.pt_d E (φ.map_grading _ _ hr)]

lemma envMap_pt {S E : DifferentialGradedAlgebra.{0, 0} R} (φ : S.Hom E) (r s : S.A) :
    (envMap φ).toAlgebraHom (Env.pt S r s) = Env.pt E (φ.toAlgebraHom r) (φ.toAlgebraHom s) :=
  Env.liftE_pt S _ r s

lemma envMap_comp {S₁ S₂ S₃ : DifferentialGradedAlgebra.{0, 0} R}
    (ψ : S₂.Hom S₃) (φ : S₁.Hom S₂) (u : (Env.E S₁).A) :
    (envMap (ψ.comp φ)).toAlgebraHom u = (envMap ψ).toAlgebraHom ((envMap φ).toAlgebraHom u) := by
  induction u using Env.induction_pt S₁ with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hpt _ _ r s _ _ => simp only [envMap_pt]; rfl

/-- Signed sandwich action of `Env.E S` along an `R`-algebra map `f : S.A →ₐ[R] E` on an element
`w : E` of degree `d`: sends `pt S r s` (with `r ∈ S.grading p`) to
`(-1)^{p * d} • (f r * w * f s)`. -/
def envActAlong (S : DifferentialGradedAlgebra.{0, 0} R) {E : Type} [Ring E] [Algebra R E]
    (f : S.A →ₐ[R] E) (d : ℤ) (w : E) : (Env.E S).A →ₗ[R] E :=
  Env.liftE S
    { toFun := fun r ↦
        { toFun := fun s ↦ f (Env.tw S d r) * w * f s
          map_add' := fun _ _ ↦ by simp [map_add, mul_add]
          map_smul' := fun _ _ ↦ by simp [map_smul] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, add_mul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul] }

lemma envActAlong_pt (S : DifferentialGradedAlgebra.{0, 0} R) {E : Type} [Ring E] [Algebra R E]
    (f : S.A →ₐ[R] E) (d : ℤ) (w : E) (r s : S.A) :
    envActAlong S f d w (Env.pt S r s) = f (Env.tw S d r) * w * f s :=
  Env.liftE_pt S _ r s

lemma envActAlong_pt_of_mem (S : DifferentialGradedAlgebra.{0, 0} R)
    {E : Type} [Ring E] [Algebra R E] (f : S.A →ₐ[R] E) (d : ℤ) (w : E)
    {p : ℤ} {r : S.A} (hr : r ∈ S.grading p) (s : S.A) :
    envActAlong S f d w (Env.pt S r s) = ((p * d).negOnePow : ℤ) • (f r * w * f s) := by
  rw [envActAlong_pt, Env.tw_of_mem S d hr, map_zsmul, smul_mul_assoc, smul_mul_assoc]

lemma envActAlong_pt_of_even (S : DifferentialGradedAlgebra.{0, 0} R)
    {E : Type} [Ring E] [Algebra R E] (f : S.A →ₐ[R] E) {d : ℤ} (hd : Even d)
    (w : E) (r s : S.A) :
    envActAlong S f d w (Env.pt S r s) = f r * w * f s := by
  rw [envActAlong_pt, env_tw_of_even S hd]

lemma envActAlong_one (S : DifferentialGradedAlgebra.{0, 0} R)
    {E : Type} [Ring E] [Algebra R E] (f : S.A →ₐ[R] E) (d : ℤ) (w : E) :
    envActAlong S f d w 1 = w := by
  rw [← Env.pt_one_one S, envActAlong_pt, env_tw_one, map_one, one_mul, mul_one]

lemma envActAlong_zero_w (S : DifferentialGradedAlgebra.{0, 0} R)
    {E : Type} [Ring E] [Algebra R E] (f : S.A →ₐ[R] E) (d : ℤ) (u : (Env.E S).A) :
    envActAlong S f d 0 u = 0 := by
  induction u using Env.induction_pt S with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | hpt _ _ r s _ _ => rw [envActAlong_pt, mul_zero, zero_mul]

lemma envActAlong_add_w (S : DifferentialGradedAlgebra.{0, 0} R)
    {E : Type} [Ring E] [Algebra R E] (f : S.A →ₐ[R] E) (d : ℤ) (w₁ w₂ : E) (u : (Env.E S).A) :
    envActAlong S f d (w₁ + w₂) u = envActAlong S f d w₁ u + envActAlong S f d w₂ u := by
  induction u using Env.induction_pt S with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
  | hpt _ _ r s _ _ => simp only [envActAlong_pt, mul_add, add_mul]

lemma envActAlong_smul_w (S : DifferentialGradedAlgebra.{0, 0} R)
    {E : Type} [Ring E] [Algebra R E] (f : S.A →ₐ[R] E) (d : ℤ) (c : R) (w : E)
    (u : (Env.E S).A) :
    envActAlong S f d (c • w) u = c • envActAlong S f d w u := by
  induction u using Env.induction_pt S with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂, smul_add]
  | hpt _ _ r s _ _ => simp only [envActAlong_pt, mul_smul_comm, smul_mul_assoc]

lemma envActAlong_zsmul_w (S : DifferentialGradedAlgebra.{0, 0} R)
    {E : Type} [Ring E] [Algebra R E] (f : S.A →ₐ[R] E) (d : ℤ) (c : ℤ) (w : E)
    (u : (Env.E S).A) :
    envActAlong S f d (c • w) u = c • envActAlong S f d w u := by
  induction u using Env.induction_pt S with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂, smul_add]
  | hpt _ _ r s _ _ => simp only [envActAlong_pt, mul_smul_comm, smul_mul_assoc]

lemma envActAlong_sum_w {κ : Type*} (S : DifferentialGradedAlgebra.{0, 0} R)
    {E : Type} [Ring E] [Algebra R E] (f : S.A →ₐ[R] E) (d : ℤ)
    (t : Finset κ) (w : κ → E) (u : (Env.E S).A) :
    envActAlong S f d (∑ i ∈ t, w i) u = ∑ i ∈ t, envActAlong S f d (w i) u := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [envActAlong_zero_w]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, envActAlong_add_w, ih]

lemma envActAlong_mul (S : DifferentialGradedAlgebra.{0, 0} R)
    {E : Type} [Ring E] [Algebra R E] (f : S.A →ₐ[R] E) (d : ℤ) (w : E)
    {m : ℤ} {u : (Env.E S).A} (hu : u ∈ (Env.E S).grading m) (v : (Env.E S).A) :
    envActAlong S f d w (u * v) = envActAlong S f (d + m) (envActAlong S f d w u) v := by
  change u ∈ DifferentialGradedAlgebra.tensorProductGrading (oppAlgebra S) S m at hu
  refine Submodule.span_induction
    (p := fun z _ ↦ envActAlong S f d w (z * v) =
      envActAlong S f (d + m) (envActAlong S f d w z) v)
    ?_ (by simp [zero_mul, map_zero, envActAlong_zero_w])
    (fun z₁ z₂ _ _ h₁ h₂ ↦ by
      simp only [add_mul, map_add, envActAlong_add_w, h₁, h₂])
    (fun c z _ hz ↦ by
      simp only [smul_mul_assoc, map_smul, envActAlong_smul_w, hz]) hu
  rintro _ ⟨p₁, q₁, r₁', s₁, hr₁', hs₁, hpq, rfl⟩
  obtain ⟨r₁, rfl⟩ := (Env.lo S).surjective r₁'
  have hr₁ : r₁ ∈ S.grading p₁ := by
    have := ((opposite R S).mem_grading_iff p₁ (Env.lo S r₁)).mp hr₁'
    rwa [Env.equiv_lo] at this
  change envActAlong S f d w (Env.pt S r₁ s₁ * v) =
    envActAlong S f (d + m) (envActAlong S f d w (Env.pt S r₁ s₁)) v
  induction v using Env.induction_pt S with
  | h0 => simp [mul_zero, map_zero]
  | hadd v₁ v₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
  | hpt p₂ q₂ r₂ s₂ hr₂ _ =>
    rw [Env.pt_mul S hr₁ hs₁ hr₂ ‹_›, Units.smul_def, map_zsmul,
      envActAlong_pt_of_mem S f d w (SetLike.mul_mem_graded hr₂ hr₁),
      envActAlong_pt_of_mem S f d w hr₁,
      envActAlong_zsmul_w, envActAlong_pt_of_mem S f (d + m) _ hr₂,
      smul_smul, smul_smul, map_mul, map_mul]
    simp only [mul_assoc]
    congr 1
    rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
    exact env_negOnePow_val_eq ⟨0, by rw [← hpq]; ring⟩

lemma envActAlong_mul_pt_zero (S : DifferentialGradedAlgebra.{0, 0} R)
    {E : Type} [Ring E] [Algebra R E] (f : S.A →ₐ[R] E) (d : ℤ) (w : E)
    {e₁ e₂ : S.A} (he₁ : e₁ ∈ S.grading 0) (he₂ : e₂ ∈ S.grading 0) (u : (Env.E S).A) :
    envActAlong S f d w (u * Env.pt S e₁ e₂) = f e₁ * envActAlong S f d w u * f e₂ := by
  induction u using Env.induction_pt S with
  | h0 => simp [zero_mul, mul_zero, map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [add_mul, map_add, mul_add, h₁, h₂]
  | hpt p q r s hr hs =>
    rw [Env.pt_mul S hr hs he₁ he₂, mul_zero, mul_zero, add_zero, Int.negOnePow_zero, one_smul,
      envActAlong_pt, envActAlong_pt, env_tw_mul_left_zero S d he₁, map_mul, map_mul]
    simp only [mul_assoc]

lemma envActAlong_mul_pt_one_right (S : DifferentialGradedAlgebra.{0, 0} R)
    {E : Type} [Ring E] [Algebra R E] (f : S.A →ₐ[R] E) (d : ℤ) (w : E)
    (u : (Env.E S).A) (c : S.A) :
    envActAlong S f d w (u * Env.pt S 1 c) = envActAlong S f d w u * f c := by
  induction u using Env.induction_pt S with
  | h0 => simp [zero_mul, map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
  | hpt _ _ r s _ _ =>
    rw [Env.pt_mul_pt_one, envActAlong_pt, envActAlong_pt, map_mul]
    simp only [mul_assoc]

lemma envActAlong_comp_algHom (S : DifferentialGradedAlgebra.{0, 0} R)
    {E₁ E₂ : Type} [Ring E₁] [Algebra R E₁] [Ring E₂] [Algebra R E₂]
    (f : S.A →ₐ[R] E₁) (g : E₁ →ₐ[R] E₂) (d : ℤ) (w : E₁) (u : (Env.E S).A) :
    g (envActAlong S f d w u) = envActAlong S (g.comp f) d (g w) u := by
  induction u using Env.induction_pt S with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hpt _ _ r s _ _ => simp only [envActAlong_pt, map_mul, AlgHom.comp_apply]

lemma envActAlong_mem (S : DifferentialGradedAlgebra.{0, 0} R)
    {E : Type} [Ring E] [Algebra R E] {gr : ℤ → Submodule R E} [SetLike.GradedMonoid gr]
    (f : S.A →ₐ[R] E) (hf : ∀ m a, a ∈ S.grading m → f a ∈ gr m)
    {d m : ℤ} {w : E} (hw : w ∈ gr d) {u : (Env.E S).A} (hu : u ∈ (Env.E S).grading m) :
    envActAlong S f d w u ∈ gr (d + m) := by
  change u ∈ DifferentialGradedAlgebra.tensorProductGrading (oppAlgebra S) S m at hu
  refine Submodule.span_induction
    (p := fun z _ ↦ envActAlong S f d w z ∈ gr (d + m))
    ?_ (by simp)
    (fun z₁ z₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun c z _ hz ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hz) hu
  rintro _ ⟨p, q, r', s, hr', hs, hpq, rfl⟩
  obtain ⟨r, rfl⟩ := (Env.lo S).surjective r'
  have hr : r ∈ S.grading p := by
    have := ((opposite R S).mem_grading_iff p (Env.lo S r)).mp hr'
    rwa [Env.equiv_lo] at this
  change envActAlong S f d w (Env.pt S r s) ∈ gr (d + m)
  rw [envActAlong_pt_of_mem S f d w hr s]
  refine Submodule.smul_of_tower_mem _ _ ?_
  have hm := SetLike.mul_mem_graded (SetLike.mul_mem_graded (hf p r hr) hw) (hf q s hs)
  exact (show p + d + q = d + m by omega) ▸ hm

lemma envActAlong_d_gen (S : DifferentialGradedAlgebra.{0, 0} R)
    {E : Type} [Ring E] [Algebra R E] {gr : ℤ → Submodule R E} [SetLike.GradedMonoid gr]
    (f : S.A →ₐ[R] E) (hf : ∀ m a, a ∈ S.grading m → f a ∈ gr m)
    (dE : E →ₗ[R] E) (hfd : ∀ a, dE (f a) = f (S.d a))
    (hleib : ∀ p q x y, x ∈ gr p → y ∈ gr q →
      dE (x * y) = dE x * y + (p.negOnePow : ℤ) • (x * dE y))
    {d : ℤ} {w : E} (hw : w ∈ gr d) (u : (Env.E S).A) :
    dE (envActAlong S f d w u) =
      envActAlong S f (d + 1) (dE w) u +
        (d.negOnePow : ℤ) • envActAlong S f d w ((Env.E S).d u) := by
  induction u using Env.induction_pt S with
  | h0 => simp [map_zero, smul_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂, smul_add]; abel
  | hpt p q r s hr hs =>
    have hfr : f r ∈ gr p := hf p r hr
    have hfs : f s ∈ gr q := hf q s hs
    have hfrw : f r * w ∈ gr (p + d) := SetLike.mul_mem_graded hfr hw
    rw [envActAlong_pt_of_mem S f d w hr s, Env.pt_d S hr s, map_zsmul, map_add, map_zsmul,
      envActAlong_pt_of_mem S f (d + 1) (dE w) hr s,
      envActAlong_pt_of_mem S f d w (S.d_mem p r hr) s,
      envActAlong_pt_of_mem S f d w hr (S.d s),
      hleib (p + d) q (f r * w) (f s) hfrw hfs,
      hleib p d (f r) w hfr hw, hfd r, hfd s]
    simp only [add_mul, smul_mul_assoc, smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    have hs1 : ((p * d + (p + d)).negOnePow : ℤ) = ((d + (p + p * d)).negOnePow : ℤ) :=
      env_negOnePow_val_eq ⟨0, by ring⟩
    have hs2 : ((d + (p * d + 1 * d)).negOnePow : ℤ) = ((p * d).negOnePow : ℤ) :=
      env_negOnePow_val_eq ⟨d, by ring⟩
    have hs3 : ((p * d + p).negOnePow : ℤ) = ((p * (d + 1)).negOnePow : ℤ) :=
      env_negOnePow_val_eq ⟨0, by ring⟩
    rw [hs1, hs2, hs3]
    abel

/-- Signed sandwich action `Env.E S →ₗ[R] S.A` on an element `w : S.A` of degree `d`, sending
`pt S r s` (with `r ∈ S.grading p`) to `((p * d).negOnePow : ℤ) • (r * w * s)`. -/
def envAct (S : DifferentialGradedAlgebra.{0, 0} R) (d : ℤ) (w : S.A) : (Env.E S).A →ₗ[R] S.A :=
  envActAlong S (AlgHom.id R S.A) d w

lemma envAct_pt (S : DifferentialGradedAlgebra.{0, 0} R) (d : ℤ) (w r s : S.A) :
    envAct S d w (Env.pt S r s) = Env.tw S d r * w * s :=
  envActAlong_pt S (AlgHom.id R S.A) d w r s

lemma envAct_pt_of_mem (S : DifferentialGradedAlgebra.{0, 0} R) (d : ℤ) (w : S.A)
    {p : ℤ} {r : S.A} (hr : r ∈ S.grading p) (s : S.A) :
    envAct S d w (Env.pt S r s) = ((p * d).negOnePow : ℤ) • (r * w * s) :=
  envActAlong_pt_of_mem S (AlgHom.id R S.A) d w hr s

lemma envAct_pt_of_even (S : DifferentialGradedAlgebra.{0, 0} R) {d : ℤ} (hd : Even d)
    (w r s : S.A) : envAct S d w (Env.pt S r s) = r * w * s :=
  envActAlong_pt_of_even S (AlgHom.id R S.A) hd w r s

lemma envAct_one (S : DifferentialGradedAlgebra.{0, 0} R) (d : ℤ) (w : S.A) :
    envAct S d w 1 = w :=
  envActAlong_one S (AlgHom.id R S.A) d w

lemma envAct_zero_w (S : DifferentialGradedAlgebra.{0, 0} R) (d : ℤ) (u : (Env.E S).A) :
    envAct S d 0 u = 0 :=
  envActAlong_zero_w S (AlgHom.id R S.A) d u

lemma envAct_add_w (S : DifferentialGradedAlgebra.{0, 0} R) (d : ℤ) (w₁ w₂ : S.A)
    (u : (Env.E S).A) : envAct S d (w₁ + w₂) u = envAct S d w₁ u + envAct S d w₂ u :=
  envActAlong_add_w S (AlgHom.id R S.A) d w₁ w₂ u

lemma envAct_smul_w (S : DifferentialGradedAlgebra.{0, 0} R) (d : ℤ) (c : R) (w : S.A)
    (u : (Env.E S).A) : envAct S d (c • w) u = c • envAct S d w u :=
  envActAlong_smul_w S (AlgHom.id R S.A) d c w u

lemma envAct_zsmul_w (S : DifferentialGradedAlgebra.{0, 0} R) (d : ℤ) (c : ℤ) (w : S.A)
    (u : (Env.E S).A) : envAct S d (c • w) u = c • envAct S d w u :=
  envActAlong_zsmul_w S (AlgHom.id R S.A) d c w u

lemma envAct_sum_w {κ : Type*} (S : DifferentialGradedAlgebra.{0, 0} R) (d : ℤ)
    (t : Finset κ) (w : κ → S.A) (u : (Env.E S).A) :
    envAct S d (∑ i ∈ t, w i) u = ∑ i ∈ t, envAct S d (w i) u :=
  envActAlong_sum_w S (AlgHom.id R S.A) d t w u

lemma envAct_mul (S : DifferentialGradedAlgebra.{0, 0} R) (d : ℤ) (w : S.A)
    {m : ℤ} {u : (Env.E S).A} (hu : u ∈ (Env.E S).grading m) (v : (Env.E S).A) :
    envAct S d w (u * v) = envAct S (d + m) (envAct S d w u) v :=
  envActAlong_mul S (AlgHom.id R S.A) d w hu v

lemma envAct_mem (S : DifferentialGradedAlgebra.{0, 0} R) {d m : ℤ} {w : S.A}
    (hw : w ∈ S.grading d) {u : (Env.E S).A} (hu : u ∈ (Env.E S).grading m) :
    envAct S d w u ∈ S.grading (d + m) :=
  envActAlong_mem S (AlgHom.id R S.A) (fun _ _ h ↦ h) hw hu

lemma envAct_d (S : DifferentialGradedAlgebra.{0, 0} R) {d : ℤ} {w : S.A}
    (hw : w ∈ S.grading d) (u : (Env.E S).A) :
    S.d (envAct S d w u) =
      envAct S (d + 1) (S.d w) u + (d.negOnePow : ℤ) • envAct S d w ((Env.E S).d u) :=
  envActAlong_d_gen S (AlgHom.id R S.A) (fun _ _ h ↦ h) S.d (fun _ ↦ rfl) S.leibniz hw u

lemma envActAlong_eq_envAct_envMap {S E : DifferentialGradedAlgebra.{0, 0} R}
    (φ : S.Hom E) (d : ℤ) (w : E.A) (u : (Env.E S).A) :
    envActAlong S φ.toAlgebraHom d w u = envAct E d w ((envMap φ).toAlgebraHom u) := by
  induction u using Env.induction_pt S with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hpt _ _ r s _ _ => rw [envActAlong_pt, envMap_pt, envAct_pt, env_tw_map]

lemma envAct_map {S E : DifferentialGradedAlgebra.{0, 0} R}
    (φ : S.Hom E) (d : ℤ) (w : S.A) (u : (Env.E S).A) :
    φ.toAlgebraHom (envAct S d w u) =
      envAct E d (φ.toAlgebraHom w) ((envMap φ).toAlgebraHom u) := by
  rw [envAct, envActAlong_comp_algHom, AlgHom.comp_id, envActAlong_eq_envAct_envMap]

end EnvAction

/-! ## Section 3: Extension data, alternating words, and multiplication -/

section WordsAndAlg

variable {R : Type} [CommRing R]

/-- Data defining the quotient-free twisted free tensor-algebra extension `T_S(K)` over a DG
`R`-algebra `S` with vertex idempotents `idem : Fin n → S.A`: a finite twisted complex
`K : TwistCol.Data (Env.E S) ι` whose idempotents are pure tensors `pt (idem (vL i)) (idem (vR i))`,
together with a twisting element `ω : ι → S.A` satisfying the compatibility equation ensuring
`d² = 0` for `d(g_i) = ω i + ∑ j, envAct (K.deg j) g_j (K.δ j i)`. -/
structure FreeExtData (S : DifferentialGradedAlgebra.{0, 0} R) {n : ℕ}
    (idem : Fin n → S.A) (ι : Type) [Fintype ι] [DecidableEq ι] where
  K : TwistCol.Data (Env.E S) ι
  vL : ι → Fin n
  vR : ι → Fin n
  f_eq : ∀ i, K.f i = Env.pt S (idem (vL i)) (idem (vR i))
  ω : ι → S.A
  ω_mem : ∀ i, ω i ∈ S.grading (K.deg i + 1)
  ω_left : ∀ i, idem (vL i) * ω i = ω i
  ω_right : ∀ i, ω i * idem (vR i) = ω i
  ω_d : ∀ i, S.d (ω i) + ∑ j, envAct S (K.deg j + 1) (ω j) (K.δ j i) = 0

/-- Push forward `FreeExtData` along a DG algebra homomorphism preserving vertex idempotents. -/
def FreeExtData.push {C S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ}
    {idemC : Fin n → C.A} {idemS : Fin n → S.A} {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : C.Hom S) (hφ : ∀ v, φ.toAlgebraHom (idemC v) = idemS v)
    (F : FreeExtData C idemC ι) : FreeExtData S idemS ι where
  K := TwistCol.push (envMap φ) F.K
  vL := F.vL
  vR := F.vR
  f_eq i := by
    change (envMap φ).toAlgebraHom (F.K.f i) = _
    rw [F.f_eq, envMap_pt, hφ, hφ]
  ω i := φ.toAlgebraHom (F.ω i)
  ω_mem i := φ.map_grading _ _ (F.ω_mem i)
  ω_left i := by rw [← hφ, ← map_mul, F.ω_left]
  ω_right i := by rw [← hφ, ← map_mul, F.ω_right]
  ω_d i := by
    have h := congrArg φ.toAlgebraHom (F.ω_d i)
    rw [map_add, map_sum, map_zero, φ.map_d] at h
    simpa only [TwistCol.push, envAct_map] using h

variable {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {β : Type}
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Composable alternating words `b₀ · g_{i₁} · b₁ · … · g_{i_r} · b_r` from vertex `u` to `v`. -/
inductive ExtWord (B : GradedVertexBasis S n β) (F : FreeExtData S B.idem ι) :
    Fin n → Fin n → Type
  | base (b : β) : ExtWord B F (B.bLeft b) (B.bRight b)
  | cons {v : Fin n} (b : β) (i : ι) (hb : B.bRight b = F.vL i)
      (rest : ExtWord B F (F.vR i) v) : ExtWord B F (B.bLeft b) v

/-- Total cohomological degree of an alternating word. -/
def ExtWord.deg {B : GradedVertexBasis S n β} {F : FreeExtData S B.idem ι} :
    ∀ {u v : Fin n}, ExtWord B F u v → ℤ
  | _, _, .base b => B.bDeg b
  | _, _, .cons b i _ rest => B.bDeg b + F.K.deg i + rest.deg

/-- Total index type of composable alternating words. -/
abbrev ExtIdx (B : GradedVertexBasis S n β) (F : FreeExtData S B.idem ι) : Type :=
  Σ u v : Fin n, ExtWord B F u v

/-- Underlying free `R`-module of `freeExtDGA B F`. -/
abbrev ExtCarrier (B : GradedVertexBasis S n β) (F : FreeExtData S B.idem ι) : Type :=
  ExtIdx B F →₀ R

variable (B : GradedVertexBasis S n β) (F : FreeExtData S B.idem ι)

/-- The basis element `Finsupp.single w 1` in `ExtCarrier B F`. -/
def freeExtOfWord (w : ExtIdx B F) : ExtCarrier B F := Finsupp.single w 1

/-- Extend a function on `ExtIdx B F` to an `R`-linear map out of `ExtCarrier B F`. -/
def freeExtLiftWord {M : Type*} [AddCommMonoid M] [Module R M]
    (f : ExtIdx B F → M) : ExtCarrier B F →ₗ[R] M :=
  Finsupp.lsum R fun w ↦ (LinearMap.lsmul R M).flip (f w)

lemma freeExtLiftWord_ofWord {M : Type*} [AddCommMonoid M] [Module R M]
    (f : ExtIdx B F → M) (w : ExtIdx B F) :
    freeExtLiftWord B F f (freeExtOfWord B F w) = f w := by
  simp [freeExtLiftWord, freeExtOfWord]

lemma freeExtCarrier_ext {B : GradedVertexBasis S n β} {F : FreeExtData S B.idem ι}
    {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : ExtCarrier B F →ₗ[R] M}
    (h : ∀ w, f (freeExtOfWord B F w) = g (freeExtOfWord B F w)) : f = g := by
  apply Finsupp.lhom_ext'
  intro w
  apply LinearMap.ext_ring
  simpa [freeExtOfWord] using h w

@[elab_as_elim]
theorem freeExtCarrier_induction {B : GradedVertexBasis S n β} {F : FreeExtData S B.idem ι}
    {P : ExtCarrier B F → Prop} (x : ExtCarrier B F)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (r : R) (x : ExtCarrier B F), P x → P (r • x))
    (word : ∀ w, P (freeExtOfWord B F w)) : P x := by
  induction x using Finsupp.induction_linear with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | single w r =>
    rw [show Finsupp.single w r = r • freeExtOfWord B F w by simp [freeExtOfWord]]
    exact smul r _ (word w)

/-- Linear embedding of `S.A` into `ExtCarrier B F`. -/
def freeExtOfS : S.A →ₗ[R] ExtCarrier B F :=
  B.basis.constr R fun b ↦ freeExtOfWord B F ⟨B.bLeft b, B.bRight b, .base b⟩

lemma freeExtOfS_basis {B : GradedVertexBasis S n β} {F : FreeExtData S B.idem ι} (b : β) :
    freeExtOfS B F (B.basis b) = freeExtOfWord B F ⟨B.bLeft b, B.bRight b, .base b⟩ := by
  simp [freeExtOfS]

/-- Prepend a basis element `b` and generator `i` to a word `w`, returning `0` if vertices do not
match. -/
def freeExtConsSingle (i : ι) (b : β) : ExtIdx B F → ExtCarrier B F
  | ⟨u, v, rest⟩ =>
    if hb : B.bRight b = F.vL i then
      if hu : u = F.vR i then
        freeExtOfWord B F ⟨B.bLeft b, v, .cons b i hb (hu ▸ rest)⟩
      else 0
    else 0

/-- Bilinear operation sending `(a, x)` to `a · g_i · x`. -/
def freeExtConsS (i : ι) : S.A →ₗ[R] ExtCarrier B F →ₗ[R] ExtCarrier B F :=
  B.basis.constr R fun b ↦ freeExtLiftWord B F (freeExtConsSingle B F i b)

/-- Left multiplication by `S.A` on `ExtCarrier B F`. -/
def freeExtMulLeftS : S.A →ₗ[R] ExtCarrier B F →ₗ[R] ExtCarrier B F :=
  (freeExtLiftWord B F fun w ↦ match w with
    | ⟨_, _, .base b⟩ => (freeExtOfS B F).comp (LinearMap.mulRight R (B.basis b))
    | ⟨_, v, .cons b i _ rest⟩ =>
      ((freeExtConsS B F i).flip (freeExtOfWord B F ⟨F.vR i, v, rest⟩)).comp
        (LinearMap.mulRight R (B.basis b))).flip

/-- Left multiplication by a single word, by structural recursion on `ExtWord`. -/
def freeExtMulWordLeft : ∀ {u v : Fin n}, ExtWord B F u v → ExtCarrier B F →ₗ[R] ExtCarrier B F
  | _, _, .base b => freeExtMulLeftS B F (B.basis b)
  | _, _, .cons b i _ rest => (freeExtConsS B F i (B.basis b)).comp (freeExtMulWordLeft rest)

/-- Bilinear multiplication on `ExtCarrier B F`. -/
def freeExtMulLin : ExtCarrier B F →ₗ[R] ExtCarrier B F →ₗ[R] ExtCarrier B F :=
  freeExtLiftWord B F fun w ↦ freeExtMulWordLeft B F w.2.2

/-- The generator element `g_i` in `ExtCarrier B F`. -/
def freeExtOfGen (i : ι) : ExtCarrier B F :=
  freeExtConsS B F i (B.idem (F.vL i)) (freeExtOfS B F (B.idem (F.vR i)))

variable {B F}

lemma freeExtConsS_basis_ofWord (i : ι) (b : β) (w : ExtIdx B F) :
    freeExtConsS B F i (B.basis b) (freeExtOfWord B F w) = freeExtConsSingle B F i b w := by
  simp [freeExtConsS, freeExtLiftWord_ofWord]

lemma freeExtOfWord_cons_eq {v : Fin n} (b : β) (i : ι) (hb : B.bRight b = F.vL i)
    (rest : ExtWord B F (F.vR i) v) :
    freeExtOfWord B F ⟨B.bLeft b, v, .cons b i hb rest⟩ =
      freeExtConsS B F i (B.basis b) (freeExtOfWord B F ⟨F.vR i, v, rest⟩) := by
  simp [freeExtConsS_basis_ofWord, freeExtConsSingle, hb]

lemma freeExtConsS_basis_eq_zero_of_ne {i : ι} {b : β} (h : B.bRight b ≠ F.vL i)
    (x : ExtCarrier B F) : freeExtConsS B F i (B.basis b) x = 0 := by
  refine LinearMap.congr_fun
    (freeExtCarrier_ext (f := freeExtConsS B F i (B.basis b)) (g := 0) fun w ↦ ?_) x
  rcases w with ⟨u, v, rest⟩
  simp [freeExtConsS_basis_ofWord, freeExtConsSingle, h]

lemma freeExtConsS_ofWord_eq_zero_of_ne {i : ι} (a : S.A) {w : ExtIdx B F}
    (h : w.1 ≠ F.vR i) : freeExtConsS B F i a (freeExtOfWord B F w) = 0 := by
  rcases w with ⟨u, v, rest⟩
  dsimp only at h
  refine B.linear_ext
    (f := (freeExtConsS B F i).flip (freeExtOfWord B F ⟨u, v, rest⟩)) (g := 0) (fun b ↦ ?_) a
  simp only [LinearMap.flip_apply, LinearMap.zero_apply, freeExtConsS_basis_ofWord,
    freeExtConsSingle]
  split_ifs <;> rfl

lemma freeExtMulLeftS_base (a : S.A) (b : β) :
    freeExtMulLeftS B F a (freeExtOfWord B F ⟨B.bLeft b, B.bRight b, .base b⟩) =
      freeExtOfS B F (a * B.basis b) := by
  simp [freeExtMulLeftS, freeExtLiftWord_ofWord]

lemma freeExtMulLeftS_cons (a : S.A) {v : Fin n} (b : β) (i : ι) (hb : B.bRight b = F.vL i)
    (rest : ExtWord B F (F.vR i) v) :
    freeExtMulLeftS B F a (freeExtOfWord B F ⟨B.bLeft b, v, .cons b i hb rest⟩) =
      freeExtConsS B F i (a * B.basis b) (freeExtOfWord B F ⟨F.vR i, v, rest⟩) := by
  simp [freeExtMulLeftS, freeExtLiftWord_ofWord]

lemma freeExtMulLeftS_ofS (a c : S.A) :
    freeExtMulLeftS B F a (freeExtOfS B F c) = freeExtOfS B F (a * c) := by
  refine B.linear_ext
    (f := (freeExtMulLeftS B F a).comp (freeExtOfS B F))
    (g := (freeExtOfS B F).comp (LinearMap.mulLeft R a)) (fun b ↦ ?_) c
  simp [freeExtOfS_basis, freeExtMulLeftS_base]

lemma freeExtMulLeftS_consS (a c : S.A) (i : ι) (x : ExtCarrier B F) :
    freeExtMulLeftS B F a (freeExtConsS B F i c x) = freeExtConsS B F i (a * c) x := by
  refine freeExtCarrier_induction x (by simp) (fun _ _ h1 h2 ↦ by simp [h1, h2])
    (fun r _ h ↦ by simp [h]) fun w ↦ ?_
  rcases w with ⟨u, v, rest⟩
  refine B.linear_ext
    (f := (freeExtMulLeftS B F a).comp ((freeExtConsS B F i).flip (freeExtOfWord B F ⟨u, v, rest⟩)))
    (g := ((freeExtConsS B F i).flip (freeExtOfWord B F ⟨u, v, rest⟩)).comp
      (LinearMap.mulLeft R a)) (fun b ↦ ?_) c
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mulLeft_apply,
    freeExtConsS_basis_ofWord, freeExtConsSingle]
  split_ifs with hb hu
  · subst hu; exact freeExtMulLeftS_cons a b i hb rest
  · rw [map_zero, freeExtConsS_ofWord_eq_zero_of_ne _ hu]
  · rw [map_zero, ← B.sum_repr_support (a * B.basis b), map_sum, LinearMap.coe_sum,
      Finset.sum_apply]
    refine (Finset.sum_eq_zero fun b' hb' ↦ ?_).symm
    rw [map_smul, LinearMap.smul_apply, freeExtConsS_basis_eq_zero_of_ne
      (by rw [B.repr_mul_right_ne_zero (Finsupp.mem_support_iff.mp hb')]; exact hb), smul_zero]

lemma freeExtMulLeftS_assoc (a c : S.A) (x : ExtCarrier B F) :
    freeExtMulLeftS B F a (freeExtMulLeftS B F c x) = freeExtMulLeftS B F (a * c) x := by
  refine freeExtCarrier_induction x (by simp) (fun _ _ h1 h2 ↦ by simp [h1, h2])
    (fun r _ h ↦ by simp [h]) fun w ↦ ?_
  rcases w with ⟨u, v, ⟨b⟩ | ⟨b, i, hb, rest⟩⟩
  · simp [freeExtMulLeftS_base, freeExtMulLeftS_ofS, mul_assoc]
  · rw [freeExtMulLeftS_cons, freeExtMulLeftS_consS, freeExtMulLeftS_cons, mul_assoc]

lemma freeExtMulLeftS_one (x : ExtCarrier B F) : freeExtMulLeftS B F 1 x = x := by
  refine freeExtCarrier_induction x (by simp) (fun _ _ h1 h2 ↦ by simp [h1, h2])
    (fun r _ h ↦ by simp [h]) fun w ↦ ?_
  rcases w with ⟨u, v, ⟨b⟩ | ⟨b, i, hb, rest⟩⟩
  · simp [freeExtMulLeftS_base, freeExtOfS_basis]
  · rw [freeExtMulLeftS_cons, one_mul, freeExtOfWord_cons_eq]

lemma freeExtMulLeftS_idem_ofWord (u : Fin n) (w : ExtIdx B F) :
    freeExtMulLeftS B F (B.idem u) (freeExtOfWord B F w) =
      if u = w.1 then freeExtOfWord B F w else 0 := by
  rcases w with ⟨u', v, ⟨b⟩ | ⟨b, i, hb, rest⟩⟩
  · simp only [freeExtMulLeftS_base, B.idem_mul_basis]
    split_ifs with h <;> simp [freeExtOfS_basis]
  · rw [freeExtMulLeftS_cons, B.idem_mul_basis]
    split_ifs with h
    · exact (freeExtOfWord_cons_eq b i hb rest).symm
    · simp

lemma freeExtConsS_support_leftV (i : ι) (b : β) (x : ExtCarrier B F) :
    ∀ z ∈ (freeExtConsS B F i (B.basis b) x).support, z.1 = B.bLeft b := by
  refine freeExtCarrier_induction x (by simp) (fun x₁ x₂ h₁ h₂ z hz ↦ ?_)
    (fun r x₁ hx z hz ↦ ?_) fun w z hz ↦ ?_
  · rw [map_add] at hz
    classical
    exact (Finset.mem_union.mp (Finsupp.support_add hz)).elim (h₁ z) (h₂ z)
  · rw [map_smul] at hz
    exact hx z (Finsupp.support_smul hz)
  · rcases w with ⟨u, v, rest⟩
    rw [freeExtConsS_basis_ofWord, freeExtConsSingle] at hz
    split_ifs at hz with hb hu
    · classical
      simp only [freeExtOfWord, Finsupp.mem_support_iff, Finsupp.single_apply] at hz
      split_ifs at hz with hEq
      · subst hEq; rfl
      · exact absurd rfl hz
    · simp at hz
    · simp at hz

lemma freeExtMulLeftS_support_leftV (b : β) (x : ExtCarrier B F) :
    ∀ z ∈ (freeExtMulLeftS B F (B.basis b) x).support, z.1 = B.bLeft b := by
  refine freeExtCarrier_induction x (by simp) (fun x₁ x₂ h₁ h₂ z hz ↦ ?_)
    (fun r x₁ hx z hz ↦ ?_) fun w z hz ↦ ?_
  · rw [map_add] at hz
    classical
    exact (Finset.mem_union.mp (Finsupp.support_add hz)).elim (h₁ z) (h₂ z)
  · rw [map_smul] at hz
    exact hx z (Finsupp.support_smul hz)
  · rcases w with ⟨u, v, ⟨b'⟩ | ⟨b', i, hb', rest⟩⟩
    · classical
      rw [freeExtMulLeftS_base, ← B.sum_repr_support (B.basis b * B.basis b'), map_sum,
        Finsupp.mem_support_iff, GradedVertexBasis.finsupp_sum_apply] at hz
      obtain ⟨c, hc, hcz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
      rw [map_smul, freeExtOfS_basis, freeExtOfWord, Finsupp.smul_apply, Finsupp.single_apply] at hcz
      split_ifs at hcz with hEq
      · subst hEq
        exact B.repr_mul_left_ne_zero (Finsupp.mem_support_iff.mp hc)
      · simp at hcz
    · classical
      rw [freeExtMulLeftS_cons, ← B.sum_repr_support (B.basis b * B.basis b'), map_sum,
        LinearMap.coe_sum, Finset.sum_apply, Finsupp.mem_support_iff,
        GradedVertexBasis.finsupp_sum_apply] at hz
      obtain ⟨c, hc, hcz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
      rw [map_smul, LinearMap.smul_apply, Finsupp.smul_apply] at hcz
      have hsup : z ∈ (freeExtConsS B F i (B.basis c) (freeExtOfWord B F ⟨F.vR i, v, rest⟩)).support :=
        Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul (by simpa using hcz))
      rw [freeExtConsS_support_leftV i c _ z hsup]
      exact B.repr_mul_left_ne_zero (Finsupp.mem_support_iff.mp hc)

lemma freeExtMulWordLeft_support_leftV {u v : Fin n} (w : ExtWord B F u v) (x : ExtCarrier B F) :
    ∀ z ∈ (freeExtMulWordLeft B F w x).support, z.1 = u := by
  cases w with
  | base b => exact freeExtMulLeftS_support_leftV b x
  | cons b i _ rest => exact freeExtConsS_support_leftV i b _

lemma freeExtMulLin_ofWord (w : ExtIdx B F) (x : ExtCarrier B F) :
    freeExtMulLin B F (freeExtOfWord B F w) x = freeExtMulWordLeft B F w.2.2 x := by
  simp [freeExtMulLin, freeExtLiftWord_ofWord]

lemma freeExtMulLin_ofS (a : S.A) (x : ExtCarrier B F) :
    freeExtMulLin B F (freeExtOfS B F a) x = freeExtMulLeftS B F a x := by
  refine B.linear_ext
    (f := ((freeExtMulLin B F).flip x).comp (freeExtOfS B F))
    (g := (freeExtMulLeftS B F).flip x) (fun b ↦ ?_) a
  simp [freeExtOfS_basis, freeExtMulLin_ofWord, freeExtMulWordLeft]

lemma freeExtMulLin_consS (i : ι) (a : S.A) (x y : ExtCarrier B F) :
    freeExtMulLin B F (freeExtConsS B F i a x) y = freeExtConsS B F i a (freeExtMulLin B F x y) := by
  refine freeExtCarrier_induction x (by simp)
    (fun _ _ h1 h2 ↦ by simp only [map_add, LinearMap.add_apply, h1, h2])
    (fun r _ h ↦ by simp only [map_smul, LinearMap.smul_apply, h]) fun w ↦ ?_
  rcases w with ⟨u, v, rest⟩
  refine B.linear_ext
    (f := ((freeExtMulLin B F).flip y).comp
      ((freeExtConsS B F i).flip (freeExtOfWord B F ⟨u, v, rest⟩)))
    (g := (freeExtConsS B F i).flip (freeExtMulLin B F (freeExtOfWord B F ⟨u, v, rest⟩) y))
    (fun b ↦ ?_) a
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, freeExtConsS_basis_ofWord,
    freeExtConsSingle]
  split_ifs with hb hu
  · subst hu; simp [freeExtMulLin_ofWord, freeExtMulWordLeft]
  · rw [map_zero, LinearMap.zero_apply, freeExtMulLin_ofWord]
    have hzero : ∀ z : ExtCarrier B F, (∀ w' ∈ z.support, w'.1 = u) →
        freeExtConsS B F i (B.basis b) z = 0 := fun z hz ↦ by
      rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun w' hw' ↦ ?_
      rw [show Finsupp.single w' (z w') = z w' • freeExtOfWord B F w' by simp [freeExtOfWord],
        map_smul, freeExtConsS_ofWord_eq_zero_of_ne _ (by rw [hz w' hw']; exact hu), smul_zero]
    exact (hzero _ (freeExtMulWordLeft_support_leftV rest y)).symm
  · rw [map_zero, LinearMap.zero_apply, freeExtConsS_basis_eq_zero_of_ne hb]

lemma freeExtConsS_idem_left (i : ι) (a : S.A) (x : ExtCarrier B F) :
    freeExtConsS B F i (a * B.idem (F.vL i)) x = freeExtConsS B F i a x := by
  refine B.linear_ext
    (f := ((freeExtConsS B F i).flip x).comp (LinearMap.mulRight R (B.idem (F.vL i))))
    (g := (freeExtConsS B F i).flip x) (fun b ↦ ?_) a
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mulRight_apply, B.basis_mul_idem]
  split_ifs with h
  · rfl
  · rw [map_zero, LinearMap.zero_apply, freeExtConsS_basis_eq_zero_of_ne h]

lemma freeExtConsS_mulLeftS_idem (i : ι) (a : S.A) (x : ExtCarrier B F) :
    freeExtConsS B F i a (freeExtMulLeftS B F (B.idem (F.vR i)) x) = freeExtConsS B F i a x := by
  refine freeExtCarrier_induction x (by simp) (fun _ _ h1 h2 ↦ by simp [h1, h2])
    (fun r _ h ↦ by simp [h]) fun w ↦ ?_
  rw [freeExtMulLeftS_idem_ofWord]
  split_ifs with h
  · rfl
  · rw [map_zero, freeExtConsS_ofWord_eq_zero_of_ne _ (Ne.symm h)]

lemma freeExtMulLin_ofGen (i : ι) (x : ExtCarrier B F) :
    freeExtMulLin B F (freeExtOfGen B F i) x = freeExtConsS B F i 1 x := by
  rw [freeExtOfGen, freeExtMulLin_consS, freeExtMulLin_ofS, freeExtConsS_mulLeftS_idem,
    ← freeExtConsS_idem_left i 1 x, one_mul]

lemma freeExtMulLin_assoc (x y z : ExtCarrier B F) :
    freeExtMulLin B F (freeExtMulLin B F x y) z = freeExtMulLin B F x (freeExtMulLin B F y z) := by
  refine freeExtCarrier_induction x (by simp)
    (fun _ _ h1 h2 ↦ by simp only [map_add, LinearMap.add_apply, h1, h2])
    (fun r _ h ↦ by simp only [map_smul, LinearMap.smul_apply, h]) fun w ↦ ?_
  rcases w with ⟨u, v, w⟩
  induction w with
  | base b =>
    rw [← freeExtOfS_basis (F := F) b, freeExtMulLin_ofS, freeExtMulLin_ofS]
    refine freeExtCarrier_induction y (by simp)
      (fun _ _ h1 h2 ↦ by simp only [map_add, LinearMap.add_apply, h1, h2])
      (fun r _ h ↦ by simp only [map_smul, LinearMap.smul_apply, h]) fun w' ↦ ?_
    rcases w' with ⟨u', v', ⟨c⟩ | ⟨c, i, hc, rest⟩⟩
    · rw [← freeExtOfS_basis (F := F) c, freeExtMulLeftS_ofS, freeExtMulLin_ofS,
        freeExtMulLin_ofS, freeExtMulLeftS_assoc]
    · rw [freeExtOfWord_cons_eq c i hc rest, freeExtMulLeftS_consS, freeExtMulLin_consS,
        freeExtMulLin_consS, freeExtMulLeftS_consS]
  | cons b i hb rest ih =>
    rw [freeExtOfWord_cons_eq b i hb rest, freeExtMulLin_consS, freeExtMulLin_consS,
      freeExtMulLin_consS, ih]

lemma freeExtMulLin_one_left (y : ExtCarrier B F) :
    freeExtMulLin B F (freeExtOfS B F 1) y = y := by
  rw [freeExtMulLin_ofS, freeExtMulLeftS_one]

lemma freeExtMulLin_one_right (x : ExtCarrier B F) :
    freeExtMulLin B F x (freeExtOfS B F 1) = x := by
  refine freeExtCarrier_induction x (by simp)
    (fun _ _ h1 h2 ↦ by simp only [map_add, LinearMap.add_apply, h1, h2])
    (fun r _ h ↦ by simp only [map_smul, LinearMap.smul_apply, h]) fun w ↦ ?_
  rcases w with ⟨u, v, w⟩
  induction w with
  | base b => rw [← freeExtOfS_basis (F := F) b, freeExtMulLin_ofS, freeExtMulLeftS_ofS, mul_one]
  | cons b i hb rest ih => rw [freeExtOfWord_cons_eq b i hb rest, freeExtMulLin_consS, ih]

variable (B F)

/-- Ring structure on `ExtCarrier B F`. -/
@[instance_reducible]
def freeExtRing : Ring (ExtCarrier B F) :=
  { (inferInstance : AddCommGroup (ExtCarrier B F)) with
    mul := fun x y ↦ freeExtMulLin B F x y
    one := freeExtOfS B F 1
    mul_assoc := freeExtMulLin_assoc
    one_mul := freeExtMulLin_one_left
    mul_one := freeExtMulLin_one_right
    left_distrib := fun x y z ↦ map_add (freeExtMulLin B F x) y z
    right_distrib := fun x y z ↦ by
      change (freeExtMulLin B F (x + y)) z = freeExtMulLin B F x z + freeExtMulLin B F y z
      rw [map_add, LinearMap.add_apply]
    zero_mul := fun x ↦ by change (freeExtMulLin B F 0) x = 0; simp
    mul_zero := fun x ↦ map_zero (freeExtMulLin B F x) }

/-- `R`-algebra structure on `ExtCarrier B F`. -/
@[instance_reducible]
def freeExtAlgebra :
    letI := freeExtRing B F
    Algebra R (ExtCarrier B F) :=
  letI := freeExtRing B F
  Algebra.ofModule
    (fun r x y ↦ by change freeExtMulLin B F (r • x) y = r • freeExtMulLin B F x y; simp)
    (fun r x y ↦ by change freeExtMulLin B F x (r • y) = r • freeExtMulLin B F x y; simp)

/-- `freeExtOfS` as an `R`-algebra homomorphism `S.A →ₐ[R] ExtCarrier B F`. -/
def freeExtOfSAlgHom :
    letI := freeExtRing B F
    letI := freeExtAlgebra B F
    S.A →ₐ[R] ExtCarrier B F :=
  letI := freeExtRing B F
  letI := freeExtAlgebra B F
  AlgHom.ofLinearMap (freeExtOfS B F) rfl
    (fun a c ↦ ((freeExtMulLin_ofS a (freeExtOfS B F c)).trans (freeExtMulLeftS_ofS a c)).symm)

end WordsAndAlg

/-! ## Section 4: Grading, differential, and `freeExtDGA` -/

section GradingAndDiff

variable {R : Type} [CommRing R] {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {β : Type}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (B : GradedVertexBasis S n β) (F : FreeExtData S B.idem ι)

/-- Degree-`m` submodule of `ExtCarrier B F`. -/
def freeExtGrading (m : ℤ) : Submodule R (ExtCarrier B F) where
  carrier := { x | ∀ w ∈ x.support, w.2.2.deg = m }
  zero_mem' _ hw := absurd hw (by simp)
  add_mem' {x y} hx hy w hw := by
    classical
    exact (Finset.mem_union.mp (Finsupp.support_add hw)).elim (hx w) (hy w)
  smul_mem' _ _ hx w hw := hx w (Finsupp.support_smul hw)

variable {B F}

lemma freeExtOfWord_mem (w : ExtIdx B F) :
    freeExtOfWord B F w ∈ freeExtGrading B F w.2.2.deg := by
  intro w' hw'
  classical
  rw [freeExtOfWord, Finsupp.mem_support_iff, Finsupp.single_apply] at hw'
  split_ifs at hw' with h
  · rw [← h]
  · exact absurd rfl hw'

lemma freeExtSingle_mem (w : ExtIdx B F) (r : R) :
    Finsupp.single w r ∈ freeExtGrading B F w.2.2.deg := by
  rw [show Finsupp.single w r = r • freeExtOfWord B F w by simp [freeExtOfWord]]
  exact Submodule.smul_mem _ r (freeExtOfWord_mem w)

lemma freeExtOfS_mem {m : ℤ} {a : S.A} (ha : a ∈ S.grading m) :
    freeExtOfS B F a ∈ freeExtGrading B F m := by
  rw [← B.sum_repr_support a, map_sum]
  refine Submodule.sum_mem _ fun b hb ↦ ?_
  rw [map_smul, freeExtOfS_basis]
  have hdeg : B.bDeg b = m := B.repr_mem_grading ha (Finsupp.mem_support_iff.mp hb)
  exact hdeg ▸ Submodule.smul_mem _ _ (freeExtOfWord_mem ⟨B.bLeft b, B.bRight b, .base b⟩)

lemma freeExtConsS_mem {m p : ℤ} {a : S.A} {x : ExtCarrier B F} (i : ι)
    (ha : a ∈ S.grading m) (hx : x ∈ freeExtGrading B F p) :
    freeExtConsS B F i a x ∈ freeExtGrading B F (m + F.K.deg i + p) := by
  rw [← B.sum_repr_support a, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine Submodule.sum_mem _ fun b hb ↦ ?_
  have hbd : B.bDeg b = m := B.repr_mem_grading ha (Finsupp.mem_support_iff.mp hb)
  rw [map_smul, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  have hwd : w.2.2.deg = p := hx w hw
  rw [show Finsupp.single w (x w) = x w • freeExtOfWord B F w by simp [freeExtOfWord],
    map_smul, freeExtConsS_basis_ofWord]
  refine Submodule.smul_mem _ _ ?_
  rcases w with ⟨u, v, rest⟩
  dsimp only [freeExtConsSingle] at hwd ⊢
  split_ifs with hbi hu
  · subst hu
    exact (show B.bDeg b + F.K.deg i + rest.deg = m + F.K.deg i + p by rw [hbd, hwd]) ▸
      freeExtOfWord_mem ⟨B.bLeft b, v, .cons b i hbi rest⟩
  · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

lemma freeExtMulLeftS_mem {m p : ℤ} {a : S.A} {x : ExtCarrier B F}
    (ha : a ∈ S.grading m) (hx : x ∈ freeExtGrading B F p) :
    freeExtMulLeftS B F a x ∈ freeExtGrading B F (m + p) := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  have hwd : w.2.2.deg = p := hx w hw
  rw [show Finsupp.single w (x w) = x w • freeExtOfWord B F w by simp [freeExtOfWord], map_smul]
  refine Submodule.smul_mem _ _ ?_
  rcases w with ⟨u, v, ⟨b⟩ | ⟨b, i, hb, rest⟩⟩
  · rw [freeExtMulLeftS_base]
    exact freeExtOfS_mem (hwd ▸ SetLike.mul_mem_graded ha (B.basis_mem b))
  · rw [freeExtMulLeftS_cons]
    exact (show m + B.bDeg b + F.K.deg i + rest.deg = m + p by
      change B.bDeg b + F.K.deg i + rest.deg = p at hwd; omega) ▸
      freeExtConsS_mem i (SetLike.mul_mem_graded ha (B.basis_mem b))
        (freeExtOfWord_mem ⟨F.vR i, v, rest⟩)

lemma freeExtMulWordLeft_mem {u v : Fin n} (w : ExtWord B F u v) {p : ℤ} {x : ExtCarrier B F}
    (hx : x ∈ freeExtGrading B F p) :
    freeExtMulWordLeft B F w x ∈ freeExtGrading B F (w.deg + p) := by
  induction w with
  | base b => exact freeExtMulLeftS_mem (B.basis_mem b) hx
  | cons b i _ rest ih =>
    exact (show B.bDeg b + F.K.deg i + (rest.deg + p) = B.bDeg b + F.K.deg i + rest.deg + p by
      omega) ▸ freeExtConsS_mem i (B.basis_mem b) ih

lemma freeExtMulLin_mem {m p : ℤ} {x y : ExtCarrier B F}
    (hx : x ∈ freeExtGrading B F m) (hy : y ∈ freeExtGrading B F p) :
    freeExtMulLin B F x y ∈ freeExtGrading B F (m + p) := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • freeExtOfWord B F w by simp [freeExtOfWord],
    map_smul, LinearMap.smul_apply, freeExtMulLin_ofWord]
  exact Submodule.smul_mem _ _ (hx w hw ▸ freeExtMulWordLeft_mem w.2.2 hy)

lemma freeExtOfGen_mem (i : ι) : freeExtOfGen B F i ∈ freeExtGrading B F (F.K.deg i) := by
  have h := freeExtConsS_mem i (B.idem_mem (F.vL i)) (freeExtOfS_mem (F := F) (B.idem_mem (F.vR i)))
  simpa [freeExtOfGen] using h

variable (B F)

/-- Direct-sum decomposition for `freeExtGrading B F`. -/
@[instance_reducible]
def freeExtDecomposition : DirectSum.Decomposition (freeExtGrading B F) where
  decompose' x := x.sum fun w r ↦
    DirectSum.of (fun m : ℤ ↦ freeExtGrading B F m) w.2.2.deg
      ⟨Finsupp.single w r, freeExtSingle_mem w r⟩
  left_inv x := by
    change DirectSum.coeAddMonoidHom (freeExtGrading B F) (Finsupp.sum x _) = x
    rw [Finsupp.sum, map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact Finsupp.sum_single x
  right_inv y := by
    let f : ExtCarrier B F →+ ⨁ m : ℤ, freeExtGrading B F m :=
      { toFun := fun x ↦ x.sum fun w r ↦
          DirectSum.of (fun m : ℤ ↦ freeExtGrading B F m) w.2.2.deg
            ⟨Finsupp.single w r, freeExtSingle_mem w r⟩
        map_zero' := by simp
        map_add' := fun a c ↦ by
          rw [Finsupp.sum_add_index']
          · intro w
            rw [show (⟨Finsupp.single w 0, freeExtSingle_mem w 0⟩ :
                freeExtGrading B F w.2.2.deg) = 0 from Subtype.ext (by simp), map_zero]
          · intro w r₁ r₂
            rw [← map_add]; congr 1; exact Subtype.ext (by simp [Finsupp.single_add]) }
    change f (DirectSum.coeAddMonoidHom (freeExtGrading B F) y) = y
    induction y using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | of m z =>
      rw [DirectSum.coeAddMonoidHom_of]
      change ∑ w ∈ z.1.support, DirectSum.of (fun k : ℤ ↦ freeExtGrading B F k) w.2.2.deg
        ⟨Finsupp.single w (z.1 w), freeExtSingle_mem w (z.1 w)⟩ = _
      have hof : ∀ (k : ℤ) (_ : k = m) (v : ExtCarrier B F)
          (hv1 : v ∈ freeExtGrading B F k) (hv2 : v ∈ freeExtGrading B F m),
          DirectSum.of (fun j : ℤ ↦ freeExtGrading B F j) k ⟨v, hv1⟩ =
          DirectSum.of (fun j : ℤ ↦ freeExtGrading B F j) m ⟨v, hv2⟩ := by
        rintro _ rfl _ _ _; rfl
      rw [← Finset.sum_attach]
      have hterm : ∀ w ∈ z.1.support.attach,
          DirectSum.of (fun k : ℤ ↦ freeExtGrading B F k) w.1.2.2.deg
            ⟨Finsupp.single w.1 (z.1 w.1), freeExtSingle_mem w.1 (z.1 w.1)⟩ =
          DirectSum.of (fun k : ℤ ↦ freeExtGrading B F k) m
            ⟨Finsupp.single w.1 (z.1 w.1), by
              have hmem := freeExtSingle_mem w.1 (z.1 w.1); rwa [z.2 w.1 w.2] at hmem⟩ :=
        fun w _ ↦ hof _ (z.2 w.1 w.2) _ _ _
      rw [Finset.sum_congr rfl hterm, ← map_sum]
      congr 1; apply Subtype.ext
      simp only [Submodule.coe_sum, Finset.sum_attach (f := fun w ↦ Finsupp.single w (z.1 w))]
      exact Finsupp.sum_single z.1

/-- Graded algebra instance on `ExtCarrier B F`. -/
@[instance_reducible]
def freeExtGradedAlgebra :
    letI := freeExtRing B F
    letI := freeExtAlgebra B F
    GradedAlgebra (freeExtGrading B F) :=
  letI := freeExtRing B F
  letI := freeExtAlgebra B F
  letI := freeExtDecomposition B F
  { one_mem := freeExtOfS_mem (SetLike.one_mem_graded S.grading)
    mul_mem := fun _ _ _ _ hx hy ↦ freeExtMulLin_mem hx hy }

attribute [local instance] freeExtRing freeExtAlgebra freeExtDecomposition freeExtGradedAlgebra

/-- Target differential `d(g_i) = ω i + ∑ j, envAct (K.deg j) g_j (K.δ j i)` of generator `g_i`. -/
def freeExtGenBoundary (i : ι) : ExtCarrier B F :=
  freeExtOfS B F (F.ω i) +
    ∑ j, envActAlong S (freeExtOfSAlgHom B F) (F.K.deg j) (freeExtOfGen B F j) (F.K.δ j i)

lemma freeExtOfS_mul (a c : S.A) :
    freeExtOfS B F a * freeExtOfS B F c = freeExtOfS B F (a * c) :=
  (freeExtMulLin_ofS a _).trans (freeExtMulLeftS_ofS a c)

lemma freeExtOfS_mul_eq (a : S.A) (x : ExtCarrier B F) :
    freeExtOfS B F a * x = freeExtMulLeftS B F a x :=
  freeExtMulLin_ofS a x

lemma freeExtOfGen_mul_eq (i : ι) (x : ExtCarrier B F) :
    freeExtOfGen B F i * x = freeExtConsS B F i 1 x :=
  freeExtMulLin_ofGen i x

lemma freeExtConsS_eq_mul (i : ι) (a : S.A) (x : ExtCarrier B F) :
    freeExtConsS B F i a x = freeExtOfS B F a * freeExtOfGen B F i * x := by
  rw [mul_assoc, freeExtOfGen_mul_eq, freeExtOfS_mul_eq, freeExtMulLeftS_consS, mul_one]

lemma freeExtOfGen_left (i : ι) :
    freeExtOfS B F (B.idem (F.vL i)) * freeExtOfGen B F i = freeExtOfGen B F i := by
  rw [freeExtOfS_mul_eq, freeExtOfGen, freeExtMulLeftS_consS, B.idem_self]

lemma freeExtOfGen_right (i : ι) :
    freeExtOfGen B F i * freeExtOfS B F (B.idem (F.vR i)) = freeExtOfGen B F i := by
  rw [freeExtOfGen_mul_eq, freeExtOfGen, ← freeExtConsS_idem_left i 1, one_mul]

lemma freeExtGenBoundary_left_right (i : ι) :
    freeExtOfS B F (B.idem (F.vL i)) * freeExtGenBoundary B F i *
      freeExtOfS B F (B.idem (F.vR i)) = freeExtGenBoundary B F i := by
  simp only [freeExtGenBoundary, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
    freeExtOfS_mul, F.ω_left, F.ω_right]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := envActAlong_mul_pt_zero S (freeExtOfSAlgHom B F) (F.K.deg j) (freeExtOfGen B F j)
    (B.idem_mem (F.vL i)) (B.idem_mem (F.vR i)) (F.K.δ j i)
  rw [← F.f_eq i, F.K.δ_right j i] at h
  exact h.symm

lemma freeExtGenBoundary_left (i : ι) :
    freeExtOfS B F (B.idem (F.vL i)) * freeExtGenBoundary B F i = freeExtGenBoundary B F i := by
  conv_lhs => rw [← freeExtGenBoundary_left_right B F i]
  rw [← mul_assoc, ← mul_assoc, freeExtOfS_mul, B.idem_self, freeExtGenBoundary_left_right]

lemma freeExtGenBoundary_right (i : ι) :
    freeExtGenBoundary B F i * freeExtOfS B F (B.idem (F.vR i)) = freeExtGenBoundary B F i := by
  conv_lhs => rw [← freeExtGenBoundary_left_right B F i]
  rw [mul_assoc, freeExtOfS_mul, B.idem_self, freeExtGenBoundary_left_right]

lemma freeExtGenBoundary_mem (i : ι) :
    freeExtGenBoundary B F i ∈ freeExtGrading B F (F.K.deg i + 1) := by
  refine add_mem (freeExtOfS_mem (F.ω_mem i)) (Submodule.sum_mem _ fun j _ ↦ ?_)
  have hm := envActAlong_mem S (gr := freeExtGrading B F) (freeExtOfSAlgHom B F)
    (fun _ _ ha ↦ freeExtOfS_mem ha) (freeExtOfGen_mem j) (F.K.δ_mem j i)
  exact (show F.K.deg j + (F.K.deg i - F.K.deg j + 1) = F.K.deg i + 1 by ring) ▸ hm

/-- Differential on a composable alternating word, defined recursively via the Leibniz rule. -/
def freeExtDWord : ∀ {u v : Fin n}, ExtWord B F u v → ExtCarrier B F
  | _, _, .base b => freeExtOfS B F (S.d (B.basis b))
  | _, v, .cons b i _ rest =>
    freeExtConsS B F i (S.d (B.basis b)) (freeExtOfWord B F ⟨F.vR i, v, rest⟩)
    + ((B.bDeg b).negOnePow : ℤ) •
        freeExtMulLin B F (freeExtMulLeftS B F (B.basis b) (freeExtGenBoundary B F i))
          (freeExtOfWord B F ⟨F.vR i, v, rest⟩)
    + ((B.bDeg b + F.K.deg i).negOnePow : ℤ) •
        freeExtConsS B F i (B.basis b) (freeExtDWord rest)

/-- The `R`-linear differential on `ExtCarrier B F`. -/
def freeExtD : ExtCarrier B F →ₗ[R] ExtCarrier B F :=
  freeExtLiftWord B F fun w ↦ freeExtDWord B F w.2.2

lemma freeExtD_ofWord (w : ExtIdx B F) :
    freeExtD B F (freeExtOfWord B F w) = freeExtDWord B F w.2.2 :=
  freeExtLiftWord_ofWord B F _ w

lemma freeExtD_ofS (a : S.A) :
    freeExtD B F (freeExtOfS B F a) = freeExtOfS B F (S.d a) := by
  refine B.linear_ext
    (f := (freeExtD B F).comp (freeExtOfS B F))
    (g := (freeExtOfS B F).comp S.d) (fun b ↦ ?_) a
  simp [freeExtOfS_basis, freeExtD_ofWord, freeExtDWord]

lemma freeExtMulLin_support_leftV {u : Fin n} {x : ExtCarrier B F}
    (hx : ∀ w ∈ x.support, w.1 = u) (y : ExtCarrier B F) :
    ∀ z ∈ (freeExtMulLin B F x y).support, z.1 = u := by
  intro z hz
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, LinearMap.coe_sum, Finset.sum_apply,
    Finsupp.mem_support_iff, GradedVertexBasis.finsupp_sum_apply] at hz
  obtain ⟨w, hw, hwz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  rw [show Finsupp.single w (x w) = x w • freeExtOfWord B F w by simp [freeExtOfWord],
    map_smul, LinearMap.smul_apply, freeExtMulLin_ofWord, Finsupp.smul_apply] at hwz
  have hsup : z ∈ (freeExtMulWordLeft B F w.2.2 y).support :=
    Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul (by simpa using hwz))
  rw [freeExtMulWordLeft_support_leftV w.2.2 y z hsup]
  exact hx w hw

lemma freeExtDWord_support_leftV {u v : Fin n} (w : ExtWord B F u v) :
    ∀ z ∈ (freeExtDWord B F w).support, z.1 = u := by
  cases w with
  | base b =>
    intro z hz
    classical
    dsimp only [freeExtDWord] at hz
    rw [← B.sum_repr_support (S.d (B.basis b)), map_sum, Finsupp.mem_support_iff,
      GradedVertexBasis.finsupp_sum_apply] at hz
    obtain ⟨c, hc, hcz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    rw [map_smul, freeExtOfS_basis, freeExtOfWord, Finsupp.smul_apply, Finsupp.single_apply] at hcz
    split_ifs at hcz with hEq
    · subst hEq; exact (B.repr_d_basis_ne_zero (Finsupp.mem_support_iff.mp hc)).1
    · simp at hcz
  | cons b i _ rest =>
    intro z hz
    classical
    dsimp only [freeExtDWord] at hz
    rcases Finset.mem_union.mp (Finsupp.support_add hz) with hz1 | hz2
    · rcases Finset.mem_union.mp (Finsupp.support_add hz1) with ha | hb
      · rw [← B.sum_repr_support (S.d (B.basis b)), map_sum, LinearMap.coe_sum, Finset.sum_apply,
          Finsupp.mem_support_iff, GradedVertexBasis.finsupp_sum_apply] at ha
        obtain ⟨c, hc, hcz⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
        rw [map_smul, LinearMap.smul_apply, Finsupp.smul_apply] at hcz
        have hsup := Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul (by simpa using hcz))
        rw [freeExtConsS_support_leftV i c _ z hsup]
        exact (B.repr_d_basis_ne_zero (Finsupp.mem_support_iff.mp hc)).1
      · exact freeExtMulLin_support_leftV B F (freeExtMulLeftS_support_leftV b _) _ z
          (Finsupp.support_smul hb)
    · exact freeExtConsS_support_leftV i b _ z (Finsupp.support_smul hz2)

lemma freeExtD_mem_word {u v : Fin n} (w : ExtWord B F u v) :
    freeExtDWord B F w ∈ freeExtGrading B F (w.deg + 1) := by
  induction w with
  | base b => exact freeExtOfS_mem (S.d_mem _ _ (B.basis_mem b))
  | cons b i _ rest ih =>
    dsimp only [freeExtDWord, ExtWord.deg]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact (show B.bDeg b + 1 + F.K.deg i + rest.deg =
        B.bDeg b + F.K.deg i + rest.deg + 1 by ring) ▸
        freeExtConsS_mem i (S.d_mem _ _ (B.basis_mem b)) (freeExtOfWord_mem ⟨F.vR i, _, rest⟩)
    · refine Submodule.smul_of_tower_mem _ _ ?_
      have hm := freeExtMulLin_mem
        (freeExtMulLeftS_mem (B.basis_mem b) (freeExtGenBoundary_mem B F i))
        (freeExtOfWord_mem ⟨F.vR i, _, rest⟩)
      exact (show B.bDeg b + (F.K.deg i + 1) + rest.deg =
        B.bDeg b + F.K.deg i + rest.deg + 1 by ring) ▸ hm
    · refine Submodule.smul_of_tower_mem _ _ ?_
      exact (show B.bDeg b + F.K.deg i + (rest.deg + 1) =
        B.bDeg b + F.K.deg i + rest.deg + 1 by ring) ▸
        freeExtConsS_mem i (B.basis_mem b) ih

lemma freeExtD_mem (m : ℤ) (x : ExtCarrier B F) (hx : x ∈ freeExtGrading B F m) :
    freeExtD B F x ∈ freeExtGrading B F (m + 1) := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • freeExtOfWord B F w by simp [freeExtOfWord],
    map_smul, freeExtD_ofWord]
  exact Submodule.smul_mem _ _ (hx w hw ▸ freeExtD_mem_word B F w.2.2)

lemma freeExtD_consS {m : ℤ} {a : S.A} (ha : a ∈ S.grading m) (i : ι) (x : ExtCarrier B F) :
    freeExtD B F (freeExtConsS B F i a x) =
      freeExtConsS B F i (S.d a) x
      + (m.negOnePow : ℤ) • (freeExtOfS B F a * freeExtGenBoundary B F i * x)
      + ((m + F.K.deg i).negOnePow : ℤ) • freeExtConsS B F i a (freeExtD B F x) := by
  rw [← B.sum_repr_support a]
  simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, Finset.sum_mul, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hbd : B.bDeg b = m := B.repr_mem_grading ha (Finsupp.mem_support_iff.mp hb)
  simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, ← smul_comm (B.basis.repr a b),
    ← smul_add]
  congr 1
  rw [← Finsupp.sum_single x, Finsupp.sum]
  simp only [map_sum, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [show Finsupp.single w (x w) = x w • freeExtOfWord B F w by simp [freeExtOfWord]]
  simp only [map_smul, mul_smul_comm, ← smul_comm (x w), ← smul_add]
  congr 1
  rcases w with ⟨u, v, rest⟩
  rw [freeExtConsS_basis_ofWord, ← hbd]
  dsimp only [freeExtConsSingle]
  split_ifs with hbi hu
  · subst hu
    rw [freeExtD_ofWord, freeExtD_ofWord]
    change freeExtDWord B F (.cons b i hbi rest) = _
    simp only [freeExtDWord, freeExtOfS_mul_eq]
    rfl
  · rw [map_zero]
    have t1 : freeExtConsS B F i (S.d (B.basis b)) (freeExtOfWord B F ⟨u, v, rest⟩) = 0 :=
      freeExtConsS_ofWord_eq_zero_of_ne _ hu
    have t2 : freeExtOfS B F (B.basis b) * freeExtGenBoundary B F i *
        freeExtOfWord B F ⟨u, v, rest⟩ = 0 := by
      rw [← freeExtGenBoundary_right B F i, mul_assoc (freeExtOfS B F (B.basis b)),
        mul_assoc (freeExtGenBoundary B F i), freeExtOfS_mul_eq B F (B.idem (F.vR i)),
        freeExtMulLeftS_idem_ofWord, ite_eq_right (Ne.symm hu), mul_zero, mul_zero]
    have t3 : freeExtConsS B F i (B.basis b) (freeExtD B F (freeExtOfWord B F ⟨u, v, rest⟩)) = 0 := by
      rw [freeExtD_ofWord, ← Finsupp.sum_single (freeExtDWord B F rest), Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      rw [show Finsupp.single z (freeExtDWord B F rest z) =
          freeExtDWord B F rest z • freeExtOfWord B F z by simp [freeExtOfWord],
        map_smul, freeExtConsS_ofWord_eq_zero_of_ne _
          (by rw [freeExtDWord_support_leftV B F rest z hz]; exact hu), smul_zero]
    simp [t1, t2, t3]
  · rw [map_zero]
    have t1 : freeExtConsS B F i (S.d (B.basis b)) (freeExtOfWord B F ⟨u, v, rest⟩) = 0 := by
      rw [← B.sum_repr_support (S.d (B.basis b)), map_sum, LinearMap.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      rw [map_smul, LinearMap.smul_apply, freeExtConsS_basis_eq_zero_of_ne
        (by rw [(B.repr_d_basis_ne_zero (Finsupp.mem_support_iff.mp hc)).2.1]; exact hbi),
        smul_zero]
    have t2 : freeExtOfS B F (B.basis b) * freeExtGenBoundary B F i *
        freeExtOfWord B F ⟨u, v, rest⟩ = 0 := by
      rw [← freeExtGenBoundary_left B F i, ← mul_assoc (freeExtOfS B F (B.basis b)),
        freeExtOfS_mul, B.basis_mul_idem, ite_eq_right hbi, map_zero, zero_mul, zero_mul]
    have t3 : freeExtConsS B F i (B.basis b) (freeExtD B F (freeExtOfWord B F ⟨u, v, rest⟩)) = 0 :=
      freeExtConsS_basis_eq_zero_of_ne hbi _
    simp [t1, t2, t3]

lemma freeExtD_ofGen (i : ι) : freeExtD B F (freeExtOfGen B F i) = freeExtGenBoundary B F i := by
  rw [freeExtOfGen, freeExtD_consS B F (B.idem_mem (F.vL i)), freeExtD_ofS, B.idem_d, B.idem_d,
    map_zero, LinearMap.zero_apply, zero_add, map_zero, map_zero, smul_zero, add_zero,
    Int.negOnePow_zero, Units.val_one, one_zsmul, freeExtGenBoundary_left, freeExtGenBoundary_right]

lemma freeExtD_ofS_mul {m : ℤ} {a : S.A} (ha : a ∈ S.grading m) (x : ExtCarrier B F) :
    freeExtD B F (freeExtOfS B F a * x) =
      freeExtOfS B F (S.d a) * x + (m.negOnePow : ℤ) • (freeExtOfS B F a * freeExtD B F x) := by
  rw [← B.sum_repr_support a]
  simp only [map_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hbd : B.bDeg b = m := B.repr_mem_grading ha (Finsupp.mem_support_iff.mp hb)
  simp only [map_smul, smul_mul_assoc, ← smul_comm (B.basis.repr a b), ← smul_add]
  congr 1
  rw [← hbd]
  refine freeExtCarrier_induction x (by simp)
    (fun _ _ h1 h2 ↦ by simp only [mul_add, map_add, smul_add, h1, h2]; abel)
    (fun r _ h ↦ by simp only [mul_smul_comm, map_smul, ← smul_comm r, ← smul_add, h]) fun w ↦ ?_
  rcases w with ⟨u, v, ⟨c⟩ | ⟨c, i, hc, rest⟩⟩
  · rw [← freeExtOfS_basis (F := F) c, freeExtOfS_mul, freeExtD_ofS, freeExtD_ofS,
      freeExtOfS_mul, freeExtOfS_mul, S.leibniz _ _ _ _ (B.basis_mem b) (B.basis_mem c),
      map_add, map_zsmul]
  · rw [freeExtOfWord_cons_eq c i hc rest, freeExtOfS_mul_eq, freeExtMulLeftS_consS,
      freeExtD_consS B F (SetLike.mul_mem_graded (B.basis_mem b) (B.basis_mem c)),
      freeExtD_consS B F (B.basis_mem c),
      S.leibniz _ _ _ _ (B.basis_mem b) (B.basis_mem c)]
    simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, freeExtConsS_eq_mul,
      ← freeExtOfS_mul, mul_add, mul_smul_comm, smul_add, smul_smul, ← Units.val_mul,
      ← Int.negOnePow_add, mul_assoc, add_assoc]

lemma freeExtD_leibniz (m p : ℤ) (x y : ExtCarrier B F)
    (hx : x ∈ freeExtGrading B F m) (_ : y ∈ freeExtGrading B F p) :
    freeExtD B F (x * y) =
      freeExtD B F x * y + (m.negOnePow : ℤ) • (x * freeExtD B F y) := by
  rw [← Finsupp.sum_single x, Finsupp.sum]
  simp only [Finset.sum_mul, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hwd : w.2.2.deg = m := hx w hw
  rw [show Finsupp.single w (x w) = x w • freeExtOfWord B F w by simp [freeExtOfWord]]
  simp only [smul_mul_assoc, map_smul, ← smul_comm (x w), ← smul_add]
  congr 1
  rw [← hwd]
  clear hw hwd
  rcases w with ⟨u, v, w⟩
  induction w with
  | base b =>
    rw [← freeExtOfS_basis (F := F) b, freeExtD_ofS]
    exact freeExtD_ofS_mul B F (B.basis_mem b) y
  | cons b i hb rest ih =>
    rw [freeExtOfWord_cons_eq b i hb rest]
    have hmul : freeExtConsS B F i (B.basis b) (freeExtOfWord B F ⟨F.vR i, _, rest⟩) * y =
        freeExtConsS B F i (B.basis b) (freeExtOfWord B F ⟨F.vR i, _, rest⟩ * y) :=
      freeExtMulLin_consS i _ _ y
    rw [hmul, freeExtD_consS B F (B.basis_mem b), freeExtD_consS B F (B.basis_mem b), ih]
    simp only [freeExtConsS_eq_mul, ExtWord.deg, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add, mul_assoc, add_assoc]

lemma freeExtD_genBoundary (i : ι) : freeExtD B F (freeExtGenBoundary B F i) = 0 := by
  have hd_env : ∀ (d : ℤ) (w : ExtCarrier B F), w ∈ freeExtGrading B F d → ∀ u : (Env.E S).A,
      freeExtD B F (envActAlong S (freeExtOfSAlgHom B F) d w u) =
        envActAlong S (freeExtOfSAlgHom B F) (d + 1) (freeExtD B F w) u +
          (d.negOnePow : ℤ) • envActAlong S (freeExtOfSAlgHom B F) d w ((Env.E S).d u) :=
    fun d w hw u ↦ envActAlong_d_gen S (gr := freeExtGrading B F) (freeExtOfSAlgHom B F)
      (fun _ _ ha ↦ freeExtOfS_mem ha) (freeExtD B F) (freeExtD_ofS B F)
      (freeExtD_leibniz B F) hw u
  rw [freeExtGenBoundary, map_add, map_sum, freeExtD_ofS]
  have hterm : ∀ j : ι,
      freeExtD B F (envActAlong S (freeExtOfSAlgHom B F) (F.K.deg j) (freeExtOfGen B F j)
          (F.K.δ j i)) =
        freeExtOfS B F (envAct S (F.K.deg j + 1) (F.ω j) (F.K.δ j i)) +
          ∑ l, envActAlong S (freeExtOfSAlgHom B F) (F.K.deg l) (freeExtOfGen B F l)
            (F.K.δ l j * F.K.δ j i) +
          envActAlong S (freeExtOfSAlgHom B F) (F.K.deg j) (freeExtOfGen B F j)
            (((F.K.deg j).negOnePow : ℤ) • (Env.E S).d (F.K.δ j i)) := fun j ↦ by
    rw [hd_env _ _ (freeExtOfGen_mem j), freeExtD_ofGen, freeExtGenBoundary,
      envActAlong_add_w, envActAlong_sum_w, ← map_zsmul]
    congr 1
    congr 1
    · change envActAlong S ((freeExtOfSAlgHom B F).comp (AlgHom.id R S.A)) (F.K.deg j + 1)
          (freeExtOfSAlgHom B F (F.ω j)) (F.K.δ j i) = _
      rw [← envActAlong_comp_algHom]; rfl
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [envActAlong_mul S (freeExtOfSAlgHom B F) (F.K.deg l) (freeExtOfGen B F l)
        (F.K.δ_mem l j) (F.K.δ j i),
        show F.K.deg l + (F.K.deg j - F.K.deg l + 1) = F.K.deg j + 1 by ring]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j l ↦ envActAlong S (freeExtOfSAlgHom B F) (F.K.deg l) (freeExtOfGen B F l)
      (F.K.δ l j * F.K.δ j i))]
  have hmc : ∀ l : ι,
      ∑ j, envActAlong S (freeExtOfSAlgHom B F) (F.K.deg l) (freeExtOfGen B F l)
          (F.K.δ l j * F.K.δ j i) +
        envActAlong S (freeExtOfSAlgHom B F) (F.K.deg l) (freeExtOfGen B F l)
          (((F.K.deg l).negOnePow : ℤ) • (Env.E S).d (F.K.δ l i)) = 0 := fun l ↦ by
    rw [← map_sum, ← map_add, F.K.mc l i, map_zero]
  have hmc_sum : (∑ l, ∑ j, envActAlong S (freeExtOfSAlgHom B F) (F.K.deg l) (freeExtOfGen B F l)
      (F.K.δ l j * F.K.δ j i)) +
      ∑ l, envActAlong S (freeExtOfSAlgHom B F) (F.K.deg l) (freeExtOfGen B F l)
        (((F.K.deg l).negOnePow : ℤ) • (Env.E S).d (F.K.δ l i)) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun l _ ↦ hmc l
  have hω : freeExtOfS B F (S.d (F.ω i)) +
      ∑ j, freeExtOfS B F (envAct S (F.K.deg j + 1) (F.ω j) (F.K.δ j i)) = 0 := by
    rw [← map_sum, ← map_add, F.ω_d i, map_zero]
  calc freeExtOfS B F (S.d (F.ω i)) +
        ((∑ j, freeExtOfS B F (envAct S (F.K.deg j + 1) (F.ω j) (F.K.δ j i))) +
          (∑ l, ∑ j, envActAlong S (freeExtOfSAlgHom B F) (F.K.deg l) (freeExtOfGen B F l)
            (F.K.δ l j * F.K.δ j i)) +
          ∑ j, envActAlong S (freeExtOfSAlgHom B F) (F.K.deg j) (freeExtOfGen B F j)
            (((F.K.deg j).negOnePow : ℤ) • (Env.E S).d (F.K.δ j i)))
      = (freeExtOfS B F (S.d (F.ω i)) +
          ∑ j, freeExtOfS B F (envAct S (F.K.deg j + 1) (F.ω j) (F.K.δ j i))) +
        ((∑ l, ∑ j, envActAlong S (freeExtOfSAlgHom B F) (F.K.deg l) (freeExtOfGen B F l)
            (F.K.δ l j * F.K.δ j i)) +
          ∑ l, envActAlong S (freeExtOfSAlgHom B F) (F.K.deg l) (freeExtOfGen B F l)
            (((F.K.deg l).negOnePow : ℤ) • (Env.E S).d (F.K.δ l i))) := by abel
    _ = 0 := by rw [hω, hmc_sum, add_zero]

lemma freeExtD_comp_d : (freeExtD B F).comp (freeExtD B F) = 0 := by
  refine freeExtCarrier_ext fun w ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  rcases w with ⟨u, v, w⟩
  induction w with
  | base b =>
    have hdd : S.d (S.d (B.basis b)) = 0 := LinearMap.congr_fun S.d_comp_d (B.basis b)
    rw [← freeExtOfS_basis (F := F) b, freeExtD_ofS, freeExtD_ofS, hdd, map_zero]
  | cons b i hb rest ih =>
    have hddb : S.d (S.d (B.basis b)) = 0 := LinearMap.congr_fun S.d_comp_d (B.basis b)
    rw [freeExtOfWord_cons_eq b i hb rest, freeExtD_consS B F (B.basis_mem b),
      map_add, map_add, map_zsmul, map_zsmul,
      freeExtD_consS B F (S.d_mem _ _ (B.basis_mem b)),
      freeExtD_consS B F (B.basis_mem b),
      freeExtD_leibniz B F _ _ (freeExtOfS B F (B.basis b) * freeExtGenBoundary B F i)
        (freeExtOfWord B F ⟨F.vR i, _, rest⟩)
        (freeExtMulLin_mem (freeExtOfS_mem (B.basis_mem b)) (freeExtGenBoundary_mem B F i))
        (freeExtOfWord_mem ⟨F.vR i, _, rest⟩),
      freeExtD_ofS_mul B F (B.basis_mem b) (freeExtGenBoundary B F i),
      freeExtD_genBoundary B F i, mul_zero, smul_zero, add_zero, hddb, ih,
      map_zero, LinearMap.zero_apply, zero_add, map_zero, smul_zero, add_zero,
      smul_add, smul_add, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
      ← Int.negOnePow_add, ← Int.negOnePow_add,
      show B.bDeg b + 1 + F.K.deg i = B.bDeg b + F.K.deg i + 1 by ring,
      Int.negOnePow_succ, Units.val_neg, neg_smul,
      show B.bDeg b + (B.bDeg b + (F.K.deg i + 1)) = (B.bDeg b + F.K.deg i + B.bDeg b) + 1 by ring,
      Int.negOnePow_succ, Units.val_neg, neg_smul]
    abel_nf
    rw [show ∀ a b : ℤ, (a + (b + 1)).negOnePow = -((a + b).negOnePow) from fun a b ↦ by
        rw [← add_assoc, Int.negOnePow_succ],
      Units.val_neg, neg_smul, neg_add_cancel]

/-- **The quotient-free twisted free tensor-algebra extension `T_S(K)`.** -/
def freeExtDGA : DifferentialGradedAlgebra.{0, 0} R where
  A := ExtCarrier B F
  ring := freeExtRing B F
  isAlg := freeExtAlgebra B F
  grading := freeExtGrading B F
  gradedAlg := freeExtGradedAlgebra B F
  d := freeExtD B F
  d_comp_d := freeExtD_comp_d B F
  d_mem := freeExtD_mem B F
  leibniz := freeExtD_leibniz B F

end GradingAndDiff

/-! ## Section 5: Public API, basis, universal property, and square-zero map -/

section APIAndUniversal

variable {R : Type} [CommRing R] {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {β : Type}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (B : GradedVertexBasis S n β) (F : FreeExtData S B.idem ι)

/-- The canonical strict DG algebra inclusion `S → freeExtDGA B F`. -/
def freeExtIncl : S.Hom (freeExtDGA B F) where
  toAlgebraHom := freeExtOfSAlgHom B F
  map_grading _ _ ha := freeExtOfS_mem ha
  map_d a := (freeExtD_ofS B F a).symm

/-- The generator `g_i` in `(freeExtDGA B F).A`. -/
def freeExtGen (i : ι) : (freeExtDGA B F).A := freeExtOfGen B F i

lemma freeExtGen_mem (i : ι) : freeExtGen B F i ∈ (freeExtDGA B F).grading (F.K.deg i) :=
  freeExtOfGen_mem i

lemma freeExtGen_left (i : ι) :
    (freeExtIncl B F).toAlgebraHom (B.idem (F.vL i)) * freeExtGen B F i = freeExtGen B F i :=
  freeExtOfGen_left B F i

lemma freeExtGen_right (i : ι) :
    freeExtGen B F i * (freeExtIncl B F).toAlgebraHom (B.idem (F.vR i)) = freeExtGen B F i :=
  freeExtOfGen_right B F i

lemma freeExtGen_d (i : ι) :
    (freeExtDGA B F).d (freeExtGen B F i) =
      (freeExtIncl B F).toAlgebraHom (F.ω i) +
        ∑ j, envAct (freeExtDGA B F) (F.K.deg j) (freeExtGen B F j)
          ((envMap (freeExtIncl B F)).toAlgebraHom (F.K.δ j i)) := by
  refine (freeExtD_ofGen B F i).trans ?_
  change (freeExtIncl B F).toAlgebraHom (F.ω i) +
      ∑ j, envActAlong S (freeExtIncl B F).toAlgebraHom (F.K.deg j) (freeExtGen B F j)
        (F.K.δ j i) = _
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact envActAlong_eq_envAct_envMap (freeExtIncl B F) _ _ _

/-- The canonical homogeneous vertex-cut `R`-basis of `freeExtDGA B F`, indexed by `ExtIdx B F`. -/
def freeExtBasis : GradedVertexBasis (freeExtDGA B F) n (ExtIdx B F) where
  idem v := (freeExtIncl B F).toAlgebraHom (B.idem v)
  idem_mem v := (freeExtIncl B F).map_grading 0 _ (B.idem_mem v)
  idem_mul u v := by
    rw [← map_mul, B.idem_mul]
    split_ifs <;> simp
  idem_d v := by rw [← (freeExtIncl B F).map_d, B.idem_d, map_zero]
  idem_sum := by rw [← map_sum, B.idem_sum, map_one]
  basis := Finsupp.basisSingleOne
  bDeg w := w.2.2.deg
  bLeft w := w.1
  bRight w := w.2.1
  basis_mem w := freeExtOfWord_mem w
  basis_left w := by
    change freeExtMulLin B F (freeExtOfS B F (B.idem w.1)) (freeExtOfWord B F w) =
      freeExtOfWord B F w
    rw [freeExtMulLin_ofS, freeExtMulLeftS_idem_ofWord, ite_eq_left rfl]
  basis_right w := by
    rcases w with ⟨u, v, w⟩
    change freeExtMulLin B F (freeExtOfWord B F ⟨u, v, w⟩) (freeExtOfS B F (B.idem v)) =
      freeExtOfWord B F ⟨u, v, w⟩
    induction w with
    | base b =>
      rw [← freeExtOfS_basis (F := F) b, freeExtMulLin_ofS, freeExtMulLeftS_ofS, B.basis_right]
    | cons b i hb rest ih =>
      rw [freeExtOfWord_cons_eq b i hb rest, freeExtMulLin_consS, ih]

variable {B F}

/-- Word-level evaluation for the universal property of `freeExtDGA B F`. -/
def freeExtEvalWord {E : Type} [Ring E] [Algebra R E] (φ : S.A →ₐ[R] E) (κ : ι → E) :
    ∀ {u v : Fin n}, ExtWord B F u v → E
  | _, _, .base b => φ (B.basis b)
  | _, _, .cons b i _ rest => φ (B.basis b) * κ i * freeExtEvalWord φ κ rest

lemma freeExtEvalWord_left {E : Type} [Ring E] [Algebra R E] (φ : S.A →ₐ[R] E) (κ : ι → E)
    {u v : Fin n} (w : ExtWord B F u v) :
    φ (B.idem u) * freeExtEvalWord φ κ w = freeExtEvalWord φ κ w := by
  cases w with
  | base b => rw [freeExtEvalWord, ← map_mul, B.basis_left]
  | cons b i _ rest => rw [freeExtEvalWord, ← mul_assoc, ← mul_assoc, ← map_mul, B.basis_left]

/-- Linear extension of `freeExtEvalWord` to `ExtCarrier B F`. -/
def freeExtEvalLin {E : Type} [Ring E] [Algebra R E] (φ : S.A →ₐ[R] E) (κ : ι → E) :
    ExtCarrier B F →ₗ[R] E :=
  freeExtLiftWord B F fun w ↦ freeExtEvalWord φ κ w.2.2

lemma freeExtEvalLin_ofS {E : Type} [Ring E] [Algebra R E] (φ : S.A →ₐ[R] E) (κ : ι → E)
    (a : S.A) : freeExtEvalLin φ κ (freeExtOfS B F a) = φ a := by
  refine B.linear_ext
    (f := (freeExtEvalLin φ κ).comp (freeExtOfS B F)) (g := φ.toLinearMap) (fun b ↦ ?_) a
  simp [freeExtEvalLin, freeExtOfS_basis, freeExtLiftWord_ofWord, freeExtEvalWord]

lemma freeExtEvalLin_consS {E : Type} [Ring E] [Algebra R E] (φ : S.A →ₐ[R] E) (κ : ι → E)
    (hκ_l : ∀ i, φ (B.idem (F.vL i)) * κ i = κ i)
    (hκ_r : ∀ i, κ i * φ (B.idem (F.vR i)) = κ i)
    (i : ι) (a : S.A) (x : ExtCarrier B F) :
    freeExtEvalLin φ κ (freeExtConsS B F i a x) = φ a * κ i * freeExtEvalLin φ κ x := by
  refine freeExtCarrier_induction x (by simp)
    (fun _ _ h1 h2 ↦ by simp only [map_add, mul_add, h1, h2])
    (fun r _ h ↦ by simp only [map_smul, mul_smul_comm, h]) fun w ↦ ?_
  rcases w with ⟨u, v, rest⟩
  refine B.linear_ext
    (f := (freeExtEvalLin φ κ).comp ((freeExtConsS B F i).flip (freeExtOfWord B F ⟨u, v, rest⟩)))
    (g := ((LinearMap.mulRight R (freeExtEvalLin φ κ (freeExtOfWord B F ⟨u, v, rest⟩))).comp
      (LinearMap.mulRight R (κ i))).comp φ.toLinearMap) (fun b ↦ ?_) a
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply, freeExtConsS_basis_ofWord, freeExtConsSingle]
  split_ifs with hb hu
  · subst hu
    simp [freeExtEvalLin, freeExtLiftWord_ofWord, freeExtEvalWord]
  · rw [map_zero]
    simp only [freeExtEvalLin, freeExtLiftWord_ofWord]
    rw [← hκ_r i, ← freeExtEvalWord_left φ κ rest, mul_assoc (φ (B.basis b)),
      mul_assoc (κ i), ← mul_assoc (φ (B.idem (F.vR i))), ← map_mul,
      B.idem_ne_mul (Ne.symm hu), map_zero, zero_mul, mul_zero, mul_zero]
  · rw [map_zero]
    rw [← hκ_l i, ← mul_assoc (φ (B.basis b)), ← map_mul, B.basis_mul_idem, ite_eq_right hb,
      map_zero, zero_mul, zero_mul]

/-- Algebra-level universal property of `freeExtDGA B F`. -/
def freeExtLiftAlgHom {E : Type} [Ring E] [Algebra R E] (φ : S.A →ₐ[R] E) (κ : ι → E)
    (hκ_l : ∀ i, φ (B.idem (F.vL i)) * κ i = κ i)
    (hκ_r : ∀ i, κ i * φ (B.idem (F.vR i)) = κ i) :
    (freeExtDGA B F).A →ₐ[R] E :=
  AlgHom.ofLinearMap (freeExtEvalLin φ κ)
    ((freeExtEvalLin_ofS φ κ 1).trans φ.map_one)
    fun (x y : ExtCarrier B F) ↦ by
      change freeExtEvalLin φ κ (freeExtMulLin B F x y) =
        freeExtEvalLin φ κ x * freeExtEvalLin φ κ y
      refine freeExtCarrier_induction x (by simp)
        (fun _ _ h1 h2 ↦ by simp only [map_add, LinearMap.add_apply, add_mul, h1, h2])
        (fun r _ h ↦ by simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, h]) fun w ↦ ?_
      rcases w with ⟨u, v, w⟩
      induction w with
      | base b =>
        rw [← freeExtOfS_basis (F := F) b, freeExtMulLin_ofS, freeExtEvalLin_ofS]
        refine freeExtCarrier_induction y (by simp)
          (fun _ _ h1 h2 ↦ by simp only [map_add, mul_add, h1, h2])
          (fun r _ h ↦ by simp only [map_smul, mul_smul_comm, h]) fun w' ↦ ?_
        rcases w' with ⟨u', v', ⟨c⟩ | ⟨c, i, hc, rest⟩⟩
        · rw [← freeExtOfS_basis (F := F) c, freeExtMulLeftS_ofS, freeExtEvalLin_ofS,
            freeExtEvalLin_ofS, map_mul]
        · rw [freeExtOfWord_cons_eq c i hc rest, freeExtMulLeftS_consS,
            freeExtEvalLin_consS φ κ hκ_l hκ_r, freeExtEvalLin_consS φ κ hκ_l hκ_r]
          simp only [map_mul, mul_assoc]
      | cons b i hb rest ih =>
        rw [freeExtOfWord_cons_eq b i hb rest, freeExtMulLin_consS,
          freeExtEvalLin_consS φ κ hκ_l hκ_r, freeExtEvalLin_consS φ κ hκ_l hκ_r, ih]
        simp only [mul_assoc]

lemma freeExtLiftAlgHom_incl {E : Type} [Ring E] [Algebra R E] (φ : S.A →ₐ[R] E) (κ : ι → E)
    (hκ_l : ∀ i, φ (B.idem (F.vL i)) * κ i = κ i)
    (hκ_r : ∀ i, κ i * φ (B.idem (F.vR i)) = κ i) (a : S.A) :
    freeExtLiftAlgHom φ κ hκ_l hκ_r ((freeExtIncl B F).toAlgebraHom a) = φ a :=
  freeExtEvalLin_ofS φ κ a

lemma freeExtLiftAlgHom_gen {E : Type} [Ring E] [Algebra R E] (φ : S.A →ₐ[R] E) (κ : ι → E)
    (hκ_l : ∀ i, φ (B.idem (F.vL i)) * κ i = κ i)
    (hκ_r : ∀ i, κ i * φ (B.idem (F.vR i)) = κ i) (i : ι) :
    freeExtLiftAlgHom φ κ hκ_l hκ_r (freeExtGen B F i) = κ i := by
  change freeExtEvalLin φ κ (freeExtOfGen B F i) = κ i
  rw [freeExtOfGen, freeExtEvalLin_consS φ κ hκ_l hκ_r, freeExtEvalLin_ofS, hκ_l, hκ_r]

/-- **Strict DG algebra universal property of `freeExtDGA B F`**: extend any `φ : S.Hom E` and
generator images `κ : ι → E.A` matching degrees, idempotent cuts, and `d (κ i)` to a DG algebra
homomorphism `(freeExtDGA B F).Hom E`. -/
def freeExtLift {E : DifferentialGradedAlgebra.{0, 0} R} (φ : S.Hom E) (κ : ι → E.A)
    (hκ_mem : ∀ i, κ i ∈ E.grading (F.K.deg i))
    (hκ_l : ∀ i, φ.toAlgebraHom (B.idem (F.vL i)) * κ i = κ i)
    (hκ_r : ∀ i, κ i * φ.toAlgebraHom (B.idem (F.vR i)) = κ i)
    (hκ_d : ∀ i, E.d (κ i) =
      φ.toAlgebraHom (F.ω i) +
        ∑ j, envAct E (F.K.deg j) (κ j) ((envMap φ).toAlgebraHom (F.K.δ j i))) :
    (freeExtDGA B F).Hom E where
  toAlgebraHom := freeExtLiftAlgHom φ.toAlgebraHom κ hκ_l hκ_r
  map_grading m (x : ExtCarrier B F) hx := by
    have hw_mem : ∀ {u v : Fin n} (w : ExtWord B F u v),
        freeExtEvalWord φ.toAlgebraHom κ w ∈ E.grading w.deg := by
      intro u v w
      induction w with
      | base b => exact φ.map_grading _ _ (B.basis_mem b)
      | cons b i _ rest ih =>
        exact SetLike.mul_mem_graded
          (SetLike.mul_mem_graded (φ.map_grading _ _ (B.basis_mem b)) (hκ_mem i)) ih
    change freeExtEvalLin φ.toAlgebraHom κ x ∈ E.grading m
    rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun w hw ↦ ?_
    rw [show Finsupp.single w (x w) = x w • freeExtOfWord B F w by simp [freeExtOfWord],
      map_smul]
    exact Submodule.smul_mem _ _ (hx w hw ▸ by
      simpa [freeExtEvalLin, freeExtLiftWord_ofWord] using hw_mem w.2.2)
  map_d (x : ExtCarrier B F) := by
    let ψ := freeExtLiftAlgHom φ.toAlgebraHom κ hκ_l hκ_r
    let evL : ExtCarrier B F →ₗ[R] E.A := freeExtEvalLin φ.toAlgebraHom κ
    have hw_mem : ∀ {u v : Fin n} (w : ExtWord B F u v),
        evL (freeExtOfWord B F ⟨u, v, w⟩) ∈ E.grading w.deg := by
      intro u v w
      rw [show evL (freeExtOfWord B F ⟨u, v, w⟩) = freeExtEvalWord φ.toAlgebraHom κ w from
        freeExtLiftWord_ofWord B F _ _]
      induction w with
      | base b => exact φ.map_grading _ _ (B.basis_mem b)
      | cons b i _ rest ih =>
        exact SetLike.mul_mem_graded
          (SetLike.mul_mem_graded (φ.map_grading _ _ (B.basis_mem b)) (hκ_mem i)) ih
    have hev_mul : ∀ (a c : ExtCarrier B F),
        evL (freeExtMulLin B F a c) = evL a * evL c := fun a c ↦ by
      let aA : (freeExtDGA B F).A := a
      let cA : (freeExtDGA B F).A := c
      exact map_mul ψ aA cA
    have hψ_incl : ψ.comp (freeExtIncl B F).toAlgebraHom = φ.toAlgebraHom :=
      AlgHom.ext fun a ↦ freeExtLiftAlgHom_incl φ.toAlgebraHom κ hκ_l hκ_r a
    have hbd : ∀ i, evL (freeExtGenBoundary B F i) = E.d (κ i) := by
      intro i
      rw [hκ_d i]
      change ψ ((freeExtIncl B F).toAlgebraHom (F.ω i) +
          ∑ j, envActAlong S (freeExtIncl B F).toAlgebraHom (F.K.deg j) (freeExtGen B F j)
            (F.K.δ j i)) = _
      rw [map_add, map_sum]
      congr 1
      · exact freeExtLiftAlgHom_incl φ.toAlgebraHom κ hκ_l hκ_r (F.ω i)
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [envActAlong_comp_algHom, hψ_incl, envActAlong_eq_envAct_envMap]
        exact congrArg (fun z ↦ envAct E (F.K.deg j) z _)
          (freeExtLiftAlgHom_gen φ.toAlgebraHom κ hκ_l hκ_r j)
    change evL (freeExtD B F x) = E.d (evL x)
    refine freeExtCarrier_induction (B := B) (F := F) x (by simp [map_zero])
      (fun _ _ h1 h2 ↦ by simp only [map_add, h1, h2])
      (fun r _ h ↦ by simp only [map_smul, h]) fun w ↦ ?_
    rcases w with ⟨u, v, w⟩
    induction w with
    | base b =>
      rw [← freeExtOfS_basis (F := F) b, freeExtD_ofS, freeExtEvalLin_ofS, freeExtEvalLin_ofS,
        φ.map_d]
    | cons b i hb rest ih =>
      have hcons_ev : ∀ a (z : ExtCarrier B F),
          evL (freeExtConsS B F i a z) = φ.toAlgebraHom a * κ i * evL z :=
        fun a z ↦ freeExtEvalLin_consS φ.toAlgebraHom κ hκ_l hκ_r i a z
      have hcons_d := freeExtD_consS B F (B.basis_mem b) i (freeExtOfWord B F ⟨F.vR i, _, rest⟩)
      change freeExtD B F (freeExtConsS B F i (B.basis b) (freeExtOfWord B F ⟨F.vR i, _, rest⟩)) =
        freeExtConsS B F i (S.d (B.basis b)) (freeExtOfWord B F ⟨F.vR i, _, rest⟩) +
        ((B.bDeg b).negOnePow : ℤ) •
          freeExtMulLin B F (freeExtMulLin B F (freeExtOfS B F (B.basis b))
            (freeExtGenBoundary B F i)) (freeExtOfWord B F ⟨F.vR i, _, rest⟩) +
        ((B.bDeg b + F.K.deg i).negOnePow : ℤ) •
          freeExtConsS B F i (B.basis b) (freeExtD B F (freeExtOfWord B F ⟨F.vR i, _, rest⟩))
        at hcons_d
      rw [freeExtOfWord_cons_eq b i hb rest, hcons_d, map_add, map_add, map_zsmul, map_zsmul,
        hcons_ev, hcons_ev, hcons_ev, hev_mul, hev_mul, freeExtEvalLin_ofS, hbd i, φ.map_d, ih,
        E.leibniz (B.bDeg b + F.K.deg i) rest.deg
          (φ.toAlgebraHom (B.basis b) * κ i) (evL (freeExtOfWord B F ⟨F.vR i, _, rest⟩))
          (SetLike.mul_mem_graded (φ.map_grading _ _ (B.basis_mem b)) (hκ_mem i)) (hw_mem rest),
        E.leibniz (B.bDeg b) (F.K.deg i) (φ.toAlgebraHom (B.basis b)) (κ i)
          (φ.map_grading _ _ (B.basis_mem b)) (hκ_mem i),
        add_mul, smul_mul_assoc]

lemma freeExtLift_incl {E : DifferentialGradedAlgebra.{0, 0} R} (φ : S.Hom E) (κ : ι → E.A)
    (hκ_mem : ∀ i, κ i ∈ E.grading (F.K.deg i))
    (hκ_l : ∀ i, φ.toAlgebraHom (B.idem (F.vL i)) * κ i = κ i)
    (hκ_r : ∀ i, κ i * φ.toAlgebraHom (B.idem (F.vR i)) = κ i)
    (hκ_d : ∀ i, E.d (κ i) =
      φ.toAlgebraHom (F.ω i) +
        ∑ j, envAct E (F.K.deg j) (κ j) ((envMap φ).toAlgebraHom (F.K.δ j i))) (a : S.A) :
    (freeExtLift φ κ hκ_mem hκ_l hκ_r hκ_d).toAlgebraHom ((freeExtIncl B F).toAlgebraHom a) =
      φ.toAlgebraHom a :=
  freeExtLiftAlgHom_incl φ.toAlgebraHom κ hκ_l hκ_r a

lemma freeExtLift_comp_incl {E : DifferentialGradedAlgebra.{0, 0} R} (φ : S.Hom E) (κ : ι → E.A)
    (hκ_mem : ∀ i, κ i ∈ E.grading (F.K.deg i))
    (hκ_l : ∀ i, φ.toAlgebraHom (B.idem (F.vL i)) * κ i = κ i)
    (hκ_r : ∀ i, κ i * φ.toAlgebraHom (B.idem (F.vR i)) = κ i)
    (hκ_d : ∀ i, E.d (κ i) =
      φ.toAlgebraHom (F.ω i) +
        ∑ j, envAct E (F.K.deg j) (κ j) ((envMap φ).toAlgebraHom (F.K.δ j i))) :
    (freeExtLift φ κ hκ_mem hκ_l hκ_r hκ_d).comp (freeExtIncl B F) = φ := by
  apply dgaHom_ext
  exact freeExtLift_incl φ κ hκ_mem hκ_l hκ_r hκ_d

lemma freeExtLift_gen {E : DifferentialGradedAlgebra.{0, 0} R} (φ : S.Hom E) (κ : ι → E.A)
    (hκ_mem : ∀ i, κ i ∈ E.grading (F.K.deg i))
    (hκ_l : ∀ i, φ.toAlgebraHom (B.idem (F.vL i)) * κ i = κ i)
    (hκ_r : ∀ i, κ i * φ.toAlgebraHom (B.idem (F.vR i)) = κ i)
    (hκ_d : ∀ i, E.d (κ i) =
      φ.toAlgebraHom (F.ω i) +
        ∑ j, envAct E (F.K.deg j) (κ j) ((envMap φ).toAlgebraHom (F.K.δ j i))) (i : ι) :
    (freeExtLift φ κ hκ_mem hκ_l hκ_r hκ_d).toAlgebraHom (freeExtGen B F i) = κ i :=
  freeExtLiftAlgHom_gen φ.toAlgebraHom κ hκ_l hκ_r i

/-- Two `R`-algebra homomorphisms out of `(freeExtDGA B F).A` agreeing on `freeExtIncl` and all
`freeExtGen` are equal. -/
theorem freeExtAlgHom_ext {E : Type} [Semiring E] [Algebra R E]
    {g₁ g₂ : (freeExtDGA B F).A →ₐ[R] E}
    (hS : ∀ a : S.A,
      g₁ ((freeExtIncl B F).toAlgebraHom a) = g₂ ((freeExtIncl B F).toAlgebraHom a))
    (hG : ∀ i : ι, g₁ (freeExtGen B F i) = g₂ (freeExtGen B F i)) : g₁ = g₂ := by
  apply AlgHom.toLinearMap_injective
  refine freeExtCarrier_ext (B := B) (F := F) (f := g₁.toLinearMap) (g := g₂.toLinearMap)
    fun w ↦ ?_
  rcases w with ⟨u, v, w⟩
  induction w with
  | base b =>
    change g₁ (freeExtOfWord B F ⟨B.bLeft b, B.bRight b, .base b⟩) =
      g₂ (freeExtOfWord B F ⟨B.bLeft b, B.bRight b, .base b⟩)
    rw [← freeExtOfS_basis (F := F) b]
    exact hS (B.basis b)
  | cons b i hb rest ih =>
    let restA : (freeExtDGA B F).A := freeExtOfWord B F ⟨F.vR i, _, rest⟩
    let wA : (freeExtDGA B F).A := freeExtOfWord B F ⟨B.bLeft b, _, .cons b i hb rest⟩
    have hw : wA = (freeExtIncl B F).toAlgebraHom (B.basis b) * freeExtGen B F i * restA :=
      (freeExtOfWord_cons_eq b i hb rest).trans (freeExtConsS_eq_mul B F i _ _)
    change g₁ wA = g₂ wA
    rw [hw, map_mul, map_mul, map_mul, map_mul, hS, hG]
    exact congrArg (_ * _ * ·) ih

/-- Two strict DG algebra homomorphisms out of `freeExtDGA B F` agreeing on `freeExtIncl` and all
`freeExtGen` are equal. -/
theorem freeExtHom_ext {E : DifferentialGradedAlgebra.{0, 0} R}
    {g₁ g₂ : (freeExtDGA B F).Hom E}
    (hS : ∀ a : S.A,
      g₁.toAlgebraHom ((freeExtIncl B F).toAlgebraHom a) =
        g₂.toAlgebraHom ((freeExtIncl B F).toAlgebraHom a))
    (hG : ∀ i : ι, g₁.toAlgebraHom (freeExtGen B F i) = g₂.toAlgebraHom (freeExtGen B F i)) :
    g₁ = g₂ :=
  dgaHom_ext (DFunLike.congr_fun (freeExtAlgHom_ext hS hG))

/-! ### Maps from twisted square-zero extensions -/

section SquareZero

variable {C E : DifferentialGradedAlgebra.{0, 0} R}

/-- The `R`-algebra homomorphism from `SquareZeroExtCarrier C (bimOf (TwistCol.module K))` into
`E.A` sending `(c, k)` to `φ c + ∑ i, envAct E (K.deg i) (κ i) (envMap φ (ent K k i))`, provided
`κ i * φ c * κ j = 0` for all `i, j, c`. -/
def sqzLiftAlgHom (K : TwistCol.Data (Env.E C) ι) (φ : C.Hom E) (κ : ι → E.A)
    (hκ_sq : ∀ i j (c : C.A), κ i * φ.toAlgebraHom c * κ j = 0) :
    SquareZeroExtCarrier C (bimOf (TwistCol.module K)) →ₐ[R] E.A :=
  let J := bimOf (TwistCol.module K)
  let actK : J.rightModule.M →ₗ[R] E.A :=
    ∑ i, ((envAct E (K.deg i) (κ i)).comp (envMap φ).toAlgebraHom.toLinearMap).comp
      (TwistCol.coord K i)
  let toLin : SquareZeroExtCarrier C J →ₗ[R] E.A :=
    { toFun := fun x ↦ φ.toAlgebraHom x.fst + actK x.snd
      map_add' := fun x y ↦ by
        simp only [SquareZeroExtCarrier.add_fst, SquareZeroExtCarrier.add_snd, map_add]; abel
      map_smul' := fun r x ↦ by
        simp only [SquareZeroExtCarrier.smul_fst, SquareZeroExtCarrier.smul_snd, map_smul,
          RingHom.id_apply, smul_add] }
  AlgHom.ofLinearMap toLin
    (by simp [toLin, map_one, map_zero])
    fun x y ↦ by
      have hactK : ∀ k : J.rightModule.M, actK k =
          ∑ i, envAct E (K.deg i) (κ i) ((envMap φ).toAlgebraHom (TwistCol.ent K k i)) :=
        fun k ↦ by simp [actK, LinearMap.sum_apply, TwistCol.coord]; rfl
      have hright : ∀ (k : J.rightModule.M) (c : C.A),
          let _ := J.rightModule.rmodule
          actK (op c • k) = actK k * φ.toAlgebraHom c := fun k c ↦ by
        dsimp only
        rw [hactK, hactK, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hr : TwistCol.ent K (rightMulLin J.rightModule c k) i =
            TwistCol.ent K k i * Env.pt C 1 c := by
          rw [bimOf_rightMul (TwistCol.module K) c k]
          rfl
        change envAct E (K.deg i) (κ i)
            ((envMap φ).toAlgebraHom (TwistCol.ent K (rightMulLin J.rightModule c k) i)) = _
        rw [hr, map_mul, envMap_pt, map_one, envAct, envActAlong_mul_pt_one_right,
          AlgHom.id_apply]
      have hleft : ∀ (c : C.A) (k : J.rightModule.M),
          actK (SquareZeroExtCarrier.leftAct (J := J) c k) = φ.toAlgebraHom c * actK k := by
        intro c k
        induction c using DirectSum.Decomposition.inductionOn C.grading with
        | zero => simp [SquareZeroExtCarrier.leftAct_zero_left, map_zero, zero_mul]
        | add c₁ c₂ h₁ h₂ =>
          simp only [SquareZeroExtCarrier.leftAct_add_left, map_add, add_mul, h₁, h₂]
        | @homogeneous p c =>
        induction k using DirectSum.Decomposition.inductionOn J.rightModule.grading with
        | zero => simp [SquareZeroExtCarrier.leftAct_zero_right, map_zero, mul_zero]
        | add k₁ k₂ h₁ h₂ =>
          simp only [SquareZeroExtCarrier.leftAct_add_right, map_add, mul_add, h₁, h₂]
        | @homogeneous q k =>
          rw [show SquareZeroExtCarrier.leftAct (J := J) c.1 k.1 =
              leftActionTotal C C J.rightModule J.leftAction.val c.1 k.1 from rfl,
            bimOf_leftAction (TwistCol.module K) c k.2, map_zsmul, hactK, hactK,
            Finset.smul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hki : TwistCol.ent K k.1 i ∈ (Env.E C).grading (q - K.deg i) := k.2 i
          have hφki := (envMap φ).map_grading (q - K.deg i) _ hki
          let km : (TwistCol.module K).M := k.1
          let _ := (TwistCol.module K).rmodule
          have hent : TwistCol.ent K (op (envT (D := C) c.1 1) • km) i =
              TwistCol.ent K k.1 i * Env.pt C c.1 1 := rfl
          rw [hent, map_mul, envMap_pt, map_one, envAct_mul E (K.deg i) (κ i) hφki,
            show K.deg i + (q - K.deg i) = q by ring,
            envAct_pt_of_mem E q _ (φ.map_grading p c.1 c.2) 1,
            mul_one, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
            env_negOnePow_val_eq (a := p * q + p * q) (b := 0) ⟨p * q, by ring⟩,
            Int.negOnePow_zero, Units.val_one, one_zsmul]
      have hsq : ∀ (k₁ k₂ : J.rightModule.M), actK k₁ * actK k₂ = 0 := fun k₁ k₂ ↦ by
        rw [hactK, hactK, Finset.sum_mul]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        generalize TwistCol.ent K k₁ i = u
        generalize TwistCol.ent K k₂ j = v
        induction u using Env.induction_pt C generalizing v with
        | h0 => simp [map_zero, zero_mul]
        | hadd u₁ u₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂, add_zero]
        | hpt _ _ r₁ s₁ _ _ =>
        induction v using Env.induction_pt C with
        | h0 => simp [map_zero, mul_zero]
        | hadd v₁ v₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂, add_zero]
        | hpt _ _ r₂ s₂ _ _ =>
          rw [envMap_pt, envMap_pt, envAct_pt, envAct_pt]
          calc Env.tw E (K.deg i) (φ.toAlgebraHom r₁) * κ i * φ.toAlgebraHom s₁ *
                (Env.tw E (K.deg j) (φ.toAlgebraHom r₂) * κ j * φ.toAlgebraHom s₂)
              = Env.tw E (K.deg i) (φ.toAlgebraHom r₁) *
                  (κ i * φ.toAlgebraHom (s₁ * Env.tw C (K.deg j) r₂) * κ j) *
                  φ.toAlgebraHom s₂ := by
                rw [map_mul, env_tw_map]; simp only [mul_assoc]
            _ = 0 := by rw [hκ_sq i j, mul_zero, zero_mul]
      change φ.toAlgebraHom (x.fst * y.fst) +
          actK (SquareZeroExtCarrier.leftAct (J := J) x.fst y.snd +
            let _ := J.rightModule.rmodule; op y.fst • x.snd) =
        (φ.toAlgebraHom x.fst + actK x.snd) * (φ.toAlgebraHom y.fst + actK y.snd)
      rw [map_mul, map_add, hleft, hright, add_mul, mul_add, mul_add, hsq]
      abel

lemma sqzLiftAlgHom_apply (K : TwistCol.Data (Env.E C) ι) (φ : C.Hom E) (κ : ι → E.A)
    (hκ_sq : ∀ i j (c : C.A), κ i * φ.toAlgebraHom c * κ j = 0)
    (x : SquareZeroExtCarrier C (bimOf (TwistCol.module K))) :
    sqzLiftAlgHom K φ κ hκ_sq x =
      φ.toAlgebraHom x.fst +
        ∑ i, envAct E (K.deg i) (κ i) ((envMap φ).toAlgebraHom (TwistCol.ent K x.snd i)) := by
  simp [sqzLiftAlgHom, LinearMap.sum_apply, TwistCol.coord]; rfl

lemma sqzLiftAlgHom_map_grading (K : TwistCol.Data (Env.E C) ι) (φ : C.Hom E) (κ : ι → E.A)
    (hκ_mem : ∀ i, κ i ∈ E.grading (K.deg i))
    (hκ_sq : ∀ i j (c : C.A), κ i * φ.toAlgebraHom c * κ j = 0)
    (m : ℤ) (x : SquareZeroExtCarrier C (bimOf (TwistCol.module K)))
    (hx : x ∈ SquareZeroExtCarrier.grading C (bimOf (TwistCol.module K)) m) :
    sqzLiftAlgHom K φ κ hκ_sq x ∈ E.grading m := by
  rw [sqzLiftAlgHom_apply]
  refine add_mem (φ.map_grading m x.fst hx.1) (Submodule.sum_mem _ fun i _ ↦ ?_)
  have hm := envAct_mem E (hκ_mem i) ((envMap φ).map_grading (m - K.deg i) _ (hx.2 i))
  exact (show K.deg i + (m - K.deg i) = m by ring) ▸ hm

lemma sqzLiftAlgHom_map_d (K : TwistCol.Data (Env.E C) ι) (ω : ι → C.A)
    (φ : C.Hom E) (κ : ι → E.A)
    (hκ_mem : ∀ i, κ i ∈ E.grading (K.deg i))
    (hκ_sq : ∀ i j (c : C.A), κ i * φ.toAlgebraHom c * κ j = 0)
    (hκ_d : ∀ i, E.d (κ i) =
      φ.toAlgebraHom (ω i) +
        ∑ j, envAct E (K.deg j) (κ j) ((envMap φ).toAlgebraHom (K.δ j i)))
    (x : SquareZeroExtCarrier C (bimOf (TwistCol.module K))) :
    sqzLiftAlgHom K φ κ hκ_sq
        ⟨C.d x.fst + ∑ i, envAct C (K.deg i + 1) (ω i) (TwistCol.ent K x.snd i),
          (bimOf (TwistCol.module K)).rightModule.d x.snd⟩ =
      E.d (sqzLiftAlgHom K φ κ hκ_sq x) := by
  rw [sqzLiftAlgHom_apply, sqzLiftAlgHom_apply, map_add, map_sum, φ.map_d, map_add, map_sum]
  dsimp only
  have hlhs : ∀ j : ι,
      envAct E (K.deg j) (κ j)
          ((envMap φ).toAlgebraHom (TwistCol.ent K ((TwistCol.module K).d x.snd) j)) =
        ∑ i, envAct E (K.deg j) (κ j)
          ((envMap φ).toAlgebraHom (K.δ j i) * (envMap φ).toAlgebraHom (TwistCol.ent K x.snd i)) +
        ((K.deg j).negOnePow : ℤ) • envAct E (K.deg j) (κ j)
          ((Env.E E).d ((envMap φ).toAlgebraHom (TwistCol.ent K x.snd j))) := fun j ↦ by
    rw [TwistCol.ent_d, map_add, map_sum, map_zsmul, map_add, map_sum, map_zsmul,
      (envMap φ).map_d]
    simp only [map_mul, TwistCol.sgn]
  have hrhs : ∀ i : ι,
      E.d (envAct E (K.deg i) (κ i) ((envMap φ).toAlgebraHom (TwistCol.ent K x.snd i))) =
        φ.toAlgebraHom (envAct C (K.deg i + 1) (ω i) (TwistCol.ent K x.snd i)) +
          ∑ j, envAct E (K.deg j) (κ j)
            ((envMap φ).toAlgebraHom (K.δ j i) * (envMap φ).toAlgebraHom (TwistCol.ent K x.snd i)) +
          ((K.deg i).negOnePow : ℤ) • envAct E (K.deg i) (κ i)
            ((Env.E E).d ((envMap φ).toAlgebraHom (TwistCol.ent K x.snd i))) := fun i ↦ by
    rw [envAct_d E (hκ_mem i), hκ_d i, envAct_add_w, envAct_sum_w, envAct_map]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [envAct_mul E (K.deg j) (κ j) ((envMap φ).map_grading _ _ (K.δ_mem j i)),
      show K.deg j + (K.deg i - K.deg j + 1) = K.deg i + 1 by ring]
  change E.d (φ.toAlgebraHom x.fst) +
      ∑ i, φ.toAlgebraHom (envAct C (K.deg i + 1) (ω i) (TwistCol.ent K x.snd i)) +
      ∑ j, envAct E (K.deg j) (κ j)
        ((envMap φ).toAlgebraHom (TwistCol.ent K ((TwistCol.module K).d x.snd) j)) = _
  simp_rw [hlhs, hrhs, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i ↦ envAct E (K.deg j) (κ j)
      ((envMap φ).toAlgebraHom (K.δ j i) * (envMap φ).toAlgebraHom (TwistCol.ent K x.snd i)))]
  abel

/-- Strict DG algebra homomorphism from a twisted square-zero extension
`SquareZeroExtCarrier C (bimOf (TwistCol.module K))` with differential
`d(c, k) = (d c + ωMap k, d_K k)` into any DG algebra `E`. -/
def sqzLift (K : TwistCol.Data (Env.E C) ι) (ω : ι → C.A)
    (d : SquareZeroExtCarrier C (bimOf (TwistCol.module K)) →ₗ[R]
      SquareZeroExtCarrier C (bimOf (TwistCol.module K)))
    (hd_fst : ∀ x, (d x).fst =
      C.d x.fst + ∑ i, envAct C (K.deg i + 1) (ω i) (TwistCol.ent K x.snd i))
    (hd_snd : ∀ x, (d x).snd = (bimOf (TwistCol.module K)).rightModule.d x.snd)
    (hd_sq : d.comp d = 0)
    (hd_mem : ∀ m x, x ∈ SquareZeroExtCarrier.grading C (bimOf (TwistCol.module K)) m →
      d x ∈ SquareZeroExtCarrier.grading C (bimOf (TwistCol.module K)) (m + 1))
    (hd_leib : ∀ m p x y,
      x ∈ SquareZeroExtCarrier.grading C (bimOf (TwistCol.module K)) m →
      y ∈ SquareZeroExtCarrier.grading C (bimOf (TwistCol.module K)) p →
      d (x * y) = d x * y + (m.negOnePow : ℤ) • (x * d y))
    (φ : C.Hom E) (κ : ι → E.A)
    (hκ_mem : ∀ i, κ i ∈ E.grading (K.deg i))
    (hκ_sq : ∀ i j (c : C.A), κ i * φ.toAlgebraHom c * κ j = 0)
    (hκ_d : ∀ i, E.d (κ i) =
      φ.toAlgebraHom (ω i) +
        ∑ j, envAct E (K.deg j) (κ j) ((envMap φ).toAlgebraHom (K.δ j i))) :
    ({ A := SquareZeroExtCarrier C (bimOf (TwistCol.module K))
       grading := SquareZeroExtCarrier.grading C (bimOf (TwistCol.module K))
       d := d
       d_comp_d := hd_sq
       d_mem := hd_mem
       leibniz := hd_leib } : DifferentialGradedAlgebra.{0, 0} R).Hom E where
  toAlgebraHom := sqzLiftAlgHom K φ κ hκ_sq
  map_grading := sqzLiftAlgHom_map_grading K φ κ hκ_mem hκ_sq
  map_d x := by
    have hdx : d x =
        ⟨C.d x.fst + ∑ i, envAct C (K.deg i + 1) (ω i) (TwistCol.ent K x.snd i),
          (bimOf (TwistCol.module K)).rightModule.d x.snd⟩ :=
      SquareZeroExtCarrier.ext (hd_fst x) (hd_snd x)
    change sqzLiftAlgHom K φ κ hκ_sq (d x) = E.d (sqzLiftAlgHom K φ κ hκ_sq x)
    rw [hdx]
    exact sqzLiftAlgHom_map_d K ω φ κ hκ_mem hκ_sq hκ_d x

lemma sqzLift_gen (K : TwistCol.Data (Env.E C) ι) (φ : C.Hom E) (κ : ι → E.A)
    (hκ_sq : ∀ i j (c : C.A), κ i * φ.toAlgebraHom c * κ j = 0)
    (i : ι) (hκ_f : envAct E (K.deg i) (κ i) ((envMap φ).toAlgebraHom (K.f i)) = κ i) :
    sqzLiftAlgHom K φ κ hκ_sq ⟨0, TwistCol.gen K i⟩ = κ i := by
  rw [sqzLiftAlgHom_apply]
  simp only [map_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · rw [TwistCol.ent_gen, Pi.single_eq_same, hκ_f]
  · intro j _ hji
    change envAct E (K.deg j) (κ j) ((envMap φ).toAlgebraHom (TwistCol.ent K (TwistCol.gen K i) j)) = 0
    rw [TwistCol.ent_gen, Pi.single_eq_of_ne hji, map_zero, map_zero]
  · simp

/-- Strict DG algebra homomorphism from a twisted square-zero extension
`SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K))` into the pushed-forward free extension
`freeExtDGA B (F_C.push φ hφ)`, whenever `idemC (F_C.vR i) * c * idemC (F_C.vL j) = 0` for all
`i, j, c`. -/
def sqzToFreeExt {idemC : Fin n → C.A} (F_C : FreeExtData C idemC ι)
    (B : GradedVertexBasis S n β) (φ : C.Hom S)
    (hφ : ∀ v, φ.toAlgebraHom (idemC v) = B.idem v)
    (hsq : ∀ i j (c : C.A), idemC (F_C.vR i) * c * idemC (F_C.vL j) = 0)
    (d : SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K)) →ₗ[R]
      SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K)))
    (hd_fst : ∀ x, (d x).fst =
      C.d x.fst + ∑ i, envAct C (F_C.K.deg i + 1) (F_C.ω i) (TwistCol.ent F_C.K x.snd i))
    (hd_snd : ∀ x, (d x).snd = (bimOf (TwistCol.module F_C.K)).rightModule.d x.snd)
    (hd_sq : d.comp d = 0)
    (hd_mem : ∀ m x, x ∈ SquareZeroExtCarrier.grading C (bimOf (TwistCol.module F_C.K)) m →
      d x ∈ SquareZeroExtCarrier.grading C (bimOf (TwistCol.module F_C.K)) (m + 1))
    (hd_leib : ∀ m p x y,
      x ∈ SquareZeroExtCarrier.grading C (bimOf (TwistCol.module F_C.K)) m →
      y ∈ SquareZeroExtCarrier.grading C (bimOf (TwistCol.module F_C.K)) p →
      d (x * y) = d x * y + (m.negOnePow : ℤ) • (x * d y)) :
    ({ A := SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K))
       grading := SquareZeroExtCarrier.grading C (bimOf (TwistCol.module F_C.K))
       d := d
       d_comp_d := hd_sq
       d_mem := hd_mem
       leibniz := hd_leib } : DifferentialGradedAlgebra.{0, 0} R).Hom
      (freeExtDGA B (F_C.push φ hφ)) :=
  let F_S := F_C.push φ hφ
  let ψ : C.Hom (freeExtDGA B F_S) := (freeExtIncl B F_S).comp φ
  sqzLift F_C.K F_C.ω d hd_fst hd_snd hd_sq hd_mem hd_leib ψ (freeExtGen B F_S)
    (fun i ↦ freeExtGen_mem B F_S i)
    (fun i j c ↦ by
      have hr : freeExtGen B F_S i * ψ.toAlgebraHom (idemC (F_C.vR i)) = freeExtGen B F_S i := by
        change freeExtGen B F_S i * (freeExtIncl B F_S).toAlgebraHom (φ.toAlgebraHom _) = _
        rw [hφ]; exact freeExtGen_right B F_S i
      have hl : ψ.toAlgebraHom (idemC (F_C.vL j)) * freeExtGen B F_S j = freeExtGen B F_S j := by
        change (freeExtIncl B F_S).toAlgebraHom (φ.toAlgebraHom _) * freeExtGen B F_S j = _
        rw [hφ]; exact freeExtGen_left B F_S j
      calc freeExtGen B F_S i * ψ.toAlgebraHom c * freeExtGen B F_S j
          = (freeExtGen B F_S i * ψ.toAlgebraHom (idemC (F_C.vR i))) * ψ.toAlgebraHom c *
              (ψ.toAlgebraHom (idemC (F_C.vL j)) * freeExtGen B F_S j) := by rw [hr, hl]
        _ = freeExtGen B F_S i * ψ.toAlgebraHom (idemC (F_C.vR i) * c * idemC (F_C.vL j)) *
              freeExtGen B F_S j := by simp only [map_mul, mul_assoc]
        _ = 0 := by rw [hsq i j c, map_zero, mul_zero, zero_mul])
    (fun i ↦ by
      rw [freeExtGen_d B F_S i]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change envAct _ _ _ ((envMap (freeExtIncl B F_S)).toAlgebraHom
        ((envMap φ).toAlgebraHom (F_C.K.δ j i))) = _
      rw [envMap_comp]; rfl)

lemma sqzToFreeExt_sq {idemC : Fin n → C.A} (F_C : FreeExtData C idemC ι)
    (B : GradedVertexBasis S n β) (φ : C.Hom S)
    (hφ : ∀ v, φ.toAlgebraHom (idemC v) = B.idem v)
    (hsq : ∀ i j (c : C.A), idemC (F_C.vR i) * c * idemC (F_C.vL j) = 0)
    (i j : ι) (c : C.A) :
    freeExtGen B (F_C.push φ hφ) i *
        ((freeExtIncl B (F_C.push φ hφ)).comp φ).toAlgebraHom c *
        freeExtGen B (F_C.push φ hφ) j = 0 := by
  let F_S := F_C.push φ hφ
  let ψ : C.Hom (freeExtDGA B F_S) := (freeExtIncl B F_S).comp φ
  have hr : freeExtGen B F_S i * ψ.toAlgebraHom (idemC (F_C.vR i)) = freeExtGen B F_S i := by
    change freeExtGen B F_S i * (freeExtIncl B F_S).toAlgebraHom (φ.toAlgebraHom _) = _
    rw [hφ]; exact freeExtGen_right B F_S i
  have hl : ψ.toAlgebraHom (idemC (F_C.vL j)) * freeExtGen B F_S j = freeExtGen B F_S j := by
    change (freeExtIncl B F_S).toAlgebraHom (φ.toAlgebraHom _) * freeExtGen B F_S j = _
    rw [hφ]; exact freeExtGen_left B F_S j
  calc freeExtGen B F_S i * ψ.toAlgebraHom c * freeExtGen B F_S j
      = (freeExtGen B F_S i * ψ.toAlgebraHom (idemC (F_C.vR i))) * ψ.toAlgebraHom c *
          (ψ.toAlgebraHom (idemC (F_C.vL j)) * freeExtGen B F_S j) := by rw [hr, hl]
    _ = freeExtGen B F_S i * ψ.toAlgebraHom (idemC (F_C.vR i) * c * idemC (F_C.vL j)) *
          freeExtGen B F_S j := by simp only [map_mul, mul_assoc]
    _ = 0 := by rw [hsq i j c, map_zero, mul_zero, zero_mul]

lemma sqzToFreeExt_incl {idemC : Fin n → C.A} (F_C : FreeExtData C idemC ι)
    (B : GradedVertexBasis S n β) (φ : C.Hom S)
    (hφ : ∀ v, φ.toAlgebraHom (idemC v) = B.idem v)
    (hsq : ∀ i j (c : C.A), idemC (F_C.vR i) * c * idemC (F_C.vL j) = 0)
    (d : SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K)) →ₗ[R]
      SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K)))
    (hd_fst hd_snd hd_sq hd_mem hd_leib) (c : C.A) :
    (sqzToFreeExt F_C B φ hφ hsq d hd_fst hd_snd hd_sq hd_mem hd_leib).toAlgebraHom ⟨c, 0⟩ =
      (freeExtIncl B (F_C.push φ hφ)).toAlgebraHom (φ.toAlgebraHom c) := by
  change sqzLiftAlgHom F_C.K ((freeExtIncl B (F_C.push φ hφ)).comp φ)
      (freeExtGen B (F_C.push φ hφ)) (sqzToFreeExt_sq F_C B φ hφ hsq) ⟨c, 0⟩ = _
  rw [sqzLiftAlgHom_apply]
  have h0 : ∀ i, TwistCol.ent F_C.K (0 : (bimOf (TwistCol.module F_C.K)).rightModule.M) i = 0 :=
    fun _ ↦ rfl
  simp [h0, map_zero]

lemma sqzToFreeExt_gen {idemC : Fin n → C.A}
    (hC_mem : ∀ v, idemC v ∈ C.grading 0)
    (F_C : FreeExtData C idemC ι)
    (B : GradedVertexBasis S n β) (φ : C.Hom S)
    (hφ : ∀ v, φ.toAlgebraHom (idemC v) = B.idem v)
    (hsq : ∀ i j (c : C.A), idemC (F_C.vR i) * c * idemC (F_C.vL j) = 0)
    (d : SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K)) →ₗ[R]
      SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K)))
    (hd_fst hd_snd hd_sq hd_mem hd_leib) (i : ι) :
    (sqzToFreeExt F_C B φ hφ hsq d hd_fst hd_snd hd_sq hd_mem hd_leib).toAlgebraHom
        ⟨0, TwistCol.gen F_C.K i⟩ =
      freeExtGen B (F_C.push φ hφ) i := by
  refine sqzLift_gen F_C.K ((freeExtIncl B (F_C.push φ hφ)).comp φ)
    (freeExtGen B (F_C.push φ hφ)) (sqzToFreeExt_sq F_C B φ hφ hsq) i ?_
  rw [F_C.f_eq i, envMap_pt, envAct_pt_of_mem _ _ _
    (((freeExtIncl B (F_C.push φ hφ)).comp φ).map_grading 0 _ (hC_mem _)),
    zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
  change (freeExtIncl B (F_C.push φ hφ)).toAlgebraHom (φ.toAlgebraHom _) *
      freeExtGen B (F_C.push φ hφ) i *
      (freeExtIncl B (F_C.push φ hφ)).toAlgebraHom (φ.toAlgebraHom _) = _
  rw [hφ, hφ]
  change (freeExtIncl B (F_C.push φ hφ)).toAlgebraHom (B.idem ((F_C.push φ hφ).vL i)) *
      freeExtGen B (F_C.push φ hφ) i *
      (freeExtIncl B (F_C.push φ hφ)).toAlgebraHom (B.idem ((F_C.push φ hφ).vR i)) = _
  rw [freeExtGen_left, freeExtGen_right]

end SquareZero

end APIAndUniversal

end IntegralARC.Kernel
