module

public import StacksFrontier.Algebra.DifferentialGraded.Module.BaseChange
public import StacksFrontier.Algebra.DifferentialGraded.Module.BaseChangeTensorKFlat
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorAssocIso
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorBimoduleVariable
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorRegularRight
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorPlainIso
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionShift
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryCoproducts
public import StacksFrontier.Algebra.DifferentialGraded.Module.MappingConeTriangle
public import StacksFrontier.Algebra.DifferentialGraded.Module.PropertyPFiltrationInduction
public import StacksFrontier.Algebra.DifferentialGraded.Module.EvaluationAtOne
public import StacksFrontier.Algebra.DifferentialGraded.Module.BaseChangeLeftOrthogonal
public import IntegralARC.Lift.Triangulated.LocalTestsLift
public import IntegralARC.Lift.Triangulated.CompactKernelRecognition
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Field-Fiber Conservativity in `D(A)` for DG `ℤ`-Algebras

Let `A` be a differential graded `ℤ`-algebra whose underlying abelian group is prime-torsion-free
(e.g., `Module.Free ℤ A.A`). This file proves:

1. **Short-exact cone triangles**: Every short exact sequence `0 → K → L → M → 0` of right DG
   `A`-modules induces a quasi-isomorphism `cone(K → L) ⟶ M` and hence a distinguished triangle
   `K → L → M → K[1]` in `derivedCategory' A`.
2. **Mod-`p` distinguished triangle**: For every prime `p` and every `X : derivedCategory' A`,
   there is a distinguished triangle
   `X →[p • 𝟙 X] X → res (X ⊗_A^L (A ⊗_ℤ ZMod p)) → X[1]` in `derivedCategory' A`.
3. **Universal `ℚ`-telescope triangle**: For every `X : derivedCategory' A`, there is a
   distinguished triangle
   `∐_{ℕ} X → ∐_{ℕ} X → res (X ⊗_A^L (A ⊗_ℤ ℚ)) → (∐_{ℕ} X)[1]` in `derivedCategory' A`.
4. **Field-fiber conservativity (`isZero_of_prime_fibers`, `isIso_of_prime_fibers`)**:
   An object `X : derivedCategory' A` is zero (resp. a morphism `f` is an isomorphism) if its
   derived base change to `ℚ` and to `ZMod p` for every prime `p` is zero (resp. an isomorphism).
5. **Compact locality preservation (`hom_baseChange_ZMod_subsingleton`,
   `hom_baseChange_Rat_subsingleton_of_compact`)**: If `T : derivedCategory' A` is compact and
   `Hom_{D(A)}(T, Y[n]) = 0` for all `n : ℤ`, then the same vanishing holds after derived base
   change to `ZMod p` (every prime `p`) and to `ℚ`.
-/

@[expose] public section

namespace IntegralARC.Lift

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open scoped TensorProduct DirectSum GradedTensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

universe u v w

/-- Give `M.module` higher priority than `AddCommGroup.toIntModule` on `M.M` so `LinearMap` over
`ℤ` never hits a `Module ℤ` diamond on DG `ℤ`-modules. -/
local instance (priority := high) dgModModuleHigh {R : Type u} [CommRing R]
    {A : DifferentialGradedAlgebra.{u, v} R} (M : DifferentialGradedModule.{u, v, w} A) :
    Module R M.M := M.module

local instance (priority := high) dgaModuleHigh {R : Type u} [CommRing R]
    (A : DifferentialGradedAlgebra.{u, v} R) :
    Module R A.A := A.isAlg.toModule

/-- Canonical functor `Mod^{dg}_A ⥤ D(A)`. -/
noncomputable abbrev toD' {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra.{u, u} R) :
    DifferentialGradedModule.{u, u, u} A ⥤ derivedCategory' A :=
  toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q

/-- The differential of `1` in any DG algebra is `0`. -/
lemma dga_d_one {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra.{u, v} R) :
    A.d 1 = 0 := by
  have h1 : (1 : A.A) ∈ A.grading 0 := SetLike.one_mem_graded A.grading
  have h := A.leibniz 0 0 1 1 h1 h1
  simp only [mul_one, one_mul, Int.negOnePow_zero, one_zsmul] at h
  have h2 := congrArg (· - A.d 1) h
  simpa using h2.symm

/-- Diamond-free wrapper around an `AddCommGroup` so `AbWrap M ⊗[ℤ] R'` has a unique `Module ℤ`. -/
structure AbWrap (M : Type u) [AddCommGroup M] where
  val : M

namespace AbWrap

variable {M : Type u} [AddCommGroup M]

@[ext] lemma ext {x y : AbWrap M} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : AddCommGroup (AbWrap M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  add_comm a b := ext (add_comm _ _)
  neg_add_cancel a := ext (neg_add_cancel _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _)
  nsmul_zero a := ext (zero_nsmul _)
  nsmul_succ n a := ext (succ_nsmul _ _)
  zsmul_zero' a := ext (zero_zsmul a.val)
  zsmul_succ' n a := ext (by
    change ((n : ℤ) + 1) • a.val = (n : ℤ) • a.val + a.val
    rw [add_zsmul, one_zsmul])
  zsmul_neg' n a := ext (by
    change Int.negSucc n • a.val = -(((n + 1 : ℕ) : ℤ) • a.val)
    rw [Int.negSucc_eq, neg_zsmul]; norm_cast)

@[simp] lemma val_zero : (0 : AbWrap M).val = 0 := rfl
@[simp] lemma val_add (x y : AbWrap M) : (x + y).val = x.val + y.val := rfl
@[simp] lemma val_sub (x y : AbWrap M) : (x - y).val = x.val - y.val := rfl
@[simp] lemma val_neg (x : AbWrap M) : (-x).val = -x.val := rfl
@[simp] lemma val_nsmul (n : ℕ) (x : AbWrap M) : (n • x).val = n • x.val := rfl
@[simp] lemma val_zsmul (n : ℤ) (x : AbWrap M) : (n • x).val = n • x.val := rfl

end AbWrap

/-- Any `AddCommGroup`-preserving `ℤ`-module `inst` agrees with `AddCommGroup.toIntModule` on `zsmul`. -/
lemma zsmul_eq_module_smul {M : Type u} [AddCommGroup M] (inst : Module ℤ M) (n : ℤ) (x : M) :
    @HSMul.hSMul ℤ M M (@instHSMul ℤ M (AddCommGroup.toIntModule M).toSMul) n x =
      @HSMul.hSMul ℤ M M (@instHSMul ℤ M inst.toSMul) n x := by
  have h : AddCommGroup.toIntModule M = inst := Subsingleton.elim _ _
  cases h; rfl

/-! ## Section 1: Pure abelian group lemmas -/

section AbelianGroupLemmas

/-- If `m ⊗ₜ 1 = 0` in `M ⊗[ℤ] ℚ`, then `m` is killed by some positive integer `k`. -/
lemma exists_pos_nsmul_eq_zero_of_tmul_rat_eq_zero {M : Type 0} [AddCommGroup M]
    (m : M) (h : (m ⊗ₜ[ℤ] (1 : ℚ) : M ⊗[ℤ] ℚ) = 0) :
    ∃ k : ℕ, 0 < k ∧ k • m = 0 := by
  let denSub (q : ℚ) : nonZeroDivisors ℤ :=
    ⟨(q.den : ℤ), mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr q.den_pos.ne')⟩
  let mkAdd (q : ℚ) : M →+ LocalizedModule (nonZeroDivisors ℤ) M :=
    { toFun := fun y ↦ LocalizedModule.mk y (denSub q)
      map_zero' := LocalizedModule.zero_mk _
      map_add' := fun y₁ y₂ ↦ by
        rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
        exact ⟨1, by simp [denSub, smul_add, mul_smul]⟩ }
  let toLoc : M ⊗[ℤ] ℚ →ₗ[ℤ] LocalizedModule (nonZeroDivisors ℤ) M :=
    TensorProduct.lift
      { toFun := fun x ↦
          { toFun := fun q ↦ LocalizedModule.mk (q.num • x) (denSub q)
            map_add' := fun q₁ q₂ ↦ by
              rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
              refine ⟨1, ?_⟩
              simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul,
                denSub, ← add_smul, ← mul_smul]
              have hq : ((q₁ + q₂).num : ℚ) / ((q₁ + q₂).den : ℚ) =
                  (q₁.num : ℚ) / (q₁.den : ℚ) + (q₂.num : ℚ) / (q₂.den : ℚ) := by
                rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
              have hd : ((q₁ + q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ + q₂).den_pos.ne'
              have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_pos.ne'
              have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_pos.ne'
              have hqZ : ((q₁.den : ℤ) * (q₂.den : ℤ)) * (q₁ + q₂).num =
                  ((q₁ + q₂).den : ℤ) * ((q₂.den : ℤ) * q₁.num + (q₁.den : ℤ) * q₂.num) := by
                have hqQ : (((q₁.den : ℤ) * (q₂.den : ℤ)) * (q₁ + q₂).num : ℚ) =
                    (((q₁ + q₂).den : ℤ) * ((q₂.den : ℤ) * q₁.num + (q₁.den : ℤ) * q₂.num) : ℚ) := by
                  push_cast
                  field_simp [hd, hd1, hd2] at hq
                  linarith
                exact_mod_cast hqQ
              rw [hqZ]
            map_smul' := fun n q ↦ by
              dsimp
              have hmk_sm : n • LocalizedModule.mk (q.num • x) (denSub q) =
                  LocalizedModule.mk (n • (q.num • x)) (denSub q) :=
                (AddMonoidHom.map_zsmul (mkAdd q) n (q.num • x)).symm
              rw [hmk_sm, LocalizedModule.mk_eq]
              refine ⟨1, ?_⟩
              simp only [OneMemClass.coe_one, one_smul, Submonoid.smul_def, denSub]
              have hq : ((n • q).num : ℚ) / ((n • q).den : ℚ) =
                  (n : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
                rw [Rat.num_div_den, Rat.num_div_den, zsmul_eq_mul]
              have hd : ((n • q).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (n • q).den_pos.ne'
              have hdq : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
              have hqZ : (q.den : ℤ) * (n • q).num = ((n • q).den : ℤ) * (n * q.num) := by
                have hqQ : ((q.den : ℤ) * (n • q).num : ℚ) =
                    (((n • q).den : ℤ) * (n * q.num) : ℚ) := by
                  push_cast
                  field_simp [hd, hdq] at hq
                  linarith
                exact_mod_cast hqQ
              rw [← mul_smul, ← mul_smul, ← mul_smul, hqZ, mul_assoc] }
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun q ↦ by
          change LocalizedModule.mk (q.num • (x₁ + x₂)) (denSub q) =
            LocalizedModule.mk (q.num • x₁) (denSub q) +
              LocalizedModule.mk (q.num • x₂) (denSub q)
          rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, denSub]
          rw [smul_add, smul_add, smul_add, mul_smul, mul_smul]
        map_smul' := fun n x ↦ LinearMap.ext fun q ↦ by
          change LocalizedModule.mk (q.num • (n • x)) (denSub q) =
            n • LocalizedModule.mk (q.num • x) (denSub q)
          have hmk_sm : n • LocalizedModule.mk (q.num • x) (denSub q) =
              LocalizedModule.mk (n • (q.num • x)) (denSub q) :=
            (AddMonoidHom.map_zsmul (mkAdd q) n (q.num • x)).symm
          rw [hmk_sm, smul_comm] }
  have h1 : toLoc (m ⊗ₜ[ℤ] (1 : ℚ)) = LocalizedModule.mk m (1 : nonZeroDivisors ℤ) := by
    change LocalizedModule.mk ((1 : ℚ).num • m) (denSub 1) = _
    rw [LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp [denSub]
  have hmk : LocalizedModule.mk m (1 : nonZeroDivisors ℤ) =
      LocalizedModule.mk (0 : M) (1 : nonZeroDivisors ℤ) := by
    rw [← h1, h, map_zero, LocalizedModule.zero_mk]
  rw [LocalizedModule.mk_eq] at hmk
  obtain ⟨u, hu⟩ := hmk
  have hu' : (u : ℤ) • m = 0 := by
    have h1 : (1 : nonZeroDivisors ℤ) • m = m := one_smul _ _
    have h0 : (1 : nonZeroDivisors ℤ) • (0 : M) = 0 := smul_zero _
    rw [h1, h0, smul_zero] at hu
    exact hu
  have hu0 : (u : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp u.2
  refine ⟨(u : ℤ).natAbs, Int.natAbs_pos.mpr hu0, ?_⟩
  rw [← natCast_zsmul]
  rcases Int.natAbs_eq (u : ℤ) with hpos | hneg
  · rw [← hpos]; exact hu'
  · have : ((u : ℤ).natAbs : ℤ) • m = -((u : ℤ) • m) := by
      rw [← neg_smul]; congr 1; omega
    rw [this, hu', neg_zero]

/-- For any abelian group `M` and `p > 0`, `M ⊗[ℤ] ZMod p ≅ M / pM` detects `x ⊗ₜ 1 = 0`. -/
lemma mem_range_nsmul_of_tmul_zmod_eq_zero {M : Type 0} [AddCommGroup M] (p : ℕ) [NeZero p]
    (x : M) (h : (x ⊗ₜ[ℤ] (1 : ZMod p) : M ⊗[ℤ] ZMod p) = 0) :
    ∃ y : M, p • y = x := by
  let S : Submodule ℤ M := LinearMap.range ((p : ℤ) • LinearMap.id (R := ℤ) (M := M))
  have hkill : ∀ (m : M) (c : ℤ), ((p : ℤ) * c) • (Submodule.Quotient.mk m : M ⧸ S) = 0 := by
    intro m c
    rw [mul_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨c • m, rfl⟩
  let toQuot : M ⊗[ℤ] ZMod p →ₗ[ℤ] M ⧸ S :=
    TensorProduct.lift
      { toFun := fun m ↦
          { toFun := fun a ↦ (a.val : ℤ) • Submodule.Quotient.mk m
            map_add' := fun a b ↦ by
              have hdvd : (p : ℤ) ∣ ((a + b).val : ℤ) - ((a.val : ℤ) + (b.val : ℤ)) := by
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                push_cast
                simp only [ZMod.natCast_zmod_val, sub_self]
              obtain ⟨c, hc⟩ := hdvd
              have hdiff : ((a + b).val : ℤ) • (Submodule.Quotient.mk m : M ⧸ S) -
                  ((a.val : ℤ) • Submodule.Quotient.mk m + (b.val : ℤ) • Submodule.Quotient.mk m) =
                  0 := by
                rw [← add_smul, ← sub_smul, hc]
                exact hkill m c
              exact sub_eq_zero.mp hdiff
            map_smul' := fun n a ↦ by
              dsimp
              have hdvd : (p : ℤ) ∣ ((n • a).val : ℤ) - n * (a.val : ℤ) := by
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                push_cast
                simp only [ZMod.natCast_zmod_val, zsmul_eq_mul, sub_self]
              obtain ⟨c, hc⟩ := hdvd
              have hdiff : ((n • a).val : ℤ) • (Submodule.Quotient.mk m : M ⧸ S) -
                  n • ((a.val : ℤ) • Submodule.Quotient.mk m) = 0 := by
                rw [← mul_smul, ← sub_smul, hc]
                exact hkill m c
              exact sub_eq_zero.mp hdiff }
        map_add' := fun m₁ m₂ ↦ LinearMap.ext fun a ↦ by
          change (a.val : ℤ) • (Submodule.Quotient.mk (m₁ + m₂) : M ⧸ S) =
            (a.val : ℤ) • (Submodule.Quotient.mk m₁ : M ⧸ S) +
              (a.val : ℤ) • (Submodule.Quotient.mk m₂ : M ⧸ S)
          rw [Submodule.Quotient.mk_add, smul_add]
        map_smul' := fun n m ↦ LinearMap.ext fun a ↦ by
          change (a.val : ℤ) • (Submodule.Quotient.mk (n • m) : M ⧸ S) =
            n • ((a.val : ℤ) • (Submodule.Quotient.mk m : M ⧸ S))
          rw [Submodule.Quotient.mk_smul, smul_comm] }
  have hq : toQuot (x ⊗ₜ[ℤ] (1 : ZMod p)) = Submodule.Quotient.mk x := by
    simp only [toQuot, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
    have hdvd : (p : ℤ) ∣ ((1 : ZMod p).val : ℤ) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [ZMod.natCast_zmod_val, sub_self]
    obtain ⟨c, hc⟩ := hdvd
    have h1 : ((1 : ZMod p).val : ℤ) • (Submodule.Quotient.mk x : M ⧸ S) -
        (1 : ℤ) • (Submodule.Quotient.mk x : M ⧸ S) = 0 := by
      rw [← sub_smul, hc]
      exact hkill x c
    rw [one_smul] at h1
    exact sub_eq_zero.mp h1
  have hx0 : (Submodule.Quotient.mk x : M ⧸ S) = 0 := by
    rw [← hq, h, map_zero]
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero S).mp hx0
  exact ⟨y, by simpa [natCast_zsmul] using hy⟩

end AbelianGroupLemmas

/-! ## Section 2: Diamond-free linear identification `AbWrap M.M ⊗[ℤ] R' ≃+ (M ⊗_A (A ⊗_ℤ R')).M` -/

section BaseChangeLinearIdent

variable (A : DifferentialGradedAlgebra.{0, 0} ℤ) (R' : Type 0) [CommRing R']

/-- Total (non-homogeneous) balancing of `tensorPure N M`. -/
lemma tensorPure_balance_total {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra.{u, u} R}
    (N : DifferentialGraded.Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A)
    (x : M.M) (a : A.A) (y : N.rightModule.M) :
    (tensorPure N M).toLinearMap (MulOpposite.op a • x) y =
      (tensorPure N M).toLinearMap x
        (DifferentialGraded.leftActionTotal A B N.rightModule N.leftAction.val a y) := by
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => simp [smul_zero, map_zero]
  | add x₁ x₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
  | @homogeneous p x =>
    induction a using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp [MulOpposite.op_zero, zero_smul, map_zero]
    | add a₁ a₂ h₁ h₂ => simp [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
    | @homogeneous n a =>
      induction y using DirectSum.Decomposition.inductionOn N.rightModule.grading with
      | zero => simp [map_zero]
      | add y₁ y₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | @homogeneous q y =>
        rw [(tensorPure N M).balance p q n x y a,
          DifferentialGraded.leftActionTotal_apply A B N.rightModule N.leftAction.val n a,
          DifferentialGradedModule.totalizeCochain_apply B N.rightModule n q
            (N.leftAction.val.action n a) y]
        rfl

noncomputable def restrictRightUnitorLocal {R : Type u} [CommRing R]
    {A S C : DifferentialGradedAlgebra.{u, u} R} (ψ : C.Hom S)
    (N : DifferentialGraded.Bimodule A S) :
    (compTensor N (regularRight ψ)).rightModule ≅ (Bimodule.restrictRight ψ N).rightModule :=
  tensorRegularRightIso ψ N.rightModule

private theorem restrictRightUnitorLocal_hom_pure {R : Type u} [CommRing R]
    {A S C : DifferentialGradedAlgebra.{u, u} R} (ψ : C.Hom S)
    (N : DifferentialGraded.Bimodule A S) (x : N.rightModule.M) (b : S.A) :
    (restrictRightUnitorLocal ψ N).hom.toFun
        ((tensorPure (regularRight ψ) N.rightModule).toLinearMap x b) =
      (show (Bimodule.restrictRight ψ N).rightModule.M from MulOpposite.op b • x) :=
  tensorRegularRightIso_hom_pure ψ N.rightModule x b

private theorem restrictRightUnitorLocal_leftActionTotal_pure {R : Type u} [CommRing R]
    {A S C : DifferentialGradedAlgebra.{u, u} R} (ψ : C.Hom S)
    (N : DifferentialGraded.Bimodule A S) {n : ℤ} (a : A.grading n)
    (x : N.rightModule.M) (b : S.A) :
    (restrictRightUnitorLocal ψ N).hom.toFun
        (DifferentialGraded.leftActionTotal A C (compTensor N (regularRight ψ)).rightModule
          (compTensor N (regularRight ψ)).leftAction.val (a : A.A)
          ((tensorPure (regularRight ψ) N.rightModule).toLinearMap x b)) =
      DifferentialGraded.leftActionTotal A C (Bimodule.restrictRight ψ N).rightModule
        (Bimodule.restrictRight ψ N).leftAction.val (a : A.A)
        ((restrictRightUnitorLocal ψ N).hom.toFun
          ((tensorPure (regularRight ψ) N.rightModule).toLinearMap x b)) := by
  have hcomm : ∀ (c : S.A) (y : N.rightModule.M),
      DifferentialGraded.leftActionTotal A S N.rightModule N.leftAction.val (a : A.A)
          (MulOpposite.op c • y) =
        MulOpposite.op c •
          DifferentialGraded.leftActionTotal A S N.rightModule N.leftAction.val (a : A.A) y := by
    intro c y
    induction c using DirectSum.Decomposition.inductionOn S.grading with
    | zero => simp
    | add c c' hc hc' => simp only [MulOpposite.op_add, add_smul, map_add, hc, hc']
    | @homogeneous q c =>
      exact DifferentialGraded.leftActionTotal_commutes A S N.rightModule N.leftAction.val
        N.leftAction.property a c y
  rw [compTensor_leftActionTotal_tensorPure N (regularRight ψ) a x b,
    restrictRightUnitorLocal_hom_pure, restrictRightUnitorLocal_hom_pure]
  exact (hcomm b x).symm

noncomputable def compTensorRegularRightIsoLocal {R : Type u} [CommRing R]
    {A S C : DifferentialGradedAlgebra.{u, u} R} (ψ : C.Hom S)
    (N : DifferentialGraded.Bimodule A S) :
    compTensor N (regularRight ψ) ≅ Bimodule.restrictRight ψ N :=
  isoOfRightIso A C (restrictRightUnitorLocal ψ N) fun a y ↦ by
    have hlin : (restrictRightUnitorLocal ψ N).hom.toFun ∘ₗ
        DifferentialGraded.leftActionTotal A C (compTensor N (regularRight ψ)).rightModule
          (compTensor N (regularRight ψ)).leftAction.val a =
        DifferentialGraded.leftActionTotal A C (Bimodule.restrictRight ψ N).rightModule
          (Bimodule.restrictRight ψ N).leftAction.val a ∘ₗ
          (restrictRightUnitorLocal ψ N).hom.toFun := by
      induction a using DirectSum.Decomposition.inductionOn A.grading with
      | zero => simp
      | add a a' ha ha' => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, ha']
      | @homogeneous n a =>
        exact tensorObj_linearMap_ext (regularRight ψ) N.rightModule _ _
          (restrictRightUnitorLocal_leftActionTotal_pure ψ N a)
    exact LinearMap.congr_fun hlin y

noncomputable def tensorObjIsoOfBimoduleIso {R : Type u} [CommRing R]
    {A B : DifferentialGradedAlgebra.{u, u} R} {N N' : DifferentialGraded.Bimodule A B}
    (e : N ≅ N') (M : DifferentialGradedModule.{u, u, u} A) :
    tensorObj N M ≅ tensorObj N' M where
  hom := tensorHomOfBimoduleHom e.hom M
  inv := tensorHomOfBimoduleHom e.inv M
  hom_inv_id := by
    refine tensorObj_hom_ext N M _ _ fun x y ↦ ?_
    change (tensorHomOfBimoduleHom e.inv M).toFun
        ((tensorHomOfBimoduleHom e.hom M).toFun ((tensorPure N M).toLinearMap x y)) =
      (tensorPure N M).toLinearMap x y
    rw [tensorHomOfBimoduleHom_pure, tensorHomOfBimoduleHom_pure]
    have h : e.inv.rightHom.toFun (e.hom.rightHom.toFun y) = y :=
      LinearMap.congr_fun
        (congrArg (fun f : N ⟶ N ↦ f.rightHom.toFun) e.hom_inv_id) y
    rw [h]
  inv_hom_id := by
    refine tensorObj_hom_ext N' M _ _ fun x y ↦ ?_
    change (tensorHomOfBimoduleHom e.hom M).toFun
        ((tensorHomOfBimoduleHom e.inv M).toFun ((tensorPure N' M).toLinearMap x y)) =
      (tensorPure N' M).toLinearMap x y
    rw [tensorHomOfBimoduleHom_pure, tensorHomOfBimoduleHom_pure]
    have h : e.hom.rightHom.toFun (e.inv.rightHom.toFun y) = y :=
      LinearMap.congr_fun
        (congrArg (fun f : N' ⟶ N' ↦ f.rightHom.toFun) e.inv_hom_id) y
    rw [h]

noncomputable def tensorRestrictRightIsoLocal {R : Type u} [CommRing R]
    {A S C : DifferentialGradedAlgebra.{u, u} R} (ψ : C.Hom S)
    (N : DifferentialGraded.Bimodule A S) (M : DifferentialGradedModule.{u, u, u} A) :
    tensorObj (Bimodule.restrictRight ψ N) M ≅ restrictScalars ψ (tensorObj N M) :=
  tensorObjIsoOfBimoduleIso (compTensorRegularRightIsoLocal ψ N).symm M ≪≫
    assocIso N (regularRight ψ) M ≪≫
    tensorRegularRightIso ψ (tensorObj N M)

private lemma tensorRestrictRightIsoLocal_hom_pure {R : Type u} [CommRing R]
    {A S C : DifferentialGradedAlgebra.{u, u} R} (ψ : C.Hom S)
    (N : DifferentialGraded.Bimodule A S) (M : DifferentialGradedModule.{u, u, u} A)
    (x : M.M) (y : N.rightModule.M) :
    (tensorRestrictRightIsoLocal ψ N M).hom.toFun
        ((tensorPure (Bimodule.restrictRight ψ N) M).toLinearMap x y) =
      (tensorPure N M).toLinearMap x y := by
  have hinv_y : (compTensorRegularRightIsoLocal ψ N).inv.rightHom.toFun y =
      (tensorPure (regularRight ψ) N.rightModule).toLinearMap y (1 : S.A) := by
    have h1 : (restrictRightUnitorLocal ψ N).hom.toFun
        ((tensorPure (regularRight ψ) N.rightModule).toLinearMap y (1 : S.A)) = y := by
      have h := restrictRightUnitorLocal_hom_pure ψ N y (1 : S.A)
      rw [MulOpposite.op_one, one_smul] at h
      exact h
    have h2 : (restrictRightUnitorLocal ψ N).inv.toFun
        ((restrictRightUnitorLocal ψ N).hom.toFun
          ((tensorPure (regularRight ψ) N.rightModule).toLinearMap y (1 : S.A))) =
        (tensorPure (regularRight ψ) N.rightModule).toLinearMap y (1 : S.A) :=
      LinearMap.congr_fun
        (congrArg DifferentialGradedModule.Hom.toFun (restrictRightUnitorLocal ψ N).hom_inv_id) _
    change (restrictRightUnitorLocal ψ N).inv.toFun y = _
    conv_lhs => rw [← h1]
    exact h2
  have hstep1 : (tensorHomOfBimoduleHom (compTensorRegularRightIsoLocal ψ N).inv M).toFun
      ((tensorPure (Bimodule.restrictRight ψ N) M).toLinearMap x y) =
      (tensorPure (compTensor N (regularRight ψ)) M).toLinearMap x
        ((tensorPure (regularRight ψ) N.rightModule).toLinearMap y (1 : S.A)) := by
    let y' : (Bimodule.restrictRight ψ N).rightModule.M := y
    have h := tensorHomOfBimoduleHom_pure (compTensorRegularRightIsoLocal ψ N).inv M x y'
    exact h.trans (congrArg ((tensorPure (compTensor N (regularRight ψ)) M).toLinearMap x) hinv_y)
  have hstep2 : (assocForward N (regularRight ψ) M).toFun
      ((tensorPure (compTensor N (regularRight ψ)) M).toLinearMap x
        ((tensorPure (regularRight ψ) N.rightModule).toLinearMap y (1 : S.A))) =
      (tensorPure (regularRight ψ) (tensorObj N M)).toLinearMap
        ((tensorPure N M).toLinearMap x y) (1 : S.A) :=
    assocForward_pure N (regularRight ψ) M x y (1 : S.A)
  have hstep3 : (tensorRegularRightIso ψ (tensorObj N M)).hom.toFun
      ((tensorPure (regularRight ψ) (tensorObj N M)).toLinearMap
        ((tensorPure N M).toLinearMap x y) (1 : S.A)) =
      (tensorPure N M).toLinearMap x y := by
    have h := tensorRegularRightIso_hom_pure ψ (tensorObj N M)
      ((tensorPure N M).toLinearMap x y) (1 : S.A)
    rw [MulOpposite.op_one, one_smul] at h
    exact h
  change (tensorRegularRightIso ψ (tensorObj N M)).hom.toFun
      ((assocForward N (regularRight ψ) M).toFun
        ((tensorHomOfBimoduleHom (compTensorRegularRightIsoLocal ψ N).inv M).toFun
          ((tensorPure (Bimodule.restrictRight ψ N) M).toLinearMap x y))) = _
  rw [hstep1, hstep2, hstep3]

/-- Underlying additive equivalence `AbWrap M.M ⊗[ℤ] R' ≃+ (M ⊗_A (A ⊗_ℤ R')).M` sending
`⟨x⟩ ⊗ₜ r ↦ x ⊗_A (1 ᵍ⊗ₜ r)`. -/
noncomputable def baseChangeTensorAddEquiv (M : DifferentialGradedModule.{0, 0, 0} A) :
    AbWrap M.M ⊗[ℤ] R' ≃+ (tensorObj (DifferentialGraded.Bimodule.baseChange A R') M).M :=
  let abEquiv : AbWrap M.M ≃ₗ[ℤ] M.M :=
    { toFun := AbWrap.val
      invFun := AbWrap.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ zsmul_eq_module_smul M.module c x.val }
  let e1Lin := TensorProduct.congr abEquiv (LinearEquiv.refl ℤ R')
  let e1 : AbWrap M.M ⊗[ℤ] R' ≃+ (M.absoluteTensor (degreeZero ℤ R')).M :=
    { toFun := fun z ↦ e1Lin z
      invFun := fun z ↦ e1Lin.symm z
      left_inv := fun z ↦ e1Lin.toEquiv.left_inv z
      right_inv := fun z ↦ e1Lin.toEquiv.right_inv z
      map_add' := fun a b ↦ e1Lin.map_add' a b }
  let eIso : M.absoluteTensor (degreeZero ℤ R') ≅
      restrictScalars (tensorIncludeRightHom A (degreeZero ℤ R'))
        (tensorObj (DifferentialGraded.Bimodule.baseChange A R') M) :=
    (absBalanceIso A (degreeZero ℤ R') M).symm ≪≫
      tensorRestrictRightIsoLocal (tensorIncludeRightHom A (degreeZero ℤ R'))
        (DifferentialGraded.Bimodule.baseChange A R') M
  let e2 : (M.absoluteTensor (degreeZero ℤ R')).M ≃+
      (tensorObj (DifferentialGraded.Bimodule.baseChange A R') M).M :=
    { toFun := fun z ↦ eIso.hom.toFun z
      invFun := fun z ↦ eIso.inv.toFun z
      left_inv := fun z ↦ congrArg (fun f : M.absoluteTensor (degreeZero ℤ R') ⟶
        M.absoluteTensor (degreeZero ℤ R') ↦ f.toFun z) eIso.hom_inv_id
      right_inv := fun z ↦ congrArg (fun f :
          restrictScalars (tensorIncludeRightHom A (degreeZero ℤ R'))
            (tensorObj (DifferentialGraded.Bimodule.baseChange A R') M) ⟶
          restrictScalars (tensorIncludeRightHom A (degreeZero ℤ R'))
            (tensorObj (DifferentialGraded.Bimodule.baseChange A R') M) ↦
          f.toFun z) eIso.inv_hom_id
      map_add' := fun a b ↦ eIso.hom.toFun.map_add' a b }
  e1.trans e2

lemma baseChangeTensorAddEquiv_tmul (M : DifferentialGradedModule.{0, 0, 0} A)
    (x : M.M) (r : R') :
    baseChangeTensorAddEquiv A R' M ((⟨x⟩ : AbWrap M.M) ⊗ₜ[ℤ] r) =
      (tensorPure (DifferentialGraded.Bimodule.baseChange A R') M).toLinearMap x
        (((1 : A.A) ᵍ⊗ₜ[ℤ] r : A.grading ᵍ⊗[ℤ] (degreeZero ℤ R').grading)) := by
  dsimp only [baseChangeTensorAddEquiv, AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [TensorProduct.congr_tmul]
  change (tensorRestrictRightIsoLocal (tensorIncludeRightHom A (degreeZero ℤ R'))
      (DifferentialGraded.Bimodule.baseChange A R') M).hom.toFun
      ((absBalanceInverse A (degreeZero ℤ R') M).toFun (x ⊗ₜ[ℤ] r)) = _
  rw [show (absBalanceInverse A (degreeZero ℤ R') M).toFun (x ⊗ₜ[ℤ] r) =
      (tensorPure (baseChangeBimodule A (degreeZero ℤ R')) M).toLinearMap x
        (((1 : A.A) ᵍ⊗ₜ[ℤ] r : A.grading ᵍ⊗[ℤ] (degreeZero ℤ R').grading)) from
    absBalanceInverseLinear_tmul A (degreeZero ℤ R') M x r]
  exact tensorRestrictRightIsoLocal_hom_pure (tensorIncludeRightHom A (degreeZero ℤ R'))
    (DifferentialGraded.Bimodule.baseChange A R') M x _

lemma baseChangeTensorAddEquiv_d_tmul (M : DifferentialGradedModule.{0, 0, 0} A)
    (n : ℤ) (x : M.grading n) (r : R') :
    (tensorObj (DifferentialGraded.Bimodule.baseChange A R') M).d
        (baseChangeTensorAddEquiv A R' M ((⟨x.1⟩ : AbWrap M.M) ⊗ₜ[ℤ] r)) =
      baseChangeTensorAddEquiv A R' M ((⟨M.d x.1⟩ : AbWrap M.M) ⊗ₜ[ℤ] r) := by
  let N := DifferentialGraded.Bimodule.baseChange A R'
  let oneTm : N.rightModule.M :=
    ((1 : A.A) ᵍ⊗ₜ[ℤ] r : A.grading ᵍ⊗[ℤ] (degreeZero ℤ R').grading)
  rw [baseChangeTensorAddEquiv_tmul, baseChangeTensorAddEquiv_tmul]
  change (tensorObj N M).d ((tensorPure N M).toLinearMap x.1 oneTm) =
    (tensorPure N M).toLinearMap (M.d x.1) oneTm
  have hmd := (tensorPure N M).map_d n x oneTm
  have hd1 : N.rightModule.d oneTm = 0 := by
    have h1 : (1 : A.A) ∈ A.grading 0 := SetLike.one_mem_graded A.grading
    change (A.baseChange R').d ((1 : A.A) ᵍ⊗ₜ[ℤ] r :
      A.grading ᵍ⊗[ℤ] (degreeZero ℤ R').grading) = 0
    rw [baseChange_d_tmul A R' 0 ⟨1, h1⟩ r, dga_d_one A]
    simp [GradedTensorProduct.tmul, TensorProduct.zero_tmul]
  have hz0 : (n.negOnePow : ℤ) • (0 : (tensorObj N M).M) = 0 := zsmul_zero _
  rw [hmd, hd1, map_zero, hz0, add_zero]

lemma baseChangeTensorAddEquiv_mem_grading (M : DifferentialGradedModule.{0, 0, 0} A)
    (n : ℤ) (x : M.M) (hx : x ∈ M.grading n) (r : R') :
    baseChangeTensorAddEquiv A R' M ((⟨x⟩ : AbWrap M.M) ⊗ₜ[ℤ] r) ∈
      (tensorObj (DifferentialGraded.Bimodule.baseChange A R') M).grading n := by
  rw [baseChangeTensorAddEquiv_tmul]
  have h1r : ((1 : A.A) ᵍ⊗ₜ[ℤ] r : A.grading ᵍ⊗[ℤ] (degreeZero ℤ R').grading) ∈
      (DifferentialGraded.Bimodule.baseChange A R').rightModule.grading 0 :=
    tmul_mem_baseChange_grading A R' 0 1 (SetLike.one_mem_graded A.grading) r
  simpa only [add_zero] using
    (tensorPure (DifferentialGraded.Bimodule.baseChange A R') M).map_grading n 0 ⟨x, hx⟩ ⟨_, h1r⟩

/-- Every degree-`n` element of `M ⊗_A (A ⊗_ℤ R')` is in the `ℤ`-span of `e(⟨x⟩ ⊗ₜ r)` with `x ∈ M.grading n`. -/
lemma mem_grading_tensorObj_baseChange_span (M : DifferentialGradedModule.{0, 0, 0} A) (n : ℤ)
    (z : (tensorObj (DifferentialGraded.Bimodule.baseChange A R') M).M)
    (hz : z ∈ (tensorObj (DifferentialGraded.Bimodule.baseChange A R') M).grading n) :
    z ∈ Submodule.span ℤ {w : (tensorObj (DifferentialGraded.Bimodule.baseChange A R') M).M |
      ∃ (x : M.M) (r : R'), x ∈ M.grading n ∧
        w = baseChangeTensorAddEquiv A R' M ((⟨x⟩ : AbWrap M.M) ⊗ₜ[ℤ] r)} := by
  classical
  let N := DifferentialGraded.Bimodule.baseChange A R'
  let e := baseChangeTensorAddEquiv A R' M
  let S (k : ℤ) : Submodule ℤ (tensorObj N M).M :=
    Submodule.span ℤ {w | ∃ (x : M.M) (r : R'), x ∈ M.grading k ∧
      w = e ((⟨x⟩ : AbWrap M.M) ⊗ₜ[ℤ] r)}
  have hS_le : ∀ k : ℤ, S k ≤ (tensorObj N M).grading k := fun k ↦ by
    rw [Submodule.span_le]
    rintro _ ⟨x, r, hx, rfl⟩
    exact baseChangeTensorAddEquiv_mem_grading A R' M k x hx r
  have hdecomp : ∀ t : AbWrap M.M ⊗[ℤ] R', ∃ (s : Finset ℤ) (f : ℤ → (tensorObj N M).M),
      (∀ k ∈ s, f k ∈ S k) ∧ e t = ∑ k ∈ s, f k := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul x r =>
      let dx := DirectSum.decompose M.grading x.val
      refine ⟨dx.support, fun k ↦ e ((⟨(dx k : M.M)⟩ : AbWrap M.M) ⊗ₜ[ℤ] r), ?_, ?_⟩
      · intro k _
        exact Submodule.subset_span ⟨(dx k : M.M), r, (dx k).2, rfl⟩
      · have hxsum : x.val = ∑ k ∈ dx.support, (dx k : M.M) := by
          simpa [dx] using (DirectSum.sum_support_decompose M.grading x.val).symm
        have hxwrap : x = ∑ k ∈ dx.support, (⟨(dx k : M.M)⟩ : AbWrap M.M) := by
          apply AbWrap.ext
          rw [hxsum]
          let valAdd : AbWrap M.M →+ M.M :=
            { toFun := AbWrap.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
          exact (map_sum valAdd (fun k ↦ (⟨(dx k : M.M)⟩ : AbWrap M.M)) dx.support).symm
        rw [hxwrap, TensorProduct.sum_tmul, map_sum]
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨s₁, f₁, hf₁, he₁⟩ := h₁
      obtain ⟨s₂, f₂, hf₂, he₂⟩ := h₂
      refine ⟨s₁ ∪ s₂, fun k ↦ (if k ∈ s₁ then f₁ k else 0) + (if k ∈ s₂ then f₂ k else 0), ?_, ?_⟩
      · intro k _
        refine add_mem ?_ ?_
        · split_ifs with hk; exact hf₁ k hk; exact (S k).zero_mem
        · split_ifs with hk; exact hf₂ k hk; exact (S k).zero_mem
      · rw [map_add, he₁, he₂, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_ite_mem, Finset.union_inter_cancel_left]
        · rw [Finset.sum_ite_mem, Finset.union_inter_cancel_right]
  obtain ⟨s, f, hf, hzeq⟩ := hdecomp (e.symm z)
  rw [AddEquiv.apply_symm_apply] at hzeq
  let dec := DirectSum.decomposeAddEquiv (tensorObj N M).grading
  have hproj : ((dec z n) : (tensorObj N M).M) =
      if n ∈ s then f n else 0 := by
    rw [hzeq, map_sum]
    have hsum : ((∑ k ∈ s, dec (f k)) n : (tensorObj N M).M) =
        ∑ k ∈ s, ((dec (f k) n) : (tensorObj N M).M) := by
      have h1 := map_sum (DFinsupp.evalAddMonoidHom n) (fun k ↦ dec (f k)) s
      have h2 := map_sum ((tensorObj N M).grading n).subtype.toAddMonoidHom
        (fun k ↦ dec (f k) n) s
      exact (congrArg Subtype.val h1).trans h2
    rw [hsum]
    have hterm : ∀ k ∈ s,
        ((dec (f k) n) : (tensorObj N M).M) =
        if k = n then f n else 0 := by
      intro k hk
      by_cases hkn : k = n
      · subst hkn
        rw [if_pos rfl]
        exact DirectSum.decompose_of_mem_same (tensorObj N M).grading (hS_le k (hf k hk))
      · rw [if_neg hkn]
        exact DirectSum.decompose_of_mem_ne (tensorObj N M).grading (hS_le k (hf k hk)) hkn
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s n]
  have hzn : ((dec z n) : (tensorObj N M).M) = z :=
    DirectSum.decompose_of_mem_same (tensorObj N M).grading hz
  rw [← hzn, hproj]
  split_ifs with hn
  · exact hf n hn
  · exact (S n).zero_mem

end BaseChangeLinearIdent

/-! ## Section 3: Short exact sequences of DG modules give distinguished triangles in `D(A)` -/

section ShortExactTriangle

variable {R : Type*} [CommRing R] {A : DifferentialGradedAlgebra R}

/-- For `f : K ⟶ L`, `g : L ⟶ M` with `f ≫ g = 0`, the canonical DG morphism
`coneModule f ⟶ M` sending `(l, k) ↦ g l`. -/
noncomputable def coneQuotientHom {K L M : DifferentialGradedModule A}
    (f : K ⟶ L) (g : L ⟶ M) (hfg : f ≫ g = 0) : coneModule f ⟶ M where
  toFun := g.toFun.comp ((LinearMap.fst R L.M K.M).comp (cone f).coordinates.toLinearMap)
  map_smul x a := g.map_smul ((cone f).coordinates x).1 a
  map_grading n x hx := g.map_grading n _ (((cone f).grading_iff n x).mp hx).1
  map_d := by
    apply LinearMap.ext; intro x
    change g.toFun ((cone f).coordinates ((coneModule f).d x)).1 =
      M.d (g.toFun ((cone f).coordinates x).1)
    rw [(cone f).differential]
    change g.toFun (L.d ((cone f).coordinates x).1 + f.toFun ((cone f).coordinates x).2) =
      M.d (g.toFun ((cone f).coordinates x).1)
    have h0 : g.toFun (f.toFun ((cone f).coordinates x).2) = 0 := by
      have h1 : (f ≫ g).toFun ((cone f).coordinates x).2 = 0 := by rw [hfg]; rfl
      exact h1
    rw [map_add, h0, add_zero]
    exact LinearMap.congr_fun g.map_d ((cone f).coordinates x).1

lemma coneQuotientHom_comp_inclusion {K L M : DifferentialGradedModule A}
    (f : K ⟶ L) (g : L ⟶ M) (hfg : f ≫ g = 0) :
    coneInclusion f ≫ coneQuotientHom f g hfg = g := by
  apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro l
  change g.toFun ((cone f).coordinates ((coneInclusion f).toFun l)).1 = g.toFun l
  rw [(cone f).inclusion_coordinates]

/-- A short exact sequence `0 → K →[f] L →[g] M → 0` of DG `A`-modules (exact in every degree,
no graded splitting required) makes `coneQuotientHom f g : coneModule f ⟶ M` a quasi-isomorphism. -/
theorem isQuasiIsomorphism_coneQuotientHom {K L M : DifferentialGradedModule A}
    (f : K ⟶ L) (g : L ⟶ M) (hfg : f ≫ g = 0)
    (hf_inj : Function.Injective f.toFun)
    (hg_surj : ∀ (n : ℤ) (m : M.M), m ∈ M.grading n → ∃ l ∈ L.grading n, g.toFun l = m)
    (hexact : ∀ (n : ℤ) (l : L.M), l ∈ L.grading n → g.toFun l = 0 →
      ∃ k ∈ K.grading n, f.toFun k = l) :
    IsQuasiIsomorphism (coneQuotientHom f g hfg) := by
  intro n
  constructor
  · intro m hm hdm
    obtain ⟨l, hl, hgl⟩ := hg_surj n m hm
    have hgdl : g.toFun (L.d l) = 0 := by
      have := LinearMap.congr_fun g.map_d l
      change g.toFun (L.d l) = M.d (g.toFun l) at this
      rw [this, hgl, hdm]
    obtain ⟨k', hk', hfk'⟩ := hexact (n + 1) (L.d l) (L.d_mem n l hl) hgdl
    let x : (coneModule f).M := (cone f).coordinates.symm (l, -k')
    have hx_coord : (cone f).coordinates x = (l, -k') := (cone f).coordinates.apply_symm_apply _
    have hx_mem : x ∈ (coneModule f).grading n := by
      rw [(cone f).grading_iff, hx_coord]
      exact ⟨hl, neg_mem hk'⟩
    have hdk' : K.d k' = 0 := by
      apply hf_inj
      have hd := LinearMap.congr_fun f.map_d k'
      change f.toFun (K.d k') = L.d (f.toFun k') at hd
      rw [hd, hfk', map_zero]
      exact LinearMap.congr_fun L.d_comp_d l
    have hdx : (coneModule f).d x = 0 := by
      apply (cone f).coordinates.injective
      rw [(cone f).differential, hx_coord, map_zero]
      apply Prod.ext
      · change L.d l + f.toFun (-k') = 0
        rw [map_neg, hfk', add_neg_cancel]
      · change -K.d (-k') = 0
        rw [map_neg, hdk', neg_zero, neg_zero]
    refine ⟨x, hx_mem, hdx, 0, Submodule.zero_mem _, ?_⟩
    rw [map_zero]
    change (0 : M.M) = m - g.toFun ((cone f).coordinates x).1
    rw [hx_coord, hgl, sub_self]
  · intro x hx hdx ⟨m, hm, hdm⟩
    obtain ⟨hl, hk⟩ := ((cone f).grading_iff n x).mp hx
    let l := ((cone f).coordinates x).1
    let k := ((cone f).coordinates x).2
    have hdx_coord := (cone f).differential x
    rw [hdx, map_zero] at hdx_coord
    have hdlfk : L.d l + f.toFun k = 0 := (congrArg Prod.fst hdx_coord).symm
    obtain ⟨l', hl', hgl'⟩ := hg_surj (n - 1) m hm
    have hgl_diff : g.toFun (l - L.d l') = 0 := by
      have hd := LinearMap.congr_fun g.map_d l'
      change g.toFun (L.d l') = M.d (g.toFun l') at hd
      have hdm' : M.d m = g.toFun l := hdm
      rw [map_sub, hd, hgl', hdm', sub_self]
    have hl_diff_mem : l - L.d l' ∈ L.grading n := by
      refine sub_mem hl ?_
      have := L.d_mem (n - 1) l' hl'
      rwa [sub_add_cancel] at this
    obtain ⟨k', hk', hfk'⟩ := hexact n (l - L.d l') hl_diff_mem hgl_diff
    have hfk_eq : f.toFun (k + K.d k') = 0 := by
      have hd := LinearMap.congr_fun f.map_d k'
      change f.toFun (K.d k') = L.d (f.toFun k') at hd
      have hdd : L.d (L.d l') = 0 := LinearMap.congr_fun L.d_comp_d l'
      rw [map_add, hd, hfk', map_sub, hdd, sub_zero, add_comm]
      exact hdlfk
    have hdk'_eq : -K.d k' = k := by
      have h0 : k + K.d k' = 0 := hf_inj (by rw [hfk_eq, map_zero])
      exact (eq_neg_of_add_eq_zero_left h0).symm
    let w : (coneModule f).M := (cone f).coordinates.symm (l', k')
    have hw_coord : (cone f).coordinates w = (l', k') := (cone f).coordinates.apply_symm_apply _
    have hw_mem : w ∈ (coneModule f).grading (n - 1) := by
      rw [(cone f).grading_iff, hw_coord]
      exact ⟨hl', by rwa [sub_add_cancel]⟩
    refine ⟨w, hw_mem, ?_⟩
    apply (cone f).coordinates.injective
    rw [(cone f).differential, hw_coord]
    apply Prod.ext
    · change L.d l' + f.toFun k' = l
      rw [hfk']; abel
    · change -K.d k' = k
      exact hdk'_eq

/-- Every exact sequence `0 → K →[f] L →[g] M → 0` of DG `A`-modules (exact in every degree)
gives a distinguished triangle `K → L → M → K[1]` in `derivedCategory' A`. -/
theorem exists_distTriang_of_shortExact {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, u} R}
    {K L M : DifferentialGradedModule.{u, u, u} A}
    (f : K ⟶ L) (g : L ⟶ M) (hfg : f ≫ g = 0)
    (hf_inj : Function.Injective f.toFun)
    (hg_surj : ∀ (n : ℤ) (m : M.M), m ∈ M.grading n → ∃ l ∈ L.grading n, g.toFun l = m)
    (hexact : ∀ (n : ℤ) (l : L.M), l ∈ L.grading n → g.toFun l = 0 →
      ∃ k ∈ K.grading n, f.toFun k = l) :
    ∃ δ : (toD' A).obj M ⟶ ((toD' A).obj K)⟦(1 : ℤ)⟧,
      Triangle.mk ((toD' A).map f) ((toD' A).map g) δ ∈
        distTriang (derivedCategory' A) := by
  let q : coneModule f ⟶ M := coneQuotientHom f g hfg
  have hqi : QuasiIso ((forgetToCochainComplex A).map q) :=
    quasiIso_of_isQuasiIsomorphism q (isQuasiIsomorphism_coneQuotientHom f g hfg hf_inj hg_surj hexact)
  have hqiso : IsIso ((toD' A).map q) :=
    (isIso_q_map_toHomotopyCategory_map_iff A q).2 hqi
  let e3 : (toD' A).obj (coneModule f) ≅ (toD' A).obj M :=
    @asIso _ _ _ _ ((toD' A).map q) hqiso
  obtain ⟨L', M', f', g', hfg', _, _, e_cone, _, _⟩ :=
    exists_associatedTriangle_iso_mappingConeTriangle f
  have hT_adm : associatedTriangle A f' g' hfg' ∈ distTriang (HomotopyCategory A) :=
    associatedTriangle_mem_distTriang A f' g' hfg'
  have hT_distK : mappingConeTriangle f ∈ distTriang (HomotopyCategory A) :=
    isomorphic_distinguished _ hT_adm _ e_cone.symm
  have hT_distD : ((quasiIsomorphisms' A).Q).mapTriangle.obj (mappingConeTriangle f) ∈
      distTriang (derivedCategory' A) :=
    ((quasiIsomorphisms' A).Q).map_distinguished _ hT_distK
  let δ : (toD' A).obj M ⟶ ((toD' A).obj K)⟦(1 : ℤ)⟧ :=
    e3.inv ≫ (((quasiIsomorphisms' A).Q).mapTriangle.obj (mappingConeTriangle f)).mor₃
  refine ⟨δ, isomorphic_distinguished _ hT_distD _ ?_⟩
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e3.symm ?_ ?_ ?_
  · simp [mappingConeTriangle, toD']
  · simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom]
    have hcomp : (toD' A).map (coneInclusion f) ≫ e3.hom = (toD' A).map g := by
      change (toD' A).map (coneInclusion f) ≫ (toD' A).map q = _
      rw [← Functor.map_comp, coneQuotientHom_comp_inclusion]
    change (toD' A).map g ≫ e3.inv = 𝟙 _ ≫ (toD' A).map (coneInclusion f)
    rw [Category.id_comp]
    rw [← hcomp, Category.assoc, e3.hom_inv_id, Category.comp_id]
  · change δ ≫ (CategoryTheory.shiftFunctor (derivedCategory' A) 1).map (𝟙 _) =
      e3.inv ≫ (((quasiIsomorphisms' A).Q).mapTriangle.obj (mappingConeTriangle f)).mor₃
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl

end ShortExactTriangle

/-! ## Section 4: Mod-`p` distinguished triangle for prime-torsion-free DG `ℤ`-algebras -/

section ModPTriangle

variable (A : DifferentialGradedAlgebra.{0, 0} ℤ)

/-- Property: `p • x = 0 → x = 0` (`nsmul`, diamond-free!) for every prime `p`. -/
def PrimeTorsionFree (M : DifferentialGradedModule.{0, 0, 0} A) : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ x : M.M, p • x = 0 → x = 0

/-- Every module with a property-(P) filtration over a prime-torsion-free DG `ℤ`-algebra is
prime-torsion-free. -/
theorem primeTorsionFree_of_propertyPFiltration
    (hA : ∀ (p : ℕ), p.Prime → ∀ a : A.A, p • a = 0 → a = 0)
    {P : DifferentialGradedModule.{0, 0, 0} A} (F : PropertyPFiltration P) :
    PrimeTorsionFree A P := by
  refine propertyPFiltration_induction (PrimeTorsionFree A) ?_ ?_ ?_ ?_ ?_ F
  · intro M M' e hM p hp x hx
    have h1 : p • e.inv.toFun x = 0 := by
      rw [← map_nsmul, hx, map_zero]
    have h2 : e.inv.toFun x = 0 := hM p hp _ h1
    have hx' : e.hom.toFun (e.inv.toFun x) = x := by
      have hc := congrArg DifferentialGradedModule.Hom.toFun e.inv_hom_id
      exact LinearMap.congr_fun hc x
    rw [← hx', h2, map_zero]
  · intro ι _ k p hp x hx
    let e := directSumObjIsoDirectSumShifts A k
    have h1 : p • e.inv.toFun x = 0 := by
      rw [← map_nsmul, hx, map_zero]
    let y : ⨁ j, (shift (regularModule A) (k j)).M := e.inv.toFun x
    have h2 : y = 0 := by
      apply DFinsupp.ext; intro i
      have hi : p • (y i) = 0 := by
        have hcomp : DFinsupp.evalAddMonoidHom i (p • y) = 0 :=
          congrArg (fun z : ⨁ j, (shift (regularModule A) (k j)).M ↦ z i) h1
        rw [map_nsmul] at hcomp
        exact hcomp
      exact hA p hp (y i) hi
    have hx' : e.hom.toFun (e.inv.toFun x) = x := by
      have hc := congrArg DifferentialGradedModule.Hom.toFun e.inv_hom_id
      exact LinearMap.congr_fun hc x
    rw [← hx']
    change e.hom.toFun y = 0
    rw [h2, map_zero]
  · intro N hN p hp x hx
    let y : ⨁ j : ULift.{0} ℕ, (N j.down).M := x
    change y = 0
    apply DFinsupp.ext; intro n
    have hn : p • (y n) = 0 := by
      have hcomp : DFinsupp.evalAddMonoidHom n (p • y) = 0 :=
        congrArg (fun z : ⨁ j : ULift.{0} ℕ, (N j.down).M ↦ z n) hx
      rw [map_nsmul] at hcomp
      exact hcomp
    exact hN n.down p hp (y n) hn
  · intro K L M i q hiq hK hM p hp x hx
    have hq0 : q.toFun x = 0 := by
      apply hM p hp
      rw [← map_nsmul, hx, map_zero]
    have hmem : x ∈ LinearMap.range i.toFun := by
      rw [hiq.exact]
      exact LinearMap.mem_ker.mpr hq0
    obtain ⟨k, hk⟩ := hmem
    have hik : i.toFun (p • k) = 0 := by
      rw [map_nsmul, hk, hx]
    have hk0 : p • k = 0 := hiq.injective (by rw [hik, map_zero])
    have hk' : k = 0 := hK p hp k hk0
    rw [← hk, hk', map_zero]
  · intro K L M i q hiq _ hL p hp x hx
    obtain ⟨s, hs⟩ := hiq.admissibleEpi
    have hsx : s.toFun x = 0 := by
      apply hL p hp
      rw [← map_nsmul, hx, map_zero]
    rw [← hs x, hsx, map_zero]

/-- The canonical unit map `M ⟶ res(M ⊗_A (A ⊗_ℤ R'))` sends `x ↦ e(⟨x⟩ ⊗ₜ 1)`. -/
noncomputable def toBaseChangeUnitHom (R' : Type 0) [CommRing R']
    (M : DifferentialGradedModule.{0, 0, 0} A) :
    M ⟶ restrictScalars (A.toBaseChange R')
      (tensorObj (DifferentialGraded.Bimodule.baseChange A R') M) :=
  (tensorRegularAdjRestrictScalars (A.toBaseChange R')).unit.app M

lemma toBaseChangeUnitHom_apply (R' : Type 0) [CommRing R']
    (M : DifferentialGradedModule.{0, 0, 0} A) (x : M.M) :
    (toBaseChangeUnitHom A R' M).toFun x =
      baseChangeTensorAddEquiv A R' M ((⟨x⟩ : AbWrap M.M) ⊗ₜ[ℤ] (1 : R')) := by
  have h := tensorRegularAdj_unit_apply (A.toBaseChange R') M x
  rw [baseChangeTensorAddEquiv_tmul]
  exact h

/-- For a prime `p`, the unit map `P ⟶ res(P ⊗_A (A ⊗_ℤ ZMod p))` sits in a short exact sequence
`0 → P →[p·] P → res(P ⊗_A (A ⊗_ℤ ZMod p)) → 0` whenever `P` is prime-torsion-free. -/
theorem exists_modP_distTriang_of_module
    {P : DifferentialGradedModule.{0, 0, 0} A} (hP : PrimeTorsionFree A P)
    (p : ℕ) [Fact p.Prime] :
    ∃ δ : (toD' A).obj
        (restrictScalars (A.toBaseChange (ZMod p))
          (tensorObj (DifferentialGraded.Bimodule.baseChange A (ZMod p)) P)) ⟶
        ((toD' A).obj P)⟦(1 : ℤ)⟧,
      Triangle.mk ((toD' A).map (p • 𝟙 P))
        ((toD' A).map (toBaseChangeUnitHom A (ZMod p) P)) δ ∈
        distTriang (derivedCategory' A) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let f : P ⟶ P := p • 𝟙 P
  let g := toBaseChangeUnitHom A (ZMod p) P
  let e := baseChangeTensorAddEquiv A (ZMod p) P
  have hf_apply : ∀ x : P.M, f.toFun x = p • x := fun x ↦ by
    have hadd := AddMonoidHom.map_nsmul
      ({ toFun := fun h : P ⟶ P ↦ h.toFun x
         map_zero' := rfl
         map_add' := fun _ _ ↦ rfl } : (P ⟶ P) →+ P.M) p (𝟙 P)
    exact hadd
  have hfg : f ≫ g = 0 := by
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
    change g.toFun (f.toFun x) = 0
    rw [hf_apply, toBaseChangeUnitHom_apply]
    have htm : ((⟨p • x⟩ : AbWrap P.M) ⊗ₜ[ℤ] (1 : ZMod p)) = 0 := by
      have h1 : (⟨p • x⟩ : AbWrap P.M) = (p : ℤ) • (⟨x⟩ : AbWrap P.M) :=
        AbWrap.ext (by change p • x = (p : ℤ) • x; rw [natCast_zsmul])
      rw [h1, TensorProduct.smul_tmul, zsmul_eq_mul, mul_one,
        (ZMod.intCast_zmod_eq_zero_iff_dvd (p : ℤ) p).mpr dvd_rfl, TensorProduct.tmul_zero]
    rw [htm, map_zero]
  have hf_inj : Function.Injective f.toFun := fun x y hxy ↦ by
    rw [hf_apply, hf_apply] at hxy
    exact sub_eq_zero.mp (hP p hp (x - y) (by rw [smul_sub]; exact sub_eq_zero.mpr hxy))
  have hg_surj : ∀ (n : ℤ) (m : (tensorObj (DifferentialGraded.Bimodule.baseChange A (ZMod p)) P).M),
      m ∈ (tensorObj (DifferentialGraded.Bimodule.baseChange A (ZMod p)) P).grading n →
      ∃ l ∈ P.grading n, g.toFun l = m := by
    intro n m hm
    have hspan := mem_grading_tensorObj_baseChange_span A (ZMod p) P n m hm
    refine Submodule.span_induction
      (p := fun w _ ↦ ∃ l ∈ P.grading n, g.toFun l = w) ?_ ?_ ?_ ?_ hspan
    · rintro _ ⟨x, a, hx, rfl⟩
      refine ⟨a.val • x, nsmul_mem hx _, ?_⟩
      rw [toBaseChangeUnitHom_apply]
      congr 1
      have h1 : (⟨a.val • x⟩ : AbWrap P.M) = (a.val : ℤ) • (⟨x⟩ : AbWrap P.M) :=
        AbWrap.ext (by change a.val • x = (a.val : ℤ) • x; rw [natCast_zsmul])
      rw [h1, TensorProduct.smul_tmul, zsmul_eq_mul, mul_one, Int.cast_natCast,
        ZMod.natCast_zmod_val]
    · exact ⟨0, Submodule.zero_mem _, map_zero _⟩
    · rintro _ _ _ _ ⟨l₁, hl₁, rfl⟩ ⟨l₂, hl₂, rfl⟩
      exact ⟨l₁ + l₂, add_mem hl₁ hl₂, map_add _ _ _⟩
    · rintro c _ _ ⟨l, hl, rfl⟩
      refine ⟨c • l, zsmul_mem hl c, ?_⟩
      rw [← zsmul_eq_module_smul (tensorObj (DifferentialGraded.Bimodule.baseChange A (ZMod p)) P).module c]
      exact AddMonoidHom.map_zsmul g.toFun.toAddMonoidHom c l
  have hexact : ∀ (n : ℤ) (l : P.M), l ∈ P.grading n → g.toFun l = 0 →
      ∃ k ∈ P.grading n, f.toFun k = l := by
    intro n l hl hgl
    rw [toBaseChangeUnitHom_apply] at hgl
    have htmul : ((⟨l⟩ : AbWrap P.M) ⊗ₜ[ℤ] (1 : ZMod p)) = 0 :=
      e.injective (by rw [hgl, map_zero])
    obtain ⟨k, hk⟩ := mem_range_nsmul_of_tmul_zmod_eq_zero p (⟨l⟩ : AbWrap P.M) htmul
    have hk_val : p • k.val = l := congrArg AbWrap.val hk
    let dec := DirectSum.decomposeLinearEquiv P.grading
    let kn : P.M := (dec k.val n : P.M)
    have hkn_mem : kn ∈ P.grading n := (dec k.val n).2
    have hkn : p • kn = l := by
      have hdecomp : dec (p • k.val) n = dec l n := congrArg (fun z ↦ dec z n) hk_val
      have hl_eq : (dec l n : P.M) = l := by
        change (DirectSum.decompose P.grading l n : P.M) = l
        rw [DirectSum.decompose_of_mem_same P.grading hl]
      have hpk_eq : (dec (p • k.val) n : P.M) = p • kn := by
        rw [map_nsmul]; rfl
      rw [← hl_eq, ← hdecomp, hpk_eq]
    exact ⟨kn, hkn_mem, by rw [hf_apply]; exact hkn⟩
  exact exists_distTriang_of_shortExact f g hfg hf_inj hg_surj hexact

/-- **Mod-`p` distinguished triangle in `D(A)`**: for any prime-torsion-free DG `ℤ`-algebra `A`,
any prime `p`, and any `X : derivedCategory' A`, there is a distinguished triangle
`X →[p • 𝟙 X] X → res(X ⊗_A^L (A ⊗_ℤ ZMod p)) → X[1]`. -/
theorem exists_modP_distTriang
    (hA : ∀ (p : ℕ), p.Prime → ∀ a : A.A, p • a = 0 → a = 0)
    (p : ℕ) [Fact p.Prime] (X : derivedCategory' A) :
    ∃ (g : X ⟶ (derivedRestriction (A.toBaseChange (ZMod p))).obj
        ((derivedBaseChangeFunctor A (ZMod p)).obj X))
      (δ : (derivedRestriction (A.toBaseChange (ZMod p))).obj
        ((derivedBaseChangeFunctor A (ZMod p)).obj X) ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk (p • 𝟙 X) g δ ∈ distTriang (derivedCategory' A) := by
  obtain ⟨M, rfl⟩ := (Localization.Construction.objEquiv (quasiIsomorphisms' A)).surjective X
  obtain ⟨P, q, hq, ⟨F⟩⟩ := exists_propertyP_resolution A M.as
  have hP_orth : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P) :=
    leftOrthogonal_acyclic_of_propertyP F
  have hP_tf : PrimeTorsionFree A P := primeTorsionFree_of_propertyPFiltration A hA F
  have hqiso : IsIso ((toD' A).map q) :=
    (isIso_q_map_toHomotopyCategory_map_iff A q).2 hq
  let eX : (toD' A).obj P ≅
      (Localization.Construction.objEquiv (quasiIsomorphisms' A)) M := by
    rw [Localization.Construction.objEquiv_apply]
    exact @asIso _ _ _ _ ((toD' A).map q) hqiso
  let ePlain : (derivedBaseChangeFunctor A (ZMod p)).obj ((toD' A).obj P) ≅
      (toD' (A.baseChange (ZMod p))).obj
        (tensorObj (DifferentialGraded.Bimodule.baseChange A (ZMod p)) P) :=
    derivedTensorObjIsoPlain (DifferentialGraded.Bimodule.baseChange A (ZMod p)) P hP_orth
  let eRes : (derivedRestriction (A.toBaseChange (ZMod p))).obj
        ((derivedBaseChangeFunctor A (ZMod p)).obj
          ((Localization.Construction.objEquiv (quasiIsomorphisms' A)) M)) ≅
      (toD' A).obj
        (restrictScalars (A.toBaseChange (ZMod p))
          (tensorObj (DifferentialGraded.Bimodule.baseChange A (ZMod p)) P)) :=
    (derivedRestriction (A.toBaseChange (ZMod p))).mapIso
      ((derivedBaseChangeFunctor A (ZMod p)).mapIso eX.symm ≪≫ ePlain) ≪≫
      (derivedRestrictionFactorization (A.toBaseChange (ZMod p))).app _ ≪≫
      ((quasiIsomorphisms' A).Q).mapIso
        ((restrictScalarsHomotopyFunctorIso (A.toBaseChange (ZMod p))).app _)
  obtain ⟨δP, hTP⟩ := exists_modP_distTriang_of_module A hP_tf p
  let g := eX.inv ≫ (toD' A).map (toBaseChangeUnitHom A (ZMod p) P) ≫ eRes.inv
  let δ := eRes.hom ≫ δP ≫ eX.hom⟦(1 : ℤ)⟧'
  refine ⟨g, δ, isomorphic_distinguished _ hTP _ ?_⟩
  refine Triangle.isoMk _ _ eX.symm eX.symm eRes ?_ ?_ ?_
  · simp [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  · simp [g, Category.assoc]
  · simp [δ, Category.assoc]

end ModPTriangle

/-! ## Section 5: Universal `ℚ`-telescope distinguished triangle -/

section RatTelescopeTriangle

variable (A : DifferentialGradedAlgebra.{0, 0} ℤ)

/-- Shift-difference endomorphism `σ` on `⨁_{n : ℕ} M` sending `ι_n x ↦ ι_n x - ι_{n+1} ((n+1) • x)`. -/
noncomputable def ratTelescopeShift (M : DifferentialGradedModule.{0, 0, 0} A) :
    directSumObj (fun _ : ℕ ↦ M) ⟶ directSumObj (fun _ : ℕ ↦ M) :=
  directSumDesc (fun _ : ℕ ↦ M) fun n ↦
    directSumInj (fun _ : ℕ ↦ M) n - (n + 1) • directSumInj (fun _ : ℕ ↦ M) (n + 1)

/-- Evaluation map `π : ⨁_{n : ℕ} M ⟶ res(M ⊗_A (A ⊗_ℤ ℚ))` sending
`ι_n x ↦ e(⟨x⟩ ⊗ₜ (n! : ℚ)⁻¹)`. -/
noncomputable def ratTelescopeEval (M : DifferentialGradedModule.{0, 0, 0} A) :
    directSumObj (fun _ : ℕ ↦ M) ⟶
      restrictScalars (A.toBaseChange ℚ)
        (tensorObj (DifferentialGraded.Bimodule.baseChange A ℚ) M) :=
  directSumDesc (fun _ : ℕ ↦ M) fun n ↦
    { toFun :=
        { toFun := fun x ↦ baseChangeTensorAddEquiv A ℚ M
            ((⟨x⟩ : AbWrap M.M) ⊗ₜ[ℤ] ((n.factorial : ℚ)⁻¹))
          map_add' := fun x y ↦ by
            have h : (⟨x + y⟩ : AbWrap M.M) = ⟨x⟩ + ⟨y⟩ := rfl
            rw [h, TensorProduct.add_tmul, map_add]
          map_smul' := fun c x ↦ by
            have h : (⟨@HSMul.hSMul ℤ M.M M.M (@instHSMul ℤ M.M M.module.toSMul) c x⟩ : AbWrap M.M) =
                c • (⟨x⟩ : AbWrap M.M) :=
              AbWrap.ext (zsmul_eq_module_smul M.module c x).symm
            dsimp only [RingHom.id_apply]
            rw [h, ← TensorProduct.smul_tmul',
              ← zsmul_eq_module_smul
                (tensorObj (DifferentialGraded.Bimodule.baseChange A ℚ) M).module c,
              map_zsmul (baseChangeTensorAddEquiv A ℚ M) c] }
      map_smul := fun x a ↦ by
        let N := DifferentialGraded.Bimodule.baseChange A ℚ
        let oneTm : N.rightModule.M :=
          ((1 : A.A) ᵍ⊗ₜ[ℤ] ((n.factorial : ℚ)⁻¹) : A.grading ᵍ⊗[ℤ] (degreeZero ℤ ℚ).grading)
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [baseChangeTensorAddEquiv_tmul, baseChangeTensorAddEquiv_tmul]
        change (tensorPure N M).toLinearMap (MulOpposite.op a • x) oneTm =
          MulOpposite.op ((A.toBaseChange ℚ).toAlgebraHom a) •
            (tensorPure N M).toLinearMap x oneTm
        rw [tensorPure_balance_total N M x a oneTm]
        have hright : MulOpposite.op ((A.toBaseChange ℚ).toAlgebraHom a) •
            (tensorPure N M).toLinearMap x oneTm =
            (tensorPure N M).toLinearMap x
              (MulOpposite.op ((A.toBaseChange ℚ).toAlgebraHom a) • oneTm) :=
          ((tensorPure N M).map_right x oneTm ((A.toBaseChange ℚ).toAlgebraHom a)).symm
        rw [hright]
        congr 1
        clear hright
        induction a using DirectSum.Decomposition.inductionOn A.grading with
        | zero => simp [map_zero, MulOpposite.op_zero, zero_smul]
        | add a₁ a₂ h₁ h₂ => simp [map_add, MulOpposite.op_add, add_smul, h₁, h₂]
        | @homogeneous p a =>
          rw [DifferentialGraded.leftActionTotal_apply A (A.baseChange ℚ) N.rightModule N.leftAction.val p a]
          have hmem : oneTm ∈ N.rightModule.grading 0 :=
            tmul_mem_baseChange_grading A ℚ 0 1 (SetLike.one_mem_graded A.grading) _
          have ht := DifferentialGradedModule.totalizeCochain_apply (A.baseChange ℚ) N.rightModule
            p 0 (N.leftAction.val.action p a) ⟨oneTm, hmem⟩
          rw [ht]
          let y : A.grading ᵍ⊗[ℤ] (degreeZero ℤ ℚ).grading :=
            ((1 : A.A) ᵍ⊗ₜ[ℤ] ((n.factorial : ℚ)⁻¹) : A.grading ᵍ⊗[ℤ] (degreeZero ℤ ℚ).grading)
          change ((a.1 ᵍ⊗ₜ[ℤ] (1 : ℚ) : A.grading ᵍ⊗[ℤ] (degreeZero ℤ ℚ).grading) * y) =
            (y * (a.1 ᵍ⊗ₜ[ℤ] (1 : ℚ) : A.grading ᵍ⊗[ℤ] (degreeZero ℤ ℚ).grading))
          have hq0 : ((n.factorial : ℚ)⁻¹) ∈ (degreeZero ℤ ℚ).grading 0 := by simp [degreeZeroGrading]
          have hL : ((a.1 ᵍ⊗ₜ[ℤ] (1 : ℚ) : A.grading ᵍ⊗[ℤ] (degreeZero ℤ ℚ).grading) * y) =
              ((a.1 ᵍ⊗ₜ[ℤ] ((n.factorial : ℚ)⁻¹) : A.grading ᵍ⊗[ℤ] (degreeZero ℤ ℚ).grading)) := by
            simpa [y, mul_one] using tmul_one_mul_tmul A (degreeZero ℤ ℚ) a.1 1 ((n.factorial : ℚ)⁻¹)
          have hR : (y * (a.1 ᵍ⊗ₜ[ℤ] (1 : ℚ) : A.grading ᵍ⊗[ℤ] (degreeZero ℤ ℚ).grading)) =
              ((a.1 ᵍ⊗ₜ[ℤ] ((n.factorial : ℚ)⁻¹) : A.grading ᵍ⊗[ℤ] (degreeZero ℤ ℚ).grading)) := by
            simpa [y, one_mul, mul_one] using
              GradedTensorProduct.tmul_coe_mul_coe_tmul A.grading (degreeZero ℤ ℚ).grading
                (1 : A.A) ⟨((n.factorial : ℚ)⁻¹), hq0⟩ a (1 : ℚ)
          exact hL.trans hR.symm
      map_grading := fun deg x hx ↦
        baseChangeTensorAddEquiv_mem_grading A ℚ M deg x hx _
      map_d := LinearMap.ext fun x ↦ by
        induction x using DirectSum.Decomposition.inductionOn M.grading with
        | zero => simp [map_zero]
        | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | @homogeneous p x =>
          exact (baseChangeTensorAddEquiv_d_tmul A ℚ M p x _).symm }

lemma ratTelescopeShift_of (M : DifferentialGradedModule.{0, 0, 0} A) (n : ℕ) (x : M.M) :
    ((ratTelescopeShift A M).toFun (DirectSum.of (fun _ : ℕ ↦ M.M) n x) : ⨁ _ : ℕ, M.M) =
      DirectSum.of (fun _ : ℕ ↦ M.M) n x -
        DirectSum.of (fun _ : ℕ ↦ M.M) (n + 1) ((n + 1) • x) := by
  have h := LinearMap.congr_fun
    (congrArg DifferentialGradedModule.Hom.toFun (directSumInj_comp_directSumDesc (fun _ : ℕ ↦ M)
      (fun k ↦ directSumInj (fun _ : ℕ ↦ M) k -
        (k + 1) • directSumInj (fun _ : ℕ ↦ M) (k + 1)) n)) x
  let ev : (M ⟶ directSumObj (fun _ : ℕ ↦ M)) →+ (directSumObj (fun _ : ℕ ↦ M)).M :=
    { toFun := fun f ↦ f.toFun x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hns : ((n + 1) • directSumInj (fun _ : ℕ ↦ M) (n + 1)).toFun x =
      (n + 1) • (directSumInj (fun _ : ℕ ↦ M) (n + 1)).toFun x :=
    AddMonoidHom.map_nsmul ev (n + 1) (directSumInj (fun _ : ℕ ↦ M) (n + 1))
  have hsub : (directSumInj (fun _ : ℕ ↦ M) n -
      (n + 1) • directSumInj (fun _ : ℕ ↦ M) (n + 1)).toFun x =
      (directSumInj (fun _ : ℕ ↦ M) n).toFun x -
        ((n + 1) • directSumInj (fun _ : ℕ ↦ M) (n + 1)).toFun x :=
    map_sub ev _ _
  have h' : (ratTelescopeShift A M).toFun (DirectSum.of (fun _ : ℕ ↦ M.M) n x) =
      DirectSum.of (fun _ : ℕ ↦ M.M) n x - (n + 1) • DirectSum.of (fun _ : ℕ ↦ M.M) (n + 1) x := by
    rw [hsub, hns] at h
    exact h
  simpa [map_nsmul] using h'

lemma ratTelescopeEval_of (M : DifferentialGradedModule.{0, 0, 0} A) (n : ℕ) (x : M.M) :
    (ratTelescopeEval A M).toFun (DirectSum.of (fun _ : ℕ ↦ M.M) n x) =
      baseChangeTensorAddEquiv A ℚ M ((⟨x⟩ : AbWrap M.M) ⊗ₜ[ℤ] ((n.factorial : ℚ)⁻¹)) := by
  change (directSumInj (fun _ : ℕ ↦ M) n ≫ ratTelescopeEval A M).toFun x = _
  rw [ratTelescopeEval, directSumInj_comp_directSumDesc]
  rfl

/-- Pushing `of n x` to `of (n + k) (((n+k)! / n!) • x)` differs by an element in `range σ`. -/
lemma of_sub_push_mem_range_ratTelescopeShift (M : DifferentialGradedModule.{0, 0, 0} A)
    (deg : ℤ) (n : ℕ) (k : ℕ) (x : M.M) (hx : x ∈ M.grading deg) :
    ∃ w : ⨁ _ : ℕ, M.M, w ∈ (directSumObj (fun _ : ℕ ↦ M)).grading deg ∧
      ((ratTelescopeShift A M).toFun w : ⨁ _ : ℕ, M.M) =
        DirectSum.of (fun _ : ℕ ↦ M.M) n x -
          DirectSum.of (fun _ : ℕ ↦ M.M) (n + k) (((n + k).factorial / n.factorial) • x) := by
  induction k with
  | zero =>
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero, Nat.add_zero, Nat.div_self (Nat.factorial_pos n), one_smul, sub_self]
  | succ k ih =>
    obtain ⟨w, hw, hweq⟩ := ih
    let c : ℕ := (n + k).factorial / n.factorial
    have hc_mul : (n + k + 1) * c = (n + (k + 1)).factorial / n.factorial := by
      have hdvd : n.factorial ∣ (n + k).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right n k)
      calc (n + k + 1) * ((n + k).factorial / n.factorial)
          = ((n + k + 1) * (n + k).factorial) / n.factorial := (Nat.mul_div_assoc _ hdvd).symm
        _ = (n + (k + 1)).factorial / n.factorial := by
              rw [← Nat.add_assoc, Nat.factorial_succ]
    let step : ⨁ _ : ℕ, M.M := DirectSum.of (fun _ : ℕ ↦ M.M) (n + k) (c • x)
    have hstep_mem : step ∈ (directSumObj (fun _ : ℕ ↦ M)).grading deg :=
      of_mem_directSumGrading (fun _ : ℕ ↦ M) (n + k) (nsmul_mem hx _)
    refine ⟨w + step, add_mem hw hstep_mem, ?_⟩
    rw [map_add, hweq, ratTelescopeShift_of]
    have hcoeff : (n + k + 1) • (c • x) = ((n + (k + 1)).factorial / n.factorial) • x := by
      rw [← mul_smul, hc_mul]
    rw [hcoeff]
    change DirectSum.of (fun _ : ℕ ↦ M.M) n x -
        DirectSum.of (fun _ : ℕ ↦ M.M) (n + k) (c • x) +
        (DirectSum.of (fun _ : ℕ ↦ M.M) (n + k) (c • x) -
          DirectSum.of (fun _ : ℕ ↦ M.M) (n + k + 1)
            (((n + (k + 1)).factorial / n.factorial) • x)) = _
    abel

/-- Universal `ℚ`-telescope short exact sequence gives a distinguished triangle for any DG `A`-module. -/
theorem exists_ratTelescope_distTriang_of_module (M : DifferentialGradedModule.{0, 0, 0} A) :
    ∃ δ : (toD' A).obj
        (restrictScalars (A.toBaseChange ℚ)
          (tensorObj (DifferentialGraded.Bimodule.baseChange A ℚ) M)) ⟶
        ((toD' A).obj (directSumObj (fun _ : ℕ ↦ M)))⟦(1 : ℤ)⟧,
      Triangle.mk ((toD' A).map (ratTelescopeShift A M))
        ((toD' A).map (ratTelescopeEval A M)) δ ∈
        distTriang (derivedCategory' A) := by
  classical
  let σ := ratTelescopeShift A M
  let π := ratTelescopeEval A M
  let e := baseChangeTensorAddEquiv A ℚ M
  have hσπ : σ ≫ π = 0 := by
    apply DifferentialGradedModule.Hom.ext
    apply LinearMap.ext; intro u
    change π.toFun (σ.toFun u) = 0
    have hcomp : ∀ (n : ℕ) (x : M.M),
        π.toFun (σ.toFun (DirectSum.of (fun _ : ℕ ↦ M.M) n x)) = 0 := by
      intro n x
      rw [ratTelescopeShift_of, map_sub, ratTelescopeEval_of, ratTelescopeEval_of, ← map_sub]
      have h1 : (⟨(n + 1) • x⟩ : AbWrap M.M) = ((n + 1 : ℕ) : ℤ) • (⟨x⟩ : AbWrap M.M) :=
        AbWrap.ext (by change (n + 1) • x = ((n + 1 : ℕ) : ℤ) • x; rw [natCast_zsmul])
      rw [h1, TensorProduct.smul_tmul, zsmul_eq_mul, ← TensorProduct.tmul_sub]
      have hq : ((n.factorial : ℚ)⁻¹ - (((n + 1 : ℕ) : ℤ) : ℚ) * (((n + 1).factorial : ℚ)⁻¹)) = 0 := by
        rw [Nat.factorial_succ, Int.cast_natCast, Nat.cast_mul, mul_inv]
        have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        field_simp [hne]
        ring
      rw [hq, TensorProduct.tmul_zero, map_zero]
    let u' : ⨁ _ : ℕ, M.M := u
    change π.toFun (σ.toFun u') = 0
    have hsum : u' = ∑ i ∈ u'.support, DirectSum.of (fun _ : ℕ ↦ M.M) i (u' i) :=
      (DirectSum.sum_support_of u').symm
    conv_lhs => rw [hsum]
    rw [map_sum, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ hcomp i (u' i)
  have hσ_inj : Function.Injective σ.toFun := by
    intro u v huv
    suffices h0 : ∀ w : ⨁ _ : ℕ, M.M, σ.toFun w = 0 → w = 0 by
      exact sub_eq_zero.mp (h0 (u - v) (by rw [map_sub, huv, sub_self]))
    intro w hw
    by_contra hw0
    have hne : w.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (by simpa [DFinsupp.support_eq_empty] using hw0)
    let n₀ := w.support.min' hne
    have hn₀_mem : n₀ ∈ w.support := Finset.min'_mem _ hne
    let σw : ⨁ _ : ℕ, M.M := σ.toFun w
    have hcoord : σw n₀ = w n₀ := by
      have hsum : σw = ∑ i ∈ w.support,
          (DirectSum.of (fun _ : ℕ ↦ M.M) i (w i) -
            DirectSum.of (fun _ : ℕ ↦ M.M) (i + 1) ((i + 1) • w i)) := by
        have hwsum : w = ∑ i ∈ w.support, DirectSum.of (fun _ : ℕ ↦ M.M) i (w i) :=
          (DirectSum.sum_support_of w).symm
        change (σ.toFun w : ⨁ _ : ℕ, M.M) = _
        conv_lhs => rw [hwsum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ratTelescopeShift_of A M i (w i)
      rw [hsum]
      change DFinsupp.evalAddMonoidHom n₀ _ = _
      rw [map_sum]
      have hterm : ∀ i ∈ w.support,
          DFinsupp.evalAddMonoidHom n₀
            (DirectSum.of (fun _ : ℕ ↦ M.M) i (w i) -
              DirectSum.of (fun _ : ℕ ↦ M.M) (i + 1) ((i + 1) • w i)) =
          if i = n₀ then w n₀ else 0 := by
        intro i hi
        have hle : n₀ ≤ i := Finset.min'_le _ i hi
        have hne1 : n₀ ≠ i + 1 := by omega
        rw [map_sub]
        have h2 : DFinsupp.evalAddMonoidHom n₀
            (DirectSum.of (fun _ : ℕ ↦ M.M) (i + 1) ((i + 1) • w i)) = 0 :=
          DirectSum.of_eq_of_ne (i + 1) n₀ _ hne1
        rw [h2, sub_zero]
        by_cases heq : i = n₀
        · subst heq; simp [DFinsupp.evalAddMonoidHom]
        · rw [if_neg heq]
          exact DirectSum.of_eq_of_ne i n₀ _ (Ne.symm heq)
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ n₀, if_pos hn₀_mem]
    have hw_n0 : w n₀ = 0 := by
      rw [← hcoord]
      have hσ0 : σw = 0 := hw
      rw [hσ0]; rfl
    exact (DFinsupp.mem_support_toFun w n₀).mp hn₀_mem hw_n0
  have hπ_surj : ∀ (deg : ℤ) (m : (tensorObj (DifferentialGraded.Bimodule.baseChange A ℚ) M).M),
      m ∈ (tensorObj (DifferentialGraded.Bimodule.baseChange A ℚ) M).grading deg →
      ∃ l ∈ (directSumObj (fun _ : ℕ ↦ M)).grading deg, π.toFun l = m := by
    intro deg m hm
    have hspan := mem_grading_tensorObj_baseChange_span A ℚ M deg m hm
    refine Submodule.span_induction
      (p := fun w _ ↦ ∃ l ∈ (directSumObj (fun _ : ℕ ↦ M)).grading deg, π.toFun l = w)
      ?_ ?_ ?_ ?_ hspan
    · rintro _ ⟨x, q, hx, rfl⟩
      let b : ℕ := q.den
      have hb : 0 < b := q.den_pos
      let coeff : ℤ := q.num * (((b - 1).factorial : ℕ) : ℤ)
      refine ⟨DirectSum.of (fun _ : ℕ ↦ M.M) b (coeff • x),
        of_mem_directSumGrading (fun _ : ℕ ↦ M) b (zsmul_mem hx coeff), ?_⟩
      rw [ratTelescopeEval_of]
      congr 1
      have h1 : (⟨coeff • x⟩ : AbWrap M.M) = coeff • (⟨x⟩ : AbWrap M.M) :=
        AbWrap.ext rfl
      rw [h1, TensorProduct.smul_tmul, zsmul_eq_mul]
      congr 1
      have hbfac : (b.factorial : ℚ) = (b : ℚ) * ((b - 1).factorial : ℚ) := by
        have hb1 : b = (b - 1) + 1 := (Nat.sub_add_cancel hb).symm
        conv_lhs => rw [hb1, Nat.factorial_succ, Nat.cast_mul, ← hb1]
      have hbfac_ne : ((b - 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      calc ((coeff : ℤ) : ℚ) * (b.factorial : ℚ)⁻¹
          = (q.num : ℚ) * ((b - 1).factorial : ℚ) * ((b : ℚ) * ((b - 1).factorial : ℚ))⁻¹ := by
              simp [coeff, hbfac]
        _ = (q.num : ℚ) / (b : ℚ) := by field_simp [hbfac_ne, hb_ne]
        _ = q := Rat.num_div_den q
    · exact ⟨0, Submodule.zero_mem _, map_zero _⟩
    · rintro _ _ _ _ ⟨l₁, hl₁, rfl⟩ ⟨l₂, hl₂, rfl⟩
      exact ⟨l₁ + l₂, add_mem hl₁ hl₂, map_add _ _ _⟩
    · rintro c _ _ ⟨l, hl, rfl⟩
      refine ⟨c • l, zsmul_mem hl c, ?_⟩
      rw [← zsmul_eq_module_smul (tensorObj (DifferentialGraded.Bimodule.baseChange A ℚ) M).module c]
      exact AddMonoidHom.map_zsmul π.toFun.toAddMonoidHom c l
  have hexact : ∀ (deg : ℤ) (u : (directSumObj (fun _ : ℕ ↦ M)).M),
      u ∈ (directSumObj (fun _ : ℕ ↦ M)).grading deg → π.toFun u = 0 →
      ∃ w ∈ (directSumObj (fun _ : ℕ ↦ M)).grading deg, σ.toFun w = u := by
    intro deg u hu hπu
    let u' : ⨁ _ : ℕ, M.M := u
    let fσ : (⨁ _ : ℕ, M.M) →+ (⨁ _ : ℕ, M.M) := σ.toFun.toAddMonoidHom
    let N : ℕ := u'.support.sup id
    have hpush_all : ∃ (w₁ : ⨁ _ : ℕ, M.M) (m : M.M),
        w₁ ∈ (directSumObj (fun _ : ℕ ↦ M)).grading deg ∧ m ∈ M.grading deg ∧
        u' - fσ w₁ = DirectSum.of (fun _ : ℕ ↦ M.M) N m := by
      have hterm : ∀ i ∈ u'.support, ∃ (wi : ⨁ _ : ℕ, M.M) (mi : M.M),
          wi ∈ (directSumObj (fun _ : ℕ ↦ M)).grading deg ∧ mi ∈ M.grading deg ∧
          DirectSum.of (fun _ : ℕ ↦ M.M) i (u' i) - fσ wi =
            DirectSum.of (fun _ : ℕ ↦ M.M) N mi := by
        intro i hi
        have hle : i ≤ N := Finset.le_sup (f := id) hi
        obtain ⟨wi, hwi, hwieq⟩ :=
          of_sub_push_mem_range_ratTelescopeShift A M deg i (N - i) (u' i) (hu i)
        have hNi : i + (N - i) = N := Nat.add_sub_of_le hle
        refine ⟨wi, ((i + (N - i)).factorial / i.factorial) • u' i, hwi,
          nsmul_mem (hu i) _, ?_⟩
        let swi : ⨁ _ : ℕ, M.M := (ratTelescopeShift A M).toFun wi
        change DirectSum.of (fun _ : ℕ ↦ M.M) i (u' i) - swi = _
        have hswi : swi = _ := hwieq
        rw [hswi, hNi]; abel
      choose wi mi hwi hmi heq using hterm
      refine ⟨∑ i ∈ u'.support.attach, wi i.1 i.2, ∑ i ∈ u'.support.attach, mi i.1 i.2,
        Submodule.sum_mem _ fun i _ ↦ hwi i.1 i.2,
        Submodule.sum_mem _ fun i _ ↦ hmi i.1 i.2, ?_⟩
      rw [map_sum, map_sum]
      conv_lhs => arg 1; rw [← DirectSum.sum_support_of u', ← Finset.sum_attach u'.support]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ heq i.1 i.2
    obtain ⟨w₁, m, hw₁, hm, huw₁⟩ := hpush_all
    have hπm_e : e ((⟨m⟩ : AbWrap M.M) ⊗ₜ[ℤ] ((N.factorial : ℚ)⁻¹)) = 0 := by
      have huw₁' : (u - σ.toFun w₁ : (directSumObj (fun _ : ℕ ↦ M)).M) =
          DirectSum.of (fun _ : ℕ ↦ M.M) N m := huw₁
      rw [← ratTelescopeEval_of A M N m, ← huw₁', map_sub, hπu, zero_sub, neg_eq_zero]
      have h0 : (σ ≫ π).toFun w₁ = 0 := by rw [hσπ]; rfl
      exact h0
    have hπm : ((⟨m⟩ : AbWrap M.M) ⊗ₜ[ℤ] ((N.factorial : ℚ)⁻¹)) = 0 :=
      e.injective (by rw [hπm_e, map_zero])
    have htmul1 : ((⟨m⟩ : AbWrap M.M) ⊗ₜ[ℤ] (1 : ℚ)) = 0 := by
      have hne : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      let mulN : AbWrap M.M ⊗[ℤ] ℚ →ₗ[ℤ] AbWrap M.M ⊗[ℤ] ℚ :=
        TensorProduct.map LinearMap.id
          { toFun := fun q ↦ (N.factorial : ℚ) * q
            map_add' := fun _ _ ↦ mul_add _ _ _
            map_smul' := fun c q ↦ by simp [mul_left_comm] }
      have h1 : mulN ((⟨m⟩ : AbWrap M.M) ⊗ₜ[ℤ] ((N.factorial : ℚ)⁻¹)) =
          (⟨m⟩ : AbWrap M.M) ⊗ₜ[ℤ] (1 : ℚ) := by
        change (⟨m⟩ : AbWrap M.M) ⊗ₜ[ℤ] ((N.factorial : ℚ) * (N.factorial : ℚ)⁻¹) = _
        rw [mul_inv_cancel₀ hne]
      rw [← h1, hπm, map_zero]
    obtain ⟨k, hkpos, hkm⟩ := exists_pos_nsmul_eq_zero_of_tmul_rat_eq_zero (⟨m⟩ : AbWrap M.M) htmul1
    have hkm_nat : k • m = 0 := congrArg AbWrap.val hkm
    obtain ⟨w₂, hw₂, hw₂eq⟩ := of_sub_push_mem_range_ratTelescopeShift A M deg N k m hm
    have hkdvd : k ∣ (N + k).factorial / N.factorial := by
      let r : ℕ := (N / k + 1) * k
      have hr_gt : N < r := by
        have := Nat.lt_mul_div_succ N hkpos
        simpa [r, Nat.mul_comm] using this
      have hr_le : r ≤ N + k := by
        have h1 : (N / k) * k ≤ N := Nat.div_mul_le_self N k
        have h2 : r = (N / k) * k + k := by dsimp [r]; ring
        omega
      have hr_dvd_fac : N.factorial * r ∣ (N + k).factorial := by
        have h1 : N.factorial ∣ (r - 1).factorial := Nat.factorial_dvd_factorial (by omega)
        have h2 : N.factorial * r ∣ (r - 1).factorial * r := Nat.mul_dvd_mul_right h1 r
        have h3 : (r - 1).factorial * r = r.factorial := by
          have hr1 : r = (r - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ r)).symm
          conv_rhs => rw [hr1, Nat.factorial_succ, ← hr1, mul_comm]
        rw [h3] at h2
        exact dvd_trans h2 (Nat.factorial_dvd_factorial hr_le)
      have hr_dvd_quot : r ∣ (N + k).factorial / N.factorial := by
        obtain ⟨t, ht⟩ := hr_dvd_fac
        refine ⟨t, ?_⟩
        have hNpos : 0 < N.factorial := Nat.factorial_pos N
        have ht' : (N + k).factorial = (r * t) * N.factorial := by rw [ht]; ring
        rw [ht', Nat.mul_div_cancel _ hNpos]
      exact dvd_trans (dvd_mul_left k (N / k + 1)) hr_dvd_quot
    obtain ⟨t, ht⟩ := hkdvd
    have hzero_push : ((N + k).factorial / N.factorial) • m = 0 := by
      rw [ht, mul_comm, mul_smul, hkm_nat, smul_zero]
    rw [hzero_push, map_zero, sub_zero] at hw₂eq
    refine ⟨w₁ + w₂, add_mem hw₁ hw₂, ?_⟩
    change fσ (w₁ + w₂) = u'
    rw [map_add]
    have hw₂eq' : fσ w₂ = DirectSum.of (fun _ : ℕ ↦ M.M) N m := hw₂eq
    rw [hw₂eq', ← huw₁]; abel
  exact exists_distTriang_of_shortExact σ π hσπ hσ_inj hπ_surj hexact

/-- **Universal `ℚ`-telescope distinguished triangle in `D(A)`**: for any DG `ℤ`-algebra `A`
and any `X : derivedCategory' A`, there is a distinguished triangle
`∐_{_ : ℕ} X → ∐_{_ : ℕ} X → res(X ⊗_A^L (A ⊗_ℤ ℚ)) → (∐_{_ : ℕ} X)[1]`. -/
theorem exists_ratTelescope_distTriang (X : derivedCategory' A) :
    ∃ (f : (∐ fun _ : ℕ ↦ X) ⟶ (∐ fun _ : ℕ ↦ X))
      (g : (∐ fun _ : ℕ ↦ X) ⟶ (derivedRestriction (A.toBaseChange ℚ)).obj
        ((derivedBaseChangeFunctor A ℚ).obj X))
      (δ : (derivedRestriction (A.toBaseChange ℚ)).obj
        ((derivedBaseChangeFunctor A ℚ).obj X) ⟶ (∐ fun _ : ℕ ↦ X)⟦(1 : ℤ)⟧),
      Triangle.mk f g δ ∈ distTriang (derivedCategory' A) := by
  obtain ⟨M, rfl⟩ := (Localization.Construction.objEquiv (quasiIsomorphisms' A)).surjective X
  obtain ⟨P, q, hq, ⟨F⟩⟩ := exists_propertyP_resolution A M.as
  have hP_orth : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P) :=
    leftOrthogonal_acyclic_of_propertyP F
  have hqiso : IsIso ((toD' A).map q) :=
    (isIso_q_map_toHomotopyCategory_map_iff A q).2 hq
  let eX : (toD' A).obj P ≅
      (Localization.Construction.objEquiv (quasiIsomorphisms' A)) M := by
    rw [Localization.Construction.objEquiv_apply]
    exact @asIso _ _ _ _ ((toD' A).map q) hqiso
  have hcolim_D : IsColimit
      ((toD' A).mapCocone (Cofan.mk (directSumObj (fun _ : ℕ ↦ P)) (directSumInj (fun _ : ℕ ↦ P)))) :=
    isColimit_q_mapCocone_directSumObj (fun _ : ℕ ↦ P) (fun _ ↦ hP_orth)
  let eSumP1 : (toD' A).obj (directSumObj (fun _ : ℕ ↦ P)) ≅
      colimit (Discrete.functor (fun _ : ℕ ↦ P) ⋙ toD' A) :=
    hcolim_D.coconePointUniqueUpToIso (colimit.isColimit _)
  let eSumP2 : colimit (Discrete.functor (fun _ : ℕ ↦ P) ⋙ toD' A) ≅
      ∐ (fun _ : ℕ ↦ (toD' A).obj P) :=
    HasColimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _)
  let eSum : (toD' A).obj (directSumObj (fun _ : ℕ ↦ P)) ≅
      ∐ (fun _ : ℕ ↦ (Localization.Construction.objEquiv (quasiIsomorphisms' A)) M) :=
    eSumP1 ≪≫ eSumP2 ≪≫ Sigma.mapIso (fun _ ↦ eX)
  let ePlain : (derivedBaseChangeFunctor A ℚ).obj ((toD' A).obj P) ≅
      (toD' (A.baseChange ℚ)).obj (tensorObj (DifferentialGraded.Bimodule.baseChange A ℚ) P) :=
    derivedTensorObjIsoPlain (DifferentialGraded.Bimodule.baseChange A ℚ) P hP_orth
  let eRes : (derivedRestriction (A.toBaseChange ℚ)).obj
        ((derivedBaseChangeFunctor A ℚ).obj
          ((Localization.Construction.objEquiv (quasiIsomorphisms' A)) M)) ≅
      (toD' A).obj
        (restrictScalars (A.toBaseChange ℚ)
          (tensorObj (DifferentialGraded.Bimodule.baseChange A ℚ) P)) :=
    (derivedRestriction (A.toBaseChange ℚ)).mapIso
      ((derivedBaseChangeFunctor A ℚ).mapIso eX.symm ≪≫ ePlain) ≪≫
      (derivedRestrictionFactorization (A.toBaseChange ℚ)).app _ ≪≫
      ((quasiIsomorphisms' A).Q).mapIso
        ((restrictScalarsHomotopyFunctorIso (A.toBaseChange ℚ)).app _)
  obtain ⟨δP, hTP⟩ := exists_ratTelescope_distTriang_of_module A P
  let f := eSum.inv ≫ (toD' A).map (ratTelescopeShift A P) ≫ eSum.hom
  let g := eSum.inv ≫ (toD' A).map (ratTelescopeEval A P) ≫ eRes.inv
  let δ := eRes.hom ≫ δP ≫ eSum.hom⟦(1 : ℤ)⟧'
  refine ⟨f, g, δ, isomorphic_distinguished _ hTP _ ?_⟩
  refine Triangle.isoMk _ _ eSum.symm eSum.symm eRes ?_ ?_ ?_
  · simp [f, Category.assoc]
  · simp [g, Category.assoc]
  · simp [δ, Category.assoc]

end RatTelescopeTriangle

/-! ## Section 6: Cocycle representation & Field-fiber conservativity -/

section MainTheorems

variable (A : DifferentialGradedAlgebra.{0, 0} ℤ)

/-- Derived base change along `ℤ → R'` is left adjoint to `derivedRestriction (A.toBaseChange R')`. -/
noncomputable def derivedBaseChangeAdjRestrict (R' : Type 0) [CommRing R'] :
    derivedBaseChangeFunctor A R' ⊣ derivedRestriction (A.toBaseChange R') :=
  derivedTensorFunctor_adj_derivedRestriction (A.toBaseChange R')

/-- Clean direct equivalence `(T⟦-n⟧ ⟶ Z) ≃ (T ⟶ Z⟦n⟧)`. -/
noncomputable def shiftNegHomEquiv {D : Type*} [Category* D] [HasShift D ℤ]
    (T Z : D) (n : ℤ) : (T⟦-n⟧ ⟶ Z) ≃ (T ⟶ Z⟦n⟧) :=
  (shiftEquiv D n).symm.toAdjunction.homEquiv T Z

/-- **Locality preservation for `ZMod p`**: if `T` is orthogonal to all shifts of `Y` in `D(A)`,
then `T ⊗^L ZMod p` is orthogonal to all shifts of `Y ⊗^L ZMod p`. -/
theorem hom_baseChange_ZMod_subsingleton
    (hA : ∀ (p : ℕ), p.Prime → ∀ a : A.A, p • a = 0 → a = 0)
    (p : ℕ) [Fact p.Prime] (T Y : derivedCategory' A)
    (hTY : ∀ n : ℤ, Subsingleton (T ⟶ Y⟦n⟧)) (n : ℤ) :
    Subsingleton ((derivedBaseChangeFunctor A (ZMod p)).obj T ⟶
      ((derivedBaseChangeFunctor A (ZMod p)).obj Y)⟦n⟧) := by
  let L := derivedBaseChangeFunctor A (ZMod p)
  let R := derivedRestriction (A.toBaseChange (ZMod p))
  let adj : L ⊣ R := derivedBaseChangeAdjRestrict A (ZMod p)
  let e1 : (L.obj T ⟶ (L.obj Y)⟦n⟧) ≃ (T ⟶ R.obj ((L.obj Y)⟦n⟧)) := adj.homEquiv T ((L.obj Y)⟦n⟧)
  let e2 : R.obj ((L.obj Y)⟦n⟧) ≅ (R.obj (L.obj Y))⟦n⟧ := (R.commShiftIso n).app (L.obj Y)
  refine (e1.trans (((Iso.refl T).homCongr e2).trans
    (shiftNegHomEquiv T (R.obj (L.obj Y)) n).symm)).subsingleton_congr.mpr ?_
  obtain ⟨g, δ, hTri⟩ := exists_modP_distTriang A hA p Y
  have hrot := Pretriangulated.rot_of_distTriang _ hTri
  refine ⟨fun u v ↦ ?_⟩
  suffices h0 : ∀ w : T⟦-n⟧ ⟶ R.obj (L.obj Y), w = 0 from (h0 u).trans (h0 v).symm
  intro w
  have hzero1 : w ≫ δ = 0 := by
    have hsub : Subsingleton (T⟦-n⟧ ⟶ Y⟦(1 : ℤ)⟧) := by
      refine (shiftNegHomEquiv T (Y⟦(1 : ℤ)⟧) n).subsingleton_congr.mpr ?_
      let eShift : ((Y⟦(1 : ℤ)⟧)⟦n⟧) ≅ Y⟦n + 1⟧ :=
        ((shiftFunctorAdd' (derivedCategory' A) 1 n (n + 1) (by omega)).app Y).symm
      exact ((Iso.refl T).homCongr eShift).subsingleton_congr.mpr (hTY (n + 1))
    exact @Subsingleton.elim _ hsub _ _
  obtain ⟨u', hu'⟩ := Triangle.coyoneda_exact₂ _ hrot w (by simpa [Triangle.rotate] using hzero1)
  have hu'0 : u' = 0 := by
    have hsub : Subsingleton (T⟦-n⟧ ⟶ Y) :=
      (shiftNegHomEquiv T Y n).subsingleton_congr.mpr (hTY n)
    exact @Subsingleton.elim _ hsub _ _
  simpa [hu'0] using hu'

/-- **Compact locality preservation for `ℚ`**: if `T` is compact in `D(A)` and orthogonal to all
shifts of `Y`, then `T ⊗^L ℚ` is orthogonal to all shifts of `Y ⊗^L ℚ`. -/
theorem hom_baseChange_Rat_subsingleton_of_compact
    (T Y : derivedCategory' A) [hT : IsCompactObject.{0} T]
    (hTY : ∀ n : ℤ, Subsingleton (T ⟶ Y⟦n⟧)) (n : ℤ) :
    Subsingleton ((derivedBaseChangeFunctor A ℚ).obj T ⟶
      ((derivedBaseChangeFunctor A ℚ).obj Y)⟦n⟧) := by
  let L := derivedBaseChangeFunctor A ℚ
  let R := derivedRestriction (A.toBaseChange ℚ)
  let adj : L ⊣ R := derivedBaseChangeAdjRestrict A ℚ
  let e1 : (L.obj T ⟶ (L.obj Y)⟦n⟧) ≃ (T ⟶ R.obj ((L.obj Y)⟦n⟧)) := adj.homEquiv T ((L.obj Y)⟦n⟧)
  let e2 : R.obj ((L.obj Y)⟦n⟧) ≅ (R.obj (L.obj Y))⟦n⟧ := (R.commShiftIso n).app (L.obj Y)
  refine (e1.trans (((Iso.refl T).homCongr e2).trans
    (shiftNegHomEquiv T (R.obj (L.obj Y)) n).symm)).subsingleton_congr.mpr ?_
  have hsum_zero : ∀ k : ℤ, Subsingleton (T⟦-k⟧ ⟶ (∐ fun _ : ℕ ↦ Y)) := by
    intro k
    have hT_shift : IsCompactObject.{0} (T⟦-k⟧) :=
      (isCompactObject_iff_isCompactObject_obj
        (CategoryTheory.shiftFunctor (derivedCategory' A) (-k)) T).mp hT
    refine ⟨fun a b ↦ ?_⟩
    suffices h0 : ∀ w : T⟦-k⟧ ⟶ (∐ fun _ : ℕ ↦ Y), w = 0 from (h0 a).trans (h0 b).symm
    intro w
    refine IntegralARC.WindowLift.compact_hom_sigma_eq_zero hT_shift (fun _ : ℕ ↦ Y) ?_ w
    intro _ g
    have hsub : Subsingleton (T⟦-k⟧ ⟶ Y) :=
      (shiftNegHomEquiv T Y k).subsingleton_congr.mpr (hTY k)
    exact @Subsingleton.elim _ hsub g 0
  obtain ⟨f, g, δ, hTri⟩ := exists_ratTelescope_distTriang A Y
  have hrot := Pretriangulated.rot_of_distTriang _ hTri
  refine ⟨fun u v ↦ ?_⟩
  suffices h0 : ∀ w : T⟦-n⟧ ⟶ R.obj (L.obj Y), w = 0 from (h0 u).trans (h0 v).symm
  intro w
  have hzero1 : w ≫ δ = 0 := by
    have hsub : Subsingleton (T⟦-n⟧ ⟶ (∐ fun _ : ℕ ↦ Y)⟦(1 : ℤ)⟧) := by
      let eIso : (T⟦-n⟧)⟦(-1 : ℤ)⟧ ≅ T⟦-(n + 1)⟧ :=
        ((shiftFunctorAdd' (derivedCategory' A) (-n) (-1) (-(n + 1)) (by omega)).app T).symm
      let eSh : (T⟦-n⟧ ⟶ (∐ fun _ : ℕ ↦ Y)⟦(1 : ℤ)⟧) ≃ (T⟦-(n + 1)⟧ ⟶ (∐ fun _ : ℕ ↦ Y)) :=
        (shiftNegHomEquiv (T⟦-n⟧) (∐ fun _ : ℕ ↦ Y) 1).symm.trans
          (eIso.homCongr (Iso.refl _))
      exact eSh.subsingleton_congr.mpr (hsum_zero (n + 1))
    exact @Subsingleton.elim _ hsub _ _
  obtain ⟨u', hu'⟩ := Triangle.coyoneda_exact₂ _ hrot w (by simpa [Triangle.rotate] using hzero1)
  have hu'0 : u' = 0 := @Subsingleton.elim _ (hsum_zero n) _ _
  simpa [hu'0] using hu'

/-- Given a degree-`n` cocycle `z ∈ M.grading n` (`M.d z = 0`), the DG morphism
`shift (regularModule B) 0 ⟶ shift M n` sending `a ↦ op a • z`. -/
noncomputable def cocycleHom {R : Type u} [CommRing R] {B : DifferentialGradedAlgebra.{u, u} R}
    (M : DifferentialGradedModule.{u, u, u} B) (n : ℤ) (z : M.M) (hz : z ∈ M.grading n)
    (hdz : M.d z = 0) : shift (regularModule B) 0 ⟶ shift M n where
  toFun :=
    { toFun := fun (a : B.A) ↦ MulOpposite.op a • z
      map_add' := fun (a b : B.A) ↦ by rw [MulOpposite.op_add, add_smul]
      map_smul' := fun r (a : B.A) ↦ by rw [MulOpposite.op_smul, smul_assoc]; rfl }
  map_smul (x : B.A) (a : B.A) := by
    change MulOpposite.op (x * a) • z = MulOpposite.op a • (MulOpposite.op x • z)
    rw [MulOpposite.op_mul, mul_smul]
  map_grading p (a : B.A) ha := by
    change MulOpposite.op a • z ∈ M.grading (p + n)
    have ha' : a ∈ B.grading p := by simpa using ha
    rw [add_comm]
    exact M.smul_mem n p z a hz ha'
  map_d := LinearMap.ext fun (a : B.A) ↦ by
    change MulOpposite.op ((0 : ℤ).negOnePow • B.d a) • z =
      n.negOnePow • M.d (MulOpposite.op a • z)
    rw [Int.negOnePow_zero, one_smul]
    induction a using DirectSum.Decomposition.inductionOn B.grading with
    | zero => simp [map_zero, MulOpposite.op_zero, zero_smul]
    | add a₁ a₂ h₁ h₂ => simp [map_add, MulOpposite.op_add, add_smul, h₁, h₂]
    | @homogeneous p a =>
      rw [M.leibniz n p z a.1 hz a.2, hdz, smul_zero, zero_add]
      change MulOpposite.op (B.d a.1) • z =
        n.negOnePow • (n.negOnePow • (MulOpposite.op (B.d a.1) • z))
      have hsq : n.negOnePow * n.negOnePow = 1 := by
        rw [← Int.negOnePow_add]; exact Int.negOnePow_even _ ⟨n, rfl⟩
      rw [← mul_smul, hsq, one_smul]

/-- If `cocycleHom M n z hz hdz` maps to `0` in `D(B)`, then `z` is a coboundary in `M`. -/
lemma exists_coboundary_of_cocycleHom_eq_zero {R : Type u} [CommRing R]
    {B : DifferentialGradedAlgebra.{u, u} R}
    (M : DifferentialGradedModule.{u, u, u} B) (n : ℤ) (z : M.M) (hz : z ∈ M.grading n)
    (hdz : M.d z = 0) (h0 : (toD' B).map (cocycleHom M n z hz hdz) = 0) :
    ∃ v ∈ M.grading (n - 1), M.d v = z := by
  have hreg : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj (shift (regularModule B) 0)) :=
    leftOrthogonal_acyclic_toHomotopyCategory_shift_regularModule B 0
  have hK : (toHomotopyCategory B).map (cocycleHom M n z hz hdz) = 0 :=
    (map_q_bijective_of_leftOrthogonal hreg _).1 (by simpa [toD'] using h0)
  have hhomot : Homotopic (cocycleHom M n z hz hdz) 0 :=
    (CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel B) _ 0).mp (by simpa using hK)
  obtain ⟨h⟩ := hhomot
  let oneB : (shift (regularModule B) 0).M := (1 : B.A)
  let h1 : M.M := h.toLinearMap oneB
  refine ⟨n.negOnePow • h1, ?_, ?_⟩
  · have hmem : h1 ∈ (shift M n).grading (0 - 1) :=
      h.map_grading 0 oneB (by simpa [oneB] using SetLike.one_mem_graded B.grading)
    change n.negOnePow • h1 ∈ M.grading (n - 1)
    have hmem' : h1 ∈ M.grading (n - 1) := by
      change h1 ∈ M.grading (0 - 1 + n) at hmem
      rwa [zero_sub, neg_add_eq_sub] at hmem
    exact zsmul_mem hmem' _
  · have heq := h.homotopy_eq oneB
    have hd1_zero : (shift (regularModule B) 0).d oneB = 0 := by
      change (0 : ℤ).negOnePow • B.d 1 = 0
      rw [dga_d_one B, smul_zero]
    rw [hd1_zero, map_zero, add_zero] at heq
    have heq' : MulOpposite.op (1 : B.A) • z - 0 = n.negOnePow • M.d h1 := heq
    rw [MulOpposite.op_one, one_smul, sub_zero] at heq'
    rw [Units.smul_def, map_zsmul, ← Units.smul_def, ← heq']

/-- If `M.d u = c • z` (`c : ℕ`) with `u ∈ M.grading (n - 1)`, then `c • cocycleHom M n z hz hdz` is null-homotopic. -/
lemma homotopic_nsmul_cocycleHom_zero {B : DifferentialGradedAlgebra.{0, 0} ℤ}
    (M : DifferentialGradedModule.{0, 0, 0} B) (n : ℤ) (z : M.M) (hz : z ∈ M.grading n)
    (hdz : M.d z = 0) (c : ℕ) (u : M.M) (hu : u ∈ M.grading (n - 1)) (hdu : M.d u = c • z) :
    Homotopic (c • cocycleHom M n z hz hdz) 0 := by
  refine ⟨{
    toLinearMap :=
      { toFun := fun (a : B.A) ↦ n.negOnePow • (MulOpposite.op a • u)
        map_add' := fun (a b : B.A) ↦ by
          change n.negOnePow • (MulOpposite.op (a + b) • u) =
            n.negOnePow • (MulOpposite.op a • u) + n.negOnePow • (MulOpposite.op b • u)
          rw [MulOpposite.op_add, add_smul, Units.smul_def, Units.smul_def, Units.smul_def, zsmul_add]
        map_smul' := fun b (a : B.A) ↦ by
          change n.negOnePow • (MulOpposite.op (a * MulOpposite.unop b) • u) =
            b • (n.negOnePow • (MulOpposite.op a • u))
          rw [MulOpposite.op_mul, mul_smul, MulOpposite.op_unop, smul_comm] }
    map_grading := fun p (a : B.A) ha ↦ by
      have ha' : a ∈ B.grading p := by simpa using ha
      change n.negOnePow • (MulOpposite.op a • u) ∈ M.grading (p - 1 + n)
      have hmem : MulOpposite.op a • u ∈ M.grading (p - 1 + n) := by
        have := M.smul_mem (n - 1) p u a hu ha'
        have hidx : n - 1 + p = p - 1 + n := by omega
        rwa [hidx] at this
      exact zsmul_mem hmem _
    homotopy_eq := fun (a : B.A) ↦ by
      have hsub : ∀ x : B.A, (c • cocycleHom M n z hz hdz).toFun x = c • (MulOpposite.op x • z) :=
        fun x ↦
          AddMonoidHom.map_nsmul
            ({ toFun := fun f : shift (regularModule B) 0 ⟶ shift M n ↦ f.toFun x
               map_zero' := rfl
               map_add' := fun _ _ ↦ rfl } :
              (shift (regularModule B) 0 ⟶ shift M n) →+ M.M) c (cocycleHom M n z hz hdz)
      change (c • cocycleHom M n z hz hdz).toFun a - 0 =
        n.negOnePow • M.d (n.negOnePow • (MulOpposite.op a • u)) +
          n.negOnePow • (MulOpposite.op ((0 : ℤ).negOnePow • B.d a) • u)
      rw [sub_zero, hsub a, Int.negOnePow_zero, one_smul]
      induction a using DirectSum.Decomposition.inductionOn B.grading with
      | zero =>
        simp only [map_zero, MulOpposite.op_zero, zero_smul, nsmul_zero, Units.smul_def, zsmul_zero,
          add_zero]
      | add a₁ a₂ h₁ h₂ =>
        rw [MulOpposite.op_add, add_smul, smul_add, h₁, h₂,
          map_add, MulOpposite.op_add, add_smul,
          Units.smul_def, Units.smul_def, Units.smul_def, Units.smul_def,
          Units.smul_def, Units.smul_def, Units.smul_def, Units.smul_def,
          Units.smul_def,
          zsmul_add, map_add, zsmul_add, add_smul, zsmul_add]
        abel
      | @homogeneous p a =>
        have hsq : n.negOnePow * n.negOnePow = 1 := by
          rw [← Int.negOnePow_add]; exact Int.negOnePow_even _ ⟨n, rfl⟩
        have hdzs : M.d (n.negOnePow • (MulOpposite.op a.1 • u)) =
            n.negOnePow • M.d (MulOpposite.op a.1 • u) := by
          rw [Units.smul_def, Units.smul_def, map_zsmul]
        rw [hdzs, ← mul_smul, hsq, one_smul,
          M.leibniz (n - 1) p u a.1 hu a.2, hdu, smul_comm]
        have hsign : ((n - 1).negOnePow : ℤ) = -(n.negOnePow : ℤ) := by
          rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]
          ring
        have hcm : MulOpposite.op a.1 • (c • z) = c • (MulOpposite.op a.1 • z) :=
          smul_comm (MulOpposite.op a.1) c z
        rw [hcm, Units.smul_def n.negOnePow (MulOpposite.op (B.d a.1) • u),
          hsign, neg_zsmul, add_assoc, neg_add_cancel, add_zero]
  }⟩

/-- An object `M` of `D(A)` is zero if every cocycle in every degree is a coboundary. -/
lemma isZero_of_exact_cohomology (M : DifferentialGradedModule.{0, 0, 0} A)
    (hex : ∀ (n : ℤ) (z : M.M), z ∈ M.grading n → M.d z = 0 →
      ∃ u ∈ M.grading (n - 1), M.d u = z) :
    IsZero ((toD' A).obj M) := by
  let Z0 : DifferentialGradedModule.{0, 0, 0} A :=
    directSumObj (fun _ : PEmpty.{1} ↦ regularModule A)
  have hZ0_sub : ∀ x : Z0.M, x = 0 := fun x ↦ by
    change (x : ⨁ _ : PEmpty.{1}, A.A) = 0
    apply DFinsupp.ext; intro i; exact PEmpty.elim i
  let f0 : Z0 ⟶ M := 0
  have hqi : IsQuasiIsomorphism f0 := by
    intro n
    constructor
    · intro y hy hdy
      obtain ⟨u, hu, hdu⟩ := hex n y hy hdy
      exact ⟨0, Submodule.zero_mem _, map_zero _, u, hu, by simpa [f0] using hdu⟩
    · intro x _ _ _
      exact ⟨0, Submodule.zero_mem _, by rw [map_zero, hZ0_sub x]⟩
  have hqiso : IsIso ((toD' A).map f0) :=
    (isIso_q_map_toHomotopyCategory_map_iff A f0).2 (quasiIso_of_isQuasiIsomorphism f0 hqi)
  have hZ0_mod : IsZero Z0 := by
    rw [IsZero.iff_id_eq_zero]
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
    exact hZ0_sub x
  exact (Functor.map_isZero (toD' A) hZ0_mod).of_iso (@asIso _ _ _ _ ((toD' A).map f0) hqiso).symm

/-- **Field-fiber conservativity in `D(A)`**: an object `X : derivedCategory' A` over a
prime-torsion-free DG `ℤ`-algebra `A` is zero if its derived base change to `ℚ` and to `ZMod p`
for every prime `p` is zero. -/
theorem isZero_of_prime_fibers
    (hA : ∀ (p : ℕ), p.Prime → ∀ a : A.A, p • a = 0 → a = 0)
    (X : derivedCategory' A)
    (hp : ∀ (p : ℕ) [Fact p.Prime], IsZero ((derivedBaseChangeFunctor A (ZMod p)).obj X))
    (hq : IsZero ((derivedBaseChangeFunctor A ℚ).obj X)) :
    IsZero X := by
  obtain ⟨M, rfl⟩ := (Localization.Construction.objEquiv (quasiIsomorphisms' A)).surjective X
  obtain ⟨P, q, hq_qi, ⟨F⟩⟩ := exists_propertyP_resolution A M.as
  have hP_orth : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P) :=
    leftOrthogonal_acyclic_of_propertyP F
  have hqiso : IsIso ((toD' A).map q) :=
    (isIso_q_map_toHomotopyCategory_map_iff A q).2 hq_qi
  let eX : (toD' A).obj P ≅
      (Localization.Construction.objEquiv (quasiIsomorphisms' A)) M := by
    rw [Localization.Construction.objEquiv_apply]
    exact @asIso _ _ _ _ ((toD' A).map q) hqiso
  suffices hP0 : IsZero ((toD' A).obj P) from hP0.of_iso eX.symm
  -- Step 1: For every prime `p`, `p • 𝟙 ((toD' A).obj P)` is an isomorphism in `D(A)`,
  -- hence `p • -` cancels on `H^n(P)`.
  have hP_p_cancel : ∀ (p : ℕ), p.Prime → ∀ (n : ℤ) (z : P.M), z ∈ P.grading n → P.d z = 0 →
      (∃ u ∈ P.grading (n - 1), P.d u = p • z) →
      ∃ v ∈ P.grading (n - 1), P.d v = z := by
    intro p hpp n z hz hdz ⟨u, hu, hdu⟩
    have : Fact p.Prime := ⟨hpp⟩
    obtain ⟨g, δ, hTri⟩ := exists_modP_distTriang A hA p ((toD' A).obj P)
    have hZ0 : IsZero ((derivedRestriction (A.toBaseChange (ZMod p))).obj
        ((derivedBaseChangeFunctor A (ZMod p)).obj ((toD' A).obj P))) :=
      Functor.map_isZero (derivedRestriction (A.toBaseChange (ZMod p)))
        ((hp p).of_iso ((derivedBaseChangeFunctor A (ZMod p)).mapIso eX))
    have hpiso : IsIso (p • 𝟙 ((toD' A).obj P)) :=
      (Triangle.isZero₃_iff_isIso₁ _ hTri).mp hZ0
    let fz := cocycleHom P n z hz hdz
    have hpfz0 : p • (toD' A).map fz = 0 := by
      rw [← Functor.map_nsmul]
      change ((quasiIsomorphisms' A).Q).map ((toHomotopyCategory A).map (p • fz)) = 0
      rw [quotient_map_eq_of_homotopic (homotopic_nsmul_cocycleHom_zero P n z hz hdz p u hu hdu),
        Functor.map_zero, Functor.map_zero]
    let eSh : (toD' A).obj (shift P n) ≅ ((toD' A).obj P)⟦n⟧ :=
      ((quasiIsomorphisms' A).Q).mapIso
        (eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A) ℤ P n).symm) ≪≫
      ((quasiIsomorphisms' A).Q.commShiftIso n).app ((toHomotopyCategory A).obj P)
    have : IsIso ((CategoryTheory.shiftFunctor (derivedCategory' A) n).map
        (p • 𝟙 ((toD' A).obj P))) := inferInstance
    have hfz0 : (toD' A).map fz = 0 := by
      have h1 : ((toD' A).map fz ≫ eSh.hom) ≫
          ((CategoryTheory.shiftFunctor (derivedCategory' A) n).map
            (p • 𝟙 ((toD' A).obj P))) = 0 := by
        rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.comp_nsmul,
          Category.comp_id, ← Preadditive.nsmul_comp, hpfz0, zero_comp]
      have h2 : (toD' A).map fz ≫ eSh.hom = 0 := by
        apply (cancel_mono ((CategoryTheory.shiftFunctor (derivedCategory' A) n).map
          (p • 𝟙 ((toD' A).obj P)))).mp
        rw [h1, zero_comp]
      exact (cancel_mono eSh.hom).mp (by rw [h2, zero_comp])
    exact exists_coboundary_of_cocycleHom_eq_zero P n z hz hdz hfz0
  -- Step 2: From `hq`, `tensorObj (baseChange A ℚ) P` is zero in `D(A.baseChange ℚ)`.
  let ePlain : (derivedBaseChangeFunctor A ℚ).obj ((toD' A).obj P) ≅
      (toD' (A.baseChange ℚ)).obj (tensorObj (DifferentialGraded.Bimodule.baseChange A ℚ) P) :=
    derivedTensorObjIsoPlain (DifferentialGraded.Bimodule.baseChange A ℚ) P hP_orth
  have hPQ_zero : IsZero ((toD' (A.baseChange ℚ)).obj
      (tensorObj (DifferentialGraded.Bimodule.baseChange A ℚ) P)) :=
    hq.of_iso (ePlain.symm ≪≫ (derivedBaseChangeFunctor A ℚ).mapIso eX)
  -- Step 3: Prove every cocycle of `P` is a coboundary by strong induction on `K * D`!
  refine isZero_of_exact_cohomology A P fun n z hz hdz ↦ ?_
  let e := baseChangeTensorAddEquiv A ℚ P
  have hzm : e ((⟨z⟩ : AbWrap P.M) ⊗ₜ[ℤ] (1 : ℚ)) ∈
      (tensorObj (DifferentialGraded.Bimodule.baseChange A ℚ) P).grading n :=
    baseChangeTensorAddEquiv_mem_grading A ℚ P n z hz 1
  have hdzm : (tensorObj (DifferentialGraded.Bimodule.baseChange A ℚ) P).d
      (e ((⟨z⟩ : AbWrap P.M) ⊗ₜ[ℤ] (1 : ℚ))) = 0 := by
    rw [baseChangeTensorAddEquiv_d_tmul A ℚ P n ⟨z, hz⟩ 1, hdz]
    have h0 : ((⟨0⟩ : AbWrap P.M) ⊗ₜ[ℤ] (1 : ℚ)) = 0 := TensorProduct.zero_tmul _ _
    rw [h0, map_zero]
  have hPQ_shift_zero : IsZero ((toD' (A.baseChange ℚ)).obj
      (shift (tensorObj (DifferentialGraded.Bimodule.baseChange A ℚ) P) n)) := by
    let eShQ : (toD' (A.baseChange ℚ)).obj
        (shift (tensorObj (DifferentialGraded.Bimodule.baseChange A ℚ) P) n) ≅
        ((toD' (A.baseChange ℚ)).obj
          (tensorObj (DifferentialGraded.Bimodule.baseChange A ℚ) P))⟦n⟧ :=
      ((quasiIsomorphisms' (A.baseChange ℚ)).Q).mapIso
        (eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel (A.baseChange ℚ)) ℤ _ n).symm) ≪≫
      ((quasiIsomorphisms' (A.baseChange ℚ)).Q.commShiftIso n).app _
    exact (Functor.map_isZero (CategoryTheory.shiftFunctor _ n) hPQ_zero).of_iso eShQ
  obtain ⟨w, hw_mem, hdw⟩ := exists_coboundary_of_cocycleHom_eq_zero
    (tensorObj (DifferentialGraded.Bimodule.baseChange A ℚ) P) n _ hzm hdzm
    (hPQ_shift_zero.eq_of_tgt _ 0)
  have hclear : ∃ (D : ℕ) (u : P.M), 0 < D ∧ u ∈ P.grading (n - 1) ∧
      D • w = e ((⟨u⟩ : AbWrap P.M) ⊗ₜ[ℤ] (1 : ℚ)) := by
    have hspan := mem_grading_tensorObj_baseChange_span A ℚ P (n - 1) w hw_mem
    refine Submodule.span_induction
      (p := fun w' _ ↦ ∃ (D : ℕ) (u : P.M), 0 < D ∧ u ∈ P.grading (n - 1) ∧
        D • w' = e ((⟨u⟩ : AbWrap P.M) ⊗ₜ[ℤ] (1 : ℚ))) ?_ ?_ ?_ ?_ hspan
    · rintro _ ⟨x, c, hx, rfl⟩
      refine ⟨c.den, c.num • x, c.den_pos, zsmul_mem hx c.num, ?_⟩
      change c.den • e ((⟨x⟩ : AbWrap P.M) ⊗ₜ[ℤ] c) =
        e ((⟨c.num • x⟩ : AbWrap P.M) ⊗ₜ[ℤ] (1 : ℚ))
      rw [← map_nsmul]
      congr 1
      have h1 : c.den • ((⟨x⟩ : AbWrap P.M) ⊗ₜ[ℤ] c) =
          (c.den : ℤ) • ((⟨x⟩ : AbWrap P.M) ⊗ₜ[ℤ] c) := (natCast_zsmul _ _).symm
      have h2 : (⟨c.num • x⟩ : AbWrap P.M) = c.num • (⟨x⟩ : AbWrap P.M) :=
        AbWrap.ext rfl
      rw [h1, h2, TensorProduct.smul_tmul', TensorProduct.smul_tmul, TensorProduct.smul_tmul,
        zsmul_eq_mul, zsmul_eq_mul, mul_one, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num]
    · exact ⟨1, 0, Nat.one_pos, Submodule.zero_mem _, by
        have h0 : ((⟨0⟩ : AbWrap P.M) ⊗ₜ[ℤ] (1 : ℚ)) = 0 := TensorProduct.zero_tmul _ _
        rw [smul_zero, h0, map_zero]⟩
    · rintro _ _ _ _ ⟨D₁, u₁, hD₁, hu₁, heq₁⟩ ⟨D₂, u₂, hD₂, hu₂, heq₂⟩
      refine ⟨D₁ * D₂, D₂ • u₁ + D₁ • u₂, Nat.mul_pos hD₁ hD₂,
        add_mem (nsmul_mem hu₁ _) (nsmul_mem hu₂ _), ?_⟩
      have hsum : (⟨D₂ • u₁ + D₁ • u₂⟩ : AbWrap P.M) =
          D₂ • (⟨u₁⟩ : AbWrap P.M) + D₁ • (⟨u₂⟩ : AbWrap P.M) := rfl
      rw [smul_add, mul_comm D₁ D₂, mul_smul, heq₁,
        mul_comm D₂ D₁, mul_smul, heq₂, hsum, TensorProduct.add_tmul, map_add,
        ← map_nsmul, ← map_nsmul]
      have hns : ∀ (k : ℕ) (x : P.M),
          k • ((⟨x⟩ : AbWrap P.M) ⊗ₜ[ℤ] (1 : ℚ)) = (k • (⟨x⟩ : AbWrap P.M)) ⊗ₜ[ℤ] (1 : ℚ) :=
        fun k x ↦ by rw [← natCast_zsmul, ← natCast_zsmul, ← TensorProduct.smul_tmul']
      rw [hns, hns]
    · rintro c w' _ ⟨D, u, hD, hu, heq⟩
      refine ⟨D, c • u, hD, zsmul_mem hu c, ?_⟩
      rw [← zsmul_eq_module_smul
        (tensorObj (DifferentialGraded.Bimodule.baseChange A ℚ) P).module c w',
        smul_comm, heq]
      have h1 : (⟨c • u⟩ : AbWrap P.M) = c • (⟨u⟩ : AbWrap P.M) :=
        AbWrap.ext rfl
      rw [h1, ← TensorProduct.smul_tmul', map_zsmul e c]
  obtain ⟨D, u, hDpos, hu_mem, hDw⟩ := hclear
  have hdiff_e : e ((⟨D • z - P.d u⟩ : AbWrap P.M) ⊗ₜ[ℤ] (1 : ℚ)) = 0 := by
    have hsub : (⟨D • z - P.d u⟩ : AbWrap P.M) =
        D • (⟨z⟩ : AbWrap P.M) - (⟨P.d u⟩ : AbWrap P.M) := rfl
    rw [hsub, TensorProduct.sub_tmul, map_sub]
    have hD_tm : e ((D • (⟨z⟩ : AbWrap P.M)) ⊗ₜ[ℤ] (1 : ℚ)) =
        D • e ((⟨z⟩ : AbWrap P.M) ⊗ₜ[ℤ] (1 : ℚ)) := by
      rw [← natCast_zsmul, ← TensorProduct.smul_tmul', map_zsmul e (D : ℤ), natCast_zsmul]
    rw [hD_tm, ← hdw, ← map_nsmul, hDw,
      baseChangeTensorAddEquiv_d_tmul A ℚ P (n - 1) ⟨u, hu_mem⟩ 1, sub_self]
  have hdiff_tmul : ((⟨D • z - P.d u⟩ : AbWrap P.M) ⊗ₜ[ℤ] (1 : ℚ)) = 0 :=
    e.injective (by rw [hdiff_e, map_zero])
  obtain ⟨K, hKpos, hKeq⟩ := exists_pos_nsmul_eq_zero_of_tmul_rat_eq_zero _ hdiff_tmul
  have hKD_bdry : ∃ u' ∈ P.grading (n - 1), P.d u' = (K * D) • z := by
    refine ⟨K • u, nsmul_mem hu_mem _, ?_⟩
    rw [map_nsmul]
    have hKnat : K • (D • z - P.d u) = 0 := congrArg AbWrap.val hKeq
    rw [smul_sub, ← mul_smul] at hKnat
    exact (sub_eq_zero.mp hKnat).symm
  have hmpos : 0 < K * D := Nat.mul_pos hKpos hDpos
  generalize K * D = m at hKD_bdry hmpos
  clear hzm hdzm hPQ_shift_zero w hw_mem hdw D u hDpos hu_mem hDw hdiff_e hdiff_tmul K hKpos hKeq
  induction m using Nat.strongRecOn generalizing z with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simpa using hKD_bdry
    · obtain ⟨p, hpp, hpdvd⟩ := Nat.exists_prime_and_dvd hm1
      obtain ⟨m', rfl⟩ := hpdvd
      have hm'pos : 0 < m' := by
        rcases Nat.eq_zero_or_pos m' with rfl | hpos
        · simp at hmpos
        · exact hpos
      have hm'lt : m' < p * m' := lt_mul_of_one_lt_left hm'pos hpp.one_lt
      have hmz_mem : m' • z ∈ P.grading n := nsmul_mem hz _
      have hdmz : P.d (m' • z) = 0 := by rw [map_nsmul, hdz, smul_zero]
      have hpmz : ∃ u' ∈ P.grading (n - 1), P.d u' = p • (m' • z) := by
        obtain ⟨u', hu', hdu'⟩ := hKD_bdry
        exact ⟨u', hu', by rw [hdu', mul_smul]⟩
      obtain ⟨v, hv, hdv⟩ := hP_p_cancel p hpp n (m' • z) hmz_mem hdmz hpmz
      exact ih m' hm'lt z hz hdz ⟨v, hv, hdv⟩ hm'pos

/-- **Field-fiber isomorphism detection in `D(A)`**: a morphism `f : X ⟶ Y` in `D(A)` is an
isomorphism if its derived base change to `ℚ` and to `ZMod p` (every prime `p`) is an
isomorphism. -/
theorem isIso_of_prime_fibers
    (hA : ∀ (p : ℕ), p.Prime → ∀ a : A.A, p • a = 0 → a = 0)
    {X Y : derivedCategory' A} (f : X ⟶ Y)
    (hp : ∀ (p : ℕ) [Fact p.Prime], IsIso ((derivedBaseChangeFunctor A (ZMod p)).map f))
    (hq : IsIso ((derivedBaseChangeFunctor A ℚ).map f)) :
    IsIso f := by
  obtain ⟨Z, g, h, hTri⟩ := Pretriangulated.distinguished_cocone_triangle f
  have hZ0 : IsZero Z := by
    refine isZero_of_prime_fibers A hA Z (fun p _ ↦ ?_) ?_
    · have : IsIso ((derivedBaseChangeFunctor A (ZMod p)).map f) := hp p
      have hTp := (derivedBaseChangeFunctor A (ZMod p)).map_distinguished _ hTri
      exact Triangle.isZero₃_of_isIso₁ _ hTp this
    · have hTq := (derivedBaseChangeFunctor A ℚ).map_distinguished _ hTri
      exact Triangle.isZero₃_of_isIso₁ _ hTq hq
  exact (Triangle.isZero₃_iff_isIso₁ _ hTri).mp hZ0

/-- If `Y : D(A)` is local for a family of tests `K` over `ℤ`, then `Y ⊗_ℤ^L ZMod p` is local for
`K ⊗_ℤ^L ZMod p` for every prime `p`. -/
theorem localObjects_baseChange_ZMod
    (hA : ∀ (p : ℕ), p.Prime → ∀ a : A.A, p • a = 0 → a = 0)
    (p : ℕ) [Fact p.Prime] {ι : Type 0} (K : ι → derivedCategory' A)
    {Y : derivedCategory' A}
    (hY : ∀ (i : ι) (n : ℤ), Subsingleton (K i ⟶ Y⟦n⟧)) :
    ∀ (i : ι) (n : ℤ),
      Subsingleton ((derivedBaseChangeFunctor A (ZMod p)).obj (K i) ⟶
        ((derivedBaseChangeFunctor A (ZMod p)).obj Y)⟦n⟧) :=
  fun i n ↦ hom_baseChange_ZMod_subsingleton A hA p (K i) Y (hY i) n

/-- If `Y : D(A)` is local for a family of **compact** tests `K` over `ℤ`, then `Y ⊗_ℤ^L ℚ` is
local for `K ⊗_ℤ^L ℚ`. -/
theorem localObjects_baseChange_Rat
    {ι : Type 0} (K : ι → derivedCategory' A)
    (hK : ∀ i : ι, IsCompactObject.{0} (K i))
    {Y : derivedCategory' A}
    (hY : ∀ (i : ι) (n : ℤ), Subsingleton (K i ⟶ Y⟦n⟧)) :
    ∀ (i : ι) (n : ℤ),
      Subsingleton ((derivedBaseChangeFunctor A ℚ).obj (K i) ⟶
        ((derivedBaseChangeFunctor A ℚ).obj Y)⟦n⟧) :=
  fun i n ↦ by
    haveI : IsCompactObject.{0} (K i) := hK i
    exact hom_baseChange_Rat_subsingleton_of_compact A (K i) Y (hY i) n

end MainTheorems

end IntegralARC.Lift
