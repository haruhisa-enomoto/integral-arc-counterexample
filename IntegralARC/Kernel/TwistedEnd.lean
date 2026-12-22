/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.TwistCol
public import IntegralARC.Kernel.RowModule
public import IntegralARC.Kernel.LeftActionBimodule
public import IntegralARC.Lift.GradedDualBasis

/-! # Homological properties and endomorphism DG algebra of a finite twisted complex

Given a finite twisted complex `T : TwistCol.Data A ι` over a DG algebra `A`:
1. If `T` is strictly weighted (`∃ w : ι → ℕ, ∀ j i, T.δ j i ≠ 0 → w j < w i`), then
   `TwistCol.module T` is finitely generated, homotopically projective (`kProj`), and compact.
2. Any bimodule whose underlying right module is `TwistCol.module T` carries a finite
   `Lift.GradedDualBasis`.
3. `TwistEnd.dga T` is the internal endomorphism DG algebra of `TwistCol.module T`, realized as
   `ι × ι` matrices cut on both sides by `T.f` with shifted grading and twisted commutator
   differential. Every DG algebra homomorphism `φ : B.Hom (TwistEnd.dga T)` yields a DG
   `(B, A)`-bimodule `TwistEnd.bimodule T φ` whose underlying right module is `TwistCol.module T`.
4. `QuiverEvaluation.toDGAHom` lifts a `QuiverEvaluation` into any DG algebra `C`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule
  MulOpposite IntegralARC.Lift

/-! ## Section 1: Homological properties of `TwistCol` -/

namespace TwistCol

variable {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}
  {ι : Type} [Fintype ι] [DecidableEq ι] (T : Data A ι)

private lemma negOnePow_sq (n : ℤ) : (n.negOnePow : ℤ) * (n.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

private lemma negOnePow_sub_one (n : ℤ) : ((n - 1).negOnePow : ℤ) = -((n.negOnePow : ℤ)) := by
  rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]

/-- The differential of a generator expands along the columns of `T.δ`. -/
theorem d_gen (i : ι) :
    (module T).d (gen T i) = ∑ j, op (T.δ j i) • gen T j := by
  apply ent_ext; funext j
  rw [ent_d, ent_sum, Finset.sum_apply, ent_gen,
    Finset.sum_eq_single i (fun l _ hl ↦ by simp [Pi.single_eq_of_ne hl]) (by simp),
    Finset.sum_eq_single j (fun l _ hl ↦ by rw [ent_smul, ent_gen, Pi.single_eq_of_ne hl.symm, zero_mul]) (by simp),
    Pi.single_eq_same, ent_smul, ent_gen, Pi.single_eq_same, T.δ_right, T.δ_left]
  by_cases hji : j = i
  · subst hji; rw [Pi.single_eq_same, T.f_d, smul_zero, add_zero]
  · rw [Pi.single_eq_of_ne hji, map_zero, smul_zero, add_zero]

/-- `TwistCol.module T` is finitely generated over `Aᵐᵒᵖ`. -/
theorem isFinite : IsFinite (module T) := by
  classical
  refine ⟨⟨Finset.univ.image (gen T), eq_top_iff.2 fun x _ ↦ ?_⟩⟩
  rw [← (basis T).expand x]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

private lemma exists_nullHom_gens (w : ι → ℕ) (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i)
    {N : DifferentialGradedModule.{0, 0, 0} A} (hN : acyclic' A ((toHomotopyCategory A).obj N))
    (g : module T ⟶ N) :
    ∀ m : ℕ, ∃ z : ι → N.M, ∀ i, w i < m →
      z i ∈ N.grading (T.deg i - 1) ∧ op (T.f i) • z i = z i ∧
        N.d (z i) = g.toFun (gen T i) - ∑ j, op (T.δ j i) • z j
  | 0 => ⟨fun _ ↦ 0, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | m + 1 => by
    obtain ⟨z₀, hz₀⟩ := exists_nullHom_gens w hw hN g m
    have hstep : ∀ i : ι, w i = m → ∃ u : N.M,
        u ∈ N.grading (T.deg i - 1) ∧ op (T.f i) • u = u ∧
          N.d u = g.toFun (gen T i) - ∑ j, op (T.δ j i) • z₀ j := by
      intro i him
      let y : N.M := g.toFun (gen T i) - ∑ j, op (T.δ j i) • z₀ j
      have hy_mem : y ∈ N.grading ((T.deg i - 1) + 1) := by
        rw [sub_add_cancel]
        refine Submodule.sub_mem _ (g.map_grading _ _ ((basis T).gen_mem i))
          (Submodule.sum_mem _ fun j _ ↦ ?_)
        by_cases hδ : T.δ j i = 0
        · rw [hδ, op_zero, zero_smul]; exact Submodule.zero_mem _
        · have hj := (hz₀ j (him ▸ hw j i hδ)).1
          have hm := N.smul_mem _ _ _ _ hj (T.δ_mem j i)
          convert hm using 2; ring
      have hy_d : N.d y = 0 := by
        have hdg : N.d (g.toFun (gen T i)) = ∑ j, op (T.δ j i) • g.toFun (gen T j) := by
          have h := LinearMap.congr_fun g.map_d (gen T i)
          simp only [LinearMap.comp_apply] at h
          rw [← h, d_gen, map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ g.map_smul _ _
        have hterm : ∀ j, N.d (op (T.δ j i) • z₀ j) =
            op (T.δ j i) • g.toFun (gen T j)
              - (∑ l, op (T.δ l j * T.δ j i) • z₀ l)
              - sgn T j • (op (A.d (T.δ j i)) • z₀ j) := by
          intro j
          by_cases hδ : T.δ j i = 0
          · simp [hδ]
          · obtain ⟨hj_mem, _, hj_d⟩ := hz₀ j (him ▸ hw j i hδ)
            rw [DGModule.leibniz_any N hj_mem, hj_d, smul_sub, Finset.smul_sum,
              negOnePow_sub_one, neg_smul, ← sub_eq_add_neg]
            congr 2
            exact Finset.sum_congr rfl fun l _ ↦ by rw [← mul_smul, ← op_mul]
        have hmc_sum : ∑ l, op (∑ j, T.δ l j * T.δ j i + sgn T l • A.d (T.δ l i)) • z₀ l = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by rw [T.mc l i, op_zero, zero_smul]
        simp only [y, map_sub, map_sum, hdg, hterm, Finset.sum_sub_distrib]
        rw [Finset.sum_comm (f := fun j l ↦ op (T.δ l j * T.δ j i) • z₀ l)]
        have hre : (∑ l, ∑ j, op (T.δ l j * T.δ j i) • z₀ l) +
            ∑ l, sgn T l • (op (A.d (T.δ l i)) • z₀ l) = 0 := by
          rw [← Finset.sum_add_distrib]
          refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans hmc_sum
          symm
          rw [MulOpposite.op_add, add_smul, Finset.op_sum, Finset.sum_smul, MulOpposite.op_smul,
            smul_assoc]
        rw [sub_sub, hre, sub_zero, sub_self]
      have hy_f : op (T.f i) • y = y := by
        simp only [y, smul_sub, Finset.smul_sum]
        congr 1
        · rw [← g.map_smul]; exact congrArg g.toFun ((basis T).gen_f i)
        · exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_smul, ← op_mul, T.δ_right]
      obtain ⟨v, hv_mem, hdv⟩ := exists_d_eq_of_acyclic hN (T.deg i - 1) y hy_mem hy_d
      refine ⟨op (T.f i) • v, ?_, ?_, ?_⟩
      · simpa using N.smul_mem _ 0 v (T.f i) hv_mem (T.f_mem i)
      · rw [← mul_smul, ← op_mul, T.f_idem]
      · rw [DGModule.leibniz_any N hv_mem, T.f_d, op_zero, zero_smul, smul_zero, add_zero,
          show N.d v = y from hdv, hy_f]
    classical
    choose u hu using hstep
    refine ⟨fun i ↦ if h : w i < m then z₀ i else if h' : w i = m then u i h' else 0, fun i hi ↦ ?_⟩
    have hsum_eq : ∑ j, op (T.δ j i) •
        (if h : w j < m then z₀ j else if h' : w j = m then u j h' else 0) =
        ∑ j, op (T.δ j i) • z₀ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hδ : T.δ j i = 0
      · simp [hδ]
      · have hj : w j < m := by have := hw j i hδ; omega
        rw [dite_eq_left hj]
    by_cases hlt : w i < m
    · dsimp only; rw [dite_eq_left hlt, hsum_eq]; exact hz₀ i hlt
    · have heq : w i = m := by omega
      dsimp only; rw [dite_eq_right hlt, dite_eq_left heq, hsum_eq]; exact hu i heq

/-- **A strictly weighted finite twisted complex is homotopically projective.** -/
theorem leftOrthogonal (w : ι → ℕ) (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i) :
    (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj (module T)) := by
  refine (General.leftOrthogonal_acyclic_iff _).2 fun N hN g ↦ ?_
  obtain ⟨z, hz⟩ := exists_nullHom_gens T w hw hN g (Finset.univ.sup w + 1)
  have hzi : ∀ i, z i ∈ N.grading (T.deg i - 1) ∧ op (T.f i) • z i = z i ∧
      N.d (z i) = g.toFun (gen T i) - ∑ j, op (T.δ j i) • z j :=
    fun i ↦ hz i (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))
  let h : (module T).M →ₗ[A.Aᵐᵒᵖ] N.M :=
    { toFun := fun x ↦ ∑ i, op (ent T x i) • z i
      map_add' := fun x y ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [ent_add, Pi.add_apply, MulOpposite.op_add, add_smul]
      map_smul' := fun a x ↦ by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change op (ent T (op a.unop • x) i) • z i = a • (op (ent T x i) • z i)
        rw [ent_smul, MulOpposite.op_mul, op_unop, mul_smul] }
  refine (General.isNullHomotopic_iff_homotopic_zero g).mp ⟨h, fun n x hx ↦ ?_, fun x ↦ ?_⟩
  · refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hm := N.smul_mem _ _ _ _ (hzi i).1 (hx i)
    have hdeg : T.deg i - 1 + (n - T.deg i) = n - 1 := by ring
    exact hdeg ▸ hm
  · have hgx : g.toFun x = ∑ i, op (ent T x i) • g.toFun (gen T i) := by
      conv_lhs => rw [← (basis T).expand x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ g.map_smul _ _
    have hdh : N.d (h x) = (∑ i, op (ent T x i) • g.toFun (gen T i))
        - (∑ i, ∑ j, op (ent T x i) • op (T.δ j i) • z j)
        - ∑ i, sgn T i • (op (A.d (ent T x i)) • z i) := by
      change N.d (∑ i, op (ent T x i) • z i) = _
      rw [map_sum]
      have ht : ∀ i, N.d (op (ent T x i) • z i) =
          op (ent T x i) • g.toFun (gen T i)
            - (∑ j, op (ent T x i) • op (T.δ j i) • z j)
            - sgn T i • (op (A.d (ent T x i)) • z i) := by
        intro i
        rw [DGModule.leibniz_any N (hzi i).1, (hzi i).2.2, smul_sub, Finset.smul_sum,
          negOnePow_sub_one, neg_smul, ← sub_eq_add_neg]
      simp only [ht, Finset.sum_sub_distrib]
    have hhd : h ((module T).d x) =
        (∑ i, ∑ j, op (ent T x i) • op (T.δ j i) • z j)
          + ∑ j, sgn T j • (op (A.d (ent T x j)) • z j) := by
      change ∑ j, op (ent T ((module T).d x) j) • z j = _
      simp only [ent_d, MulOpposite.op_add, add_smul, Finset.sum_add_distrib, Finset.op_sum,
        Finset.sum_smul, MulOpposite.op_mul, mul_smul]
      congr 1
      · exact Finset.sum_comm
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [MulOpposite.op_smul, smul_assoc]
    rw [hgx, hdh, hhd]; abel

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

/-- **A strictly weighted finite twisted complex is compact** in the derived category. -/
theorem isCompact (w : ι → ℕ) (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i) :
    IsCompactObject.{0} ((toDerivedCategory' A).obj (module T)) :=
  isCompactObject_q_of_isFinite A (isFinite T) fun _ ↦
    bijective_q_map_of_leftOrthogonal (leftOrthogonal T w hw) _

/-- Coordinate projection as a homogeneous right `A`-linear map of degree `-T.deg i`. -/
def coordHom (i : ι) : HomogeneousMap A (module T) (regularModule A) (-T.deg i) :=
  ⟨coord T i,
   fun n x hx ↦ by
     have := hx i
     rwa [sub_eq_add_neg] at this,
   fun _ _ ↦ rfl⟩

/-- Every bimodule with underlying right module `TwistCol.module T` has a graded dual basis. -/
def dualBasis {B : DifferentialGradedAlgebra.{0, 0} k} (F : Bimodule B A)
    (hR : F.rightModule = module T) : Lift.GradedDualBasis F :=
  have := hR
  { m := Fintype.card ι
    sh s := -T.deg ((Fintype.equivFin ι).symm s)
    δ s := hR ▸ gen T ((Fintype.equivFin ι).symm s)
    δ_mem s := by
      cases F with | mk rm la =>
        dsimp only at hR ⊢; subst hR; rw [neg_neg]; exact (basis T).gen_mem _
    φ s := by
      cases F with | mk rm la =>
        dsimp only at hR ⊢; subst hR; exact coordHom T ((Fintype.equivFin ι).symm s)
    recon x := by
      cases F with | mk rm la =>
        dsimp only at hR ⊢; subst hR
        let f : ι → (module T).M := fun i ↦ op (ent T x i) • gen T i
        exact ((basis T).expand x).symm.trans
          (Fintype.sum_equiv (Fintype.equivFin ι).symm
            (f ∘ (Fintype.equivFin ι).symm) f (fun _ ↦ rfl)).symm }

end TwistCol

/-! ## Section 2: Sign twist and the endomorphism DG algebra `TwistEnd` -/

section SignTwist

variable {k : Type} [CommRing k] (A : DifferentialGradedAlgebra.{0, 0} k)

/-- The grading involution `a ↦ (-1)^|a| • a` on a DG algebra `A`. -/
def signTwist : A.A →ₗ[k] A.A :=
  (DirectSum.toModule k ℤ A.A (fun n ↦ (n.negOnePow : ℤ) • (A.grading n).subtype)).comp
    (DirectSum.decomposeLinearEquiv A.grading).toLinearMap

theorem signTwist_of_mem {n : ℤ} {a : A.A} (ha : a ∈ A.grading n) :
    signTwist A a = (n.negOnePow : ℤ) • a := by
  change DirectSum.toModule k ℤ A.A (fun m ↦ (m.negOnePow : ℤ) • (A.grading m).subtype)
    (DirectSum.decompose A.grading a) = _
  rw [DirectSum.decompose_of_mem A.grading ha, ← DirectSum.lof_eq_of k]
  exact DirectSum.toModule_lof k _ _

theorem signTwist_mem {n : ℤ} {a : A.A} (ha : a ∈ A.grading n) :
    signTwist A a ∈ A.grading n := by
  rw [signTwist_of_mem A ha]; exact zsmul_mem ha _

theorem mul_signTwist_of_deg0 {e a : A.A} (he : e ∈ A.grading 0) :
    e * signTwist A a = signTwist A (e * a) := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add x y hx hy => rw [map_add, mul_add, mul_add, map_add, hx, hy]
  | @homogeneous n x =>
    have hex : e * x.1 ∈ A.grading n := by simpa using SetLike.mul_mem_graded he x.2
    rw [signTwist_of_mem A x.2, signTwist_of_mem A hex, mul_smul_comm]

end SignTwist

namespace TwistEnd

variable {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}
  {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data A ι)

/-- `ι × ι` matrices over `A` cut on both sides by `T.f`. -/
structure Mat where
  /-- The underlying matrix. -/
  mat : Matrix ι ι A.A
  cut : ∀ j i, T.f j * mat j i = mat j i ∧ mat j i * T.f i = mat j i

/-- Alias for `Mat T`. -/
abbrev sub := Mat T

/-- Entry `(j, i)` of an endomorphism matrix. -/
abbrev val (M : Mat T) (j i : ι) : A.A := M.mat j i

omit [DecidableEq ι] in
theorem ext {M N : Mat T} (h : ∀ j i, val T M j i = val T N j i) : M = N := by
  cases M; cases N; congr; exact Matrix.ext h

instance : Zero (Mat T) := ⟨⟨0, fun _ _ ↦ by simp⟩⟩
instance : Add (Mat T) := ⟨fun M N ↦ ⟨M.mat + N.mat, fun j i ↦ by
  simp only [Matrix.add_apply, mul_add, add_mul, (M.cut j i).1, (N.cut j i).1, (M.cut j i).2,
    (N.cut j i).2, and_self]⟩⟩
instance : Neg (Mat T) := ⟨fun M ↦ ⟨-M.mat, fun j i ↦ by
  simp only [Matrix.neg_apply, mul_neg, neg_mul, (M.cut j i).1, (M.cut j i).2, and_self]⟩⟩
instance : Sub (Mat T) := ⟨fun M N ↦ ⟨M.mat - N.mat, fun j i ↦ by
  simp only [Matrix.sub_apply, mul_sub, sub_mul, (M.cut j i).1, (N.cut j i).1, (M.cut j i).2,
    (N.cut j i).2, and_self]⟩⟩
instance : SMul ℕ (Mat T) := ⟨fun n M ↦ ⟨n • M.mat, fun j i ↦ by
  simp only [Matrix.smul_apply, mul_smul_comm, smul_mul_assoc, (M.cut j i).1, (M.cut j i).2,
    and_self]⟩⟩
instance : SMul ℤ (Mat T) := ⟨fun n M ↦ ⟨n • M.mat, fun j i ↦ by
  simp only [Matrix.smul_apply, mul_smul_comm, smul_mul_assoc, (M.cut j i).1, (M.cut j i).2,
    and_self]⟩⟩
instance : SMul k (Mat T) := ⟨fun c M ↦ ⟨c • M.mat, fun j i ↦ by
  simp only [Matrix.smul_apply, mul_smul_comm, smul_mul_assoc, (M.cut j i).1, (M.cut j i).2,
    and_self]⟩⟩
instance : One (Mat T) := ⟨⟨Matrix.diagonal T.f, fun j i ↦ by
  by_cases h : j = i
  · subst h; simp [T.f_idem]
  · simp [h]⟩⟩
instance : Mul (Mat T) := ⟨fun M N ↦ ⟨M.mat * N.mat, fun j i ↦ by
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
  exact ⟨Finset.sum_congr rfl fun l _ ↦ by rw [(M.cut j l).1],
    Finset.sum_congr rfl fun l _ ↦ by rw [mul_assoc, (N.cut l i).2]⟩⟩⟩

omit [DecidableEq ι] in
theorem mat_injective : Function.Injective (Mat.mat : Mat T → Matrix ι ι A.A) :=
  fun _ _ h ↦ ext T fun j i ↦ congrFun (congrFun h j) i

instance : Ring (Mat T) :=
  { (mat_injective T).nonUnitalRing Mat.mat rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) with
    one := 1
    one_mul := fun M ↦ ext T fun j i ↦ by
      change (Matrix.diagonal T.f * M.mat) j i = M.mat j i
      rw [Matrix.diagonal_mul, (M.cut j i).1]
    mul_one := fun M ↦ ext T fun j i ↦ by
      change (M.mat * Matrix.diagonal T.f) j i = M.mat j i
      rw [Matrix.mul_diagonal, (M.cut j i).2] }

instance : Algebra k (Mat T) where
  algebraMap :=
    { toFun := fun c ↦ c • (1 : Mat T)
      map_one' := ext T fun j i ↦ one_smul k _
      map_mul' := fun a b ↦ mat_injective T (by
        change (a * b) • Matrix.diagonal T.f = (a • Matrix.diagonal T.f) * (b • Matrix.diagonal T.f)
        rw [smul_mul_smul_comm, Matrix.diagonal_mul_diagonal]
        ext j i; simp [T.f_idem])
      map_zero' := ext T fun j i ↦ zero_smul k _
      map_add' := fun a b ↦ ext T fun j i ↦ add_smul a b (Matrix.diagonal T.f j i) }
  commutes' := fun c M ↦ mat_injective T (by
    change (c • Matrix.diagonal T.f) * M.mat = M.mat * (c • Matrix.diagonal T.f)
    rw [Matrix.smul_mul, Matrix.mul_smul]
    congr 1; exact (congrArg Mat.mat (one_mul M)).trans (congrArg Mat.mat (mul_one M)).symm)
  smul_def' := fun c M ↦ ext T fun j i ↦ by
    change c • M.mat j i = ((c • Matrix.diagonal T.f) * M.mat) j i
    rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.diagonal_mul, (M.cut j i).1]

theorem val_add (M N : Mat T) (j i : ι) : val T (M + N) j i = val T M j i + val T N j i := rfl

theorem val_smul (c : k) (M : Mat T) (j i : ι) : val T (c • M) j i = c • val T M j i := rfl

theorem val_sum {α : Type*} (s : Finset α) (g : α → Mat T) (j i : ι) :
    val T (∑ a ∈ s, g a) j i = ∑ a ∈ s, val T (g a) j i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, val_add, ih]

/-- Degree-`m` endomorphisms: entry `(j, i)` lies in degree `m + deg i - deg j`. -/
def gr (m : ℤ) : Submodule k (Mat T) where
  carrier := {M | ∀ j i, val T M j i ∈ A.grading (m + T.deg i - T.deg j)}
  add_mem' ha hb j i := Submodule.add_mem _ (ha j i) (hb j i)
  zero_mem' _ _ := Submodule.zero_mem _
  smul_mem' c _ ha j i := by rw [val_smul]; exact Submodule.smul_mem _ c (ha j i)

theorem iSupIndep_gr : iSupIndep (gr T) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s z hz hsum m hm
  refine ext T fun j i ↦ ?_
  change val T (z m) j i = 0
  have hsum' : ∑ n ∈ s, val T (z n) j i = 0 := by
    rw [← val_sum]; exact congrArg (fun w : Mat T ↦ val T w j i) hsum
  have := TwistCol.eq_zero_of_sum (A := A) (s := s.image (fun n ↦ n + T.deg i - T.deg j))
    (z := fun q ↦ val T (z (q - T.deg i + T.deg j)) j i) (fun q hq ↦ by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
      have h := hz n hn j i
      convert h using 3 <;> ring) (by
      rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
      refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans hsum'
      congr 2; ring) (m + T.deg i - T.deg j) (Finset.mem_image_of_mem _ hm)
  convert this using 2; ring

/-- Single-entry cut matrix `T.f j * r * T.f i` at `(j, i)`. -/
def single (j i : ι) (r : A.A) : sub T :=
  ⟨Matrix.of fun a b ↦ if a = j ∧ b = i then T.f j * r * T.f i else 0, fun a b ↦ by
    dsimp only [Matrix.of_apply]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      simp only [← mul_assoc, T.f_idem, true_and]
      simp only [mul_assoc, T.f_idem]
    · simp⟩

theorem single_mem (j i : ι) {q : ℤ} {r : A.A} (hr : r ∈ A.grading q) :
    single T j i r ∈ gr T (q - T.deg i + T.deg j) := fun a b ↦ by
  change (if a = j ∧ b = i then T.f j * r * T.f i else 0) ∈ _
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have := SetLike.mul_mem_graded (SetLike.mul_mem_graded (T.f_mem a) hr) (T.f_mem b)
    convert this using 2; ring
  · exact Submodule.zero_mem _

theorem iSup_gr : ⨆ m, gr T m = ⊤ := by
  classical
  rw [eq_top_iff]
  rintro M -
  have hM : M = ∑ j, ∑ i, ∑ q ∈ (DirectSum.decompose A.grading (val T M j i)).support,
      single T j i (DirectSum.decompose A.grading (val T M j i) q) := by
    refine ext T fun a b ↦ ?_
    simp only [val_sum]
    rw [Finset.sum_eq_single a (fun j _ hj ↦ Finset.sum_eq_zero fun i _ ↦
        Finset.sum_eq_zero fun q _ ↦ by change (if a = j ∧ b = i then _ else _) = 0; simp [hj.symm]) (by simp),
      Finset.sum_eq_single b (fun i _ hi ↦
        Finset.sum_eq_zero fun q _ ↦ by change (if a = a ∧ b = i then _ else _) = 0; simp [hi.symm]) (by simp)]
    simp only [val, single, Matrix.of_apply, and_self, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul,
      DirectSum.sum_support_decompose A.grading, (M.cut a b).1, (M.cut a b).2]
  rw [hM]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun q _ ↦
    Submodule.mem_iSup_of_mem _ (single_mem T j i (SetLike.coe_mem _))

theorem isInternal_gr : DirectSum.IsInternal (gr T) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨iSupIndep_gr T, iSup_gr T⟩

/-- Left action of `sub T` on `TwistCol.module T` by matrix-vector multiplication. -/
def mulVec (M : sub T) (x : (TwistCol.module T).M) : (TwistCol.module T).M :=
  (⟨fun j ↦ ∑ i, val T M j i * TwistCol.ent T x i, fun j ↦ by
    simp only [Finset.mul_sum, ← mul_assoc, (M.cut j _).1]⟩ : TwistCol.sub T)

theorem ent_mulVec (M : sub T) (x : (TwistCol.module T).M) (j : ι) :
    TwistCol.ent T (mulVec T M x) j = ∑ i, val T M j i * TwistCol.ent T x i := rfl

theorem mulVec_gen (M : sub T) (j l : ι) :
    TwistCol.ent T (mulVec T M (TwistCol.gen T l)) j = val T M j l := by
  rw [ent_mulVec, TwistCol.ent_gen,
    Finset.sum_eq_single l (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, mul_zero]) (by simp),
    Pi.single_eq_same, (M.cut j l).2]

theorem ext_mulVec {M N : sub T} (h : ∀ x, mulVec T M x = mulVec T N x) : M = N :=
  ext T fun j l ↦ by rw [← mulVec_gen, ← mulVec_gen, h]

theorem mulVec_add (M N : sub T) (x : (TwistCol.module T).M) :
    mulVec T (M + N) x = mulVec T M x + mulVec T N x :=
  TwistCol.ent_ext T (funext fun j ↦ by
    simp only [ent_mulVec, TwistCol.ent_add, Pi.add_apply, val_add, add_mul,
      Finset.sum_add_distrib])

theorem val_zsmul (c : ℤ) (M : Mat T) (j i : ι) : val T (c • M) j i = c • val T M j i := rfl

theorem mulVec_zsmul (c : ℤ) (M : sub T) (x : (TwistCol.module T).M) :
    mulVec T (c • M) x = c • mulVec T M x :=
  TwistCol.ent_ext T (funext fun j ↦ by
    simp only [ent_mulVec, TwistCol.ent_zsmul, Pi.smul_apply, val_zsmul, smul_mul_assoc,
      Finset.smul_sum])

theorem mulVec_mul (M N : sub T) (x : (TwistCol.module T).M) :
    mulVec T (M * N) x = mulVec T M (mulVec T N x) :=
  TwistCol.ent_ext T (funext fun j ↦ by
    simp only [ent_mulVec]
    change ∑ l, (∑ i, val T M j i * val T N i l) * TwistCol.ent T x l = _
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm)

/-- Differential on `sub T`. -/
def dFun (M : sub T) : Matrix ι ι A.A :=
  fun j l ↦ ∑ i, T.δ j i * val T M i l + TwistCol.sgn T j • A.d (val T M j l)
    - ∑ i, (TwistCol.sgn T j * TwistCol.sgn T i) • (signTwist A (val T M j i) * T.δ i l)

theorem dFun_cut (M : sub T) (j l : ι) :
    T.f j * dFun T M j l = dFun T M j l ∧ dFun T M j l * T.f l = dFun T M j l := by
  have hdL : T.f j * A.d (val T M j l) = A.d (val T M j l) := by
    have := DGA.leibniz_left A (T.f_mem j) (val T M j l)
    rw [T.f_d, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul, (M.cut j l).1] at this
    exact this.symm
  have hdR : A.d (val T M j l) * T.f l = A.d (val T M j l) := by
    have := DGA.d_mul_closed A (T.f_mem l) (T.f_d l) (val T M j l)
    rw [(M.cut j l).2] at this
    exact this.symm
  have hsL : ∀ i, T.f j * signTwist A (val T M j i) = signTwist A (val T M j i) := fun i ↦ by
    rw [mul_signTwist_of_deg0 A (T.f_mem j), (M.cut j i).1]
  constructor
  · simp only [dFun, mul_sub, mul_add, Finset.mul_sum, ← mul_assoc, T.δ_left, mul_smul_comm, hdL,
      hsL]
  · simp only [dFun, sub_mul, add_mul, Finset.sum_mul, mul_assoc, (M.cut _ l).2, smul_mul_assoc, hdR,
      T.δ_right]

/-- The differential on `sub T` as a `k`-linear map. -/
def dLin : sub T →ₗ[k] sub T where
  toFun M := ⟨dFun T M, dFun_cut T M⟩
  map_add' M N := ext T fun j l ↦ by
    change dFun T (M + N) j l = dFun T M j l + dFun T N j l
    simp only [dFun, val_add, mul_add, Finset.sum_add_distrib, map_add, smul_add, add_mul]
    abel
  map_smul' c M := ext T fun j l ↦ by
    simp only [RingHom.id_apply, val_smul]
    change dFun T (c • M) j l = c • dFun T M j l
    simp only [dFun, val_smul, mul_smul_comm, ← Finset.smul_sum, map_smul, smul_comm _ c,
      smul_mul_assoc, smul_add, smul_sub]

theorem val_dLin_homog {m : ℤ} {M : sub T} (hM : M ∈ gr T m) (j l : ι) :
    val T (dLin T M) j l = ∑ i, T.δ j i * val T M i l + TwistCol.sgn T j • A.d (val T M j l)
      - (m.negOnePow : ℤ) • ∑ i, val T M j i * T.δ i l := by
  change dFun T M j l = _
  simp only [dFun, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [signTwist_of_mem A (hM j i), smul_mul_assoc, smul_smul]
  congr 1
  simp only [TwistCol.sgn, ← Units.val_mul, ← Int.negOnePow_add]
  congr 1
  have h : T.deg j + T.deg i + (m + T.deg i - T.deg j) = m + (T.deg i + T.deg i) := by ring
  rw [h, Int.negOnePow_add, Int.negOnePow_even _ ⟨T.deg i, rfl⟩, mul_one]

theorem dLin_mem (m : ℤ) (M : sub T) (hM : M ∈ gr T m) : dLin T M ∈ gr T (m + 1) := fun j l ↦ by
  rw [val_dLin_homog T hM]
  refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_)
    (zsmul_mem ?_ _)) (zsmul_mem (Submodule.sum_mem _ fun i _ ↦ ?_) _)
  · have := SetLike.mul_mem_graded (T.δ_mem j i) (hM i l); convert this using 2; ring
  · have := A.d_mem _ _ (hM j l); convert this using 2; ring
  · have := SetLike.mul_mem_graded (hM j i) (T.δ_mem i l); convert this using 2; ring

theorem mul_mem {m n : ℤ} {M N : sub T} (hM : M ∈ gr T m) (hN : N ∈ gr T n) :
    M * N ∈ gr T (m + n) := fun j l ↦
  Submodule.sum_mem _ fun i _ ↦ by
    have := SetLike.mul_mem_graded (hM j i) (hN i l); convert this using 2; ring

theorem one_mem : (1 : sub T) ∈ gr T 0 := fun j i ↦ by
  change Matrix.diagonal T.f j i ∈ _
  by_cases h : j = i
  · subst h; simp only [Matrix.diagonal_apply_eq, zero_add, sub_self]; exact T.f_mem j
  · simp only [Matrix.diagonal_apply_ne _ h]; exact Submodule.zero_mem _

/-- Matrix-vector Leibniz identity for homogeneous endomorphisms. -/
theorem mulVec_d {m : ℤ} {M : sub T} (hM : M ∈ gr T m) (x : (TwistCol.module T).M) :
    mulVec T (dLin T M) x = (TwistCol.module T).d (mulVec T M x) -
      (m.negOnePow : ℤ) • mulVec T M ((TwistCol.module T).d x) := by
  rw [eq_sub_iff_add_eq]
  refine TwistCol.ent_ext T (funext fun j ↦ ?_)
  simp only [ent_mulVec, val_dLin_homog T hM, TwistCol.ent_d, TwistCol.ent_zsmul, Pi.smul_apply,
    TwistCol.ent_add, Pi.add_apply]
  simp only [sub_mul, add_mul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, mul_add, map_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    DGA.leibniz_left A (hM j _), smul_add, mul_assoc]
  have hs : ∀ i, TwistCol.sgn T j • ((m + T.deg i - T.deg j).negOnePow : ℤ) •
      (val T M j i * A.d (TwistCol.ent T x i)) =
      (m.negOnePow : ℤ) • TwistCol.sgn T i • (val T M j i * A.d (TwistCol.ent T x i)) := by
    intro i
    rw [smul_smul, smul_smul]
    congr 1
    simp only [TwistCol.sgn, ← Units.val_mul, ← Int.negOnePow_add]
    congr 2; ring
  simp only [hs]
  rw [Finset.sum_comm (f := fun l i ↦ T.δ j i * (val T M i l * TwistCol.ent T x l))]
  rw [Finset.sum_comm (f := fun l i ↦ (m.negOnePow : ℤ) • (val T M j i * (T.δ i l * TwistCol.ent T x l)))]
  abel

theorem dLin_dLin_homog {m : ℤ} {M : sub T} (hM : M ∈ gr T m) : dLin T (dLin T M) = 0 := by
  refine ext_mulVec T fun x ↦ ?_
  rw [mulVec_d T (dLin_mem T m M hM), mulVec_d T hM, mulVec_d T hM]
  change (TwistCol.module T).d ((TwistCol.module T).d (mulVec T M x) -
      (m.negOnePow : ℤ) • mulVec T M ((TwistCol.module T).d x)) -
    ((m + 1).negOnePow : ℤ) • ((TwistCol.module T).d (mulVec T M ((TwistCol.module T).d x)) -
      (m.negOnePow : ℤ) • mulVec T M ((TwistCol.module T).d ((TwistCol.module T).d x))) =
    mulVec T 0 x
  have hdd : ∀ y : (TwistCol.module T).M, (TwistCol.module T).d ((TwistCol.module T).d y) = 0 :=
    fun y ↦ LinearMap.congr_fun (TwistCol.module T).d_comp_d y
  have h0 : mulVec T 0 x = 0 := TwistCol.ent_ext T (funext fun _ ↦
    Finset.sum_eq_zero fun _ _ ↦ zero_mul _)
  rw [map_sub, map_zsmul, hdd, hdd, h0, smul_sub, Int.negOnePow_succ, Units.val_neg]
  have hm0 : mulVec T M 0 = 0 := TwistCol.ent_ext T (funext fun _ ↦ by
    simp only [ent_mulVec]; exact Finset.sum_eq_zero fun _ _ ↦ mul_zero _)
  rw [hm0, smul_zero, smul_zero, sub_zero, zero_sub, neg_smul, sub_neg_eq_add, neg_add_cancel]

instance : SetLike.GradedMonoid (gr T) where
  one_mem := one_mem T
  mul_mem := fun _ _ _ _ hM hN ↦ mul_mem T hM hN

instance : GradedAlgebra (gr T) where
  toDecomposition := (isInternal_gr T).chooseDecomposition

/-- **The endomorphism DG algebra of a finite twisted complex.** -/
def dga : DifferentialGradedAlgebra.{0, 0} k :=
  { A := Mat T
    grading := gr T
    d := dLin T
    d_comp_d := LinearMap.ext fun M ↦ by
      induction M using DirectSum.Decomposition.inductionOn (gr T) with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add]; exact congrArg₂ (· + ·) hx hy
      | homogeneous x => exact dLin_dLin_homog T x.2
    d_mem := dLin_mem T
    leibniz := fun m n M N hM hN ↦ by
      refine ext_mulVec T fun x ↦ ?_
      rw [mulVec_d T (mul_mem T hM hN), mulVec_add, mulVec_zsmul, mulVec_mul, mulVec_mul,
        mulVec_mul, mulVec_mul, mulVec_d T hM, mulVec_d T hN]
      have hma : ∀ y z, mulVec T M (y - z) = mulVec T M y - mulVec T M z := fun y z ↦
        TwistCol.ent_ext T (funext fun _ ↦ by
          change ∑ i, val T M _ i * (TwistCol.ent T y i - TwistCol.ent T z i) =
            (∑ i, val T M _ i * TwistCol.ent T y i) - ∑ i, val T M _ i * TwistCol.ent T z i
          simp only [mul_sub, Finset.sum_sub_distrib])
      have hms : ∀ (c : ℤ) y, mulVec T M (c • y) = c • mulVec T M y := fun c y ↦
        TwistCol.ent_ext T (funext fun _ ↦ by
          simp only [ent_mulVec, TwistCol.ent_zsmul, Pi.smul_apply, mul_smul_comm, Finset.smul_sum])
      rw [hma, hms, smul_sub, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
      abel }

/-- The canonical left action of `B` on `TwistCol.module T` via `φ : B.Hom (dga T)`. -/
@[instance_reducible]
def leftModule {B : DifferentialGradedAlgebra.{0, 0} k} (φ : B.Hom (dga T)) :
    Module B.A (TwistCol.module T).M where
  smul b x := mulVec T (φ.toAlgebraHom b) x
  one_smul x := TwistCol.ent_ext T (funext fun j ↦ by
    change TwistCol.ent T (mulVec T (φ.toAlgebraHom 1) x) j = _
    rw [map_one]
    change ∑ i, Matrix.diagonal T.f j i * TwistCol.ent T x i = _
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [Matrix.diagonal_apply_ne _ hi.symm, zero_mul]) (by simp),
      Matrix.diagonal_apply_eq, TwistCol.f_ent])
  mul_smul a b x := by
    change mulVec T (φ.toAlgebraHom (a * b)) x = mulVec T (φ.toAlgebraHom a) (mulVec T (φ.toAlgebraHom b) x)
    rw [map_mul]; exact mulVec_mul T _ _ _
  smul_zero b := TwistCol.ent_ext T (funext fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ mul_zero _)
  smul_add b x y := TwistCol.ent_ext T (funext fun j ↦ by
    change ∑ i, val T (φ.toAlgebraHom b) j i * (TwistCol.ent T x i + TwistCol.ent T y i) =
      (∑ i, val T (φ.toAlgebraHom b) j i * TwistCol.ent T x i) +
        ∑ i, val T (φ.toAlgebraHom b) j i * TwistCol.ent T y i
    simp only [mul_add, Finset.sum_add_distrib])
  add_smul a b x := by
    change mulVec T (φ.toAlgebraHom (a + b)) x = mulVec T (φ.toAlgebraHom a) x + mulVec T (φ.toAlgebraHom b) x
    rw [map_add]; exact mulVec_add T _ _ _
  zero_smul x := TwistCol.ent_ext T (funext fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
    rw [map_zero]; exact zero_mul _)

/-- **The DG `(B, A)`-bimodule associated to a DG algebra map `φ : B.Hom (dga T)`.** -/
def bimodule {B : DifferentialGradedAlgebra.{0, 0} k} (φ : B.Hom (dga T)) : Bimodule B A :=
  letI := leftModule T φ
  haveI : IsScalarTower k B.A (TwistCol.module T).M := ⟨fun c b x ↦ TwistCol.ent_ext T (funext fun _ ↦ by
    change ∑ i, val T (φ.toAlgebraHom (c • b)) _ i * _ = c • ∑ i, val T (φ.toAlgebraHom b) _ i * _
    rw [map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [show val T (c • φ.toAlgebraHom b) _ _ = c • val T (φ.toAlgebraHom b) _ _ from
        val_smul T c _ _ _, smul_mul_assoc])⟩
  bimoduleOfAction (TwistCol.module T)
    (fun m n b x hb hx j ↦ Submodule.sum_mem _ fun i _ ↦ by
      have hm := SetLike.mul_mem_graded (φ.map_grading m b hb j i) (hx i)
      have hdeg : m + T.deg i - T.deg j + (n - T.deg i) = m + n - T.deg j := by ring
      exact hdeg ▸ hm)
    (fun m _ b x hb _ ↦ by
      change (TwistCol.module T).d (mulVec T (φ.toAlgebraHom b) x) =
        mulVec T (φ.toAlgebraHom (B.d b)) x +
          (m.negOnePow : ℤ) • mulVec T (φ.toAlgebraHom b) ((TwistCol.module T).d x)
      have hmd : dLin T (φ.toAlgebraHom b) = φ.toAlgebraHom (B.d b) := (φ.map_d b).symm
      exact eq_add_of_sub_eq ((mulVec_d T (φ.map_grading m b hb) x).symm.trans (by rw [hmd])))
    (fun b a x ↦ TwistCol.ent_ext T (funext fun _ ↦ by
      change ∑ i, val T (φ.toAlgebraHom b) _ i * (TwistCol.ent T x i * a) =
        (∑ i, val T (φ.toAlgebraHom b) _ i * TwistCol.ent T x i) * a
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm))

theorem bimodule_rightModule {B : DifferentialGradedAlgebra.{0, 0} k} (φ : B.Hom (dga T)) :
    (bimodule T φ).rightModule = TwistCol.module T := rfl

end TwistEnd

/-! ## Section 3: Lifting a `QuiverEvaluation` to an arbitrary DG algebra -/

section QuiverLift

open TauCeti TauCeti.PathAlgebra

/-- Lift a `QuiverEvaluation` into an arbitrary target DG algebra `C`. -/
def quiverEvalToDGAHom {R : Type} [CommRing R] {n : ℕ} [Quiver.{0} (Fin n)]
    (D : QuiverDGData R (n := n)) (C : DifferentialGradedAlgebra.{0, 0} R)
    (E : QuiverEvaluation R n C.A)
    (hidem_mem : ∀ v, E.idem v ∈ C.grading 0)
    (hidem_d : ∀ v, C.d (E.idem v) = 0)
    (harrow_mem : ∀ {i j : Fin n} (a : i ⟶ j), E.arrow a ∈ C.grading (D.degree a))
    (harrow_d : ∀ {i j : Fin n} (a : i ⟶ j), C.d (E.arrow a) = E.algHom (D.boundary a)) :
    D.algebra.Hom C where
  toAlgebraHom := E.algHom
  map_grading m x hx := by
    have hpath : ∀ {i j : Fin n} (p : Quiver.Path i j),
        E.algHom (ofPath ⟨i, j, p⟩) ∈ C.grading (p.addWeight D.degree) := by
      intro i j p
      induction p with
      | nil =>
        rw [← vertexIdempotent_eq_ofPath, E.algHom_idem]
        simpa using hidem_mem _
      | cons p a ih =>
        rw [← ofArrow_mul_ofPath, map_mul, E.algHom_arrow, Quiver.Path.addWeight_cons, add_comm]
        exact SetLike.mul_mem_graded (harrow_mem a) ih
    suffices gradeBy R D.degree m ≤ (C.grading m).comap E.algHom.toLinearMap from this hx
    rw [gradeBy_eq_span_image_basis]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨q, hq, rfl⟩
    change E.algHom ((pathAlgebraBasis R (Fin n)) q) ∈ C.grading m
    rw [coe_pathAlgebraBasis]
    exact (show q.2.2.addWeight D.degree = m from hq) ▸ hpath q.2.2
  map_d x := by
    have hpath : ∀ {i j : Fin n} (p : Quiver.Path i j),
        C.d (E.algHom (ofPath ⟨i, j, p⟩)) = E.algHom (D.algebra.d (ofPath ⟨i, j, p⟩)) := by
      intro i j p
      induction p with
      | nil =>
        rw [← vertexIdempotent_eq_ofPath, E.algHom_idem, hidem_d]
        change 0 = E.algHom (liftDerivation R D.degree D.boundary (vertexIdempotent R _))
        rw [liftDerivation_vertexIdempotent, map_zero]
      | cons p a ih =>
        change _ = E.algHom (liftDerivation R D.degree D.boundary (ofPath ⟨_, _, p.cons a⟩))
        rw [← ofArrow_mul_ofPath, map_mul, E.algHom_arrow,
          DGA.leibniz_left C (harrow_mem a), harrow_d a, ih,
          liftDerivation_ofArrow_mul R D.degree D.boundary D.boundary_left D.boundary_right,
          map_add, map_mul, Units.smul_def, map_zsmul, map_mul, E.algHom_arrow]
    induction x using PathAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single q c => rw [single_eq_smul_ofPath, map_smul, map_smul, map_smul, map_smul, hpath q.2.2]

end QuiverLift

end IntegralARC.Kernel
