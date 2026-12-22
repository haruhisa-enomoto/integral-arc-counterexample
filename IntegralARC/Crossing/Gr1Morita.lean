/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.Gr1Push
public import IntegralARC.Kernel.ExtKunneth

/-! # Morita contexts over finite twisted complexes and conservativity of corners

Let `data : TwistCol.Data U α`. A `MCtx data Λ` is a DG algebra `Λ` containing a (non-unital) copy
of `U`, together with column and row units `q j`, `p j` whose differentials are governed by
`data.δ`. It produces a non-unital map `TwistEnd.dga data → Λ`. If `data` is strictly weighted and
weakly generates `D(U)`, then a right DG `Λ`-module which is acyclic on the
`TwistEnd.dga data`-corner is acyclic on the `U`-corner (`MCtx.conserv`).
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Lift IntegralARC.Kernel
  IntegralARC.Lift.FiniteDirectedDGA IntegralARC.Kernel.Env TauCeti
open scoped TensorProduct DirectSum BigOperators

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {R : Type} [CommRing R]

lemma gm_sign {a b : ℤ} (h : Even (a - b)) : (a.negOnePow : ℤ) = (b.negOnePow : ℤ) :=
  negOnePow_val_eq_of_even_sub h

lemma gm_sign_mul (a b : ℤ) : (a.negOnePow : ℤ) * (b.negOnePow : ℤ) = ((a + b).negOnePow : ℤ) := by
  rw [← Units.val_mul, ← Int.negOnePow_add]

section Res

variable {U Λ : DifferentialGradedAlgebra.{0, 0} R} (φ : NUHom U Λ)

lemma NUHom.one_mem : φ.toLin 1 ∈ Λ.grading 0 := φ.map_grading 0 1 (SetLike.one_mem_graded _)

lemma NUHom.one_idem : φ.toLin 1 * φ.toLin 1 = φ.toLin 1 := by rw [← φ.map_mul, one_mul]

lemma NUHom.one_d : Λ.d (φ.toLin 1) = 0 := by rw [← φ.map_d, U.d_one, map_zero]

/-- The elements of a right `Λ`-module fixed by `φ 1`. -/
def NUHom.resSub (M : DifferentialGradedModule.{0, 0, 0} Λ) : Submodule R M.M where
  carrier := { x | op (φ.toLin 1) • x = x }
  zero_mem' := smul_zero _
  add_mem' hx hy := by
    change _ • _ = _
    rw [smul_add, show _ • _ = _ from hx, show _ • _ = _ from hy]
  smul_mem' c x hx := by
    change _ • _ = _
    rw [smul_comm, show _ • _ = _ from hx]

lemma d_op_closed_smul (M : DifferentialGradedModule.{0, 0, 0} Λ) {e : Λ.A}
    (he : e ∈ Λ.grading 0) (hd : Λ.d e = 0) (x : M.M) : M.d (op e • x) = op e • M.d x := by
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => simp
  | add a b ha hb => simp only [smul_add, map_add, ha, hb]
  | @homogeneous n x =>
    rw [M.leibniz n 0 x.1 e x.2 he, hd, op_zero, zero_smul, smul_zero, add_zero]

/-- Restriction of a right DG `Λ`-module along a non-unital map: the corner `M φ(1)`. -/
def NUHom.res (M : DifferentialGradedModule.{0, 0, 0} Λ) : DifferentialGradedModule.{0, 0, 0} U :=
  let pr : M.M →ₗ[R] M.M :=
    { toFun := fun x ↦ op (φ.toLin 1) • x
      map_add' := fun _ _ ↦ smul_add _ _ _
      map_smul' := fun c _ ↦ smul_comm _ c _ }
  letI decomp : DirectSum.Decomposition (fun n ↦ (M.grading n).comap (φ.resSub M).subtype) :=
    (isInternal_fixed_comap M.grading (φ.resSub M) pr (fun _ ↦ Iff.rfl) fun n x hx ↦
      M.mem_grading_congr (add_zero n) (M.smul_mem n 0 x _ hx φ.one_mem)).chooseDecomposition
  let act : Module U.Aᵐᵒᵖ (φ.resSub M) :=
    { smul := fun u x ↦ ⟨op (φ.toLin u.unop) • x.1, by
        change op _ • op _ • _ = _
        rw [← mul_smul, ← op_mul, ← φ.map_mul, mul_one]⟩
      one_smul := fun x ↦ Subtype.ext x.2
      mul_smul := fun a b x ↦ Subtype.ext (by
        change op (φ.toLin (b.unop * a.unop)) • x.1 = op _ • op _ • x.1
        rw [φ.map_mul, op_mul, mul_smul])
      smul_zero := fun _ ↦ Subtype.ext (smul_zero _)
      smul_add := fun _ _ _ ↦ Subtype.ext (smul_add _ _ _)
      add_smul := fun a b x ↦ Subtype.ext (by
        change op (φ.toLin (a.unop + b.unop)) • x.1 = op _ • x.1 + op _ • x.1
        rw [map_add, MulOpposite.op_add, add_smul])
      zero_smul := fun x ↦ Subtype.ext (by
        change op (φ.toLin 0) • x.1 = 0
        rw [map_zero, op_zero, zero_smul]) }
  letI : Module U.Aᵐᵒᵖ (φ.resSub M) := act
  { M := φ.resSub M
    rmodule := act
    isScalarTower := ⟨fun c a x ↦ Subtype.ext (by
      change op (φ.toLin (c • a.unop)) • x.1 = c • op (φ.toLin a.unop) • x.1
      rw [map_smul, op_smul, smul_assoc])⟩
    grading := fun n ↦ (M.grading n).comap (φ.resSub M).subtype
    decomposition := decomp
    smul_mem := fun n m x u hx hu ↦ M.smul_mem n m x.1 _ hx (φ.map_grading m u hu)
    d :=
      { toFun := fun x ↦ ⟨M.d x.1, by
          change op _ • M.d x.1 = M.d x.1
          rw [← d_op_closed_smul M φ.one_mem φ.one_d, show op _ • x.1 = x.1 from x.2]⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun c _ ↦ Subtype.ext (map_smul _ c _) }
    d_mem := fun n x hx ↦ M.d_mem n x.1 hx
    d_comp_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun M.d_comp_d x.1)
    leibniz := fun n m x u hx hu ↦ Subtype.ext (by
      change M.d (op (φ.toLin u) • x.1) =
        op (φ.toLin u) • M.d x.1 + (n.negOnePow : ℤ) • (op (φ.toLin (U.d u)) • x.1)
      rw [φ.map_d]
      exact M.leibniz n m x.1 _ hx (φ.map_grading m u hu)) }

end Res

/-- A DG algebra `Λ` containing `U` and the column and row units of a twisted complex `data`. -/
structure MCtx {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
    (data : TwistCol.Data U α) (Λ : DifferentialGradedAlgebra.{0, 0} R) where
  φ : NUHom U Λ
  q : α → Λ.A
  p : α → Λ.A
  q_mem : ∀ j, q j ∈ Λ.grading (data.deg j)
  p_mem : ∀ j, p j ∈ Λ.grading (-data.deg j)
  q_f : ∀ j, q j * φ.toLin (data.f j) = q j
  f_p : ∀ j, φ.toLin (data.f j) * p j = p j
  pq : ∀ l j, p l * q j = if l = j then φ.toLin (data.f j) else 0
  d_q : ∀ j, Λ.d (q j) = ∑ k, q k * φ.toLin (data.δ k j)
  d_p : ∀ l, Λ.d (p l) = -(((data.deg l).negOnePow : ℤ) • ∑ k, φ.toLin (data.δ l k) * p k)

lemma edq_map_zero_of_homotopic {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} {f : M ⟶ N} (h : Homotopic f 0) :
    (toDerivedCategory' A).map f = 0 := by
  have h1 : (toHomotopyCategory A).map f = (toHomotopyCategory A).map 0 :=
    (CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel A) f 0).mpr h
  change (quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map f) = 0
  rw [h1, Functor.map_zero, Functor.map_zero]

/-- A morphism out of a finite twisted complex is null-homotopic when its values on generators are. -/
lemma homotopic_zero_of_gens {A : DifferentialGradedAlgebra.{0, 0} R} {ι : Type} [Fintype ι]
    [DecidableEq ι] (T : TwistCol.Data A ι) {N : DifferentialGradedModule.{0, 0, 0} A}
    (g : TwistCol.module T ⟶ N) (z : ι → N.M) (hz : ∀ i, z i ∈ N.grading (T.deg i - 1))
    (hzd : ∀ i, N.d (z i) = g.toFun (TwistCol.gen T i) - ∑ j, op (T.δ j i) • z j) :
    Homotopic g 0 := by
  let h : (TwistCol.module T).M →ₗ[A.Aᵐᵒᵖ] N.M :=
    { toFun := fun x ↦ ∑ i, op (TwistCol.ent T x i) • z i
      map_add' := fun x y ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [TwistCol.ent_add, Pi.add_apply, MulOpposite.op_add, add_smul]
      map_smul' := fun a x ↦ by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change op (TwistCol.ent T (op a.unop • x) i) • z i = a • (op (TwistCol.ent T x i) • z i)
        rw [TwistCol.ent_smul, MulOpposite.op_mul, op_unop, mul_smul] }
  refine (General.isNullHomotopic_iff_homotopic_zero g).mp ⟨h, fun n x hx ↦ ?_, fun x ↦ ?_⟩
  · refine Submodule.sum_mem _ fun i _ ↦ ?_
    exact N.mem_grading_congr (by ring) (N.smul_mem _ _ _ _ (hz i) (hx i))
  · have hgx : g.toFun x = ∑ i, op (TwistCol.ent T x i) • g.toFun (TwistCol.gen T i) := by
      conv_lhs => rw [← (TwistCol.basis T).expand x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ g.map_smul _ _
    have hdh : N.d (h x) = (∑ i, op (TwistCol.ent T x i) • g.toFun (TwistCol.gen T i))
        - (∑ i, ∑ j, op (TwistCol.ent T x i) • op (T.δ j i) • z j)
        - ∑ i, TwistCol.sgn T i • (op (A.d (TwistCol.ent T x i)) • z i) := by
      change N.d (∑ i, op (TwistCol.ent T x i) • z i) = _
      rw [map_sum]
      have ht : ∀ i, N.d (op (TwistCol.ent T x i) • z i) =
          op (TwistCol.ent T x i) • g.toFun (TwistCol.gen T i)
            - (∑ j, op (TwistCol.ent T x i) • op (T.δ j i) • z j)
            - TwistCol.sgn T i • (op (A.d (TwistCol.ent T x i)) • z i) := by
        intro i
        have hs : ((T.deg i - 1).negOnePow : ℤ) = -TwistCol.sgn T i := by
          rw [Int.negOnePow_sub]; simp [TwistCol.sgn]
        rw [DGModule.leibniz_any N (hz i), hzd i, smul_sub, Finset.smul_sum,
          hs, neg_smul, ← sub_eq_add_neg]
      simp only [ht, Finset.sum_sub_distrib]
    have hhd : h ((TwistCol.module T).d x) =
        (∑ i, ∑ j, op (TwistCol.ent T x i) • op (T.δ j i) • z j)
          + ∑ j, TwistCol.sgn T j • (op (A.d (TwistCol.ent T x j)) • z j) := by
      change ∑ j, op (TwistCol.ent T ((TwistCol.module T).d x) j) • z j = _
      simp only [TwistCol.ent_d, MulOpposite.op_add, add_smul, Finset.sum_add_distrib, Finset.op_sum,
        Finset.sum_smul, MulOpposite.op_mul, mul_smul]
      congr 1
      · exact Finset.sum_comm
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [MulOpposite.op_smul, smul_assoc]
    rw [hgx, hdh, hhd]; abel

namespace MCtx

variable {U Λ : DifferentialGradedAlgebra.{0, 0} R} {α : Type} [Fintype α] [DecidableEq α]
  {data : TwistCol.Data U α} (c : MCtx data Λ)

lemma f_pq (l j : α) (x : U.A) (hx : x * data.f l = x) :
    c.φ.toLin x * (c.p l * c.q j) = if l = j then c.φ.toLin x else 0 := by
  rw [c.pq]
  split_ifs with h
  · subst h; rw [← c.φ.map_mul, hx]
  · exact mul_zero _

/-- The underlying linear map of `MCtx.hom`. -/
def homLin : (TwistEnd.dga data).A →ₗ[R] Λ.A where
  toFun M := ∑ j, ∑ l, c.q j * c.φ.toLin (TwistEnd.val data M j l) * c.p l
  map_add' M N := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show TwistEnd.val data (M + N) j l = TwistEnd.val data M j l + TwistEnd.val data N j l from rfl,
      map_add, mul_add, add_mul]
  map_smul' r M := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show TwistEnd.val data (r • M) j l = r • TwistEnd.val data M j l from rfl,
      map_smul, mul_smul_comm, smul_mul_assoc]

lemma homLin_apply (M : (TwistEnd.dga data).A) :
    c.homLin M = ∑ j, ∑ l, c.q j * c.φ.toLin (TwistEnd.val data M j l) * c.p l := rfl

/-- `homLin M * q l = Σ q j * φ (M j l)`. -/
lemma homLin_mul_q (M : (TwistEnd.dga data).A) (l : α) :
    c.homLin M * c.q l = ∑ j, c.q j * c.φ.toLin (TwistEnd.val data M j l) := by
  rw [homLin_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_eq_single l]
  · rw [mul_assoc, mul_assoc, c.f_pq l l _ (M.cut j l).2, if_pos rfl]
  · intro i _ hi
    rw [mul_assoc, mul_assoc, c.f_pq i l _ (M.cut j i).2, if_neg hi, mul_zero]
  · simp

/-- `p j * homLin M = Σ φ (M j l) * p l`. -/
lemma p_mul_homLin (M : (TwistEnd.dga data).A) (j : α) :
    c.p j * c.homLin M = ∑ l, c.φ.toLin (TwistEnd.val data M j l) * c.p l := by
  rw [homLin_apply, Finset.mul_sum, Finset.sum_eq_single j]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, c.pq, if_pos rfl, ← c.φ.map_mul, (M.cut j l).1]
  · intro i _ hi
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, c.pq, if_neg (Ne.symm hi), zero_mul, zero_mul]
  · simp

lemma homLin_mul (M N : (TwistEnd.dga data).A) : c.homLin (M * N) = c.homLin M * c.homLin N := by
  conv_rhs => rw [c.homLin_apply N, Finset.mul_sum]
  have h1 : ∀ i, c.homLin M * ∑ l, c.q i * c.φ.toLin (TwistEnd.val data N i l) * c.p l =
      ∑ l, ∑ j, c.q j * c.φ.toLin (TwistEnd.val data M j i * TwistEnd.val data N i l) * c.p l := fun i ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, homLin_mul_q, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [c.φ.map_mul, mul_assoc (c.q j)]
  simp_rw [h1]
  have h2 : ∀ j l, c.q j * c.φ.toLin (TwistEnd.val data (M * N) j l) * c.p l =
      ∑ i, c.q j * c.φ.toLin (TwistEnd.val data M j i * TwistEnd.val data N i l) * c.p l := fun j l ↦ by
    have h3 : TwistEnd.val data (M * N) j l =
      ∑ i, TwistEnd.val data M j i * TwistEnd.val data N i l := rfl
    rw [h3, map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [homLin_apply]
  simp_rw [h2]
  refine Finset.sum_comm.trans (Eq.trans (Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm) Finset.sum_comm)

lemma homLin_mem {m : ℤ} {M : (TwistEnd.dga data).A} (hM : M ∈ (TwistEnd.dga data).grading m) :
    c.homLin M ∈ Λ.grading m := by
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun l _ ↦ ?_
  have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded (c.q_mem j)
    (c.φ.map_grading _ _ (hM j l))) (c.p_mem l)
  convert h using 2; ring

lemma homLin_d (M : (TwistEnd.dga data).A) :
    c.homLin ((TwistEnd.dga data).d M) = Λ.d (c.homLin M) := by
  induction M using DirectSum.Decomposition.inductionOn (TwistEnd.dga data).grading with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | @homogeneous m M =>
    have hterm : ∀ j l, Λ.d (c.q j * c.φ.toLin (TwistEnd.val data M.1 j l) * c.p l) =
        ∑ k, c.q k * c.φ.toLin (data.δ k j * TwistEnd.val data M.1 j l) * c.p l +
        TwistCol.sgn data j • (c.q j * c.φ.toLin (U.d (TwistEnd.val data M.1 j l)) * c.p l) -
        (m.negOnePow : ℤ) • ∑ k, c.q j * c.φ.toLin (TwistEnd.val data M.1 j l * data.δ l k) * c.p k := by
      intro j l
      have hx := c.φ.map_grading _ _ (M.2 j l)
      rw [DGA.leibniz_left Λ (SetLike.mul_mem_graded (c.q_mem j) hx),
        DGA.leibniz_left Λ (c.q_mem j), c.d_q, c.d_p, ← c.φ.map_d, add_mul, Finset.sum_mul,
        Finset.sum_mul, smul_mul_assoc, mul_neg, smul_neg, mul_smul_comm, smul_smul, gm_sign_mul,
        gm_sign (a := data.deg j + (m + data.deg l - data.deg j) + data.deg l) (b := m) ⟨data.deg l, by ring⟩, ← sub_eq_add_neg, Finset.mul_sum]
      refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) rfl)
        (congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_))
      · rw [c.φ.map_mul, mul_assoc (c.q k)]
      · rw [c.φ.map_mul]; simp only [mul_assoc]
    rw [homLin_apply, homLin_apply, map_sum]
    simp_rw [map_sum, hterm]
    change ∑ j, ∑ l, c.q j * c.φ.toLin (TwistEnd.val data (TwistEnd.dLin data M.1) j l) * c.p l = _
    simp_rw [TwistEnd.val_dLin_homog data M.2, map_sub, map_add, map_sum, map_zsmul, mul_sub, mul_add,
      sub_mul, add_mul, Finset.mul_sum, Finset.sum_mul, map_sum, mul_smul_comm, smul_mul_assoc,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ rfl) ?_
    · rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.smul_sum, ← Finset.smul_sum]
      congr 1
      rw [Finset.sum_comm]

/-- The non-unital map `TwistEnd.dga data → Λ`, `M ↦ Σ q j * φ (M j l) * p l`. -/
def hom : NUHom (TwistEnd.dga data) Λ where
  toLin := c.homLin
  map_mul := c.homLin_mul
  map_grading _ _ := c.homLin_mem
  map_d := c.homLin_d

lemma hom_toLin (M : (TwistEnd.dga data).A) :
    c.hom.toLin M = ∑ j, ∑ l, c.q j * c.φ.toLin (TwistEnd.val data M j l) * c.p l := rfl

lemma hom_one : c.hom.toLin 1 = ∑ j, c.q j * c.p j := by
  rw [hom_toLin]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ∀ l, TwistEnd.val data 1 j l = if j = l then data.f j else 0 := fun l ↦ by
    change Matrix.diagonal data.f j l = _
    rw [Matrix.diagonal_apply]
  refine (Finset.sum_eq_single j (fun l _ hl ↦ ?_) (by simp)).trans ?_
  · refine (congrArg (fun a ↦ c.q j * c.φ.toLin a * c.p l) ((h1 l).trans (if_neg hl.symm))).trans ?_
    rw [map_zero, mul_zero, zero_mul]
  · refine (congrArg (fun a ↦ c.q j * c.φ.toLin a * c.p j) ((h1 j).trans (if_pos rfl))).trans ?_
    rw [c.q_f]

lemma hom_one_mul_q (l : α) : c.hom.toLin 1 * c.q l = c.q l := by
  rw [hom_one, Finset.sum_mul, Finset.sum_eq_single l]
  · rw [mul_assoc, c.pq, if_pos rfl, c.q_f]
  · intro j _ hj; rw [mul_assoc, c.pq, if_neg hj, mul_zero]
  · simp

lemma p_mul_hom_one (l : α) : c.p l * c.hom.toLin 1 = c.p l := by
  rw [hom_one, Finset.mul_sum, Finset.sum_eq_single l]
  · rw [← mul_assoc, c.pq, if_pos rfl, c.f_p]
  · intro j _ hj; rw [← mul_assoc, c.pq, if_neg hj.symm, zero_mul]
  · simp

/-- **Conservativity.** A right DG `Λ`-module acyclic on the `TwistEnd.dga data`-corner is acyclic
on the `U`-corner, when `data` is strictly weighted and weakly generates `D(U)`. -/
theorem conserv (w : α → ℕ) (hw : ∀ j i, data.δ j i ≠ 0 → w j < w i)
    (hgen : ∀ X : derivedCategory' U,
      (∀ (n : ℤ) (f : (toDerivedCategory' U).obj (TwistCol.module data) ⟶ X⟦n⟧), f = 0) → Limits.IsZero X)
    (M : DifferentialGradedModule.{0, 0, 0} Λ)
    (hM : ∀ (m : ℤ) (x : M.M), x ∈ M.grading (m + 1) → M.d x = 0 → op (c.hom.toLin 1) • x = x →
      ∃ y ∈ M.grading m, M.d y = x)
    (m : ℤ) (x : M.M) (hx : x ∈ M.grading (m + 1)) (hdx : M.d x = 0)
    (hxe : op (c.φ.toLin 1) • x = x) : ∃ y ∈ M.grading m, M.d y = x := by
  let X := c.φ.res M
  let N := TwistCol.module data
  have hzero : Limits.IsZero ((toDerivedCategory' U).obj X) := by
    refine hgen _ fun n f ↦ ?_
    let e : (toDerivedCategory' U).obj (X.shift n) ≅ ((toDerivedCategory' U).obj X)⟦n⟧ :=
      ((toDerivedCategory' U).commShiftIso n).app X
    obtain ⟨g, hg⟩ := exists_lift_of_kProj (TwistCol.leftOrthogonal data w hw) (f ≫ e.inv)
    suffices h0 : (toDerivedCategory' U).map g = 0 by
      rw [← cancel_mono e.inv, ← hg, h0, Limits.zero_comp]
    let xi : α → M.M := fun i ↦ (show (c.φ.resSub M) from g.toFun (TwistCol.gen data i)).1
    have hxi_mem : ∀ i, xi i ∈ M.grading (data.deg i + n) := fun i ↦
      g.map_grading _ _ ((TwistCol.basis data).gen_mem i)
    have hxi_d : ∀ i, (n.negOnePow : ℤ) • M.d (xi i) = ∑ k, op (c.φ.toLin (data.δ k i)) • xi k := fun i ↦ by
      have h := LinearMap.congr_fun g.map_d (TwistCol.gen data i)
      simp only [LinearMap.comp_apply] at h
      rw [TwistCol.d_gen, map_sum] at h
      have h' := congrArg (fun z : c.φ.resSub M ↦ z.1) h
      refine h'.symm.trans ?_
      refine (map_sum (c.φ.resSub M).subtype _ _).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      exact congrArg (fun z : c.φ.resSub M ↦ z.1) (g.map_smul (TwistCol.gen data k) (data.δ k i))
    have hxi_f : ∀ i, op (c.φ.toLin (data.f i)) • xi i = xi i := fun i ↦ by
      have h := g.map_smul (TwistCol.gen data i) (data.f i)
      rw [show op (data.f i) • TwistCol.gen data i = TwistCol.gen data i from
        (TwistCol.basis data).gen_f i] at h
      exact (congrArg (fun z : c.φ.resSub M ↦ z.1) h).symm
    let m0 : M.M := ∑ i, op (c.p i) • xi i
    have hm0 : m0 ∈ M.grading (n - 1 + 1) := Submodule.sum_mem _ fun i _ ↦
      M.mem_grading_congr (by ring) (M.smul_mem _ _ _ _ (hxi_mem i) (c.p_mem i))
    have hxi_d' : ∀ i, M.d (xi i) = (n.negOnePow : ℤ) • ∑ k, op (c.φ.toLin (data.δ k i)) • xi k :=
      fun i ↦ by
        rw [← hxi_d, smul_smul, gm_sign_mul, gm_sign (b := 0) ⟨n, by ring⟩, Int.negOnePow_zero,
          Units.val_one, one_smul]
    have hdm0 : M.d m0 = 0 := by
      have ht : ∀ i, M.d (op (c.p i) • xi i) =
          (n.negOnePow : ℤ) • ∑ k, op (c.φ.toLin (data.δ k i) * c.p i) • xi k -
          (n.negOnePow : ℤ) • ∑ k, op (c.φ.toLin (data.δ i k) * c.p k) • xi i := fun i ↦ by
        rw [M.leibniz _ _ _ _ (hxi_mem i) (c.p_mem i), hxi_d', c.d_p, MulOpposite.op_neg, neg_smul, MulOpposite.op_smul,
          smul_neg, ← sub_eq_add_neg, smul_assoc, smul_smul, gm_sign_mul,
          gm_sign (a := data.deg i + n + data.deg i) (b := n) ⟨data.deg i, by ring⟩,
          Finset.op_sum, Finset.sum_smul, smul_comm (op (c.p i)), Finset.smul_sum]
        simp only [op_mul, mul_smul]
      change M.d (∑ i, op (c.p i) • xi i) = 0
      rw [map_sum, Finset.sum_congr rfl fun i _ ↦ ht i, Finset.sum_sub_distrib, ← Finset.smul_sum,
        ← Finset.smul_sum, sub_eq_zero]
      exact congrArg _ Finset.sum_comm
    have hem0 : op (c.hom.toLin 1) • m0 = m0 := by
      change _ • ∑ i, _ = _
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_smul, ← op_mul, c.p_mul_hom_one]
    obtain ⟨y, hy, hdy⟩ := hM (n - 1) m0 hm0 hdm0 hem0
    have hqφ : ∀ i, c.q i * c.φ.toLin 1 = c.q i := fun i ↦ by
      conv_lhs => rw [← c.q_f i]
      rw [mul_assoc, ← c.φ.map_mul, mul_one, c.q_f]
    have hqm : ∀ i, op (c.q i) • m0 = xi i := fun i ↦ by
      change _ • ∑ l, _ = _
      rw [Finset.smul_sum, Finset.sum_eq_single i]
      · rw [← mul_smul, ← op_mul, c.pq, if_pos rfl, hxi_f]
      · intro l _ hl; rw [← mul_smul, ← op_mul, c.pq, if_neg hl, op_zero, zero_smul]
      · simp
    let z : α → X.M := fun i ↦
      (⟨(n.negOnePow : ℤ) • (op (c.q i) • y), by
        change op _ • _ = _
        rw [smul_comm, ← mul_smul, ← op_mul, hqφ]⟩ : c.φ.resSub M)
    refine (edq_map_zero_of_homotopic (homotopic_zero_of_gens data g (N := X.shift n) z
      (fun i ↦ ?_) (fun i ↦ ?_)))
    · change (n.negOnePow : ℤ) • (op (c.q i) • y) ∈ M.grading (data.deg i - 1 + n)
      exact zsmul_mem (M.mem_grading_congr (by ring) (M.smul_mem _ _ _ _ hy (c.q_mem i))) _
    · refine Subtype.ext ?_
      have hR : ((show X.M from g.toFun (TwistCol.gen data i)) -
            ∑ j, op (data.δ j i) • z j : c.φ.resSub M).1 =
          xi i - ∑ j, op (c.φ.toLin (data.δ j i)) • ((n.negOnePow : ℤ) • (op (c.q j) • y)) := by
        refine congrArg (xi i - ·) ?_
        exact map_sum (c.φ.resSub M).subtype _ _
      refine Eq.trans ?_ hR.symm
      change (n.negOnePow : ℤ) • M.d ((n.negOnePow : ℤ) • (op (c.q i) • y)) = _
      rw [map_zsmul, smul_smul, gm_sign_mul, gm_sign (b := 0) ⟨n, by ring⟩, Int.negOnePow_zero,
        Units.val_one, one_smul, M.leibniz _ _ _ _ hy (c.q_mem i), hdy, hqm, c.d_q]
      have hs : ((n - 1).negOnePow : ℤ) = -(n.negOnePow : ℤ) := by rw [Int.negOnePow_sub]; simp
      rw [hs, neg_smul, ← sub_eq_add_neg, Finset.op_sum, Finset.sum_smul, Finset.smul_sum]
      refine congrArg (xi i - ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [smul_comm _ (n.negOnePow : ℤ), op_mul, mul_smul]
  have hac : X.toCochainComplex.Acyclic := (isZero_dQ_iff X).mp hzero
  obtain ⟨y, hy, hdy⟩ := exists_d_eq_of_acyclic hac m (⟨x, hxe⟩ : c.φ.resSub M) hx (Subtype.ext hdx)
  exact ⟨(show c.φ.resSub M from y).1, hy, congrArg (fun z : c.φ.resSub M ↦ z.1) hdy⟩

end MCtx

end IntegralARC.Crossing
