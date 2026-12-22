module

public import IntegralARC.Line.LineAlgRing
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
public import StacksFrontier.Algebra.DifferentialGraded.Module.CanonicalDeltaFunctorStacksSign
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleCohomology

/-! # Correspondence between `LineAlg T d`-modules and DG `T`-modules in `[-d, 0]`

For a nonpositive DG `R`-algebra `T` supported in `[-d, 0]` (`[IsSupportedIn T d]`):
* `pureHom : T.Aᵐᵒᵖ →ₐ[R] LineAlg T d` embeds the opposite graded algebra of `T` into `LineAlg T d`,
* `deltaTotal : LineAlg T d` is the sum of the differential arrows `deltaElem i`, satisfying
  `deltaTotal * deltaTotal = 0` and the exact Leibniz commutation law with `pureHom`.
* `toDGFunctor : ModuleCat (LineAlg T d) ⥤ DifferentialGradedModule T` is an exact additive functor
  sending each left `LineAlg T d`-module to a right DG `T`-module supported in `[-d, 0]`.
* `ofDG` reverses the construction on any right DG `T`-module supported in `[-d, 0]`, with
  `toDGOfDGIso : toDGFunctor.obj (ofDG X) ≅ X`.
* The projective columns `col j := (LineAlg T d) * idem j` satisfy `toDG (col 0) ≅ regularModule T`
  and `toDG (col j.succ)` contractible (hence zero in `derivedCategory' T`). -/

@[expose] public noncomputable section

namespace IntegralARC.Line

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

universe u

variable {R : Type u} [CommRing R] {T : DifferentialGradedAlgebra.{u, u} R} {d : ℕ}

namespace LineAlg

section PureHomAndDelta

/-- Homogeneous component of `a : T.A` in degree `n : ℤ`. -/
def comp (a : T.A) (n : ℤ) : T.grading n :=
  DirectSum.decompose T.grading a n

@[simp] lemma comp_zero (n : ℤ) : comp (T := T) 0 n = 0 := by
  simp [comp]

@[simp] lemma comp_add (a b : T.A) (n : ℤ) :
    comp (T := T) (a + b) n = comp a n + comp b n := by
  simp [comp]

@[simp] lemma zsmul_pVal (n : ℤ) (x : LineAlg T d) (i j : Fin (d + 1)) :
    (n • x).pVal i j = n • x.pVal i j := rfl

@[simp] lemma zsmul_qVal (n : ℤ) (x : LineAlg T d) (i j : Fin d) :
    (n • x).qVal i j = n • x.qVal i j := rfl

lemma op_sum {ι : Type} {A : Type*} [AddCommMonoid A] (s : Finset ι) (f : ι → A) :
    MulOpposite.op (∑ i ∈ s, f i) = ∑ i ∈ s, MulOpposite.op (f i) :=
  map_sum MulOpposite.opAddEquiv f s

lemma op_zsmul {A : Type*} [AddCommGroup A] (n : ℤ) (a : A) :
    MulOpposite.op (n • a) = n • MulOpposite.op a :=
  map_zsmul MulOpposite.opAddEquiv n a

@[simp] lemma comp_smul (r : R) (a : T.A) (n : ℤ) :
    comp (T := T) (r • a) n = r • comp a n := by
  simp [comp, DirectSum.smul_apply]

lemma comp_of_mem {a : T.A} {m : ℤ} (ha : a ∈ T.grading m) (n : ℤ) :
    (comp a n : T.A) = if n = m then a else 0 := by
  unfold comp
  have h := DirectSum.decompose_of_mem_same T.grading ha
  by_cases hnm : n = m
  · subst hnm
    simp [h]
  · simp only [hnm, ↓reduceIte]
    have h0 := DirectSum.decompose_of_mem_ne T.grading ha (Ne.symm hnm)
    simp [h0]

lemma comp_one (n : ℤ) :
    (comp (T := T) 1 n : T.A) = if n = 0 then 1 else 0 :=
  comp_of_mem (SetLike.one_mem_graded T.grading) n

lemma comp_d (a : T.A) (n : ℤ) :
    (comp (T.d a) (n + 1) : T.A) = T.d (comp a n : T.A) := by
  induction a using DirectSum.Decomposition.inductionOn T.grading with
  | zero => simp
  | @homogeneous m x =>
    rw [comp_of_mem (T.d_mem m x x.2), comp_of_mem x.2]
    by_cases h : n = m
    · subst h; simp
    · have h' : n + 1 ≠ m + 1 := by omega
      simp [h, h']
  | add x y hx hy => simp [map_add, hx, hy]

lemma comp_mul_eq_sum [IsSupportedIn T d] (b a : T.A) (i l : Fin (d + 1)) :
    (comp (b * a) ((l.val : ℤ) - (i.val : ℤ)) : T.A) =
      ∑ k : Fin (d + 1), (comp b ((l.val : ℤ) - (k.val : ℤ)) : T.A) *
        (comp a ((k.val : ℤ) - (i.val : ℤ)) : T.A) := by
  induction b using DirectSum.Decomposition.inductionOn T.grading with
  | zero => simp
  | add b₁ b₂ hb₁ hb₂ =>
    simp only [add_mul, comp_add, Submodule.coe_add, Finset.sum_add_distrib, hb₁, hb₂]
  | @homogeneous m y =>
    induction a using DirectSum.Decomposition.inductionOn T.grading with
    | zero => simp
    | add a₁ a₂ ha₁ ha₂ =>
      simp only [mul_add, comp_add, Submodule.coe_add, Finset.sum_add_distrib, ha₁, ha₂]
    | @homogeneous n x =>
      rw [comp_of_mem (SetLike.mul_mem_graded y.2 x.2)]
      simp only [comp_of_mem y.2, comp_of_mem x.2]
      by_cases hm : 0 < m
      · have hy0 : (y : T.A) = 0 := IsSupportedIn.eq_zero_of_pos (d := d) hm y.2
        simp [hy0]
      · by_cases hn : 0 < n
        · have hx0 : (x : T.A) = 0 := IsSupportedIn.eq_zero_of_pos (d := d) hn x.2
          simp [hx0]
        · by_cases heq : (l.val : ℤ) - (i.val : ℤ) = m + n
          · simp only [heq, ↓reduceIte]
            have hk_le : (l.val : ℤ) - m ≤ d := by
              have := i.isLt; omega
            have hk_ge : 0 ≤ (l.val : ℤ) - m := by omega
            let k₀ : Fin (d + 1) := ⟨((l.val : ℤ) - m).toNat, by omega⟩
            have hk₀_val : (k₀.val : ℤ) = (l.val : ℤ) - m := by
              simp only [k₀]; omega
            rw [Finset.sum_eq_single k₀]
            · have h1 : (l.val : ℤ) - (k₀.val : ℤ) = m := by omega
              have h2 : (k₀.val : ℤ) - (i.val : ℤ) = n := by omega
              simp [h1, h2]
            · intro k _ hne
              have : (l.val : ℤ) - (k.val : ℤ) ≠ m := fun h ↦
                hne (Fin.ext (by omega))
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [heq, ↓reduceIte]
            exact (Finset.sum_eq_zero fun k _ ↦ by
              split_ifs with h1 h2
              · exact absurd (by omega) heq
              · simp
              · simp
              · simp).symm

/-- The `R`-algebra homomorphism `T.Aᵐᵒᵖ →ₐ[R] LineAlg T d` placing homogeneous pieces on `pure`. -/
def pureHom [IsSupportedIn T d] : T.Aᵐᵒᵖ →ₐ[R] LineAlg T d where
  toFun a :=
    { pure := fun i j ↦ comp (MulOpposite.unop a) ((j.val : ℤ) - (i.val : ℤ))
      diff := fun _ _ ↦ 0 }
  map_one' := by
    apply ext_val
    · intro i j
      simp only [pVal, MulOpposite.unop_one, one_def, one_pVal, comp_one]
      have h : ((j.val : ℤ) - (i.val : ℤ) = 0) ↔ (i = j) := by
        constructor
        · intro h; exact Fin.ext (by omega)
        · intro h; subst h; ring
      simp [h]
    · intro i j; rfl
  map_mul' a b := by
    apply ext_val
    · intro i l
      rw [mul_def, mul_pVal]
      simp only [pVal, qVal, MulOpposite.unop_mul, ZeroMemClass.coe_zero, zero_mul, smul_zero,
        Finset.sum_const_zero, dite_eq_ite, ite_self, sub_zero, mul_zero, map_zero, add_zero]
      exact comp_mul_eq_sum (MulOpposite.unop b) (MulOpposite.unop a) i l
    · intro i l
      rw [mul_def, mul_qVal]
      simp [qVal]
  map_zero' := by
    apply ext_val <;> intro i j <;> simp [pVal, qVal]
  map_add' a b := by
    apply ext_val <;> intro i j <;> simp [pVal, qVal]
  commutes' r := by
    apply ext_val
    · intro i j
      change (comp (algebraMap R T.A r) ((j.val : ℤ) - (i.val : ℤ)) : T.A) =
        ((r • (1 : LineAlg T d)).pVal i j)
      rw [Algebra.algebraMap_eq_smul_one, comp_smul, Submodule.coe_smul, comp_one, smul_pVal,
        one_def, one_pVal]
      by_cases h1 : i = j
      · subst h1; simp
      · have h2 : (j.val : ℤ) - (i.val : ℤ) ≠ 0 := fun heq ↦ h1 (Fin.ext (by omega))
        simp [h1, h2]
    · intro i j
      change (0 : T.A) = (r • (1 : LineAlg T d)).qVal i j
      simp [one_def, one_qVal]

@[simp] lemma pureHom_pVal [IsSupportedIn T d] (a : T.A) (i j : Fin (d + 1)) :
    (pureHom (T := T) (d := d) (MulOpposite.op a)).pVal i j =
      (comp a ((j.val : ℤ) - (i.val : ℤ)) : T.A) := rfl

@[simp] lemma pureHom_qVal [IsSupportedIn T d] (a : T.A) (i j : Fin d) :
    (pureHom (T := T) (d := d) (MulOpposite.op a)).qVal i j = 0 := rfl

/-- The total differential element `δ = ∑ i : Fin d, deltaElem i` in `LineAlg T d`. -/
def deltaTotal : LineAlg T d :=
  ∑ i : Fin d, deltaElem i

@[simp] lemma deltaTotal_pVal (i j : Fin (d + 1)) :
    (deltaTotal (T := T) (d := d)).pVal i j = 0 := by
  simp [deltaTotal, sum_pVal]

@[simp] lemma deltaTotal_qVal (i j : Fin d) :
    (deltaTotal (T := T) (d := d)).qVal i j = if i = j then 1 else 0 := by
  rw [deltaTotal, sum_qVal]
  by_cases h : i = j
  · subst h
    rw [Finset.sum_eq_single i] <;> simp
  · simp only [h, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      simp only [deltaElem_qVal]
      split_ifs with hk
      · exact absurd (hk.1.trans hk.2.symm) h
      · rfl

lemma deltaTotal_mul_deltaTotal [IsSupportedIn T d] :
    deltaTotal (T := T) (d := d) * deltaTotal = 0 := by
  simp only [deltaTotal, Finset.sum_mul, Finset.mul_sum, deltaElem_mul_deltaElem,
    Finset.sum_const_zero]

lemma deltaTotal_mul_idem_zero [IsSupportedIn T d] :
    deltaTotal (T := T) (d := d) * idem 0 = 0 := by
  apply ext_val
  · intro i l
    rw [(mul_idem _ _).1]
    simp
  · intro i l
    rw [(mul_idem _ _).2]
    simp [Fin.succ_ne_zero]

lemma deltaTotal_mul_idem_succ [IsSupportedIn T d] (k : Fin d) :
    deltaTotal (T := T) (d := d) * idem k.succ = idem k.castSucc * deltaTotal := by
  apply ext_val
  · intro i l
    rw [(mul_idem _ _).1, (idem_mul _ _).1]
    simp
  · intro i l
    rw [(mul_idem _ _).2, (idem_mul _ _).2]
    simp only [deltaTotal_qVal]
    by_cases hl : l = k
    · subst hl
      by_cases hi : i = l <;> simp [hi, Fin.castSucc_inj]
    · have h1 : l.succ ≠ k.succ := fun h ↦ hl (Fin.succ_inj.mp h)
      simp only [h1, ↓reduceIte]
      split_ifs with h2 h3
      · exfalso; exact hl (h3.symm.trans (Fin.castSucc_inj.mp h2))
      · rfl
      · rfl

lemma idem_last_mul_deltaTotal [IsSupportedIn T d] :
    idem (Fin.last d) * deltaTotal (T := T) (d := d) = 0 := by
  apply ext_val
  · intro i l
    rw [(idem_mul _ _).1]
    simp
  · intro i l
    rw [(idem_mul _ _).2]
    have : i.castSucc ≠ Fin.last d := Fin.castSucc_ne_last i
    simp [this]

/-- Exact Leibniz commutation law in `LineAlg T d` between `deltaTotal` and `pureHom`. -/
lemma leibniz_lineAlg [IsSupportedIn T d] (a : T.A) (k : Fin (d + 1)) :
    deltaTotal * pureHom (MulOpposite.op a) * idem k =
      pureHom (MulOpposite.op a) * deltaTotal * idem k +
        ((-(k.val : ℤ)).negOnePow : ℤ) • (pureHom (MulOpposite.op (T.d a)) * idem k) := by
  apply ext_val
  · intro i l
    rw [add_pVal, zsmul_pVal, (mul_idem _ _).1, (mul_idem _ _).1, (mul_idem _ _).1]
    by_cases hlk : l = k
    · subst hlk
      simp only [↓reduceIte]
      refine Fin.cases ?_ (fun r ↦ ?_) l
      · -- l = 0
        rw [mul_def, mul_pVal, mul_def, mul_pVal]
        simp only [deltaTotal_pVal, deltaTotal_qVal, pureHom_pVal, pureHom_qVal, zero_mul,
          mul_zero, Finset.sum_const_zero, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, sub_zero,
          zero_add, true_and]
        split_ifs with hi
        · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
          · simp only [↓reduceIte, mul_one, map_zero, Finset.sum_const_zero, zero_add,
              Nat.cast_zero, neg_zero, Int.negOnePow_zero, Units.val_one, one_zsmul]
            have h1 := comp_d a (-((i.val : ℤ) + 1))
            have h2 : (-((i.val : ℤ) + 1)) + 1 = -(i.val : ℤ) := by ring
            rw [h2] at h1
            have hL : ((0 : ℕ) : ℤ) - ((⟨i.val, hi⟩ : Fin d).succ.val : ℤ) = -((i.val : ℤ) + 1) := by
              simp only [Fin.val_succ, Nat.cast_zero, zero_sub, Nat.cast_add, Nat.cast_one]
            have hR : ((0 : ℕ) : ℤ) - (i.val : ℤ) = -(i.val : ℤ) := by simp
            rw [congrArg (fun n ↦ (comp a n : T.A)) hL,
                congrArg (fun n ↦ (comp (T.d a) n : T.A)) hR, ← h1]
          · intro j _ hne
            simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hilast : i = Fin.last d := Fin.ext (by have := i.isLt; simp; omega)
          subst hilast
          simp only [zero_add, Nat.cast_zero, neg_zero, Int.negOnePow_zero, Units.val_one,
            one_zsmul, Fin.val_last]
          have h1 := comp_d a (-(d : ℤ) - 1)
          have h2 : -(d : ℤ) - 1 + 1 = -(d : ℤ) := by ring
          rw [h2] at h1
          have h0 : (comp a (-(d : ℤ) - 1) : T.A) = 0 :=
            IsSupportedIn.eq_zero_of_lt (d := d) (n := -(d : ℤ) - 1) (by omega) (comp a _).2
          rw [h0, map_zero] at h1
          have hR : ((0 : ℕ) : ℤ) - (d : ℤ) = -(d : ℤ) := by simp
          rw [congrArg (fun n ↦ (comp (T.d a) n : T.A)) hR]
          exact h1.symm
      · -- l = r.succ
        rw [mul_def, mul_pVal_succ, mul_def, mul_pVal_succ]
        simp only [deltaTotal_pVal, deltaTotal_qVal, pureHom_pVal, pureHom_qVal, zero_mul,
          mul_zero, smul_zero, Finset.sum_const_zero, sub_zero, zero_sub]
        rw [Finset.sum_eq_single r]
        · simp only [↓reduceIte, one_mul]
          have hdeg : ((r.succ.val : ℤ) - (i.val : ℤ)) = ((r.castSucc.val : ℤ) - (i.val : ℤ)) + 1 := by
            simp; omega
          rw [hdeg, comp_d]
          have hsgn : ((-(r.succ.val : ℤ)).negOnePow : ℤ) = sgn r.val := by
            simp [sgn]
          rw [hsgn, neg_add_cancel]
        · intro j _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hlk]
  · intro i l
    rw [add_qVal, zsmul_qVal, (mul_idem _ _).2, (mul_idem _ _).2, (mul_idem _ _).2]
    by_cases hlk : l.succ = k
    · subst hlk
      simp only [↓reduceIte, pureHom_qVal, smul_zero, add_zero]
      rw [mul_def, mul_qVal, mul_def, mul_qVal]
      simp only [deltaTotal_pVal, deltaTotal_qVal, pureHom_pVal, pureHom_qVal, mul_zero, zero_mul,
        map_zero, smul_zero, dite_eq_ite, ite_self, Finset.sum_const_zero, add_zero, zero_add,
        sub_zero]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single l]
      · simp only [↓reduceIte, mul_one, one_mul, Fin.val_succ, Fin.val_castSucc]
        have heq : ((l.val + 1 : ℕ) : ℤ) - ((i.val + 1 : ℕ) : ℤ) = (l.val : ℤ) - (i.val : ℤ) := by
          push_cast; ring
        rw [heq]
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hlk]

lemma pureHom_mem_layer [IsSupportedIn T d] (a : T.A) {m : ℤ} (ha : a ∈ T.grading m)
    (k : Fin (d + 1)) :
    pureHom (T := T) (d := d) (MulOpposite.op a) * idem k =
      if h : 0 ≤ (k.val : ℤ) - m ∧ (k.val : ℤ) - m ≤ d then
        idem ⟨((k.val : ℤ) - m).toNat, by omega⟩ * pureHom (MulOpposite.op a) * idem k
      else 0 := by
  apply ext_val
  · intro i l
    rw [(mul_idem _ _).1]
    by_cases hlk : l = k
    · subst hlk
      simp only [↓reduceIte, pureHom_pVal, comp_of_mem ha]
      by_cases h : 0 ≤ (l.val : ℤ) - m ∧ (l.val : ℤ) - m ≤ d
      · rw [dif_pos h, (mul_idem _ _).1, if_pos rfl, (idem_mul _ _).1]
        simp only [pureHom_pVal, comp_of_mem ha]
        by_cases hi : i = ⟨((l.val : ℤ) - m).toNat, by omega⟩
        · rw [if_pos hi, hi]
        · rw [if_neg hi]
          have hne : (l.val : ℤ) - (i.val : ℤ) ≠ m := fun heq ↦
            hi (Fin.ext (by simp; omega))
          rw [if_neg hne]
      · rw [dif_neg h, zero_pVal]
        have hne : (l.val : ℤ) - (i.val : ℤ) ≠ m := fun heq ↦
          h ⟨by omega, by have := i.isLt; omega⟩
        rw [if_neg hne]
    · simp only [hlk, ↓reduceIte]
      by_cases h : 0 ≤ (k.val : ℤ) - m ∧ (k.val : ℤ) - m ≤ d
      · rw [dif_pos h, (mul_idem _ _).1, if_neg hlk]
      · rw [dif_neg h, zero_pVal]
  · intro i l
    rw [(mul_idem _ _).2]
    by_cases h : 0 ≤ (k.val : ℤ) - m ∧ (k.val : ℤ) - m ≤ d
    · rw [dif_pos h, (mul_idem _ _).2, (idem_mul _ _).2]
      simp
    · rw [dif_neg h, zero_qVal]
      simp

end PureHomAndDelta

section ToDGModule

/-- One-field wrapper around a left `LineAlg T d`-module carrying the induced `R`-module and
right DG `T`-module structures without diamond conflicts. -/
structure ToDG (T : DifferentialGradedAlgebra.{u, u} R) (d : ℕ) (M : Type u) where
  val : M

namespace ToDG

lemma ext {M : Type u} {x y : ToDG T d M} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance {M : Type u} [AddCommGroup M] : AddCommGroup (ToDG T d M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)

@[simp] lemma zero_val {M : Type u} [AddCommGroup M] : (0 : ToDG T d M).val = 0 := rfl
@[simp] lemma add_val {M : Type u} [AddCommGroup M] (x y : ToDG T d M) :
    (x + y).val = x.val + y.val := rfl
@[simp] lemma neg_val {M : Type u} [AddCommGroup M] (x : ToDG T d M) : (-x).val = -x.val := rfl
@[simp] lemma sub_val {M : Type u} [AddCommGroup M] (x y : ToDG T d M) :
    (x - y).val = x.val - y.val := rfl

section WithSupport

variable [IsSupportedIn T d] {M : Type u} [AddCommGroup M] [Module (LineAlg T d) M]

instance : Module (LineAlg T d) (ToDG T d M) where
  smul a x := ⟨a • x.val⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul a b x := ext (mul_smul a b x.val)
  smul_zero a := ext (smul_zero a)
  smul_add a x y := ext (smul_add a x.val y.val)
  add_smul a b x := ext (add_smul a b x.val)
  zero_smul _ := ext (zero_smul _ _)

@[simp] lemma lineSmul_val (a : LineAlg T d) (x : ToDG T d M) :
    (a • x).val = a • x.val := rfl

instance : Module R (ToDG T d M) :=
  Module.compHom (ToDG T d M) (algebraMap R (LineAlg T d))

instance : IsScalarTower R (LineAlg T d) (ToDG T d M) where
  smul_assoc r a x := by
    apply ext
    change (r • a) • x.val = (algebraMap R (LineAlg T d) r) • (a • x.val)
    rw [Algebra.smul_def, mul_smul]

instance : Module (MulOpposite T.A) (ToDG T d M) :=
  Module.compHom (ToDG T d M) (pureHom (T := T) (d := d)).toRingHom

instance : IsScalarTower R (MulOpposite T.A) (ToDG T d M) where
  smul_assoc r a x := by
    apply ext
    change (pureHom (r • a)) • x.val = (algebraMap R (LineAlg T d) r) • ((pureHom a) • x.val)
    rw [map_smul, Algebra.smul_def, mul_smul]

/-- The degree-`n` graded piece of `ToDG T d M`: `idem (-n) • ToDG T d M` for `-d ≤ n ≤ 0`, and `⊥`
outside `[-d, 0]`. -/
def grading (n : ℤ) : Submodule R (ToDG T d M) :=
  if h : -(d : ℤ) ≤ n ∧ n ≤ 0 then
    { carrier := { x | idem (T := T) (d := d) ⟨(-n).toNat, by omega⟩ • x = x }
      add_mem' := fun {x y} hx hy ↦ by
        show idem (T := T) (d := d) ⟨(-n).toNat, by omega⟩ • (x + y) = x + y
        rw [smul_add, hx, hy]
      zero_mem' := by
        show idem (T := T) (d := d) ⟨(-n).toNat, by omega⟩ • (0 : ToDG T d M) = 0
        exact smul_zero _
      smul_mem' := fun r {x} hx ↦ by
        show idem (T := T) (d := d) ⟨(-n).toNat, by omega⟩ • (algebraMap R (LineAlg T d) r • x) = _
        rw [← mul_smul, ← Algebra.commutes, mul_smul]
        exact congrArg (algebraMap R (LineAlg T d) r • ·) hx }
  else ⊥

lemma mem_grading_iff (n : ℤ) (x : ToDG T d M) :
    x ∈ grading (T := T) (d := d) (M := M) n ↔
      if h : -(d : ℤ) ≤ n ∧ n ≤ 0 then
        idem (T := T) (d := d) ⟨(-n).toNat, by omega⟩ • x = x
      else x = 0 := by
  unfold grading
  split_ifs with h
  · rfl
  · simp

lemma idem_smul_mem_grading (i : Fin (d + 1)) (x : ToDG T d M) :
    idem (T := T) (d := d) i • x ∈ grading (T := T) (d := d) (M := M) (-(i.val : ℤ)) := by
  rw [mem_grading_iff]
  have h : -(d : ℤ) ≤ -(i.val : ℤ) ∧ -(i.val : ℤ) ≤ 0 := by have := i.isLt; omega
  rw [dif_pos h]
  have hi : (⟨(-(-(i.val : ℤ))).toNat, by omega⟩ : Fin (d + 1)) = i := Fin.ext (by simp)
  rw [hi, ← mul_smul, idem_mul_idem, if_pos rfl]

/-- Direct-sum decomposition of `ToDG T d M` into its `d + 1` layers. -/
def decomposition : DirectSum.Decomposition (grading (T := T) (d := d) (M := M)) where
  decompose' x :=
    ∑ i : Fin (d + 1), DirectSum.of (fun n ↦ grading (T := T) (d := d) (M := M) n) (-(i.val : ℤ))
      ⟨idem i • x, idem_smul_mem_grading i x⟩
  left_inv x := by
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    have hsum : (∑ i : Fin (d + 1), idem (T := T) (d := d) i • x) =
        (∑ i : Fin (d + 1), idem (T := T) (d := d) i) • x := Finset.sum_smul.symm
    rw [hsum, sum_idem, one_smul]
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero =>
      simp only [map_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have h0 : (⟨idem i • (0 : ToDG T d M), idem_smul_mem_grading i 0⟩ :
            grading (T := T) (d := d) (M := M) (-(i.val : ℤ))) = 0 := Subtype.ext (smul_zero _)
        rw [h0, map_zero]
    | @of n z =>
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases h : -(d : ℤ) ≤ n ∧ n ≤ 0
      · have hz := (mem_grading_iff n z.1).mp z.2
        rw [dif_pos h] at hz
        let i₀ : Fin (d + 1) := ⟨(-n).toNat, by omega⟩
        have hi₀ : -(i₀.val : ℤ) = n := by simp [i₀]; omega
        dsimp only
        rw [Finset.sum_eq_single i₀]
        · have hz' : idem (T := T) (d := d) i₀ • z.1 = z.1 := hz
          have hof : ∀ (m : ℤ) (hm : m = n) (w : grading (T := T) (d := d) (M := M) m),
              w.1 = z.1 → DirectSum.of (fun k ↦ grading (T := T) (d := d) (M := M) k) m w =
                DirectSum.of (fun k ↦ grading (T := T) (d := d) (M := M) k) n z := by
            rintro _ rfl w hw
            exact congrArg (DirectSum.of _ _) (Subtype.ext hw)
          exact hof _ hi₀ _ hz'
        · intro i _ hne
          have hzero : idem (T := T) (d := d) i • z.1 = 0 := by
            have hz' : idem (T := T) (d := d) i₀ • z.1 = z.1 := hz
            rw [← hz', ← mul_smul, idem_mul_idem, if_neg hne, zero_smul]
          have : (⟨idem i • z.1, idem_smul_mem_grading i z.1⟩ :
              grading (T := T) (d := d) (M := M) (-(i.val : ℤ))) = 0 := Subtype.ext hzero
          rw [this, map_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have hz := (mem_grading_iff n z.1).mp z.2
        rw [dif_neg h] at hz
        have hz0 : z = 0 := Subtype.ext hz
        subst hz0
        dsimp only
        simp only [ZeroMemClass.coe_zero, map_zero]
        exact Finset.sum_eq_zero fun i _ ↦ by
          have h0 : (⟨idem i • (0 : ToDG T d M), idem_smul_mem_grading i 0⟩ :
              grading (T := T) (d := d) (M := M) (-(i.val : ℤ))) = 0 := Subtype.ext (smul_zero _)
          rw [h0, map_zero]
    | add y₁ y₂ hy₁ hy₂ =>
      dsimp only at hy₁ hy₂ ⊢
      conv_rhs => rw [← hy₁, ← hy₂]
      rw [map_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← (DirectSum.of (fun n ↦ grading (T := T) (d := d) (M := M) n) (-(i.val : ℤ))).map_add]
      congr 1
      apply Subtype.ext
      exact smul_add (idem (T := T) (d := d) i)
        (DirectSum.coeAddMonoidHom (grading (T := T) (d := d) (M := M)) y₁)
        (DirectSum.coeAddMonoidHom (grading (T := T) (d := d) (M := M)) y₂)

/-- The differential on `ToDG T d M`: left multiplication by `deltaTotal`. -/
def diffMap : ToDG T d M →ₗ[R] ToDG T d M where
  toFun x := deltaTotal (T := T) (d := d) • x
  map_add' x y := smul_add _ x y
  map_smul' r x := by
    change deltaTotal (T := T) (d := d) • (algebraMap R (LineAlg T d) r • x) =
      algebraMap R (LineAlg T d) r • (deltaTotal (T := T) (d := d) • x)
    rw [← mul_smul, ← Algebra.commutes, mul_smul]

end WithSupport

end ToDG

/-- The right DG `T`-module associated to a left `LineAlg T d`-module. -/
abbrev toDG [IsSupportedIn T d] (M : ModuleCat.{u} (LineAlg T d)) :
    DifferentialGradedModule.{u, u, u} T where
  M := ToDG T d M
  addCommGroup := inferInstance
  module := inferInstance
  rmodule := inferInstance
  isScalarTower := inferInstance
  grading := ToDG.grading (T := T) (d := d) (M := M)
  decomposition := ToDG.decomposition (T := T) (d := d) (M := M)
  smul_mem n m x a hx ha := by
    rw [ToDG.mem_grading_iff] at hx ⊢
    by_cases hn : -(d : ℤ) ≤ n ∧ n ≤ 0
    · rw [dif_pos hn] at hx
      let k : Fin (d + 1) := ⟨(-n).toNat, by omega⟩
      have hk : (k.val : ℤ) = -n := by simp [k]; omega
      by_cases hnm : -(d : ℤ) ≤ n + m ∧ n + m ≤ 0
      · rw [dif_pos hnm]
        have hkm : 0 ≤ (k.val : ℤ) - m ∧ (k.val : ℤ) - m ≤ d := by omega
        let i₁ : Fin (d + 1) := ⟨(-(n + m)).toNat, by omega⟩
        let i₂ : Fin (d + 1) := ⟨((k.val : ℤ) - m).toNat, by omega⟩
        have hidx : i₁ = i₂ := Fin.ext (congrArg Int.toNat (by omega))
        change idem (T := T) (d := d) i₁ •
            (pureHom (T := T) (d := d) (MulOpposite.op a) • x) =
            pureHom (T := T) (d := d) (MulOpposite.op a) • x
        have hlayer : pureHom (T := T) (d := d) (MulOpposite.op a) * idem k =
            idem i₂ * pureHom (T := T) (d := d) (MulOpposite.op a) * idem k := by
          have := pureHom_mem_layer (T := T) (d := d) a ha k
          rw [dif_pos hkm] at this
          exact this
        calc
          idem (T := T) (d := d) i₁ • (pureHom (T := T) (d := d) (MulOpposite.op a) • x)
              = idem (T := T) (d := d) i₁ •
                  ((pureHom (T := T) (d := d) (MulOpposite.op a) * idem k) • x) := by
                    rw [mul_smul, hx]
          _ = (idem (T := T) (d := d) i₁ *
                (idem i₂ * pureHom (T := T) (d := d) (MulOpposite.op a) * idem k)) • x := by
                  rw [hlayer, ← mul_smul]
          _ = (idem i₂ * pureHom (T := T) (d := d) (MulOpposite.op a) * idem k) • x := by
                  rw [hidx, ← mul_assoc, ← mul_assoc, idem_mul_idem, if_pos rfl]
          _ = (pureHom (T := T) (d := d) (MulOpposite.op a) * idem k) • x := by rw [← hlayer]
          _ = pureHom (T := T) (d := d) (MulOpposite.op a) • x := by rw [mul_smul, hx]
      · rw [dif_neg hnm]
        have hkm : ¬ (0 ≤ (k.val : ℤ) - m ∧ (k.val : ℤ) - m ≤ d) := by omega
        change pureHom (T := T) (d := d) (MulOpposite.op a) • x = 0
        rw [← hx, ← mul_smul, pureHom_mem_layer a ha k, dif_neg hkm, zero_smul]
    · rw [dif_neg hn] at hx
      subst hx
      split_ifs <;> simp
  d := ToDG.diffMap (T := T) (d := d) (M := M)
  d_comp_d := LinearMap.ext fun x ↦ by
    change deltaTotal (T := T) (d := d) • (deltaTotal (T := T) (d := d) • x) = 0
    rw [← mul_smul, deltaTotal_mul_deltaTotal, zero_smul]
  d_mem n x hx := by
    rw [ToDG.mem_grading_iff] at hx ⊢
    by_cases hn : -(d : ℤ) ≤ n ∧ n ≤ 0
    · rw [dif_pos hn] at hx
      by_cases h1 : -(d : ℤ) ≤ n + 1 ∧ n + 1 ≤ 0
      · rw [dif_pos h1]
        let r : Fin d := ⟨(-(n + 1)).toNat, by omega⟩
        have hrval : (r.val : ℤ) = -(n + 1) := by simp [r]; omega
        have hr : r.succ = ⟨(-n).toNat, by omega⟩ := Fin.ext (by
          change r.val + 1 = (-n).toNat
          omega)
        have hrc : r.castSucc = ⟨(-(n + 1)).toNat, by omega⟩ := Fin.ext rfl
        change idem (T := T) (d := d) ⟨(-(n + 1)).toNat, by omega⟩ •
            (deltaTotal (T := T) (d := d) • x) = deltaTotal (T := T) (d := d) • x
        calc
          idem (T := T) (d := d) r.castSucc • (deltaTotal (T := T) (d := d) • x)
              = idem (T := T) (d := d) r.castSucc •
                  ((deltaTotal (T := T) (d := d) * idem (T := T) (d := d) r.succ) • x) := by
                  rw [mul_smul, hr, hx]
          _ = (idem (T := T) (d := d) r.castSucc *
                  (idem (T := T) (d := d) r.castSucc * deltaTotal (T := T) (d := d))) • x := by
                  rw [deltaTotal_mul_idem_succ (T := T) (d := d), ← mul_smul]
          _ = (idem (T := T) (d := d) r.castSucc * deltaTotal (T := T) (d := d)) • x := by
                  rw [← mul_assoc, idem_mul_idem (T := T) (d := d), if_pos rfl]
          _ = (deltaTotal (T := T) (d := d) * idem (T := T) (d := d) r.succ) • x := by
                  rw [← deltaTotal_mul_idem_succ (T := T) (d := d)]
          _ = deltaTotal (T := T) (d := d) • x := by rw [mul_smul, hr, hx]
      · rw [dif_neg h1]
        have hn0 : n = 0 := by omega
        subst hn0
        have h0 : (⟨(-(0 : ℤ)).toNat, by omega⟩ : Fin (d + 1)) = 0 := Fin.ext (by simp)
        rw [h0] at hx
        change deltaTotal (T := T) (d := d) • x = 0
        rw [← hx, ← mul_smul, deltaTotal_mul_idem_zero, zero_smul]
    · rw [dif_neg hn] at hx
      subst hx
      split_ifs <;> simp
  leibniz n m x a hx _ := by
    rw [ToDG.mem_grading_iff] at hx
    by_cases hn : -(d : ℤ) ≤ n ∧ n ≤ 0
    · rw [dif_pos hn] at hx
      let k : Fin (d + 1) := ⟨(-n).toNat, by omega⟩
      have hnk : -(k.val : ℤ) = n := by simp [k]; omega
      change deltaTotal (T := T) (d := d) • (pureHom (T := T) (d := d) (MulOpposite.op a) • x) =
        pureHom (T := T) (d := d) (MulOpposite.op a) • (deltaTotal (T := T) (d := d) • x) +
          (n.negOnePow : ℤ) • (pureHom (T := T) (d := d) (MulOpposite.op (T.d a)) • x)
      rw [← hx, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
      have h := leibniz_lineAlg (T := T) (d := d) a k
      have hact := congrArg (· • x) h
      have hpow : ((-(k.val : ℤ)).negOnePow : ℤ) = (n.negOnePow : ℤ) := by rw [hnk]
      rw [hpow] at hact
      simpa only [add_smul, smul_assoc, mul_assoc] using hact
    · rw [dif_neg hn] at hx
      subst hx; simp

/-- Functoriality of `toDG` on `LineAlg T d`-linear maps. -/
def toDGMap [IsSupportedIn T d] {M N : ModuleCat.{u} (LineAlg T d)} (f : M ⟶ N) :
    toDG (T := T) (d := d) M ⟶ toDG N where
  toFun :=
    { toFun := fun x ↦ ⟨f x.val⟩
      map_add' := fun x y ↦ ToDG.ext (map_add f.hom x.val y.val)
      map_smul' := fun r x ↦ ToDG.ext (map_smul f.hom (algebraMap R (LineAlg T d) r) x.val) }
  map_smul x a := ToDG.ext (map_smul f.hom (pureHom (MulOpposite.op a)) x.val)
  map_grading n x hx := by
    change x ∈ ToDG.grading (T := T) (d := d) (M := M) n at hx
    change (⟨f x.val⟩ : ToDG T d N) ∈ ToDG.grading (T := T) (d := d) (M := N) n
    rw [ToDG.mem_grading_iff] at hx ⊢
    by_cases h : -(d : ℤ) ≤ n ∧ n ≤ 0
    · rw [dif_pos h] at hx ⊢
      apply ToDG.ext
      change idem (T := T) (d := d) ⟨(-n).toNat, by omega⟩ • f x.val = f x.val
      rw [← map_smul f.hom]
      exact congrArg f (congrArg ToDG.val hx)
    · rw [dif_neg h] at hx ⊢
      apply ToDG.ext
      have hx0 : x.val = 0 := congrArg ToDG.val hx
      simp [hx0]
  map_d := LinearMap.ext fun x ↦ ToDG.ext (map_smul f.hom deltaTotal x.val)

/-- The exact additive functor `ModuleCat (LineAlg T d) ⥤ DifferentialGradedModule T`. -/
abbrev toDGFunctor [IsSupportedIn T d] :
    ModuleCat.{u} (LineAlg T d) ⥤ DifferentialGradedModule.{u, u, u} T where
  obj := toDG (T := T) (d := d)
  map := toDGMap
  map_id _ := by apply DifferentialGradedModule.Hom.ext; ext x; apply ToDG.ext; rfl
  map_comp _ _ := by apply DifferentialGradedModule.Hom.ext; ext x; apply ToDG.ext; rfl

instance [IsSupportedIn T d] : (toDGFunctor (T := T) (d := d)).Additive where
  map_add := by intros; apply DifferentialGradedModule.Hom.ext; ext x; apply ToDG.ext; rfl

lemma toDG_shortExact [IsSupportedIn T d] {S : ShortComplex (ModuleCat.{u} (LineAlg T d))}
    (hS : S.ShortExact) : (S.map (toDGFunctor (T := T) (d := d))).ShortExact := by
  have hinj : Function.Injective S.f := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
  have hsurj : Function.Surjective S.g := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g
  have hexM : ∀ y : S.X₂, S.g y = 0 → ∃ x : S.X₁, S.f x = y :=
    (ShortComplex.moduleCat_exact_iff S).mp hS.exact
  have hmono : Mono ((toDGFunctor (T := T) (d := d)).map S.f) := by
    constructor
    intro Z u v huv
    apply DifferentialGradedModule.Hom.ext; ext z
    have hval := congrArg (fun φ : Z ⟶ toDG S.X₂ ↦ (φ.toFun z).val) huv
    exact ToDG.ext (hinj hval)
  have hepi : Epi ((toDGFunctor (T := T) (d := d)).map S.g) := by
    constructor
    intro Z u v huv
    apply DifferentialGradedModule.Hom.ext; ext z
    obtain ⟨y, hy⟩ := hsurj z.val
    have hy' : ((toDGFunctor (T := T) (d := d)).map S.g).toFun ⟨y⟩ = z := ToDG.ext hy
    rw [← hy']
    exact congrArg (fun φ : toDG S.X₂ ⟶ Z ↦ φ.toFun ⟨y⟩) huv
  have hcolim : IsColimit (CokernelCofork.ofπ ((toDGFunctor (T := T) (d := d)).map S.g)
      (S.map (toDGFunctor (T := T) (d := d))).zero) := by
    refine CokernelCofork.IsColimit.ofπ _ _ (fun {W} ψ hψ ↦ ?_) (fun {W} ψ hψ ↦ ?_)
      (fun {W} ψ hψ u hu ↦ ?_)
    · have hkill : ∀ x : S.X₁, ψ.toFun ⟨S.f x⟩ = 0 := fun x ↦
        congrArg (fun φ : toDG S.X₁ ⟶ W ↦ φ.toFun ⟨x⟩) hψ
      have hwelldef : ∀ y₁ y₂ : S.X₂, S.g y₁ = S.g y₂ → ψ.toFun ⟨y₁⟩ = ψ.toFun ⟨y₂⟩ := by
        intro y₁ y₂ h
        obtain ⟨x, hx⟩ := hexM (y₁ - y₂) (by rw [map_sub, h, sub_self])
        have h1 : (⟨y₁⟩ : ToDG T d S.X₂) = ⟨y₂⟩ + ⟨S.f x⟩ := ToDG.ext (by
          change y₁ = y₂ + S.f x; rw [hx]; abel)
        calc
          ψ.toFun ⟨y₁⟩ = ψ.toFun (⟨y₂⟩ + ⟨S.f x⟩) := congrArg ψ.toFun h1
          _ = ψ.toFun ⟨y₂⟩ + ψ.toFun ⟨S.f x⟩ := ψ.toFun.map_add _ _
          _ = ψ.toFun ⟨y₂⟩ := by rw [hkill x, add_zero]
      let liftLin : (toDG S.X₃).M →ₗ[R] W.M :=
        { toFun := fun z ↦ ψ.toFun ⟨Classical.choose (hsurj z.val)⟩
          map_add' := fun z₁ z₂ ↦ by
            rw [← ψ.toFun.map_add]
            exact hwelldef _ _ (by
              rw [map_add, Classical.choose_spec (hsurj (z₁.val + z₂.val)),
                Classical.choose_spec (hsurj z₁.val), Classical.choose_spec (hsurj z₂.val)])
          map_smul' := fun r z ↦ by
            rw [← ψ.toFun.map_smul]
            exact hwelldef _ _ (by
              change S.g (Classical.choose (hsurj ((r • z).val))) =
                S.g (algebraMap R (LineAlg T d) r • Classical.choose (hsurj z.val))
              rw [map_smul, Classical.choose_spec (hsurj ((r • z).val)),
                Classical.choose_spec (hsurj z.val)]
              rfl) }
      refine
        { toFun := liftLin
          map_smul := fun z a ↦ by
            change ψ.toFun ⟨Classical.choose (hsurj ((MulOpposite.op a • z).val))⟩ =
              MulOpposite.op a • ψ.toFun ⟨Classical.choose (hsurj z.val)⟩
            rw [← ψ.map_smul]
            exact hwelldef _ _ (by
              change S.g (Classical.choose (hsurj ((MulOpposite.op a • z).val))) =
                S.g (pureHom (MulOpposite.op a) • Classical.choose (hsurj z.val))
              rw [map_smul, Classical.choose_spec (hsurj ((MulOpposite.op a • z).val)),
                Classical.choose_spec (hsurj z.val)]
              rfl)
          map_grading := fun n z hz ↦ by
            change ψ.toFun ⟨Classical.choose (hsurj z.val)⟩ ∈ W.grading n
            change z ∈ ToDG.grading (T := T) (d := d) (M := S.X₃) n at hz
            rw [ToDG.mem_grading_iff] at hz
            by_cases h : -(d : ℤ) ≤ n ∧ n ≤ 0
            · rw [dif_pos h] at hz
              let i₀ : Fin (d + 1) := ⟨(-n).toNat, by omega⟩
              have hi₀ : -(i₀.val : ℤ) = n := by simp [i₀]; omega
              have hsub := hwelldef (Classical.choose (hsurj z.val))
                (idem i₀ • Classical.choose (hsurj z.val)) (by
                  rw [map_smul, Classical.choose_spec (hsurj z.val)]
                  exact (congrArg ToDG.val hz).symm)
              rw [hsub]
              have hmem : idem (T := T) (d := d) i₀ • (⟨Classical.choose (hsurj z.val)⟩ : ToDG T d S.X₂) ∈
                  (toDG S.X₂).grading n := by
                change idem (T := T) (d := d) i₀ • (⟨Classical.choose (hsurj z.val)⟩ : ToDG T d S.X₂) ∈
                  ToDG.grading (T := T) (d := d) (M := S.X₂) n
                rw [← hi₀]; exact ToDG.idem_smul_mem_grading i₀ _
              exact ψ.map_grading n _ hmem
            · rw [dif_neg h] at hz
              subst hz
              have hsub := hwelldef (Classical.choose (hsurj (0 : S.X₃))) 0 (by
                rw [map_zero]; exact Classical.choose_spec (hsurj (0 : S.X₃)))
              rw [hsub]
              change ψ.toFun (0 : ToDG T d S.X₂) ∈ W.grading n
              rw [map_zero]
              exact (W.grading n).zero_mem
          map_d := LinearMap.ext fun z ↦ by
            change ψ.toFun ⟨Classical.choose (hsurj (deltaTotal • z.val))⟩ =
              W.d (ψ.toFun ⟨Classical.choose (hsurj z.val)⟩)
            have hd := LinearMap.congr_fun ψ.map_d ⟨Classical.choose (hsurj z.val)⟩
            dsimp only [LinearMap.comp_apply] at hd
            rw [← hd]
            exact hwelldef _ _ (by
              change S.g (Classical.choose (hsurj (deltaTotal • z.val))) =
                S.g (deltaTotal • Classical.choose (hsurj z.val))
              rw [map_smul, Classical.choose_spec (hsurj (deltaTotal • z.val)),
                Classical.choose_spec (hsurj z.val)]) }
    · apply DifferentialGradedModule.Hom.ext; ext y
      change ψ.toFun ⟨Classical.choose (hsurj (S.g y.val))⟩ = ψ.toFun y
      obtain ⟨x, hx⟩ := hexM (Classical.choose (hsurj (S.g y.val)) - y.val) (by
        rw [map_sub, Classical.choose_spec (hsurj (S.g y.val)), sub_self])
      have h0 : ψ.toFun ⟨S.f x⟩ = 0 :=
        congrArg (fun φ : toDG S.X₁ ⟶ W ↦ φ.toFun ⟨x⟩) hψ
      have h1 : (⟨Classical.choose (hsurj (S.g y.val))⟩ : ToDG T d S.X₂) = y + ⟨S.f x⟩ :=
        ToDG.ext (by change Classical.choose (hsurj (S.g y.val)) = y.val + S.f x; rw [hx]; abel)
      calc
        ψ.toFun ⟨Classical.choose (hsurj (S.g y.val))⟩ = ψ.toFun (y + ⟨S.f x⟩) :=
          congrArg ψ.toFun h1
        _ = ψ.toFun y + ψ.toFun ⟨S.f x⟩ := ψ.toFun.map_add _ _
        _ = ψ.toFun y := by rw [h0, add_zero]
    · rw [← cancel_epi ((toDGFunctor (T := T) (d := d)).map S.g)]
      rw [hu]
      apply DifferentialGradedModule.Hom.ext; ext y
      change ψ.toFun y = ψ.toFun ⟨Classical.choose (hsurj (S.g y.val))⟩
      obtain ⟨x, hx⟩ := hexM (Classical.choose (hsurj (S.g y.val)) - y.val) (by
        rw [map_sub, Classical.choose_spec (hsurj (S.g y.val)), sub_self])
      have h0 : ψ.toFun ⟨S.f x⟩ = 0 :=
        congrArg (fun φ : toDG S.X₁ ⟶ W ↦ φ.toFun ⟨x⟩) hψ
      have h1 : (⟨Classical.choose (hsurj (S.g y.val))⟩ : ToDG T d S.X₂) = y + ⟨S.f x⟩ :=
        ToDG.ext (by change Classical.choose (hsurj (S.g y.val)) = y.val + S.f x; rw [hx]; abel)
      symm
      calc
        ψ.toFun ⟨Classical.choose (hsurj (S.g y.val))⟩ = ψ.toFun (y + ⟨S.f x⟩) :=
          congrArg ψ.toFun h1
        _ = ψ.toFun y + ψ.toFun ⟨S.f x⟩ := ψ.toFun.map_add _ _
        _ = ψ.toFun y := by rw [h0, add_zero]
  exact ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel (S.map (toDGFunctor (T := T) (d := d))) hcolim)
    hmono hepi

end ToDGModule

section OfDGModule

/-- A right DG `T`-module `X` is supported in `[-d, 0]` if all graded pieces outside `[-d, 0]`
vanish. -/
class IsSupportedInMod (X : DifferentialGradedModule.{u, u, u} T) (d : ℕ) : Prop where
  grading_eq_bot : ∀ n : ℤ, (n < -(d : ℤ) ∨ 0 < n) → X.grading n = ⊥

lemma IsSupportedInMod.eq_zero_of_pos {X : DifferentialGradedModule.{u, u, u} T}
    [h : IsSupportedInMod X d] {n : ℤ} (hn : 0 < n) {x : X.M} (hx : x ∈ X.grading n) : x = 0 := by
  have hbot := h.grading_eq_bot n (Or.inr hn)
  rw [hbot] at hx
  exact hx

lemma IsSupportedInMod.eq_zero_of_lt {X : DifferentialGradedModule.{u, u, u} T}
    [h : IsSupportedInMod X d] {n : ℤ} (hn : n < -(d : ℤ)) {x : X.M} (hx : x ∈ X.grading n) :
    x = 0 := by
  have hbot := h.grading_eq_bot n (Or.inl hn)
  rw [hbot] at hx
  exact hx

/-- One-field wrapper around a right DG `T`-module supported in `[-d, 0]` carrying the induced
left `LineAlg T d`-module structure. -/
structure OfDG (d : ℕ) (X : DifferentialGradedModule.{u, u, u} T) where
  val : X.M

namespace OfDG

variable {X : DifferentialGradedModule.{u, u, u} T}

lemma ext {x y : OfDG d X} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : AddCommGroup (OfDG d X) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)

instance : Module R (OfDG d X) where
  smul r x := ⟨r • x.val⟩
  one_smul x := ext (one_smul _ _)
  mul_smul r s x := ext (mul_smul r s x.val)
  smul_zero r := ext (smul_zero r)
  smul_add r x y := ext (smul_add r x.val y.val)
  add_smul r s x := ext (add_smul r s x.val)
  zero_smul x := ext (zero_smul _ _)

@[simp] lemma zero_val : (0 : OfDG d X).val = 0 := rfl
@[simp] lemma add_val (x y : OfDG d X) : (x + y).val = x.val + y.val := rfl
@[simp] lemma smulR_val (r : R) (x : OfDG d X) : (r • x).val = r • x.val := rfl

/-- Degree `-i` component of `m : X.M`. -/
def proj (X : DifferentialGradedModule.{u, u, u} T) (i : Fin (d + 1)) (m : X.M) : X.M :=
  (DirectSum.decompose X.grading m (-(i.val : ℤ)) : X.M)

lemma proj_mem (i : Fin (d + 1)) (m : X.M) : proj (d := d) X i m ∈ X.grading (-(i.val : ℤ)) :=
  (DirectSum.decompose X.grading m (-(i.val : ℤ))).2

@[simp] lemma proj_zero (i : Fin (d + 1)) : proj (d := d) X i 0 = 0 := by
  simp [proj]

@[simp] lemma proj_add (i : Fin (d + 1)) (m₁ m₂ : X.M) :
    proj (d := d) X i (m₁ + m₂) = proj X i m₁ + proj X i m₂ := by
  simp [proj]

lemma proj_of_mem {n : ℤ} {m : X.M} (hm : m ∈ X.grading n) (i : Fin (d + 1)) :
    proj (d := d) X i m = if -(i.val : ℤ) = n then m else 0 := by
  unfold proj
  by_cases h : -(i.val : ℤ) = n
  · subst h
    simp [DirectSum.decompose_of_mem_same X.grading hm]
  · simp [h, DirectSum.decompose_of_mem_ne X.grading hm (Ne.symm h)]

lemma sum_proj [IsSupportedInMod X d] (m : X.M) :
    (∑ i : Fin (d + 1), proj (d := d) X i m) = m := by
  induction m using DirectSum.Decomposition.inductionOn X.grading with
  | zero => simp
  | add m₁ m₂ h₁ h₂ => simp [Finset.sum_add_distrib, h₁, h₂]
  | @homogeneous n y =>
    by_cases h : -(d : ℤ) ≤ n ∧ n ≤ 0
    · let i₀ : Fin (d + 1) := ⟨(-n).toNat, by omega⟩
      have hi₀ : -(i₀.val : ℤ) = n := by simp [i₀]; omega
      rw [Finset.sum_eq_single i₀]
      · rw [proj_of_mem y.2, if_pos hi₀]
      · intro i _ hne
        rw [proj_of_mem y.2, if_neg (fun heq ↦ hne (Fin.ext (by omega)))]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hy0 : (y : X.M) = 0 := by
        by_cases hpos : 0 < n
        · exact IsSupportedInMod.eq_zero_of_pos (d := d) hpos y.2
        · exact IsSupportedInMod.eq_zero_of_lt (d := d) (by omega) y.2
      simp [hy0]

lemma d_d_mod (m : X.M) : X.d (X.d m) = 0 :=
  LinearMap.congr_fun X.d_comp_d m

lemma proj_sum {ι : Type} (s : Finset ι) (f : ι → X.M) (i : Fin (d + 1)) :
    proj (d := d) X i (∑ a ∈ s, f a) = ∑ a ∈ s, proj (d := d) X i (f a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

/-- Action of `LineAlg T d` on `OfDG d X`. -/
def act (x : LineAlg T d) (m : OfDG d X) : OfDG d X :=
  ⟨(∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (MulOpposite.op (x.pVal i j)) • proj (d := d) X j m.val)
    + (∑ i : Fin d, ∑ j : Fin d, X.d ((MulOpposite.op (x.qVal i j)) • proj (d := d) X j.succ m.val))⟩

lemma proj_act [IsSupportedInMod X d] (x : LineAlg T d) (m : OfDG d X) (i : Fin (d + 1)) :
    proj (d := d) X i (act x m).val =
      (∑ j : Fin (d + 1), (MulOpposite.op (x.pVal i j)) • proj (d := d) X j m.val)
      + (if hi : i.val < d then
          ∑ j : Fin d, X.d ((MulOpposite.op (x.qVal ⟨i.val, hi⟩ j)) • proj (d := d) X j.succ m.val)
        else 0) := by
  simp only [act, proj_add]
  rw [proj_sum, proj_sum]
  congr 1
  · rw [Finset.sum_eq_single i]
    · rw [proj_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmem : (MulOpposite.op (x.pVal i j)) • proj (d := d) X j m.val ∈ X.grading (-(i.val : ℤ)) := by
        have h := X.smul_mem _ _ _ _ (proj_mem j m.val) (x.pure i j).2
        convert h using 2; ring
      rw [proj_of_mem hmem, if_pos rfl]
    · intro i' _ hne
      rw [proj_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hmem : (MulOpposite.op (x.pVal i' j)) • proj (d := d) X j m.val ∈ X.grading (-(i'.val : ℤ)) := by
        have h := X.smul_mem _ _ _ _ (proj_mem j m.val) (x.pure i' j).2
        convert h using 2; ring
      rw [proj_of_mem hmem, if_neg (fun h ↦ hne (Fin.ext (by omega)).symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
      · rw [proj_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmem : X.d ((MulOpposite.op (x.qVal ⟨i.val, hi⟩ j)) • proj (d := d) X j.succ m.val) ∈
            X.grading (-(i.val : ℤ)) := by
          have h1 := X.smul_mem _ _ _ _ (proj_mem j.succ m.val) (x.diff ⟨i.val, hi⟩ j).2
          have h2 := X.d_mem _ _ h1
          convert h2 using 2; simp; ring
        rw [proj_of_mem hmem, if_pos rfl]
      · intro i' _ hne
        rw [proj_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hmem : X.d ((MulOpposite.op (x.qVal i' j)) • proj (d := d) X j.succ m.val) ∈
            X.grading (-(i'.val : ℤ)) := by
          have h1 := X.smul_mem _ _ _ _ (proj_mem j.succ m.val) (x.diff i' j).2
          have h2 := X.d_mem _ _ h1
          convert h2 using 2; simp; ring
        rw [proj_of_mem hmem, if_neg (fun h ↦ hne (Fin.ext (by simp; omega)))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun i' _ ↦ ?_
      rw [proj_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hmem : X.d ((MulOpposite.op (x.qVal i' j)) • proj (d := d) X j.succ m.val) ∈
          X.grading (-(i'.val : ℤ)) := by
        have h1 := X.smul_mem _ _ _ _ (proj_mem j.succ m.val) (x.diff i' j).2
        have h2 := X.d_mem _ _ h1
        convert h2 using 2; simp; ring
      rw [proj_of_mem hmem, if_neg (fun h ↦ hi (by have := i'.isLt; omega))]

lemma act_mul [IsSupportedIn T d] [IsSupportedInMod X d] (x y : LineAlg T d) (m : OfDG d X) :
    act (x * y) m = act x (act y m) := by
  apply ext
  rw [← sum_proj (d := d) (act (x * y) m).val, ← sum_proj (d := d) (act x (act y m)).val]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [proj_act, proj_act]
  -- Expand RHS term 1: ∑ k, op (x.pVal i k) • proj k (act y m)
  have hR1 : (∑ k : Fin (d + 1), (MulOpposite.op (x.pVal i k)) • proj (d := d) X k (act y m).val) =
      (∑ l : Fin (d + 1), ∑ k : Fin (d + 1),
          (MulOpposite.op (y.pVal k l * x.pVal i k)) • proj (d := d) X l m.val)
      + (∑ l : Fin d, ∑ k : Fin d,
          (MulOpposite.op (x.pVal i k.castSucc)) •
            X.d ((MulOpposite.op (y.qVal k l)) • proj (d := d) X l.succ m.val)) := by
    have hsplit : (∑ k : Fin (d + 1), (MulOpposite.op (x.pVal i k)) • proj (d := d) X k (act y m).val) =
        (∑ k : Fin (d + 1), ∑ l : Fin (d + 1),
            (MulOpposite.op (y.pVal k l * x.pVal i k)) • proj (d := d) X l m.val)
        + (∑ k : Fin (d + 1), if hk : k.val < d then
            ∑ l : Fin d, (MulOpposite.op (x.pVal i k)) •
              X.d ((MulOpposite.op (y.qVal ⟨k.val, hk⟩ l)) • proj (d := d) X l.succ m.val)
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [proj_act, smul_add, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [smul_smul, ← MulOpposite.op_mul]
      · split_ifs with hk
        · rw [Finset.smul_sum]
        · simp
    rw [hsplit]
    congr 1
    · exact Finset.sum_comm
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero, Fin.val_castSucc,
        Fin.is_lt, Fin.eta]
      exact Finset.sum_comm
  -- Use X.leibniz on the second part of hR1!
  have hLeib1 : (∑ l : Fin d, ∑ k : Fin d,
        (MulOpposite.op (x.pVal i k.castSucc)) •
          X.d ((MulOpposite.op (y.qVal k l)) • proj (d := d) X l.succ m.val)) =
      (if hi : i.val < d then
        ∑ l : Fin d, ∑ k : Fin d,
          X.d ((MulOpposite.op (y.qVal k l * x.pVal i k.castSucc)) • proj (d := d) X l.succ m.val)
       else 0)
      - (∑ l : Fin d, ∑ k : Fin d,
          sgn k.val • ((MulOpposite.op (y.qVal k l * T.d (x.pVal i k.castSucc))) •
            proj (d := d) X l.succ m.val)) := by
    have hpt : ∀ (l k : Fin d),
        (MulOpposite.op (x.pVal i k.castSucc)) •
            X.d ((MulOpposite.op (y.qVal k l)) • proj (d := d) X l.succ m.val) =
          X.d ((MulOpposite.op (y.qVal k l * x.pVal i k.castSucc)) • proj (d := d) X l.succ m.val)
          - sgn k.val • ((MulOpposite.op (y.qVal k l * T.d (x.pVal i k.castSucc))) •
              proj (d := d) X l.succ m.val) := by
      intro l k
      have hu : (MulOpposite.op (y.qVal k l)) • proj (d := d) X l.succ m.val ∈
          X.grading (-((k.val : ℤ) + 1)) := by
        have h := X.smul_mem _ _ _ _ (proj_mem l.succ m.val) (y.diff k l).2
        convert h using 2; simp; ring
      have hl := X.leibniz _ _ _ _ hu (x.pure i k.castSucc).2
      rw [smul_smul, ← MulOpposite.op_mul, smul_smul, ← MulOpposite.op_mul] at hl
      exact eq_sub_of_add_eq hl.symm
    have hsum_all : (∑ l : Fin d, ∑ k : Fin d,
          (MulOpposite.op (x.pVal i k.castSucc)) •
            X.d ((MulOpposite.op (y.qVal k l)) • proj (d := d) X l.succ m.val)) =
        (∑ l : Fin d, ∑ k : Fin d,
          X.d ((MulOpposite.op (y.qVal k l * x.pVal i k.castSucc)) • proj (d := d) X l.succ m.val))
        - (∑ l : Fin d, ∑ k : Fin d,
          sgn k.val • ((MulOpposite.op (y.qVal k l * T.d (x.pVal i k.castSucc))) •
            proj (d := d) X l.succ m.val)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ hpt l k
    rw [hsum_all]
    congr 1
    split_ifs with hi
    · rfl
    · have hilast : i = Fin.last d := Fin.ext (by have := i.isLt; simp; omega)
      subst hilast
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      have hzero : (MulOpposite.op (y.qVal k l * x.pVal (Fin.last d) k.castSucc)) •
          proj (d := d) X l.succ m.val = 0 := by
        apply IsSupportedInMod.eq_zero_of_lt (d := d) (n := -((d : ℤ) + 1)) (by omega)
        have hprod := SetLike.mul_mem_graded (y.diff k l).2 (x.pure (Fin.last d) k.castSucc).2
        have h := X.smul_mem _ _ _ _ (proj_mem l.succ m.val) hprod
        convert h using 2; simp; ring
      rw [hzero, map_zero]
  -- Expand RHS term 2 (only when i < d)
  have hR2 : (if hi : i.val < d then
        ∑ k : Fin d, X.d ((MulOpposite.op (x.qVal ⟨i.val, hi⟩ k)) • proj (d := d) X k.succ (act y m).val)
      else 0) =
      if hi : i.val < d then
        (∑ k : Fin d, X.d ((MulOpposite.op (y.pVal k.succ 0 * x.qVal ⟨i.val, hi⟩ k)) • proj (d := d) X 0 m.val))
        + (∑ l : Fin d, ∑ k : Fin d,
            X.d ((MulOpposite.op (y.pVal k.succ l.succ * x.qVal ⟨i.val, hi⟩ k)) • proj (d := d) X l.succ m.val))
        - (∑ l : Fin d, ∑ k : Fin d, if hk : 0 < k.val then
            sgn k.val • X.d ((MulOpposite.op (y.qVal k l * T.d (x.qVal ⟨i.val, hi⟩ ⟨k.val - 1, by omega⟩))) •
              proj (d := d) X l.succ m.val)
          else 0)
      else 0 := by
    split_ifs with hi
    · have h1 : (∑ k : Fin d, X.d ((MulOpposite.op (x.qVal ⟨i.val, hi⟩ k)) • proj (d := d) X k.succ (act y m).val)) =
          (∑ k : Fin d, X.d ((MulOpposite.op (y.pVal k.succ 0 * x.qVal ⟨i.val, hi⟩ k)) • proj (d := d) X 0 m.val))
          + (∑ k : Fin d, ∑ l : Fin d,
              X.d ((MulOpposite.op (y.pVal k.succ l.succ * x.qVal ⟨i.val, hi⟩ k)) • proj (d := d) X l.succ m.val))
          + (∑ k : Fin d, if hk : k.val + 1 < d then
              ∑ l : Fin d, X.d ((MulOpposite.op (x.qVal ⟨i.val, hi⟩ k)) •
                X.d ((MulOpposite.op (y.qVal ⟨k.val + 1, hk⟩ l)) • proj (d := d) X l.succ m.val))
            else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [proj_act, smul_add, map_add, Fin.sum_univ_succ, smul_add, map_add,
          Finset.smul_sum, map_sum, smul_smul, ← MulOpposite.op_mul]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [smul_smul, ← MulOpposite.op_mul]
        · simp only [Fin.val_succ]
          split_ifs with hk
          · rw [Finset.smul_sum, map_sum]
          · simp
      rw [h1]
      have e1 : (∑ k : Fin d, ∑ l : Fin d,
            X.d ((MulOpposite.op (y.pVal k.succ l.succ * x.qVal ⟨i.val, hi⟩ k)) • proj (d := d) X l.succ m.val)) =
          ∑ l : Fin d, ∑ k : Fin d,
            X.d ((MulOpposite.op (y.pVal k.succ l.succ * x.qVal ⟨i.val, hi⟩ k)) • proj (d := d) X l.succ m.val) :=
        Finset.sum_comm
      have e2 : (∑ k : Fin d, if hk : k.val + 1 < d then
            ∑ l : Fin d, X.d ((MulOpposite.op (x.qVal ⟨i.val, hi⟩ k)) •
              X.d ((MulOpposite.op (y.qVal ⟨k.val + 1, hk⟩ l)) • proj (d := d) X l.succ m.val))
          else 0) =
          -(∑ l : Fin d, ∑ k : Fin d, if hk : 0 < k.val then
            sgn k.val • X.d ((MulOpposite.op (y.qVal k l * T.d (x.qVal ⟨i.val, hi⟩ ⟨k.val - 1, by omega⟩))) •
              proj (d := d) X l.succ m.val)
          else 0) := by
        have hreindex := sum_pos_eq_sum_lt (d := d) (f := fun k hk ↦
          ∑ l : Fin d, X.d ((MulOpposite.op (x.qVal ⟨i.val, hi⟩ ⟨k.val - 1, by omega⟩)) •
            X.d ((MulOpposite.op (y.qVal k l)) • proj (d := d) X l.succ m.val)))
        have hreindex' : (∑ k : Fin d, if hk : k.val + 1 < d then
            ∑ l : Fin d, X.d ((MulOpposite.op (x.qVal ⟨i.val, hi⟩ k)) •
              X.d ((MulOpposite.op (y.qVal ⟨k.val + 1, hk⟩ l)) • proj (d := d) X l.succ m.val))
          else 0) =
          ∑ k : Fin d, if hk : 0 < k.val then
            ∑ l : Fin d, X.d ((MulOpposite.op (x.qVal ⟨i.val, hi⟩ ⟨k.val - 1, by omega⟩)) •
              X.d ((MulOpposite.op (y.qVal k l)) • proj (d := d) X l.succ m.val))
          else 0 := by
          rw [hreindex]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs with hk
          · simp only [Nat.add_sub_cancel, Fin.eta]
          · rfl
        rw [hreindex', Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hu : (MulOpposite.op (y.qVal k l)) • proj (d := d) X l.succ m.val ∈
              X.grading (-((k.val : ℤ) + 1)) := by
            have h := X.smul_mem _ _ _ _ (proj_mem l.succ m.val) (y.diff k l).2
            convert h using 2; simp; ring
          have hl := X.leibniz _ _ _ _ hu (x.diff ⟨i.val, hi⟩ ⟨k.val - 1, by omega⟩).2
          have hd := congrArg X.d hl
          rw [d_d_mod, map_add, map_zsmul, smul_smul, ← MulOpposite.op_mul] at hd
          exact eq_neg_of_add_eq_zero_left hd.symm
        · simp
      rw [e1, e2, sub_eq_add_neg]
    · rfl
  -- Expand LHS term 1 and term 2
  have hL1 : (∑ l : Fin (d + 1), (MulOpposite.op ((x * y).pVal i l)) • proj (d := d) X l m.val) =
      (∑ l : Fin (d + 1), ∑ k : Fin (d + 1),
          (MulOpposite.op (y.pVal k l * x.pVal i k)) • proj (d := d) X l m.val)
      - (∑ l : Fin d, ∑ k : Fin d, sgn k.val •
          ((MulOpposite.op (y.qVal k l * T.d (x.pVal i k.castSucc))) • proj (d := d) X l.succ m.val))
      + (if hi : i.val < d then
          ∑ k : Fin d, (MulOpposite.op (T.d (y.pVal k.succ 0 * x.qVal ⟨i.val, hi⟩ k))) •
            proj (d := d) X 0 m.val
        else 0) := by
    have hsplit : (∑ l : Fin (d + 1), (MulOpposite.op ((x * y).pVal i l)) • proj (d := d) X l m.val) =
        (∑ l : Fin (d + 1), ∑ k : Fin (d + 1),
            (MulOpposite.op (y.pVal k l * x.pVal i k)) • proj (d := d) X l m.val)
        - (∑ l : Fin (d + 1), if hl : 0 < l.val then
            ∑ k : Fin d, sgn k.val •
              ((MulOpposite.op (y.qVal k ⟨l.val - 1, by omega⟩ * T.d (x.pVal i k.castSucc))) •
                proj (d := d) X l m.val)
          else 0)
        + (∑ l : Fin (d + 1), if hli : l.val = 0 ∧ i.val < d then
            ∑ k : Fin d, (MulOpposite.op (T.d (y.pVal k.succ 0 * x.qVal ⟨i.val, hli.2⟩ k))) •
              proj (d := d) X l m.val
          else 0) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_def, mul_pVal, MulOpposite.op_add, MulOpposite.op_sub, add_smul, sub_smul,
        op_sum, Finset.sum_smul]
      congr 1
      · congr 1
        split_ifs with hl
        · rw [op_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [op_zsmul, smul_assoc]
        · simp
      · split_ifs with hli
        · rw [op_sum, Finset.sum_smul]
        · simp
    rw [hsplit]
    congr 1
    · congr 1
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_succ,
        Nat.succ_pos, Nat.add_sub_cancel, Fin.eta]
    · rw [Fin.sum_univ_succ]
      have hrest : (∑ l : Fin d, if hli : l.succ.val = 0 ∧ i.val < d then
            ∑ k : Fin d, (MulOpposite.op (T.d (y.pVal k.succ 0 * x.qVal ⟨i.val, hli.2⟩ k))) •
              proj (d := d) X l.succ m.val
          else 0) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by simp
      rw [hrest, add_zero]
      simp only [Fin.val_zero, true_and]
  have hL2 : (if hi : i.val < d then
        ∑ l : Fin d, X.d ((MulOpposite.op ((x * y).qVal ⟨i.val, hi⟩ l)) • proj (d := d) X l.succ m.val)
      else 0) =
      if hi : i.val < d then
        (∑ l : Fin d, ∑ k : Fin d,
            X.d ((MulOpposite.op (y.pVal k.succ l.succ * x.qVal ⟨i.val, hi⟩ k)) • proj (d := d) X l.succ m.val))
        + (∑ l : Fin d, ∑ k : Fin d,
            X.d ((MulOpposite.op (y.qVal k l * x.pVal i k.castSucc)) • proj (d := d) X l.succ m.val))
        - (∑ l : Fin d, ∑ k : Fin d, if hk : 0 < k.val then
            sgn k.val • X.d ((MulOpposite.op (y.qVal k l * T.d (x.qVal ⟨i.val, hi⟩ ⟨k.val - 1, by omega⟩))) •
              proj (d := d) X l.succ m.val)
          else 0)
      else 0 := by
    split_ifs with hi
    · rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_def, mul_qVal, MulOpposite.op_sub, MulOpposite.op_add, sub_smul, add_smul,
        map_sub, map_add, op_sum, op_sum, op_sum,
        Finset.sum_smul, Finset.sum_smul, Finset.sum_smul, map_sum, map_sum, map_sum]
      have hcast : (⟨i.val, hi⟩ : Fin d).castSucc = i := Fin.ext rfl
      rw [hcast]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rw [op_zsmul, smul_assoc, map_zsmul]
      · simp
    · rfl
  -- Note: at layer 0, X.d (proj 0 m) = 0 (since X^1 = 0!), so
  -- X.d (op (y.pVal k.succ 0 * x.qVal i k) • proj 0 m) = op (T.d (...)) • proj 0 m!
  have hzero0 : ∀ (hi : i.val < d) (k : Fin d),
      (MulOpposite.op (T.d (y.pVal k.succ 0 * x.qVal ⟨i.val, hi⟩ k))) • proj (d := d) X 0 m.val =
        X.d ((MulOpposite.op (y.pVal k.succ 0 * x.qVal ⟨i.val, hi⟩ k)) • proj (d := d) X 0 m.val) := by
    intro hi k
    have h0 : proj (d := d) X 0 m.val ∈ X.grading 0 := by simpa using proj_mem (d := d) 0 m.val
    have hd0 : X.d (proj (d := d) X 0 m.val) = 0 :=
      IsSupportedInMod.eq_zero_of_pos (d := d) (n := 1) (by omega)
        (by simpa using X.d_mem 0 _ h0)
    have hmem := pVal_mul_qVal_mem y x k ⟨i.val, hi⟩
    have hl := X.leibniz 0 _ _ _ h0 hmem
    simp only [hd0, smul_zero, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul] at hl
    exact hl.symm
  rw [hR1, hLeib1, hR2, hL1, hL2]
  split_ifs with hi
  · have hsum0 : (∑ k : Fin d, (MulOpposite.op (T.d (y.pVal k.succ 0 * x.qVal ⟨i.val, hi⟩ k))) •
          proj (d := d) X 0 m.val) =
        ∑ k : Fin d, X.d ((MulOpposite.op (y.pVal k.succ 0 * x.qVal ⟨i.val, hi⟩ k)) •
          proj (d := d) X 0 m.val) :=
      Finset.sum_congr rfl fun k _ ↦ hzero0 hi k
    rw [hsum0]
    abel
  · abel

instance [IsSupportedIn T d] [IsSupportedInMod X d] : Module (LineAlg T d) (OfDG d X) where
  smul := act
  one_smul m := by
    apply ext
    change (act 1 m).val = m.val
    simp only [act, one_def, one_pVal, one_qVal, MulOpposite.op_zero, zero_smul, map_zero,
      Finset.sum_const_zero, add_zero]
    trans (∑ i : Fin (d + 1), proj (d := d) X i m.val)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact sum_proj m.val
  mul_smul := act_mul
  smul_zero x := by
    apply ext
    change (act x 0).val = 0
    simp [act]
  smul_add x m₁ m₂ := by
    apply ext
    change (act x (m₁ + m₂)).val = (act x m₁).val + (act x m₂).val
    simp only [act, add_val, proj_add, smul_add, map_add, Finset.sum_add_distrib]
    abel
  add_smul x y m := by
    apply ext
    change (act (x + y) m).val = (act x m).val + (act y m).val
    simp only [act, add_val, add_pVal, add_qVal, MulOpposite.op_add, add_smul, map_add,
      Finset.sum_add_distrib]
    abel
  zero_smul m := by
    apply ext
    change (act 0 m).val = 0
    simp [act]

instance [IsSupportedIn T d] [IsSupportedInMod X d] : IsScalarTower R (LineAlg T d) (OfDG d X) where
  smul_assoc r x m := by
    apply ext
    change (act (r • x) m).val = r • (act x m).val
    simp only [act, smul_pVal, smul_qVal, MulOpposite.op_smul, smul_assoc, map_smul,
      Finset.smul_sum, smul_add]

/-- Linear equivalence identifying `OfDG d X` with the finite product of graded pieces `X^{-i}`. -/
def piEquiv [IsSupportedInMod X d] :
    OfDG d X ≃ₗ[R] (∀ i : Fin (d + 1), X.grading (-(i.val : ℤ))) where
  toFun m i := ⟨proj (d := d) X i m.val, proj_mem i m.val⟩
  invFun f := ⟨∑ i : Fin (d + 1), (f i).1⟩
  left_inv m := ext (sum_proj m.val)
  right_inv f := funext fun i ↦ Subtype.ext <| by
    change proj (d := d) X i (∑ j : Fin (d + 1), (f j).1) = (f i).1
    rw [proj_sum, Finset.sum_eq_single i]
    · rw [proj_of_mem (f i).2, if_pos rfl]
    · intro j _ hne
      rw [proj_of_mem (f j).2, if_neg (fun h ↦ hne (Fin.ext (by omega)).symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  map_add' _ _ := funext fun _ ↦ Subtype.ext (proj_add _ _ _)
  map_smul' r m := funext fun i ↦ Subtype.ext <| by
    change (DirectSum.decompose X.grading (r • m.val) (-(i.val : ℤ)) : X.M) =
      r • (DirectSum.decompose X.grading m.val (-(i.val : ℤ)) : X.M)
    simp [DirectSum.smul_apply]

lemma module_free [IsSupportedInMod X d] [∀ n : ℤ, Module.Free R (X.grading n)] :
    Module.Free R (OfDG d X) :=
  Module.Free.of_equiv (piEquiv (d := d) (X := X)).symm

lemma module_finite [IsSupportedInMod X d] [∀ n : ℤ, Module.Finite R (X.grading n)] :
    Module.Finite R (OfDG d X) :=
  Module.Finite.equiv (piEquiv (d := d) (X := X)).symm

end OfDG

/-- The left `LineAlg T d`-module associated to a right DG `T`-module supported in `[-d, 0]`. -/
abbrev ofDG [IsSupportedIn T d] (X : DifferentialGradedModule.{u, u, u} T) [IsSupportedInMod X d] :
    ModuleCat.{u} (LineAlg T d) :=
  ModuleCat.of (LineAlg T d) (OfDG d X)

/-- Canonical isomorphism `toDG (ofDG X) ≅ X` of right DG `T`-modules. -/
def toDGOfDGIso [IsSupportedIn T d] (X : DifferentialGradedModule.{u, u, u} T)
    [IsSupportedInMod X d] :
    toDG (T := T) (d := d) (ofDG X) ≅ X where
  hom :=
    { toFun :=
        { toFun := fun x ↦ x.val.val
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun r x ↦ by
            change (OfDG.act (algebraMap R (LineAlg T d) r) x.val).val = r • x.val.val
            rw [Algebra.algebraMap_eq_smul_one]
            let v : OfDG d X := x.val
            have h : OfDG.act (r • (1 : LineAlg T d)) v = r • OfDG.act (1 : LineAlg T d) v :=
              smul_assoc r (1 : LineAlg T d) v
            have h1 : OfDG.act (1 : LineAlg T d) v = v := one_smul (LineAlg T d) v
            rw [h1] at h
            exact congrArg OfDG.val h }
      map_smul := fun x b ↦ by
        change (OfDG.act (pureHom (MulOpposite.op b)) x.val).val = MulOpposite.op b • x.val.val
        simp only [OfDG.act, pureHom_qVal, MulOpposite.op_zero, zero_smul, map_zero,
          Finset.sum_const_zero, add_zero]
        rw [← OfDG.sum_proj (d := d) x.val.val]
        conv_rhs => rw [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hproj : OfDG.proj (d := d) X j (∑ i : Fin (d + 1), OfDG.proj (d := d) X i x.val.val) =
            OfDG.proj (d := d) X j x.val.val := by rw [OfDG.sum_proj]
        simp only [hproj, pureHom_pVal]
        induction b using DirectSum.Decomposition.inductionOn T.grading with
        | zero => simp
        | add b₁ b₂ h₁ h₂ =>
          simp only [comp_add, Submodule.coe_add, MulOpposite.op_add,
            add_smul, Finset.sum_add_distrib]
          rw [h₁, h₂]
        | @homogeneous m y =>
          simp only [comp_of_mem y.2]
          by_cases hm : 0 ≤ (j.val : ℤ) - m ∧ (j.val : ℤ) - m ≤ d
          · let i₀ : Fin (d + 1) := ⟨((j.val : ℤ) - m).toNat, by omega⟩
            rw [Finset.sum_eq_single i₀]
            · have h : (j.val : ℤ) - (i₀.val : ℤ) = m := by simp [i₀]; omega
              simp [h]
            · intro i _ hne
              have : (j.val : ℤ) - (i.val : ℤ) ≠ m := fun h ↦ hne (Fin.ext (by simp [i₀]; omega))
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · trans (0 : X.M)
            · refine Finset.sum_eq_zero fun i _ ↦ ?_
              have : (j.val : ℤ) - (i.val : ℤ) ≠ m := fun h ↦
                hm ⟨by omega, by have := i.isLt; omega⟩
              simp [this]
            · symm
              have hmem := X.smul_mem _ _ _ _ (OfDG.proj_mem (d := d) j x.val.val) y.2
              by_cases hpos : 0 < -(j.val : ℤ) + m
              · exact IsSupportedInMod.eq_zero_of_pos (d := d) hpos hmem
              · exact IsSupportedInMod.eq_zero_of_lt (d := d) (by omega) hmem
      map_grading := fun n x hx ↦ by
        change x.val.val ∈ X.grading n
        rw [ToDG.mem_grading_iff] at hx
        by_cases h : -(d : ℤ) ≤ n ∧ n ≤ 0
        · rw [dif_pos h] at hx
          let i₀ : Fin (d + 1) := ⟨(-n).toNat, by omega⟩
          have hval : (OfDG.act (idem i₀) x.val).val = x.val.val :=
            congrArg (fun z ↦ z.val.val) hx
          rw [← hval]
          simp only [OfDG.act, idem_pVal, idem_qVal, MulOpposite.op_zero, zero_smul, map_zero,
            Finset.sum_const_zero, add_zero]
          rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
          · simp only [and_self, ↓reduceIte, MulOpposite.op_one, one_smul]
            have hi₀ : -(i₀.val : ℤ) = n := by simp [i₀]; omega
            rw [← hi₀]
            exact OfDG.proj_mem i₀ x.val.val
          · intro j _ hne; simp only [hne, and_false, ↓reduceIte, MulOpposite.op_zero, zero_smul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro i _ hne
            exact Finset.sum_eq_zero fun j _ ↦ by
              simp only [hne, false_and, ↓reduceIte, MulOpposite.op_zero, zero_smul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [dif_neg h] at hx
          have hx0 : x.val.val = 0 := congrArg (fun z ↦ z.val.val) hx
          rw [hx0]
          exact (X.grading n).zero_mem
      map_d := LinearMap.ext fun x ↦ by
        change (OfDG.act deltaTotal x.val).val = X.d x.val.val
        simp only [OfDG.act, deltaTotal_pVal, deltaTotal_qVal, MulOpposite.op_zero, zero_smul,
          Finset.sum_const_zero, zero_add]
        conv_rhs => rw [← OfDG.sum_proj (d := d) x.val.val, Fin.sum_univ_succ, map_add, map_sum]
        have hd0 : X.d (OfDG.proj (d := d) X 0 x.val.val) = 0 :=
          IsSupportedInMod.eq_zero_of_pos (d := d) (n := 1) (by omega)
            (by simpa using X.d_mem 0 _ (OfDG.proj_mem (d := d) 0 x.val.val))
        rw [hd0, zero_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h }
  inv :=
    { toFun :=
        { toFun := fun m ↦ ⟨⟨m⟩⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun r m ↦ ToDG.ext <| OfDG.ext <| by
            change r • m = (OfDG.act (algebraMap R (LineAlg T d) r) ⟨m⟩).val
            rw [Algebra.algebraMap_eq_smul_one]
            let v : OfDG d X := ⟨m⟩
            have h : OfDG.act (r • (1 : LineAlg T d)) v = r • OfDG.act (1 : LineAlg T d) v :=
              smul_assoc r (1 : LineAlg T d) v
            have h1 : OfDG.act (1 : LineAlg T d) v = v := one_smul (LineAlg T d) v
            rw [h1] at h
            exact (congrArg OfDG.val h).symm }
      map_smul := fun m b ↦ ToDG.ext <| OfDG.ext <| by
        change MulOpposite.op b • m = (OfDG.act (pureHom (MulOpposite.op b)) ⟨m⟩).val
        symm
        simp only [OfDG.act, pureHom_qVal, MulOpposite.op_zero, zero_smul, map_zero,
          Finset.sum_const_zero, add_zero]
        rw [← OfDG.sum_proj (d := d) m]
        conv_rhs => rw [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hproj : OfDG.proj (d := d) X j (∑ i : Fin (d + 1), OfDG.proj (d := d) X i m) =
            OfDG.proj (d := d) X j m := by rw [OfDG.sum_proj]
        simp only [hproj, pureHom_pVal]
        induction b using DirectSum.Decomposition.inductionOn T.grading with
        | zero => simp
        | add b₁ b₂ h₁ h₂ =>
          simp only [comp_add, Submodule.coe_add, MulOpposite.op_add,
            add_smul, Finset.sum_add_distrib]
          rw [h₁, h₂]
        | @homogeneous k y =>
          simp only [comp_of_mem y.2]
          by_cases hk : 0 ≤ (j.val : ℤ) - k ∧ (j.val : ℤ) - k ≤ d
          · let i₀ : Fin (d + 1) := ⟨((j.val : ℤ) - k).toNat, by omega⟩
            rw [Finset.sum_eq_single i₀]
            · have h : (j.val : ℤ) - (i₀.val : ℤ) = k := by simp [i₀]; omega
              simp [h]
            · intro i _ hne
              have : (j.val : ℤ) - (i.val : ℤ) ≠ k := fun h ↦ hne (Fin.ext (by simp [i₀]; omega))
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · trans (0 : X.M)
            · refine Finset.sum_eq_zero fun i _ ↦ ?_
              have : (j.val : ℤ) - (i.val : ℤ) ≠ k := fun h ↦
                hk ⟨by omega, by have := i.isLt; omega⟩
              simp [this]
            · symm
              have hmem := X.smul_mem _ _ _ _ (OfDG.proj_mem (d := d) j m) y.2
              by_cases hpos : 0 < -(j.val : ℤ) + k
              · exact IsSupportedInMod.eq_zero_of_pos (d := d) hpos hmem
              · exact IsSupportedInMod.eq_zero_of_lt (d := d) (by omega) hmem
      map_grading := fun n m hm ↦ by
        change (⟨⟨m⟩⟩ : ToDG T d (ofDG X)) ∈ ToDG.grading (T := T) (d := d) (M := ofDG X) n
        rw [ToDG.mem_grading_iff]
        by_cases h : -(d : ℤ) ≤ n ∧ n ≤ 0
        · rw [dif_pos h]
          apply ToDG.ext; apply OfDG.ext
          let i₀ : Fin (d + 1) := ⟨(-n).toNat, by omega⟩
          change (OfDG.act (idem i₀) ⟨m⟩).val = m
          simp only [OfDG.act, idem_pVal, idem_qVal, MulOpposite.op_zero, zero_smul, map_zero,
            Finset.sum_const_zero, add_zero]
          rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
          · simp only [and_self, ↓reduceIte, MulOpposite.op_one, one_smul]
            have hi₀ : -(i₀.val : ℤ) = n := by simp [i₀]; omega
            rw [OfDG.proj_of_mem hm, if_pos hi₀]
          · intro j _ hne; simp only [hne, and_false, ↓reduceIte, MulOpposite.op_zero, zero_smul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro i _ hne
            exact Finset.sum_eq_zero fun j _ ↦ by
              simp only [hne, false_and, ↓reduceIte, MulOpposite.op_zero, zero_smul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [dif_neg h]
          apply ToDG.ext; apply OfDG.ext
          by_cases hpos : 0 < n
          · exact IsSupportedInMod.eq_zero_of_pos (d := d) hpos hm
          · exact IsSupportedInMod.eq_zero_of_lt (d := d) (by omega) hm
      map_d := LinearMap.ext fun m ↦ ToDG.ext <| OfDG.ext <| by
        change X.d m = (OfDG.act deltaTotal ⟨m⟩).val
        symm
        simp only [OfDG.act, deltaTotal_pVal, deltaTotal_qVal, MulOpposite.op_zero, zero_smul,
          Finset.sum_const_zero, zero_add]
        conv_rhs => rw [← OfDG.sum_proj (d := d) m, Fin.sum_univ_succ, map_add, map_sum]
        have hd0 : X.d (OfDG.proj (d := d) X 0 m) = 0 :=
          IsSupportedInMod.eq_zero_of_pos (d := d) (n := 1) (by omega)
            (by simpa using X.d_mem 0 _ (OfDG.proj_mem (d := d) 0 m))
        rw [hd0, zero_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h }
  hom_inv_id := by apply DifferentialGradedModule.Hom.ext; ext x; rfl
  inv_hom_id := by apply DifferentialGradedModule.Hom.ext; ext m; rfl

end OfDGModule

section Columns

/-- The projective left ideal `col j := (LineAlg T d) * idem j`. -/
def colSubmodule [IsSupportedIn T d] (j : Fin (d + 1)) : Submodule (LineAlg T d) (LineAlg T d) where
  carrier := { x | x * idem j = x }
  add_mem' := fun {x y} hx hy ↦ by show (x + y) * idem j = x + y; rw [add_mul, hx, hy]
  zero_mem' := by show (0 : LineAlg T d) * idem j = 0; exact zero_mul _
  smul_mem' := fun a {x} hx ↦ by show (a * x) * idem j = a * x; rw [mul_assoc, hx]

/-- The column `col j` as an object of `ModuleCat (LineAlg T d)`. -/
abbrev col [IsSupportedIn T d] (j : Fin (d + 1)) : ModuleCat.{u} (LineAlg T d) :=
  ModuleCat.of (LineAlg T d) (colSubmodule (T := T) (d := d) j)

/-- Direct-sum decomposition `LineAlg T d ≃ₗ[LineAlg T d] ∀ j, colSubmodule j`. -/
def regularEquivPiCol [IsSupportedIn T d] :
    LineAlg T d ≃ₗ[LineAlg T d] (∀ j : Fin (d + 1), colSubmodule (T := T) (d := d) j) where
  toFun x j := ⟨x * idem j, by change x * idem j * idem j = x * idem j; rw [mul_assoc, idem_mul_idem, if_pos rfl]⟩
  invFun f := ∑ j : Fin (d + 1), (f j).1
  left_inv x := by
    simp only [← Finset.mul_sum, sum_idem, mul_one]
  right_inv f := funext fun j ↦ Subtype.ext <| by
    simp only [Finset.sum_mul]
    rw [Finset.sum_eq_single j]
    · exact (f j).2
    · intro k _ hne
      have hk : (f k).1 = (f k).1 * idem k := (f k).2.symm
      rw [hk, mul_assoc, idem_mul_idem, if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  map_add' x y := funext fun j ↦ Subtype.ext (add_mul x y (idem j))
  map_smul' a x := funext fun j ↦ Subtype.ext (mul_assoc a x (idem j))

instance projective_col [IsSupportedIn T d] (j : Fin (d + 1)) :
    Projective (col (T := T) (d := d) j) := by
  let incl : colSubmodule (T := T) (d := d) j →ₗ[LineAlg T d] LineAlg T d :=
    (colSubmodule (T := T) (d := d) j).subtype
  let proj : LineAlg T d →ₗ[LineAlg T d] colSubmodule (T := T) (d := d) j :=
    { toFun := fun x ↦ ⟨x * idem j, by
        change x * idem j * idem j = x * idem j
        rw [mul_assoc, idem_mul_idem, if_pos rfl]⟩
      map_add' := fun x y ↦ Subtype.ext (add_mul x y _)
      map_smul' := fun a x ↦ Subtype.ext (mul_assoc a x _) }
  letI : Module.Projective (LineAlg T d) (col (T := T) (d := d) j) :=
    Module.Projective.of_split incl proj (LinearMap.ext fun x ↦ Subtype.ext x.2)
  exact ModuleCat.projective_of_categoryTheory_projective (R := LineAlg T d)
    (P := col (T := T) (d := d) j)

/-- Helper embedding `a : T.A` into `col 0` as the pure-column element `(comp a (-i))_i`. -/
def colZeroElem (a : T.A) : LineAlg T d where
  pure i j := if hj : j = 0 then hj ▸ comp a ((0 : Fin (d + 1)).val - (i.val : ℤ)) else 0
  diff _ _ := 0

lemma colZeroElem_pVal (a : T.A) (i l : Fin (d + 1)) :
    (colZeroElem (T := T) (d := d) a).pVal i l =
      if l = 0 then (comp a ((0 : Fin (d + 1)).val - (i.val : ℤ)) : T.A) else 0 := by
  simp only [colZeroElem, pVal]
  split_ifs with hl
  · subst hl; rfl
  · rfl

lemma colZeroElem_qVal (a : T.A) (i l : Fin d) :
    (colZeroElem (T := T) (d := d) a).qVal i l = 0 := rfl

lemma colZeroElem_mem [IsSupportedIn T d] (a : T.A) :
    colZeroElem (T := T) (d := d) a * idem 0 = colZeroElem a := by
  apply ext_val
  · intro i l
    rw [(mul_idem _ _).1, colZeroElem_pVal, colZeroElem_pVal]
    by_cases hl : l = 0
    · subst hl; simp
    · simp [hl]
  · intro i l
    rw [(mul_idem _ _).2, colZeroElem_qVal]
    simp [Fin.succ_ne_zero]

/-- **Fact 1a**: `toDG (col 0) ≅ regularModule T` as right DG `T`-modules. -/
def toDGColZeroIso [IsSupportedIn T d] :
    toDG (T := T) (d := d) (col (T := T) (d := d) 0) ≅ DifferentialGradedModule.regularModule T where
  hom :=
    { toFun :=
        { toFun := fun x ↦ ∑ i : Fin (d + 1), x.val.1.pVal i 0
          map_add' := fun x y ↦ by
            simp only [ToDG.add_val, Submodule.coe_add, add_pVal, Finset.sum_add_distrib]
          map_smul' := fun r x ↦ by
            change (∑ i : Fin (d + 1), (algebraMap R (LineAlg T d) r * x.val.1).pVal i 0) =
              r • ∑ i : Fin (d + 1), x.val.1.pVal i 0
            rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Finset.smul_sum]
            rfl }
      map_smul := fun x b ↦ by
        change (∑ i : Fin (d + 1), (pureHom (MulOpposite.op b) * x.val.1).pVal i 0) =
          (∑ k : Fin (d + 1), x.val.1.pVal k 0) * b
        rw [Finset.sum_mul]
        have hx0 : ∀ k l : Fin d, x.val.1.qVal k l = 0 := by
          intro k l
          have hx := congrArg (fun z ↦ z.qVal k l) x.val.2
          rw [(mul_idem _ _).2, if_neg (Fin.succ_ne_zero l)] at hx
          exact hx.symm
        have hsum : (∑ i : Fin (d + 1), (pureHom (MulOpposite.op b) * x.val.1).pVal i 0) =
            ∑ i : Fin (d + 1), ∑ k : Fin (d + 1), x.val.1.pVal k 0 * (comp b ((k.val : ℤ) - (i.val : ℤ)) : T.A) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_def, mul_pVal]
          simp only [pureHom_pVal, pureHom_qVal, Fin.val_zero, lt_self_iff_false, ↓reduceDIte,
            sub_zero, mul_zero, map_zero, Finset.sum_const_zero, dite_eq_ite, ite_self, add_zero]
        rw [hsum, Finset.sum_comm]
        clear hsum
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        induction b using DirectSum.Decomposition.inductionOn T.grading with
        | zero => simp
        | add b₁ b₂ h₁ h₂ =>
          simp only [comp_add, Submodule.coe_add, mul_add, Finset.sum_add_distrib]
          rw [h₁, h₂]
        | @homogeneous m y =>
          simp only [comp_of_mem y.2]
          by_cases hm : 0 ≤ (k.val : ℤ) - m ∧ (k.val : ℤ) - m ≤ d
          · let i₀ : Fin (d + 1) := ⟨((k.val : ℤ) - m).toNat, by omega⟩
            rw [Finset.sum_eq_single i₀]
            · have h : (k.val : ℤ) - (i₀.val : ℤ) = m := by simp [i₀]; omega
              simp [h]
            · intro i _ hne
              have : (k.val : ℤ) - (i.val : ℤ) ≠ m := fun h ↦ hne (Fin.ext (by simp [i₀]; omega))
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · trans (0 : T.A)
            · refine Finset.sum_eq_zero fun i _ ↦ ?_
              have : (k.val : ℤ) - (i.val : ℤ) ≠ m := fun h ↦
                hm ⟨by omega, by have := i.isLt; omega⟩
              simp [this]
            · symm
              have hmem : x.val.1.pVal k 0 * y.1 ∈ T.grading (-(k.val : ℤ) + m) := by
                have h := SetLike.mul_mem_graded (x.val.1.pure k 0).2 y.2
                convert h using 2; simp
              by_cases hpos : 0 < -(k.val : ℤ) + m
              · exact IsSupportedIn.eq_zero_of_pos (d := d) hpos hmem
              · exact IsSupportedIn.eq_zero_of_lt (d := d) (by omega) hmem
      map_grading := fun n x hx ↦ by
        change x ∈ ToDG.grading (T := T) (d := d) (M := col (T := T) (d := d) 0) n at hx
        rw [ToDG.mem_grading_iff] at hx
        by_cases h : -(d : ℤ) ≤ n ∧ n ≤ 0
        · rw [dif_pos h] at hx
          let i₀ : Fin (d + 1) := ⟨(-n).toNat, by omega⟩
          have hi₀ : -(i₀.val : ℤ) = n := by simp [i₀]; omega
          have hx' : ∀ i : Fin (d + 1), x.val.1.pVal i 0 = if i = i₀ then x.val.1.pVal i₀ 0 else 0 := by
            intro i
            have := congrArg (fun z ↦ z.val.1.pVal i 0) hx
            change (idem i₀ * x.val.1).pVal i 0 = x.val.1.pVal i 0 at this
            rw [(idem_mul _ _).1] at this
            exact this.symm
          change (∑ i : Fin (d + 1), x.val.1.pVal i 0) ∈ T.grading n
          rw [Finset.sum_eq_single i₀]
          · have hmem := (x.val.1.pure i₀ 0).2
            convert hmem using 2
            change n = (0 : ℤ) - (i₀.val : ℤ)
            omega
          · intro i _ hne; rw [hx' i, if_neg hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [dif_neg h] at hx
          have hx0 : x.val.1 = 0 := congrArg (fun z ↦ z.val.1) hx
          change (∑ i : Fin (d + 1), x.val.1.pVal i 0) ∈ T.grading n
          simp [hx0]
      map_d := LinearMap.ext fun x ↦ by
        change (∑ i : Fin (d + 1), (deltaTotal * x.val.1).pVal i 0) =
          T.d (∑ i : Fin (d + 1), x.val.1.pVal i 0)
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, map_add, map_sum, d_pVal_zero_zero, zero_add]
        have hlast : (deltaTotal * x.val.1).pVal (Fin.last d) 0 = 0 := by
          rw [mul_def, mul_pVal_zero_last]
          simp
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_def, mul_pVal_zero_castSucc]
        simp only [deltaTotal_pVal, deltaTotal_qVal, mul_zero, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h }
  inv :=
    { toFun :=
        { toFun := fun a ↦ ⟨⟨colZeroElem a, colZeroElem_mem a⟩⟩
          map_add' := fun a b ↦ ToDG.ext <| Subtype.ext <| ext_val
            (fun i j ↦ by
              change (colZeroElem (a + b)).pVal i j =
                (colZeroElem a).pVal i j + (colZeroElem b).pVal i j
              simp only [colZeroElem_pVal]
              split_ifs <;> simp)
            (fun i j ↦ by
              change (colZeroElem (a + b)).qVal i j =
                (colZeroElem a).qVal i j + (colZeroElem b).qVal i j
              simp [colZeroElem_qVal])
          map_smul' := fun r a ↦ ToDG.ext <| Subtype.ext <| ext_val
            (fun i j ↦ by
              change (colZeroElem (r • a)).pVal i j =
                (algebraMap R (LineAlg T d) r * colZeroElem a).pVal i j
              rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_pVal,
                colZeroElem_pVal, colZeroElem_pVal]
              split_ifs <;> simp)
            (fun i j ↦ by
              change (colZeroElem (r • a)).qVal i j =
                (algebraMap R (LineAlg T d) r * colZeroElem a).qVal i j
              rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_qVal]
              simp [colZeroElem_qVal]) }
      map_smul := fun a b ↦ ToDG.ext <| Subtype.ext <| ext_val
        (fun i l ↦ by
          change (colZeroElem (T := T) (d := d) (a * b)).pVal i l =
            (pureHom (T := T) (d := d) (MulOpposite.op b) * colZeroElem (T := T) (d := d) a).pVal i l
          rw [mul_def, mul_pVal, colZeroElem_pVal]
          simp only [pureHom_pVal, pureHom_qVal, colZeroElem_pVal, colZeroElem_qVal, zero_mul,
            mul_zero, map_zero, smul_zero, Finset.sum_const_zero, dite_eq_ite, ite_self, sub_zero,
            add_zero]
          by_cases hl : l = 0
          · subst hl
            simp only [↓reduceIte]
            exact comp_mul_eq_sum (d := d) a b i 0
          · simp [hl])
        (fun i l ↦ by
          change (colZeroElem (T := T) (d := d) (a * b)).qVal i l =
            (pureHom (T := T) (d := d) (MulOpposite.op b) * colZeroElem (T := T) (d := d) a).qVal i l
          rw [mul_def, mul_qVal, colZeroElem_qVal]
          simp [colZeroElem_qVal])
      map_grading := fun n a ha ↦ by
        change (⟨⟨colZeroElem a, colZeroElem_mem a⟩⟩ : ToDG T d (col (T := T) (d := d) 0)) ∈
          ToDG.grading (T := T) (d := d) (M := col (T := T) (d := d) 0) n
        rw [ToDG.mem_grading_iff]
        by_cases h : -(d : ℤ) ≤ n ∧ n ≤ 0
        · rw [dif_pos h]
          apply ToDG.ext; apply Subtype.ext; apply ext_val
          · intro i l
            change (idem (T := T) (d := d) ⟨(-n).toNat, by omega⟩ * colZeroElem a).pVal i l =
              (colZeroElem a).pVal i l
            rw [(idem_mul _ _).1, colZeroElem_pVal, colZeroElem_pVal]
            by_cases hl : l = 0
            · subst hl
              simp only [↓reduceIte, comp_of_mem ha]
              by_cases hi : i = ⟨(-n).toNat, by omega⟩
              · subst hi
                have hni : ((0 : Fin (d + 1)).val : ℤ) - (⟨(-n).toNat, by omega⟩ : Fin (d + 1)).val = n := by
                  change (0 : ℤ) - ((-n).toNat : ℤ) = n; omega
                simp [hni]
              · have hni : ((0 : Fin (d + 1)).val : ℤ) - (i.val : ℤ) ≠ n := fun heq ↦
                  hi (Fin.ext (by change (0 : ℤ) - (i.val : ℤ) = n at heq; simp; omega))
                rw [if_neg hi, if_neg hni]
            · simp [hl]
          · intro i l
            change (idem (T := T) (d := d) ⟨(-n).toNat, by omega⟩ * colZeroElem a).qVal i l =
              (colZeroElem a).qVal i l
            rw [(idem_mul _ _).2]
            simp [colZeroElem_qVal]
        · rw [dif_neg h]
          apply ToDG.ext; apply Subtype.ext; apply ext_val
          · intro i l
            have ha0 : a = 0 := by
              by_cases hpos : 0 < n
              · exact IsSupportedIn.eq_zero_of_pos (d := d) hpos ha
              · exact IsSupportedIn.eq_zero_of_lt (d := d) (by omega) ha
            subst ha0
            change (colZeroElem (T := T) (d := d) 0).pVal i l = 0
            rw [colZeroElem_pVal]
            simp
          · intro i l; rfl
      map_d := LinearMap.ext fun a ↦ ToDG.ext <| Subtype.ext <| ext_val
        (fun i l ↦ by
          change (colZeroElem (T := T) (d := d) (T.d a)).pVal i l =
            (deltaTotal (T := T) (d := d) * colZeroElem (T := T) (d := d) a).pVal i l
          rw [mul_def, mul_pVal, colZeroElem_pVal]
          simp only [deltaTotal_pVal, deltaTotal_qVal, colZeroElem_pVal, colZeroElem_qVal, zero_mul,
            mul_zero, smul_zero, Finset.sum_const_zero, dite_eq_ite, ite_self, sub_zero, zero_add]
          by_cases hl : l = 0
          · subst hl
            simp only [Fin.val_zero, true_and, ↓reduceIte]
            split_ifs with hi
            · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
              · simp only [↓reduceIte, mul_one]
                have h1 := comp_d a (-((i.val : ℤ) + 1))
                have h2 : (-((i.val : ℤ) + 1)) + 1 = -(i.val : ℤ) := by ring
                rw [h2] at h1
                have hR : -((⟨i.val, hi⟩ : Fin d).succ.val : ℤ) = -((i.val : ℤ) + 1) := by
                  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
                change (comp (T.d a) (0 - (i.val : ℤ)) : T.A) =
                  T.d (comp a (0 - ((⟨i.val, hi⟩ : Fin d).succ.val : ℤ)))
                rw [zero_sub, zero_sub, hR, h1]
              · intro k _ hne; simp [hne.symm]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · have hilast : i = Fin.last d := Fin.ext (by have := i.isLt; simp; omega)
              subst hilast
              have h1 := comp_d a (-(d : ℤ) - 1)
              have h2 : -(d : ℤ) - 1 + 1 = -(d : ℤ) := by ring
              rw [h2] at h1
              have h0 : (comp a (-(d : ℤ) - 1) : T.A) = 0 :=
                IsSupportedIn.eq_zero_of_lt (d := d) (n := -(d : ℤ) - 1) (by omega) (comp a _).2
              rw [h0, map_zero] at h1
              change (comp (T.d a) (0 - (d : ℤ)) : T.A) = 0
              rw [zero_sub, h1]
          · have hlv : l.val ≠ 0 := fun h ↦ hl (Fin.ext h)
            simp [hl, hlv])
        (fun i l ↦ by
          change (colZeroElem (T := T) (d := d) (T.d a)).qVal i l =
            (deltaTotal (T := T) (d := d) * colZeroElem (T := T) (d := d) a).qVal i l
          rw [mul_def, mul_qVal, colZeroElem_qVal]
          simp [colZeroElem_pVal, colZeroElem_qVal, Fin.succ_ne_zero]) }
  hom_inv_id := by
    apply DifferentialGradedModule.Hom.ext; ext x
    apply ToDG.ext; apply Subtype.ext; apply ext_val
    · intro i l
      change (colZeroElem (∑ k : Fin (d + 1), x.val.1.pVal k 0)).pVal i l = x.val.1.pVal i l
      rw [colZeroElem_pVal]
      by_cases hl : l = 0
      · subst hl
        simp only [↓reduceIte]
        have hsum : (comp (∑ k : Fin (d + 1), x.val.1.pVal k 0) ((0 : Fin (d + 1)).val - (i.val : ℤ)) : T.A) =
            ∑ k : Fin (d + 1), (comp (x.val.1.pVal k 0) ((0 : Fin (d + 1)).val - (i.val : ℤ)) : T.A) := by
          simp [comp, Submodule.coe_sum]
        rw [hsum, Finset.sum_eq_single i]
        · rw [comp_of_mem (x.val.1.pure i 0).2, if_pos rfl]
        · intro k _ hne
          rw [comp_of_mem (x.val.1.pure k 0).2, if_neg (fun h ↦ hne (Fin.ext (by omega)).symm)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have hx := congrArg (fun z ↦ z.pVal i l) x.val.2
        rw [(mul_idem _ _).1, if_neg hl] at hx
        rw [if_neg hl, hx]
    · intro i l
      change (colZeroElem (∑ k : Fin (d + 1), x.val.1.pVal k 0)).qVal i l = x.val.1.qVal i l
      rw [colZeroElem_qVal]
      have hx := congrArg (fun z ↦ z.qVal i l) x.val.2
      rw [(mul_idem _ _).2, if_neg (Fin.succ_ne_zero l)] at hx
      exact hx
  inv_hom_id := by
    apply DifferentialGradedModule.Hom.ext; ext a
    change (∑ i : Fin (d + 1), (comp a (0 - (i.val : ℤ)) : T.A)) = a
    have h0sub : (∑ i : Fin (d + 1), (comp a (0 - (i.val : ℤ)) : T.A)) =
        ∑ i : Fin (d + 1), (comp a (-(i.val : ℤ)) : T.A) :=
      Finset.sum_congr rfl fun i _ ↦ congrArg (fun n ↦ (comp a n : T.A)) (zero_sub (i.val : ℤ))
    rw [h0sub]
    clear h0sub
    induction a using DirectSum.Decomposition.inductionOn T.grading with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => simp [Finset.sum_add_distrib, h₁, h₂]
    | @homogeneous n y =>
      by_cases h : -(d : ℤ) ≤ n ∧ n ≤ 0
      · let i₀ : Fin (d + 1) := ⟨(-n).toNat, by omega⟩
        rw [Finset.sum_eq_single i₀]
        · have hi₀ : -(i₀.val : ℤ) = n := by simp [i₀]; omega
          rw [comp_of_mem y.2, if_pos hi₀]
        · intro i _ hne
          rw [comp_of_mem y.2, if_neg (fun heq ↦ hne (Fin.ext (by simp [i₀]; omega)))]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have hy0 : (y : T.A) = 0 := by
          by_cases hpos : 0 < n
          · exact IsSupportedIn.eq_zero_of_pos (d := d) hpos y.2
          · exact IsSupportedIn.eq_zero_of_lt (d := d) (by omega) y.2
        simp [hy0]

/-- **Fact 1b**: For every `j : Fin d`, the column `toDG (col j.succ)` has an explicit
contracting homotopy `h` of degree `-1` (`d ∘ h + h ∘ d = id`), so it is acyclic. -/
lemma exists_contracting_homotopy_col_succ [IsSupportedIn T d] (j : Fin d) :
    ∃ h : (toDG (T := T) (d := d) (col j.succ)).M →ₗ[R] (toDG (T := T) (d := d) (col j.succ)).M,
      (∀ n x, x ∈ (toDG (T := T) (d := d) (col j.succ)).grading n →
        h x ∈ (toDG (T := T) (d := d) (col j.succ)).grading (n - 1)) ∧
      (∀ x, (toDG (T := T) (d := d) (col j.succ)).d (h x) +
        h ((toDG (T := T) (d := d) (col j.succ)).d x) = x) := by
  let hfun : LineAlg T d → LineAlg T d := fun x ↦
    { pure := fun i l ↦
        if hli : l = j.succ ∧ 0 < i.val then
          ⟨x.qVal ⟨i.val - 1, by omega⟩ j, by
            have hx := (x.diff ⟨i.val - 1, by omega⟩ j).2
            convert hx using 2; simp [hli.1]; omega⟩
        else 0
      diff := fun _ _ ↦ 0 }
  have hmem : ∀ x, hfun x * idem j.succ = hfun x := by
    intro x
    apply ext_val
    · intro i l
      rw [(mul_idem _ _).1]
      by_cases hl : l = j.succ
      · subst hl; simp
      · simp [hfun, pVal, hl]
    · intro i l
      rw [(mul_idem _ _).2]
      simp [hfun, qVal]
  let h : (toDG (T := T) (d := d) (col j.succ)).M →ₗ[R] (toDG (T := T) (d := d) (col j.succ)).M :=
    { toFun := fun x ↦ ⟨⟨hfun x.val.1, hmem x.val.1⟩⟩
      map_add' := fun x y ↦ ToDG.ext <| Subtype.ext <| ext_val
        (fun i l ↦ by
          simp only [ToDG.add_val, Submodule.coe_add, add_pVal, add_qVal, hfun, pVal]
          split_ifs <;> simp)
        (fun i l ↦ by
          simp only [ToDG.add_val, Submodule.coe_add, add_qVal, hfun, qVal, ZeroMemClass.coe_zero,
            add_zero])
      map_smul' := fun r x ↦ ToDG.ext <| Subtype.ext <| ext_val
        (fun i l ↦ by
          change (hfun (algebraMap R (LineAlg T d) r * x.val.1)).pVal i l =
            (algebraMap R (LineAlg T d) r * hfun x.val.1).pVal i l
          rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
            smul_pVal]
          simp only [hfun, pVal, smul_qVal]
          split_ifs <;> simp)
        (fun i l ↦ by
          change (0 : T.A) = (algebraMap R (LineAlg T d) r * hfun x.val.1).qVal i l
          rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_qVal]
          simp [hfun, qVal]) }
  refine ⟨h, ?_, ?_⟩
  · intro n x hx
    change x ∈ ToDG.grading (T := T) (d := d) (M := col (T := T) (d := d) j.succ) n at hx
    change h x ∈ ToDG.grading (T := T) (d := d) (M := col (T := T) (d := d) j.succ) (n - 1)
    rw [ToDG.mem_grading_iff] at hx ⊢
    by_cases hn : -(d : ℤ) ≤ n ∧ n ≤ 0
    · rw [dif_pos hn] at hx
      by_cases h1 : -(d : ℤ) ≤ n - 1 ∧ n - 1 ≤ 0
      · rw [dif_pos h1]
        apply ToDG.ext; apply Subtype.ext
        apply ext_val
        · intro i l
          change (idem (T := T) (d := d) ⟨(-(n - 1)).toNat, by omega⟩ * hfun x.val.1).pVal i l =
            (hfun x.val.1).pVal i l
          rw [(idem_mul _ _).1]
          have hx' : ∀ i' l', x.val.1.qVal i' l' =
              if i'.castSucc = ⟨(-n).toNat, by omega⟩ then x.val.1.qVal i' l' else 0 := by
            intro i' l'
            have := congrArg (fun z ↦ z.val.1.qVal i' l') hx
            change (idem ⟨(-n).toNat, by omega⟩ * x.val.1).qVal i' l' = x.val.1.qVal i' l' at this
            rw [(idem_mul _ _).2] at this
            exact this.symm
          by_cases hi : i = ⟨(-(n - 1)).toNat, by omega⟩
          · rw [if_pos hi, hi]
          · rw [if_neg hi]
            have hval : (hfun x.val.1).pVal i l =
                if hli : l = j.succ ∧ 0 < i.val then x.val.1.qVal ⟨i.val - 1, by omega⟩ j else 0 := by
              simp only [hfun, pVal]; split_ifs <;> rfl
            rw [hval]
            split_ifs with hli
            · rw [hx' ⟨i.val - 1, by omega⟩ j]
              have hpos : 0 < i.val := hli.2
              have hne : (⟨i.val - 1, by omega⟩ : Fin d).castSucc ≠ ⟨(-n).toNat, by omega⟩ := by
                intro heq
                apply hi
                apply Fin.ext
                have hval := congrArg Fin.val heq
                simp only [Fin.val_castSucc] at hval
                have hn1 : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
                have hn2 : ((-(n - 1)).toNat : ℤ) = -(n - 1) := Int.toNat_of_nonneg (by omega)
                change i.val = (-(n - 1)).toNat
                omega
              rw [if_neg hne]
            · rfl
        · intro i l
          change (idem (T := T) (d := d) ⟨(-(n - 1)).toNat, by omega⟩ * hfun x.val.1).qVal i l =
            (hfun x.val.1).qVal i l
          rw [(idem_mul _ _).2]
          simp [hfun, qVal]
      · rw [dif_neg h1]
        apply ToDG.ext; apply Subtype.ext; apply ext_val
        · intro i l
          have hnd : n = -(d : ℤ) := by omega
          subst hnd
          have hx' : ∀ i' l', x.val.1.qVal i' l' = 0 := by
            intro i' l'
            have := congrArg (fun z ↦ z.val.1.qVal i' l') hx
            change (idem ⟨(-(-(d : ℤ))).toNat, by omega⟩ * x.val.1).qVal i' l' =
              x.val.1.qVal i' l' at this
            rw [(idem_mul _ _).2] at this
            have hne : i'.castSucc ≠ ⟨(-(-(d : ℤ))).toNat, by omega⟩ := by
              intro heq
              have hval := congrArg Fin.val heq
              have := i'.isLt
              simp only [Fin.val_castSucc] at hval
              omega
            rw [if_neg hne] at this
            exact this.symm
          simp only [h, LinearMap.coe_mk, AddHom.coe_mk, hfun, pVal, zero_pVal]
          split_ifs with hli
          · exact hx' ⟨i.val - 1, by omega⟩ j
          · rfl
        · intro i l; simp [h, hfun, qVal]
    · rw [dif_neg hn] at hx
      subst hx
      split_ifs
      · apply ToDG.ext; apply Subtype.ext; apply ext_val
        · intro i l
          change (idem (T := T) (d := d) _ * hfun 0).pVal i l = (hfun 0).pVal i l
          rw [(idem_mul _ _).1]
          have h0 : ∀ a b, (hfun 0).pVal a b = 0 := fun a b ↦ by
            simp only [hfun, pVal]; split_ifs <;> rfl
          rw [h0, h0, ite_self]
        · intro i l
          change (idem (T := T) (d := d) _ * hfun 0).qVal i l = (hfun 0).qVal i l
          rw [(idem_mul _ _).2]
          simp [hfun, qVal]
      · apply ToDG.ext; apply Subtype.ext; apply ext_val
        · intro i l
          change (hfun 0).pVal i l = 0
          simp only [hfun, pVal]; split_ifs <;> rfl
        · intro i l; simp [h, hfun, qVal]
  · intro x
    have hxp : ∀ i l, x.val.1.pVal i l = if l = j.succ then x.val.1.pVal i j.succ else 0 := by
      intro i l
      have := congrArg (fun z ↦ z.pVal i l) x.val.2
      rw [(mul_idem _ _).1] at this
      exact this.symm
    have hxq : ∀ i l, x.val.1.qVal i l = if l = j then x.val.1.qVal i j else 0 := by
      intro i l
      have := congrArg (fun z ↦ z.qVal i l) x.val.2
      rw [(mul_idem _ _).2] at this
      by_cases hl : l = j
      · subst hl; simp
      · have hne : l.succ ≠ j.succ := fun h ↦ hl (Fin.succ_inj.mp h)
        rw [if_neg hne] at this
        rw [if_neg hl, ← this]
    have hdx_q : ∀ i l, (deltaTotal * x.val.1).qVal i l =
        if l = j then x.val.1.pVal i.succ j.succ else 0 := by
      intro i l
      rw [mul_def, mul_qVal]
      simp only [deltaTotal_pVal, deltaTotal_qVal, mul_zero, Finset.sum_const_zero, add_zero]
      have h3 : (∑ k : Fin d, if hk : 0 < k.val then
            sgn k.val • (x.val.1.qVal k l * T.d (if i = ⟨k.val - 1, by omega⟩ then 1 else 0))
          else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          split_ifs <;> simp [d_one]
      rw [h3, sub_zero, Finset.sum_eq_single i]
      · simp only [↓reduceIte, mul_one, hxp i.succ l.succ, Fin.succ_inj]
      · intro k _ hne; simp [hne.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    apply ToDG.ext; apply Subtype.ext; apply ext_val
    · intro i l
      change (deltaTotal * hfun x.val.1).pVal i l + (hfun (deltaTotal * x.val.1)).pVal i l =
        x.val.1.pVal i l
      have hd1 : (deltaTotal * hfun x.val.1).pVal i l = 0 := by
        rw [mul_def, mul_pVal]
        simp only [deltaTotal_pVal, deltaTotal_qVal, hfun, pVal, qVal, ZeroMemClass.coe_zero,
          zero_mul, mul_zero, smul_zero, Finset.sum_const_zero, dite_eq_ite, ite_self, sub_zero,
          zero_add]
        split_ifs with hli
        · exact Finset.sum_eq_zero fun k _ ↦ by
            have : (0 : Fin (d + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
            simp [this]
        · rfl
      rw [hd1, zero_add]
      have hh : (hfun (deltaTotal * x.val.1)).pVal i l =
          if hli : l = j.succ ∧ 0 < i.val then
            (deltaTotal * x.val.1).qVal ⟨i.val - 1, by omega⟩ j else 0 := by
        simp only [hfun, pVal]
        split_ifs <;> rfl
      rw [hh]
      split_ifs with hli
      · rw [hdx_q ⟨i.val - 1, by omega⟩ j, if_pos rfl, hxp i l, if_pos hli.1]
        congr 1
        have hpos : 0 < i.val := hli.2
        exact Fin.ext (by change (i.val - 1) + 1 = i.val; omega)
      · rw [hxp i l]
        by_cases hl : l = j.succ
        · subst hl
          have hnotpos : ¬ 0 < i.val := fun hp ↦ hli ⟨rfl, hp⟩
          have hi0 : i = 0 := Fin.ext (by change i.val = 0; omega)
          subst hi0
          simp [pVal_zero_succ_eq_zero]
        · simp [hl]
    · intro i l
      change (deltaTotal * hfun x.val.1).qVal i l + (hfun (deltaTotal * x.val.1)).qVal i l =
        x.val.1.qVal i l
      have h2 : (hfun (deltaTotal * x.val.1)).qVal i l = 0 := rfl
      rw [h2, add_zero, mul_def, mul_qVal]
      simp only [deltaTotal_pVal, deltaTotal_qVal, hfun, pVal, qVal, ZeroMemClass.coe_zero,
        zero_mul, mul_zero, map_zero, smul_zero, Finset.sum_const_zero, dite_eq_ite, ite_self,
        add_zero, sub_zero]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, mul_one, Fin.val_succ, Nat.succ_pos, and_true, Fin.succ_inj]
        by_cases hl : l = j
        · subst hl
          rw [dif_pos rfl]
          change x.val.1.qVal ⟨i.val + 1 - 1, by omega⟩ l = x.val.1.qVal i l
          rfl
        · rw [dif_neg hl]
          have := hxq i l
          rw [if_neg hl] at this
          exact this.symm
      · intro k _ hne; simp [hne.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm

end Columns

end LineAlg

end IntegralARC.Line
