module

public import StacksFrontier.Algebra.DGA.Abelian.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The finite-line ordinary algebra `Γ(T, d)` of Claim 115

For a nonpositive differential graded `R`-algebra `T` supported in cohomological degrees `[-d, 0]`,
`LineAlg T d` is the ordinary `R`-algebra whose left modules are precisely right DG `T`-modules
supported in degrees `[-d, 0]`.

We index the `d + 1` layers by `i : Fin (d + 1)` with cohomological degree `-(i.val : ℤ)` (`0` is
the top layer, `Fin.last d` is the bottom layer `-d`). An element consists of:
* `pure i j ∈ T^{(j : ℤ) - (i : ℤ)}` (`i, j : Fin (d + 1)`), representing right multiplication `R_a : X^j → X^i`,
* `diff i j ∈ T^{(j : ℤ) - (i : ℤ)}` (`i, j : Fin d`), representing `δ ∘ R_b : X^{j+1} → X^{i+1} → X^i`.

Because the carrier is a finite product of graded pieces of `T`, `LineAlg T d` is automatically
finitely generated and free over `R` whenever `T` is, with no quotient-ideal presentation needed. -/

@[expose] public noncomputable section

namespace IntegralARC.Line

open scoped BigOperators

universe u

variable {R : Type u} [CommRing R]

/-- A DG `R`-algebra `T` is supported in cohomological degrees `[-d, 0]` if all graded pieces
outside `[-d, 0]` vanish. -/
class IsSupportedIn (T : DifferentialGradedAlgebra.{u, u} R) (d : ℕ) : Prop where
  grading_eq_bot : ∀ n : ℤ, (n < -(d : ℤ) ∨ 0 < n) → T.grading n = ⊥

lemma IsSupportedIn.eq_zero_of_pos {T : DifferentialGradedAlgebra.{u, u} R} {d : ℕ}
    [h : IsSupportedIn T d] {n : ℤ} (hn : 0 < n) {x : T.A} (hx : x ∈ T.grading n) : x = 0 := by
  have hbot : T.grading n = ⊥ := h.grading_eq_bot n (Or.inr hn)
  rw [hbot] at hx
  exact hx

lemma IsSupportedIn.eq_zero_of_lt {T : DifferentialGradedAlgebra.{u, u} R} {d : ℕ}
    [h : IsSupportedIn T d] {n : ℤ} (hn : n < -(d : ℤ)) {x : T.A} (hx : x ∈ T.grading n) :
    x = 0 := by
  have hbot : T.grading n = ⊥ := h.grading_eq_bot n (Or.inl hn)
  rw [hbot] at hx
  exact hx

/-- The sign `(-1)^(k + 1)` appearing in the Leibniz relation `R_a ∘ δ = δ ∘ R_a - sgn k • R_{∂a}`
on layer `k + 1` (cohomological degree `-(k + 1)`). -/
abbrev sgn (k : ℕ) : ℤ := (-(k + 1 : ℤ)).negOnePow

lemma int_negOnePow_nat (n : ℕ) : ((n : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Int.negOnePow_succ, Units.val_neg, ih, pow_succ]
    ring

lemma int_negOnePow_neg_eq (n : ℤ) : ((-n).negOnePow : ℤ) = (n.negOnePow : ℤ) := by
  simp [Int.negOnePow_neg]

lemma sgn_eq_neg_pow (k : ℕ) : sgn k = (-1 : ℤ) ^ (k + 1) := by
  unfold sgn
  have h : -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, int_negOnePow_neg_eq, int_negOnePow_nat]

lemma sgn_succ (k : ℕ) : sgn (k + 1) = -sgn k := by
  rw [sgn_eq_neg_pow, sgn_eq_neg_pow, pow_succ]
  ring

lemma sgn_zero : sgn 0 = -1 := by
  rw [sgn_eq_neg_pow]; norm_num

lemma int_negOnePow_sub (a b : ℕ) : (((a : ℤ) - (b : ℤ)).negOnePow : ℤ) = (-1 : ℤ) ^ (a + b) := by
  rw [Int.negOnePow_sub, Units.val_mul, int_negOnePow_nat, int_negOnePow_nat, pow_add]

lemma sgn_mul_negOnePow_sub (r k : ℕ) :
    sgn r * (((r : ℤ) - (k : ℤ)).negOnePow : ℤ) = sgn k := by
  rw [sgn_eq_neg_pow, sgn_eq_neg_pow, int_negOnePow_sub, ← pow_add]
  have h : (r + 1) + (r + k) = 2 * r + (k + 1) := by omega
  rw [h, pow_add, pow_mul]
  norm_num

lemma sgn_mul_negOnePow_sub_one (r k : ℕ) :
    sgn r * (((r : ℤ) - (k : ℤ) - 1).negOnePow : ℤ) = -sgn k := by
  have h1 : (r : ℤ) - (k : ℤ) - 1 = (r : ℤ) - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h1, sgn_mul_negOnePow_sub, sgn_succ]

lemma negOnePow_neg_succ (k : ℕ) : ((-(k : ℤ) - 1).negOnePow : ℤ) = sgn k := by
  have h : -(k : ℤ) - 1 = -((k : ℤ) + 1) := by ring
  rw [h]

/-- Product of two homogeneous elements of `T` in the target grading. -/
def grMul {T : DifferentialGradedAlgebra.{u, u} R} {m n p : ℤ} (h : m + n = p)
    (x : T.grading m) (y : T.grading n) : T.grading p :=
  ⟨x.1 * y.1, h ▸ SetLike.mul_mem_graded x.2 y.2⟩

@[simp] lemma grMul_val {T : DifferentialGradedAlgebra.{u, u} R} {m n p : ℤ} (h : m + n = p)
    (x : T.grading m) (y : T.grading n) : (grMul h x y).1 = x.1 * y.1 := rfl

/-- Differential of a homogeneous element of `T` in the target grading. -/
def grD {T : DifferentialGradedAlgebra.{u, u} R} {m n : ℤ} (h : m + 1 = n)
    (x : T.grading m) : T.grading n :=
  ⟨T.d x.1, h ▸ T.d_mem m x.1 x.2⟩

@[simp] lemma grD_val {T : DifferentialGradedAlgebra.{u, u} R} {m n : ℤ} (h : m + 1 = n)
    (x : T.grading m) : (grD h x).1 = T.d x.1 := rfl

/-- The finite-line ordinary `R`-algebra `Γ(T, d)`. -/
@[ext]
structure LineAlg (T : DifferentialGradedAlgebra.{u, u} R) (d : ℕ) where
  pure : ∀ i j : Fin (d + 1), T.grading ((j.val : ℤ) - (i.val : ℤ))
  diff : ∀ i j : Fin d, T.grading ((j.val : ℤ) - (i.val : ℤ))

namespace LineAlg

variable {T : DifferentialGradedAlgebra.{u, u} R} {d : ℕ}

/-- Equivalence to the product of the two finite Pi-types of graded pieces. -/
def toProdEquiv :
    LineAlg T d ≃
      ((∀ i j : Fin (d + 1), T.grading ((j.val : ℤ) - (i.val : ℤ))) ×
       (∀ i j : Fin d, T.grading ((j.val : ℤ) - (i.val : ℤ)))) where
  toFun x := (x.pure, x.diff)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (LineAlg T d) where
  add x y := ⟨fun i j ↦ x.pure i j + y.pure i j, fun i j ↦ x.diff i j + y.diff i j⟩
  zero := ⟨fun _ _ ↦ 0, fun _ _ ↦ 0⟩
  neg x := ⟨fun i j ↦ -x.pure i j, fun i j ↦ -x.diff i j⟩
  sub x y := ⟨fun i j ↦ x.pure i j - y.pure i j, fun i j ↦ x.diff i j - y.diff i j⟩
  nsmul n x := ⟨fun i j ↦ n • x.pure i j, fun i j ↦ n • x.diff i j⟩
  zsmul n x := ⟨fun i j ↦ n • x.pure i j, fun i j ↦ n • x.diff i j⟩
  add_assoc _ _ _ := LineAlg.ext (funext fun _ ↦ funext fun _ ↦ add_assoc _ _ _)
    (funext fun _ ↦ funext fun _ ↦ add_assoc _ _ _)
  zero_add _ := LineAlg.ext (funext fun _ ↦ funext fun _ ↦ zero_add _)
    (funext fun _ ↦ funext fun _ ↦ zero_add _)
  add_zero _ := LineAlg.ext (funext fun _ ↦ funext fun _ ↦ add_zero _)
    (funext fun _ ↦ funext fun _ ↦ add_zero _)
  nsmul_zero _ := LineAlg.ext (funext fun _ ↦ funext fun _ ↦ zero_nsmul _)
    (funext fun _ ↦ funext fun _ ↦ zero_nsmul _)
  nsmul_succ _ _ := LineAlg.ext (funext fun _ ↦ funext fun _ ↦ succ_nsmul _ _)
    (funext fun _ ↦ funext fun _ ↦ succ_nsmul _ _)
  zsmul_zero' _ := LineAlg.ext (funext fun _ ↦ funext fun _ ↦ zero_zsmul _)
    (funext fun _ ↦ funext fun _ ↦ zero_zsmul _)
  zsmul_succ' _ _ := LineAlg.ext (funext fun _ ↦ funext fun _ ↦ SubNegMonoid.zsmul_succ' _ _)
    (funext fun _ ↦ funext fun _ ↦ SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := LineAlg.ext (funext fun _ ↦ funext fun _ ↦ SubNegMonoid.zsmul_neg' _ _)
    (funext fun _ ↦ funext fun _ ↦ SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := LineAlg.ext (funext fun _ ↦ funext fun _ ↦ neg_add_cancel _)
    (funext fun _ ↦ funext fun _ ↦ neg_add_cancel _)
  add_comm _ _ := LineAlg.ext (funext fun _ ↦ funext fun _ ↦ add_comm _ _)
    (funext fun _ ↦ funext fun _ ↦ add_comm _ _)
  sub_eq_add_neg _ _ := LineAlg.ext (funext fun _ ↦ funext fun _ ↦ sub_eq_add_neg _ _)
    (funext fun _ ↦ funext fun _ ↦ sub_eq_add_neg _ _)

@[simp] lemma zero_pure (i j : Fin (d + 1)) : (0 : LineAlg T d).pure i j = 0 := rfl
@[simp] lemma zero_diff (i j : Fin d) : (0 : LineAlg T d).diff i j = 0 := rfl
@[simp] lemma add_pure (x y : LineAlg T d) (i j : Fin (d + 1)) :
    (x + y).pure i j = x.pure i j + y.pure i j := rfl
@[simp] lemma add_diff (x y : LineAlg T d) (i j : Fin d) :
    (x + y).diff i j = x.diff i j + y.diff i j := rfl
@[simp] lemma neg_pure (x : LineAlg T d) (i j : Fin (d + 1)) :
    (-x).pure i j = -x.pure i j := rfl
@[simp] lemma neg_diff (x : LineAlg T d) (i j : Fin d) :
    (-x).diff i j = -x.diff i j := rfl

instance : Module R (LineAlg T d) where
  smul r x := ⟨fun i j ↦ r • x.pure i j, fun i j ↦ r • x.diff i j⟩
  one_smul _ := LineAlg.ext (funext fun _ ↦ funext fun _ ↦ one_smul R _)
    (funext fun _ ↦ funext fun _ ↦ one_smul R _)
  mul_smul r s _ := LineAlg.ext (funext fun _ ↦ funext fun _ ↦ mul_smul r s _)
    (funext fun _ ↦ funext fun _ ↦ mul_smul r s _)
  smul_zero r := LineAlg.ext (funext fun _ ↦ funext fun _ ↦ smul_zero r)
    (funext fun _ ↦ funext fun _ ↦ smul_zero r)
  smul_add r _ _ := LineAlg.ext (funext fun _ ↦ funext fun _ ↦ smul_add r _ _)
    (funext fun _ ↦ funext fun _ ↦ smul_add r _ _)
  add_smul r s _ := LineAlg.ext (funext fun _ ↦ funext fun _ ↦ add_smul r s _)
    (funext fun _ ↦ funext fun _ ↦ add_smul r s _)
  zero_smul _ := LineAlg.ext (funext fun _ ↦ funext fun _ ↦ zero_smul R _)
    (funext fun _ ↦ funext fun _ ↦ zero_smul R _)

@[simp] lemma smul_pure (r : R) (x : LineAlg T d) (i j : Fin (d + 1)) :
    (r • x).pure i j = r • x.pure i j := rfl
@[simp] lemma smul_diff (r : R) (x : LineAlg T d) (i j : Fin d) :
    (r • x).diff i j = r • x.diff i j := rfl

/-- `R`-linear equivalence to the product of the graded pieces. -/
def toProdLinearEquiv :
    LineAlg T d ≃ₗ[R]
      ((∀ i j : Fin (d + 1), T.grading ((j.val : ℤ) - (i.val : ℤ))) ×
       (∀ i j : Fin d, T.grading ((j.val : ℤ) - (i.val : ℤ)))) where
  toFun x := (x.pure, x.diff)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [∀ n : ℤ, Module.Free R (T.grading n)] : Module.Free R (LineAlg T d) :=
  Module.Free.of_equiv toProdLinearEquiv.symm

instance [∀ n : ℤ, Module.Finite R (T.grading n)] : Module.Finite R (LineAlg T d) := by
  classical
  have h1 : Module.Finite R (∀ i j : Fin (d + 1), T.grading ((j.val : ℤ) - (i.val : ℤ))) :=
    have _ : ∀ i : Fin (d + 1), Module.Finite R (∀ j : Fin (d + 1), T.grading ((j.val : ℤ) - (i.val : ℤ))) :=
      fun _ ↦ Module.Finite.pi
    Module.Finite.pi
  have h2 : Module.Finite R (∀ i j : Fin d, T.grading ((j.val : ℤ) - (i.val : ℤ))) :=
    have _ : ∀ i : Fin d, Module.Finite R (∀ j : Fin d, T.grading ((j.val : ℤ) - (i.val : ℤ))) :=
      fun _ ↦ Module.Finite.pi
    Module.Finite.pi
  obtain ⟨s₁, hs₁⟩ := h1.fg_top
  obtain ⟨s₂, hs₂⟩ := h2.fg_top
  let S : Finset (LineAlg T d) :=
    s₁.image (fun p ↦ (⟨p, 0⟩ : LineAlg T d)) ∪ s₂.image (fun q ↦ (⟨0, q⟩ : LineAlg T d))
  refine Module.Finite.of_fg_top ⟨S, ?_⟩
  rw [eq_top_iff]
  rintro ⟨p, q⟩ _
  have hp : p ∈ Submodule.span R (s₁ : Set _) := hs₁ ▸ trivial
  have hq : q ∈ Submodule.span R (s₂ : Set _) := hs₂ ▸ trivial
  let inl : (∀ i j : Fin (d + 1), T.grading ((j.val : ℤ) - (i.val : ℤ))) →ₗ[R] LineAlg T d :=
    { toFun := fun p ↦ ⟨p, 0⟩, map_add' := fun _ _ ↦ by ext i j <;> simp, map_smul' := fun _ _ ↦ by ext i j <;> simp }
  let inr : (∀ i j : Fin d, T.grading ((j.val : ℤ) - (i.val : ℤ))) →ₗ[R] LineAlg T d :=
    { toFun := fun q ↦ ⟨0, q⟩, map_add' := fun _ _ ↦ by ext i j <;> simp, map_smul' := fun _ _ ↦ by ext i j <;> simp }
  have hp' : inl p ∈ Submodule.span R (S : Set _) := by
    have hle : Submodule.span R (s₁ : Set _) ≤ Submodule.comap inl (Submodule.span R (S : Set _)) := by
      rw [Submodule.span_le]
      intro x hx
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))
    exact hle hp
  have hq' : inr q ∈ Submodule.span R (S : Set _) := by
    have hle : Submodule.span R (s₂ : Set _) ≤ Submodule.comap inr (Submodule.span R (S : Set _)) := by
      rw [Submodule.span_le]
      intro x hx
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
    exact hle hq
  have hdecomp : (⟨p, q⟩ : LineAlg T d) = inl p + inr q := by ext i j <;> simp [inl, inr]
  rw [hdecomp]
  exact Submodule.add_mem _ hp' hq'

/-- Underlying element of `T.A` at pure coordinate `(i, j)`. -/
abbrev pVal (x : LineAlg T d) (i j : Fin (d + 1)) : T.A := (x.pure i j).1

/-- Underlying element of `T.A` at diff coordinate `(i, j)`. -/
abbrev qVal (x : LineAlg T d) (i j : Fin d) : T.A := (x.diff i j).1

@[simp] lemma zero_pVal (i j : Fin (d + 1)) : (0 : LineAlg T d).pVal i j = 0 := rfl
@[simp] lemma zero_qVal (i j : Fin d) : (0 : LineAlg T d).qVal i j = 0 := rfl
@[simp] lemma add_pVal (x y : LineAlg T d) (i j : Fin (d + 1)) :
    (x + y).pVal i j = x.pVal i j + y.pVal i j := rfl
@[simp] lemma add_qVal (x y : LineAlg T d) (i j : Fin d) :
    (x + y).qVal i j = x.qVal i j + y.qVal i j := rfl
@[simp] lemma smul_pVal (r : R) (x : LineAlg T d) (i j : Fin (d + 1)) :
    (r • x).pVal i j = r • x.pVal i j := rfl
@[simp] lemma smul_qVal (r : R) (x : LineAlg T d) (i j : Fin d) :
    (r • x).qVal i j = r • x.qVal i j := rfl

lemma ext_val {x y : LineAlg T d}
    (hp : ∀ i j, x.pVal i j = y.pVal i j) (hq : ∀ i j, x.qVal i j = y.qVal i j) : x = y := by
  ext i j
  · exact hp i j
  · exact hq i j

/-- The `pure` component of the product `x * y` in `LineAlg T d`. -/
def mulPure (x y : LineAlg T d) (i l : Fin (d + 1)) : T.grading ((l.val : ℤ) - (i.val : ℤ)) :=
  let term1 : T.grading ((l.val : ℤ) - (i.val : ℤ)) :=
    ∑ k : Fin (d + 1), grMul (by ring) (y.pure k l) (x.pure i k)
  let term2 : T.grading ((l.val : ℤ) - (i.val : ℤ)) :=
    if hl : 0 < l.val then
      -(∑ k : Fin d, sgn k.val •
          grMul (by simp only [Fin.val_castSucc]; omega)
            (y.diff k ⟨l.val - 1, by omega⟩) (grD rfl (x.pure i k.castSucc)))
    else 0
  let term3 : T.grading ((l.val : ℤ) - (i.val : ℤ)) :=
    if hli : l.val = 0 ∧ i.val < d then
      ∑ k : Fin d,
        grD (by simp only [hli.1]; omega)
          (grMul (m := -((k.val : ℤ) + 1)) (n := (k.val : ℤ) - (i.val : ℤ))
            (p := -((i.val : ℤ) + 1)) (by ring)
            ⟨(y.pure k.succ 0).1, by
              have hy := (y.pure k.succ 0).2
              convert hy using 1; simp⟩
            (x.diff ⟨i.val, hli.2⟩ k))
    else 0
  term1 + term2 + term3

/-- The `diff` component of the product `x * y` in `LineAlg T d`. -/
def mulDiff (x y : LineAlg T d) (i l : Fin d) : T.grading ((l.val : ℤ) - (i.val : ℤ)) :=
  let term1 : T.grading ((l.val : ℤ) - (i.val : ℤ)) :=
    ∑ k : Fin d, grMul (by simp only [Fin.val_succ]; omega) (y.pure k.succ l.succ) (x.diff i k)
  let term2 : T.grading ((l.val : ℤ) - (i.val : ℤ)) :=
    ∑ k : Fin d, grMul (by simp only [Fin.val_castSucc]; omega) (y.diff k l) (x.pure i.castSucc k.castSucc)
  let term3 : T.grading ((l.val : ℤ) - (i.val : ℤ)) :=
    -(∑ k : Fin d,
      if hk : 0 < k.val then
        sgn k.val • grMul (by dsimp; omega) (y.diff k l) (grD rfl (x.diff i ⟨k.val - 1, by omega⟩))
      else 0)
  term1 + term2 + term3

/-- Multiplication in `LineAlg T d`. -/
def mul (x y : LineAlg T d) : LineAlg T d :=
  ⟨mulPure x y, mulDiff x y⟩

/-- Multiplicative identity in `LineAlg T d`. -/
def one : LineAlg T d where
  pure i j := if h : i = j then ⟨1, by subst h; simp [SetLike.one_mem_graded T.grading]⟩ else 0
  diff _ _ := 0

lemma mul_pVal (x y : LineAlg T d) (i l : Fin (d + 1)) :
    (mul x y).pVal i l =
      (∑ k : Fin (d + 1), y.pVal k l * x.pVal i k)
      - (if hl : 0 < l.val then
          ∑ k : Fin d, sgn k.val • (y.qVal k ⟨l.val - 1, by omega⟩ * T.d (x.pVal i k.castSucc))
        else 0)
      + (if hli : l.val = 0 ∧ i.val < d then
          ∑ k : Fin d, T.d (y.pVal k.succ 0 * x.qVal ⟨i.val, hli.2⟩ k)
        else 0) := by
  simp only [mul, pVal, mulPure, Submodule.coe_add, Submodule.coe_sum, grMul_val,
    sub_eq_add_neg]
  congr 1
  congr 1
  · split_ifs with hl
    · simp [grMul_val, grD_val]
    · simp
  · split_ifs with hli
    · simp only [Submodule.coe_sum, grD_val, grMul_val]
    · simp

lemma mul_pVal_succ (x y : LineAlg T d) (i : Fin (d + 1)) (l : Fin d) :
    (mul x y).pVal i l.succ =
      (∑ k : Fin (d + 1), y.pVal k l.succ * x.pVal i k)
      - (∑ k : Fin d, sgn k.val • (y.qVal k l * T.d (x.pVal i k.castSucc))) := by
  rw [mul_pVal]
  simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, add_zero]

lemma mul_pVal_zero_castSucc (x y : LineAlg T d) (i : Fin d) :
    (mul x y).pVal i.castSucc 0 =
      (∑ k : Fin (d + 1), y.pVal k 0 * x.pVal i.castSucc k)
      + (∑ k : Fin d, T.d (y.pVal k.succ 0 * x.qVal i k)) := by
  rw [mul_pVal]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, sub_zero, Fin.val_castSucc, i.isLt,
    and_self, Fin.eta]

lemma mul_pVal_zero_last (x y : LineAlg T d) :
    (mul x y).pVal (Fin.last d) 0 =
      ∑ k : Fin (d + 1), y.pVal k 0 * x.pVal (Fin.last d) k := by
  rw [mul_pVal]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, sub_zero, Fin.val_last, and_false,
    add_zero]

lemma mul_qVal (x y : LineAlg T d) (i l : Fin d) :
    (mul x y).qVal i l =
      (∑ k : Fin d, y.pVal k.succ l.succ * x.qVal i k)
      + (∑ k : Fin d, y.qVal k l * x.pVal i.castSucc k.castSucc)
      - (∑ k : Fin d, if hk : 0 < k.val then
          sgn k.val • (y.qVal k l * T.d (x.qVal i ⟨k.val - 1, by omega⟩))
        else 0) := by
  simp only [mul, qVal, mulDiff, Submodule.coe_add, Submodule.coe_neg, Submodule.coe_sum,
    grMul_val, sub_eq_add_neg]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · simp [grMul_val, grD_val]
  · simp

lemma one_pVal (i j : Fin (d + 1)) :
    (one : LineAlg T d).pVal i j = if i = j then 1 else 0 := by
  simp only [one, pVal]
  split_ifs <;> rfl

lemma one_qVal (i j : Fin d) : (one : LineAlg T d).qVal i j = 0 := rfl

lemma d_one : T.d 1 = 0 := by
  have h := T.leibniz 0 0 1 1 (SetLike.one_mem_graded T.grading) (SetLike.one_mem_graded T.grading)
  simp only [mul_one, one_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
  have h0 : T.d 1 - T.d 1 = T.d 1 + T.d 1 - T.d 1 := congrArg (· - T.d 1) h
  simpa using h0.symm

lemma d_d (a : T.A) : T.d (T.d a) = 0 :=
  congrArg (fun f : T.A →ₗ[R] T.A ↦ f a) T.d_comp_d

lemma one_mul_eq (y : LineAlg T d) : mul one y = y := by
  apply ext_val
  · intro i l
    rw [mul_pVal]
    have h1 : (∑ k : Fin (d + 1), y.pVal k l * (one : LineAlg T d).pVal i k) = y.pVal i l := by
      rw [Finset.sum_eq_single i]
      · simp [one_pVal]
      · intro k _ hki; simp [one_pVal, hki.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 : (if hl : 0 < l.val then
        ∑ k : Fin d, sgn k.val • (y.qVal k ⟨l.val - 1, by omega⟩ * T.d ((one : LineAlg T d).pVal i k.castSucc))
        else 0) = 0 := by
      split_ifs with hl
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [one_pVal]
        split_ifs <;> simp [d_one]
      · rfl
    have h3 : (if hli : l.val = 0 ∧ i.val < d then
        ∑ k : Fin d, T.d (y.pVal k.succ 0 * (one : LineAlg T d).qVal ⟨i.val, hli.2⟩ k)
        else 0) = 0 := by
      split_ifs <;> simp [one_qVal]
    rw [h1, h2, h3, sub_zero, add_zero]
  · intro i l
    rw [mul_qVal]
    have h1 : (∑ k : Fin d, y.pVal k.succ l.succ * (one : LineAlg T d).qVal i k) = 0 := by
      simp [one_qVal]
    have h2 : (∑ k : Fin d, y.qVal k l * (one : LineAlg T d).pVal i.castSucc k.castSucc) = y.qVal i l := by
      rw [Finset.sum_eq_single i]
      · simp [one_pVal]
      · intro k _ hki
        have hne : i.castSucc ≠ k.castSucc := fun h ↦ hki (Fin.castSucc_injective d h).symm
        simp [one_pVal, hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h3 : (∑ k : Fin d, if hk : 0 < k.val then
        sgn k.val • (y.qVal k l * T.d ((one : LineAlg T d).qVal i ⟨k.val - 1, by omega⟩))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs <;> simp [one_qVal]
    rw [h1, h2, h3, zero_add, sub_zero]

lemma mul_one_eq (x : LineAlg T d) : mul x one = x := by
  apply ext_val
  · intro i l
    rw [mul_pVal]
    have h1 : (∑ k : Fin (d + 1), (one : LineAlg T d).pVal k l * x.pVal i k) = x.pVal i l := by
      rw [Finset.sum_eq_single l]
      · simp [one_pVal]
      · intro k _ hkl; simp [one_pVal, hkl]
      · intro h; exact absurd (Finset.mem_univ l) h
    have h2 : (if hl : 0 < l.val then
        ∑ k : Fin d, sgn k.val • ((one : LineAlg T d).qVal k ⟨l.val - 1, by omega⟩ * T.d (x.pVal i k.castSucc))
        else 0) = 0 := by
      split_ifs <;> simp [one_qVal]
    have h3 : (if hli : l.val = 0 ∧ i.val < d then
        ∑ k : Fin d, T.d ((one : LineAlg T d).pVal k.succ 0 * x.qVal ⟨i.val, hli.2⟩ k)
        else 0) = 0 := by
      split_ifs with hli
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : k.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero k
        simp [one_pVal, hne]
      · rfl
    rw [h1, h2, h3, sub_zero, add_zero]
  · intro i l
    rw [mul_qVal]
    have h1 : (∑ k : Fin d, (one : LineAlg T d).pVal k.succ l.succ * x.qVal i k) = x.qVal i l := by
      rw [Finset.sum_eq_single l]
      · simp [one_pVal]
      · intro k _ hkl
        have hne : k.succ ≠ l.succ := fun h ↦ hkl (Fin.succ_injective d h)
        simp [one_pVal, hne]
      · intro h; exact absurd (Finset.mem_univ l) h
    have h2 : (∑ k : Fin d, (one : LineAlg T d).qVal k l * x.pVal i.castSucc k.castSucc) = 0 := by
      simp [one_qVal]
    have h3 : (∑ k : Fin d, if hk : 0 < k.val then
        sgn k.val • ((one : LineAlg T d).qVal k l * T.d (x.qVal i ⟨k.val - 1, by omega⟩))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs <;> simp [one_qVal]
    rw [h1, h2, h3, add_zero, sub_zero]

lemma add_mul_eq (x₁ x₂ y : LineAlg T d) : mul (x₁ + x₂) y = mul x₁ y + mul x₂ y := by
  apply ext_val
  · intro i l
    rw [add_pVal, mul_pVal, mul_pVal, mul_pVal]
    simp only [add_pVal, add_qVal]
    have h1 : (∑ k : Fin (d + 1), y.pVal k l * (x₁.pVal i k + x₂.pVal i k)) =
        (∑ k, y.pVal k l * x₁.pVal i k) + (∑ k, y.pVal k l * x₂.pVal i k) := by
      simp [mul_add, Finset.sum_add_distrib]
    have h2 : (if hl : 0 < l.val then
        ∑ k : Fin d, sgn k.val • (y.qVal k ⟨l.val - 1, by omega⟩ * T.d (x₁.pVal i k.castSucc + x₂.pVal i k.castSucc))
        else 0) =
      (if hl : 0 < l.val then
        ∑ k : Fin d, sgn k.val • (y.qVal k ⟨l.val - 1, by omega⟩ * T.d (x₁.pVal i k.castSucc))
        else 0) +
      (if hl : 0 < l.val then
        ∑ k : Fin d, sgn k.val • (y.qVal k ⟨l.val - 1, by omega⟩ * T.d (x₂.pVal i k.castSucc))
        else 0) := by
      split_ifs <;> simp [map_add, mul_add, smul_add, Finset.sum_add_distrib]
    have h3 : (if hli : l.val = 0 ∧ i.val < d then
        ∑ k : Fin d, T.d (y.pVal k.succ 0 * (x₁.qVal ⟨i.val, hli.2⟩ k + x₂.qVal ⟨i.val, hli.2⟩ k))
        else 0) =
      (if hli : l.val = 0 ∧ i.val < d then
        ∑ k : Fin d, T.d (y.pVal k.succ 0 * x₁.qVal ⟨i.val, hli.2⟩ k)
        else 0) +
      (if hli : l.val = 0 ∧ i.val < d then
        ∑ k : Fin d, T.d (y.pVal k.succ 0 * x₂.qVal ⟨i.val, hli.2⟩ k)
        else 0) := by
      split_ifs <;> simp [mul_add, map_add, Finset.sum_add_distrib]
    rw [h1, h2, h3]; abel
  · intro i l
    rw [add_qVal, mul_qVal, mul_qVal, mul_qVal]
    simp only [add_pVal, add_qVal]
    have h1 : (∑ k : Fin d, y.pVal k.succ l.succ * (x₁.qVal i k + x₂.qVal i k)) =
        (∑ k, y.pVal k.succ l.succ * x₁.qVal i k) + (∑ k, y.pVal k.succ l.succ * x₂.qVal i k) := by
      simp [mul_add, Finset.sum_add_distrib]
    have h2 : (∑ k : Fin d, y.qVal k l * (x₁.pVal i.castSucc k.castSucc + x₂.pVal i.castSucc k.castSucc)) =
        (∑ k, y.qVal k l * x₁.pVal i.castSucc k.castSucc) + (∑ k, y.qVal k l * x₂.pVal i.castSucc k.castSucc) := by
      simp [mul_add, Finset.sum_add_distrib]
    have h3 : (∑ k : Fin d, if hk : 0 < k.val then
        sgn k.val • (y.qVal k l * T.d (x₁.qVal i ⟨k.val - 1, by omega⟩ + x₂.qVal i ⟨k.val - 1, by omega⟩))
        else 0) =
      (∑ k : Fin d, if hk : 0 < k.val then
        sgn k.val • (y.qVal k l * T.d (x₁.qVal i ⟨k.val - 1, by omega⟩))
        else 0) +
      (∑ k : Fin d, if hk : 0 < k.val then
        sgn k.val • (y.qVal k l * T.d (x₂.qVal i ⟨k.val - 1, by omega⟩))
        else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp [map_add, mul_add, smul_add]
    rw [h1, h2, h3]; abel

lemma mul_add_eq (x y₁ y₂ : LineAlg T d) : mul x (y₁ + y₂) = mul x y₁ + mul x y₂ := by
  apply ext_val
  · intro i l
    rw [add_pVal, mul_pVal, mul_pVal, mul_pVal]
    simp only [add_pVal, add_qVal]
    have h1 : (∑ k : Fin (d + 1), (y₁.pVal k l + y₂.pVal k l) * x.pVal i k) =
        (∑ k, y₁.pVal k l * x.pVal i k) + (∑ k, y₂.pVal k l * x.pVal i k) := by
      simp [add_mul, Finset.sum_add_distrib]
    have h2 : (if hl : 0 < l.val then
        ∑ k : Fin d, sgn k.val • ((y₁.qVal k ⟨l.val - 1, by omega⟩ + y₂.qVal k ⟨l.val - 1, by omega⟩) * T.d (x.pVal i k.castSucc))
        else 0) =
      (if hl : 0 < l.val then
        ∑ k : Fin d, sgn k.val • (y₁.qVal k ⟨l.val - 1, by omega⟩ * T.d (x.pVal i k.castSucc))
        else 0) +
      (if hl : 0 < l.val then
        ∑ k : Fin d, sgn k.val • (y₂.qVal k ⟨l.val - 1, by omega⟩ * T.d (x.pVal i k.castSucc))
        else 0) := by
      split_ifs <;> simp [add_mul, smul_add, Finset.sum_add_distrib]
    have h3 : (if hli : l.val = 0 ∧ i.val < d then
        ∑ k : Fin d, T.d ((y₁.pVal k.succ 0 + y₂.pVal k.succ 0) * x.qVal ⟨i.val, hli.2⟩ k)
        else 0) =
      (if hli : l.val = 0 ∧ i.val < d then
        ∑ k : Fin d, T.d (y₁.pVal k.succ 0 * x.qVal ⟨i.val, hli.2⟩ k)
        else 0) +
      (if hli : l.val = 0 ∧ i.val < d then
        ∑ k : Fin d, T.d (y₂.pVal k.succ 0 * x.qVal ⟨i.val, hli.2⟩ k)
        else 0) := by
      split_ifs <;> simp [add_mul, map_add, Finset.sum_add_distrib]
    rw [h1, h2, h3]; abel
  · intro i l
    rw [add_qVal, mul_qVal, mul_qVal, mul_qVal]
    simp only [add_pVal, add_qVal]
    have h1 : (∑ k : Fin d, (y₁.pVal k.succ l.succ + y₂.pVal k.succ l.succ) * x.qVal i k) =
        (∑ k, y₁.pVal k.succ l.succ * x.qVal i k) + (∑ k, y₂.pVal k.succ l.succ * x.qVal i k) := by
      simp [add_mul, Finset.sum_add_distrib]
    have h2 : (∑ k : Fin d, (y₁.qVal k l + y₂.qVal k l) * x.pVal i.castSucc k.castSucc) =
        (∑ k, y₁.qVal k l * x.pVal i.castSucc k.castSucc) + (∑ k, y₂.qVal k l * x.pVal i.castSucc k.castSucc) := by
      simp [add_mul, Finset.sum_add_distrib]
    have h3 : (∑ k : Fin d, if hk : 0 < k.val then
        sgn k.val • ((y₁.qVal k l + y₂.qVal k l) * T.d (x.qVal i ⟨k.val - 1, by omega⟩))
        else 0) =
      (∑ k : Fin d, if hk : 0 < k.val then
        sgn k.val • (y₁.qVal k l * T.d (x.qVal i ⟨k.val - 1, by omega⟩))
        else 0) +
      (∑ k : Fin d, if hk : 0 < k.val then
        sgn k.val • (y₂.qVal k l * T.d (x.qVal i ⟨k.val - 1, by omega⟩))
        else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp [add_mul, smul_add]
    rw [h1, h2, h3]; abel

lemma smul_mul_eq (r : R) (x y : LineAlg T d) : mul (r • x) y = r • mul x y := by
  apply ext_val
  · intro i l
    rw [smul_pVal, mul_pVal, mul_pVal, smul_add, smul_sub, Finset.smul_sum]
    simp only [smul_pVal, smul_qVal]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ by simp
      · split_ifs <;> simp [Finset.smul_sum, map_smul, smul_comm]
    · split_ifs <;> simp [Finset.smul_sum, map_smul]
  · intro i l
    rw [smul_qVal, mul_qVal, mul_qVal, smul_sub, smul_add, Finset.smul_sum, Finset.smul_sum,
      Finset.smul_sum]
    simp only [smul_pVal, smul_qVal]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ by simp
      · refine Finset.sum_congr rfl fun k _ ↦ by simp
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp [map_smul, smul_comm]

lemma mul_smul_eq (r : R) (x y : LineAlg T d) : mul x (r • y) = r • mul x y := by
  apply ext_val
  · intro i l
    rw [smul_pVal, mul_pVal, mul_pVal, smul_add, smul_sub, Finset.smul_sum]
    simp only [smul_pVal, smul_qVal]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ by simp
      · split_ifs <;> simp [Finset.smul_sum, smul_comm]
    · split_ifs <;> simp [Finset.smul_sum, map_smul]
  · intro i l
    rw [smul_qVal, mul_qVal, mul_qVal, smul_sub, smul_add, Finset.smul_sum, Finset.smul_sum,
      Finset.smul_sum]
    simp only [smul_pVal, smul_qVal]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ by simp
      · refine Finset.sum_congr rfl fun k _ ↦ by simp
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp [smul_comm]

lemma d_qVal_last [IsSupportedIn T d] (x : LineAlg T d) (i : Fin d) (hd : 0 < d) :
    T.d (x.qVal i ⟨d - 1, by omega⟩) = 0 := by
  apply IsSupportedIn.eq_zero_of_pos (d := d) (n := ((d - 1 : ℕ) : ℤ) - (i.val : ℤ) + 1) (by omega)
  exact T.d_mem _ _ (x.diff i ⟨d - 1, by omega⟩).2

lemma pVal_last_eq_zero [IsSupportedIn T d] (x : LineAlg T d) (i : Fin d) :
    x.pVal i.castSucc (Fin.last d) = 0 := by
  apply IsSupportedIn.eq_zero_of_pos (d := d) (n := (d : ℤ) - (i.val : ℤ)) (by omega)
  exact (x.pure i.castSucc (Fin.last d)).2

lemma pVal_zero_succ_eq_zero [IsSupportedIn T d] (x : LineAlg T d) (j : Fin d) :
    x.pVal 0 j.succ = 0 := by
  apply IsSupportedIn.eq_zero_of_pos (d := d) (n := ((j.val + 1 : ℕ) : ℤ) - 0) (by omega)
  exact (x.pure 0 j.succ).2

lemma d_pVal_last_eq_zero [IsSupportedIn T d] (x : LineAlg T d) (i : Fin (d + 1)) :
    T.d (x.pVal i (Fin.last d)) = 0 := by
  apply IsSupportedIn.eq_zero_of_pos (d := d) (n := (d : ℤ) - (i.val : ℤ) + 1) (by omega)
  exact T.d_mem _ _ (x.pure i (Fin.last d)).2

lemma d_pVal_zero_zero [IsSupportedIn T d] (x : LineAlg T d) :
    T.d (x.pVal 0 0) = 0 := by
  apply IsSupportedIn.eq_zero_of_pos (d := d) (n := 1) (by omega)
  simpa using T.d_mem 0 _ (x.pure 0 0).2

/-- Reindex a sum over `k : Fin d` with `0 < k.val` to a sum over `r : Fin d` with `r.val + 1 < d`. -/
lemma sum_pos_eq_sum_lt {M : Type*} [AddCommMonoid M] (f : ∀ k : Fin d, 0 < k.val → M) :
    (∑ k : Fin d, if hk : 0 < k.val then f k hk else 0) =
      ∑ r : Fin d, if hr : r.val + 1 < d then f ⟨r.val + 1, hr⟩ (by simp) else 0 := by
  cases d with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_last,
      lt_self_iff_false, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr1 : 0 < r.succ.val := Nat.succ_pos r.val
    have hr2 : r.castSucc.val + 1 < m + 1 := by simp [r.isLt]
    simp only [hr1, hr2, ↓reduceDIte]
    rfl

end LineAlg

end IntegralARC.Line
