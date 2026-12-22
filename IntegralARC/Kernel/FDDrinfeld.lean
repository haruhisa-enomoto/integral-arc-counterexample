/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Lift.FiniteDirected
public import IntegralARC.Kernel.DrinfeldQuotient

/-! # Quotient-free Drinfeld DG quotient on a finite directed DG algebra

Given a finite directed DG `R`-algebra `B : FiniteDirectedDGA R` and a family
`T : ι → FDDrinfeldTest B` of strictly upper triangular finite twisted complexes over `B`, this
file constructs the Drinfeld DG quotient `fdDrinAlg B T` directly as a free `R`-module on valid
alternating words `b₀ · g₁ · b₁ · … · g_r · b_r` (`Finsupp`, with no quotient), where each `b_i`
ranges over `B.basis` and each `g_i = ⟨k, a, b⟩` is a contracting-homotopy generator of degree
`(T k).deg b - (T k).deg a - 1` with left vertex `(T k).vert a`, right vertex `(T k).vert b`, and
differential

    d(h_{k, a, b}) = (if a = b then s(a) • e_{vert a} else 0)
                     - s(a) • ∑ c, delta a c * h_{k, c, b}
                     - s(a) • ∑ c, h_{k, a, c} * delta c b,

matching `DrinfeldQuotient.lean`.

Main results:
1. `fdDrinAlg`, `fdDrinHom`, `fdDrinGen`: the quotient-free DG algebra and canonical inclusion.
2. `FDDrinAlgEval.algHom`, `fdDrinAlg_ext`, `FDDrinSolution.dgHom`, `FDDrinSolution.ext`:
   algebra-level and DG-algebra-level universal properties, plus functoriality (`fdDrinMap`).
3. `leftOrthogonal_restrictScalars_fdDrin`: `fdDrinAlg B T` restricted to `B` is homotopically
   projective, via the bounded-degree + Drinfeld-weight head filtration.
4. `isHomologicalEpi_fdDrinHom`: `fdDrinHom B T` is a homological epimorphism.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGradedModule MulOpposite IntegralARC.Lift
open scoped BigOperators DirectSum

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

/-! ## Section 1: Finite directed twisted-complex tests and basis helpers -/

section TestAndBasis

variable {R : Type} [CommRing R]

/-- A finite strictly upper triangular twisted complex over a `FiniteDirectedDGA R`. -/
structure FDDrinfeldTest (B : FiniteDirectedDGA R) where
  size : ℕ
  vert : Fin size → Fin B.numVertices
  deg : Fin size → ℤ
  delta : Fin size → Fin size → B.toDGA.A
  delta_mem : ∀ j i, delta j i ∈ B.toDGA.grading (deg i - deg j + 1)
  delta_left : ∀ j i, B.idem (vert j) * delta j i = delta j i
  delta_right : ∀ j i, delta j i * B.idem (vert i) = delta j i
  delta_upper : ∀ j i, i ≤ j → delta j i = 0
  mc : ∀ j l, ∑ i, delta j i * delta i l +
    ((deg j).negOnePow : ℤ) • B.toDGA.d (delta j l) = 0

/-- Sign `(-1)^(deg a) : ℤ` for a generator of an `FDDrinfeldTest`. -/
abbrev fdSign {B : FiniteDirectedDGA R} (t : FDDrinfeldTest B) (a : Fin t.size) : ℤ :=
  ((t.deg a).negOnePow : ℤ)

/-- Convert an `FDDrinfeldTest B` to a `TwistCol.Data` over `B.toDGA`. -/
def FDDrinfeldTest.toTwistCol {B : FiniteDirectedDGA R} (t : FDDrinfeldTest B) :
    TwistCol.Data B.toDGA (Fin t.size) where
  deg := t.deg
  f a := B.idem (t.vert a)
  f_mem a := B.idem_deg0 (t.vert a)
  f_idem a := B.idem_self (t.vert a)
  f_d a := B.idem_d (t.vert a)
  δ := t.delta
  δ_mem := t.delta_mem
  δ_left := t.delta_left
  δ_right := t.delta_right
  mc := t.mc

/-- Push forward an `FDDrinfeldTest` along a DG algebra map preserving vertex idempotents. -/
def FDDrinfeldTest.map {B₁ B₂ : FiniteDirectedDGA R} (φ : B₁.toDGA.Hom B₂.toDGA)
    (v : Fin B₁.numVertices → Fin B₂.numVertices)
    (hv : ∀ i, φ.toAlgebraHom (B₁.idem i) = B₂.idem (v i))
    (t : FDDrinfeldTest B₁) : FDDrinfeldTest B₂ where
  size := t.size
  vert a := v (t.vert a)
  deg := t.deg
  delta j i := φ.toAlgebraHom (t.delta j i)
  delta_mem j i := φ.map_grading _ _ (t.delta_mem j i)
  delta_left j i := by rw [← hv, ← map_mul, t.delta_left]
  delta_right j i := by rw [← hv, ← map_mul, t.delta_right]
  delta_upper j i h := by rw [t.delta_upper j i h, map_zero]
  mc j l := by
    have h := congrArg φ.toAlgebraHom (t.mc j l)
    simpa only [map_add, map_sum, map_mul, map_zsmul, map_zero, φ.map_d] using h

/-- Drop the last generator of a nonempty strictly upper triangular `FDDrinfeldTest`. -/
def FDDrinfeldTest.init {B : FiniteDirectedDGA R} (t : FDDrinfeldTest B) {m : ℕ}
    (hm : t.size = m + 1) : FDDrinfeldTest B where
  size := m
  vert i := t.vert (i.castSucc.cast hm.symm)
  deg i := t.deg (i.castSucc.cast hm.symm)
  delta j i := t.delta (j.castSucc.cast hm.symm) (i.castSucc.cast hm.symm)
  delta_mem j i := t.delta_mem _ _
  delta_left j i := t.delta_left _ _
  delta_right j i := t.delta_right _ _
  delta_upper j i h := t.delta_upper _ _ (Fin.mk_le_mk.mpr h)
  mc j l := by
    rcases t with ⟨sz, vert, deg, delta, hmem, hl, hr, hup, mc⟩
    dsimp only at hm ⊢
    subst hm
    have h := mc j.castSucc l.castSucc
    rw [Fin.sum_univ_castSucc] at h
    have hz : delta (Fin.last m) l.castSucc = 0 :=
      hup _ _ (Fin.mk_le_mk.mpr (Nat.le_of_lt l.2))
    simpa [hz] using h

section BasisHelpers

lemma fd_finsupp_sum_apply {κ α M : Type*} [AddCommMonoid M]
    (s : Finset κ) (f : κ → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

variable (B : FiniteDirectedDGA R)

lemma fd_idem_mul_basis (i : Fin B.numVertices) (α : Fin B.dim) :
    B.idem i * B.basis α = if i = B.basisSrc α then B.basis α else 0 := by
  conv_lhs => rw [← B.basis_idem α]
  rw [← mul_assoc, ← mul_assoc, B.idem_mul]
  split_ifs with h
  · rw [h, B.basis_idem α]
  · rw [zero_mul, zero_mul]

lemma fd_basis_mul_idem (α : Fin B.dim) (j : Fin B.numVertices) :
    B.basis α * B.idem j = if B.basisTgt α = j then B.basis α else 0 := by
  conv_lhs => rw [← B.basis_idem α]
  rw [mul_assoc, B.idem_mul]
  split_ifs
  · rw [B.basis_idem α]
  · rw [mul_zero]

lemma fd_basis_idem_left (α : Fin B.dim) :
    B.idem (B.basisSrc α) * B.basis α = B.basis α := by
  simpa using fd_idem_mul_basis B (B.basisSrc α) α

lemma fd_basis_idem_right (α : Fin B.dim) :
    B.basis α * B.idem (B.basisTgt α) = B.basis α := by
  simpa using fd_basis_mul_idem B α (B.basisTgt α)

lemma fd_repr_idem_ne_zero {i : Fin B.numVertices} {α : Fin B.dim}
    (h : B.basis.repr (B.idem i) α ≠ 0) :
    B.basisSrc α = i ∧ B.basisTgt α = i ∧ B.basisDeg α = 0 := by
  have hi : B.idem i * B.idem i * B.idem i = B.idem i := by rw [B.idem_self, B.idem_self]
  obtain ⟨hs, ht⟩ := B.basisSrc_tgt_of_idem_mul_idem hi h
  exact ⟨hs, ht, (B.mem_grading_iff_basis 0 _).mp (B.idem_deg0 i) α h⟩

lemma fd_repr_mul_left_ne_zero {α γ : Fin B.dim} {b : B.toDGA.A}
    (h : B.basis.repr (B.basis α * b) γ ≠ 0) : B.basisSrc γ = B.basisSrc α := by
  by_contra hne
  have h0 : B.idem (B.basisSrc γ) * (B.basis α * b) = 0 := by
    rw [← mul_assoc, fd_idem_mul_basis, if_neg hne, zero_mul]
  have h1 : B.idem (B.basisSrc γ) * (B.basis α * b) =
      ∑ β : Fin B.dim, if B.basisSrc γ = B.basisSrc β then
        B.basis.repr (B.basis α * b) β • B.basis β else 0 := by
    conv_lhs => rw [← B.basis.sum_repr (B.basis α * b)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [mul_smul_comm, fd_idem_mul_basis]
    split_ifs <;> simp
  rw [h0] at h1
  have hc := congrArg (fun x ↦ B.basis.repr x γ) h1.symm
  rw [map_sum, map_zero, Finsupp.zero_apply] at hc
  simp only [fd_finsupp_sum_apply] at hc
  have ht : ∀ β : Fin B.dim, B.basis.repr (if B.basisSrc γ = B.basisSrc β then
      B.basis.repr (B.basis α * b) β • B.basis β else 0) γ =
      if β = γ then B.basis.repr (B.basis α * b) γ else 0 := fun β ↦ by
    by_cases hβγ : β = γ
    · subst hβγ; simp
    · rw [if_neg hβγ]; split_ifs
      · simp [B.basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hβγ)]
      · simp
  simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hc
  exact h hc

lemma fd_repr_mul_right_ne_zero {a : B.toDGA.A} {β γ : Fin B.dim}
    (h : B.basis.repr (a * B.basis β) γ ≠ 0) : B.basisTgt γ = B.basisTgt β := by
  by_contra hne
  have h0 : (a * B.basis β) * B.idem (B.basisTgt γ) = 0 := by
    rw [mul_assoc, fd_basis_mul_idem, if_neg (Ne.symm hne), mul_zero]
  have h1 : (a * B.basis β) * B.idem (B.basisTgt γ) =
      ∑ α : Fin B.dim, if B.basisTgt α = B.basisTgt γ then
        B.basis.repr (a * B.basis β) α • B.basis α else 0 := by
    conv_lhs => rw [← B.basis.sum_repr (a * B.basis β)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [smul_mul_assoc, fd_basis_mul_idem]
    split_ifs <;> simp
  rw [h0] at h1
  have hc := congrArg (fun x ↦ B.basis.repr x γ) h1.symm
  rw [map_sum, map_zero, Finsupp.zero_apply] at hc
  simp only [fd_finsupp_sum_apply] at hc
  have ht : ∀ α : Fin B.dim, B.basis.repr (if B.basisTgt α = B.basisTgt γ then
      B.basis.repr (a * B.basis β) α • B.basis α else 0) γ =
      if α = γ then B.basis.repr (a * B.basis β) γ else 0 := fun α ↦ by
    by_cases hαγ : α = γ
    · subst hαγ; simp
    · rw [if_neg hαγ]; split_ifs
      · simp [B.basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hαγ)]
      · simp
  simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hc
  exact h hc

lemma fd_repr_d_basis_ne_zero {α β : Fin B.dim}
    (h : B.basis.repr (B.toDGA.d (B.basis α)) β ≠ 0) :
    B.basisSrc β = B.basisSrc α ∧ B.basisTgt β = B.basisTgt α ∧
      B.basisDeg β = B.basisDeg α + 1 := by
  have h1 := B.toDGA.leibniz 0 (B.basisDeg α) (B.idem (B.basisSrc α)) (B.basis α)
    (B.idem_deg0 _) (B.basis_mem α)
  rw [B.idem_d, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul] at h1
  have h2 := B.toDGA.leibniz (B.basisDeg α) 0 (B.idem (B.basisSrc α) * B.basis α)
    (B.idem (B.basisTgt α))
    (by simpa [fd_basis_idem_left] using B.basis_mem α) (B.idem_deg0 _)
  rw [B.idem_d, mul_zero, zsmul_zero, add_zero, B.basis_idem α, h1] at h2
  obtain ⟨hs, ht⟩ := B.basisSrc_tgt_of_idem_mul_idem h2.symm h
  exact ⟨hs, ht, (B.mem_grading_iff_basis _ _).mp (B.toDGA.d_mem _ _ (B.basis_mem α)) β h⟩

lemma fd_d_mul_idem (a : B.toDGA.A) (i : Fin B.numVertices) :
    B.toDGA.d (a * B.idem i) = B.toDGA.d a * B.idem i := by
  induction a using DirectSum.Decomposition.inductionOn B.toDGA.grading with
  | zero => simp
  | add x y hx hy => simp [add_mul, map_add, hx, hy]
  | @homogeneous n x =>
    rw [B.toDGA.leibniz n 0 x.1 (B.idem i) x.2 (B.idem_deg0 i), B.idem_d, mul_zero,
      zsmul_zero, add_zero]

lemma fd_basis_linear_ext {M : Type*} [AddCommGroup M] [Module R M]
    {f g : B.toDGA.A →ₗ[R] M} (h : ∀ α, f (B.basis α) = g (B.basis α)) (a : B.toDGA.A) :
    f a = g a :=
  LinearMap.congr_fun (B.basis.ext h) a

lemma fd_linear_eq_of_mem_grading {M : Type*} [AddCommGroup M] [Module R M]
    {f g : B.toDGA.A →ₗ[R] M} {m : ℤ} {a : B.toDGA.A} (ha : a ∈ B.toDGA.grading m)
    (h : ∀ α, B.basisDeg α = m → f (B.basis α) = g (B.basis α)) : f a = g a := by
  rw [← B.basis.sum_repr a, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases h0 : B.basis.repr a α = 0
  · simp [h0]
  · simp only [map_smul, h α ((B.mem_grading_iff_basis m a).mp ha α h0)]

lemma fd_d_mod_smul_idem {Y : DifferentialGradedModule.{0, 0, 0} B.toDGA}
    (i : Fin B.numVertices) (y : Y.M) : Y.d (op (B.idem i) • y) = op (B.idem i) • Y.d y := by
  induction y using DirectSum.Decomposition.inductionOn Y.grading with
  | zero => simp
  | add x z hx hz => simp [smul_add, map_add, hx, hz]
  | @homogeneous p x =>
    rw [Y.leibniz p 0 x.1 (B.idem i) x.2 (B.idem_deg0 i), B.idem_d, op_zero, zero_smul,
      zsmul_zero, add_zero]

lemma fd_negOnePow_sub_add_one (a b : ℤ) :
    ((b - a + 1).negOnePow : ℤ) = -((a.negOnePow : ℤ) * (b.negOnePow : ℤ)) := by
  rw [Int.negOnePow_add, Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_mul,
    Units.val_neg, Units.val_one]; ring

lemma fd_negOnePow_sub_sub_one (a b : ℤ) :
    ((b - a - 1).negOnePow : ℤ) = -((a.negOnePow : ℤ) * (b.negOnePow : ℤ)) := by
  rw [Int.negOnePow_sub, Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_mul,
    Units.val_neg, Units.val_one]; ring

lemma fd_negOnePow_add_sub (a b c : ℤ) :
    ((a + (b - c + 1)).negOnePow : ℤ) =
      -((a.negOnePow : ℤ) * (c.negOnePow : ℤ) * (b.negOnePow : ℤ)) := by
  rw [Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_sub, Int.negOnePow_one,
    Units.val_mul, Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one]; ring

lemma fd_negOnePow_add_sub' (a b c : ℤ) :
    ((a + (b - c - 1)).negOnePow : ℤ) =
      -((a.negOnePow : ℤ) * (c.negOnePow : ℤ) * (b.negOnePow : ℤ)) := by
  rw [Int.negOnePow_add, Int.negOnePow_sub, Int.negOnePow_sub, Int.negOnePow_one,
    Units.val_mul, Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one]; ring

lemma fd_op_sum {κ : Type*} (s : Finset κ) (f : κ → B.toDGA.A) :
    op (∑ i ∈ s, f i) = ∑ i ∈ s, op (f i) :=
  map_sum MulOpposite.opAddEquiv f s

end BasisHelpers

end TestAndBasis

/-! ## Section 2: Quotient-free alternating words and DG algebra construction -/

section Algebra

variable {R : Type} [CommRing R] {B : FiniteDirectedDGA R} {ι : Type}

/-- Index type for Drinfeld contracting-homotopy generators `h_{k, a, b}`. -/
abbrev FDDrinGen (T : ι → FDDrinfeldTest B) : Type :=
  Σ k : ι, Fin (T k).size × Fin (T k).size

/-- Left vertex idempotent index of a Drinfeld generator `h_{k, a, b}` (`e_{leftV} * h = h`). -/
abbrev FDDrinGen.leftV {T : ι → FDDrinfeldTest B} (g : FDDrinGen T) : Fin B.numVertices :=
  (T g.1).vert g.2.1

/-- Right vertex idempotent index of a Drinfeld generator `h_{k, a, b}` (`h * e_{rightV} = h`). -/
abbrev FDDrinGen.rightV {T : ι → FDDrinfeldTest B} (g : FDDrinGen T) : Fin B.numVertices :=
  (T g.1).vert g.2.2

/-- Cohomological degree of `h_{k, a, b}`: `deg b - deg a - 1`. -/
abbrev FDDrinGen.deg {T : ι → FDDrinfeldTest B} (g : FDDrinGen T) : ℤ :=
  (T g.1).deg g.2.2 - (T g.1).deg g.2.1 - 1

/-- Raw alternating word `α₀ · g₁ · α₁ · … · g_r · α_r`, built by appending `g · α` on the right. -/
inductive FDDrinWord (B : FiniteDirectedDGA R) (T : ι → FDDrinfeldTest B) : Type
  | nil (α : Fin B.dim)
  | snoc (w : FDDrinWord B T) (g : FDDrinGen T) (α : Fin B.dim)

variable {T : ι → FDDrinfeldTest B}

/-- Rightmost vertex of an alternating word. -/
def FDDrinWord.rightV : FDDrinWord B T → Fin B.numVertices
  | .nil α => B.basisTgt α
  | .snoc _ _ α => B.basisTgt α

/-- Leftmost vertex of an alternating word. -/
def FDDrinWord.leftV : FDDrinWord B T → Fin B.numVertices
  | .nil α => B.basisSrc α
  | .snoc w _ _ => w.leftV

/-- Total cohomological degree of an alternating word. -/
def FDDrinWord.deg : FDDrinWord B T → ℤ
  | .nil α => B.basisDeg α
  | .snoc w g α => w.deg + g.deg + B.basisDeg α

/-- Number of Drinfeld generators in an alternating word. -/
def FDDrinWord.genCount : FDDrinWord B T → ℕ
  | .nil _ => 0
  | .snoc w _ _ => w.genCount + 1

/-- Composability invariant: adjacent `B`-basis elements and Drinfeld generators share vertices. -/
def FDDrinWord.Valid : FDDrinWord B T → Prop
  | .nil _ => True
  | .snoc w g α => w.Valid ∧ w.rightV = g.leftV ∧ g.rightV = B.basisSrc α

/-- Valid alternating words, forming an `R`-basis of the Drinfeld DG quotient. -/
abbrev FDDrinBasis (B : FiniteDirectedDGA R) (T : ι → FDDrinfeldTest B) : Type :=
  { w : FDDrinWord B T // w.Valid }

/-- Underlying free `R`-module of the Drinfeld DG quotient (no quotient!). -/
abbrev FDDrinCarrier (B : FiniteDirectedDGA R) (T : ι → FDDrinfeldTest B) : Type :=
  FDDrinBasis B T →₀ R

variable (B T)

/-- Basis element `Finsupp.single w 1` in `FDDrinCarrier B T`. -/
def fdOfWord (w : FDDrinBasis B T) : FDDrinCarrier B T := Finsupp.single w 1

/-- Extend a function on `FDDrinBasis B T` to an `R`-linear map out of `FDDrinCarrier B T`. -/
def fdLiftWord {M : Type*} [AddCommMonoid M] [Module R M]
    (f : FDDrinBasis B T → M) : FDDrinCarrier B T →ₗ[R] M :=
  Finsupp.lsum R fun w ↦ (LinearMap.lsmul R M).flip (f w)

variable {B T}

lemma fdLiftWord_ofWord {M : Type*} [AddCommMonoid M] [Module R M]
    (f : FDDrinBasis B T → M) (w : FDDrinBasis B T) :
    fdLiftWord B T f (fdOfWord B T w) = f w := by
  simpa [fdLiftWord, fdOfWord]

lemma fdCarrier_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : FDDrinCarrier B T →ₗ[R] M} (h : ∀ w, f (fdOfWord B T w) = g (fdOfWord B T w)) :
    f = g := by
  apply Finsupp.lhom_ext'
  intro w
  apply LinearMap.ext_ring
  simpa [fdOfWord] using h w

@[elab_as_elim]
theorem fdCarrier_induction {P : FDDrinCarrier B T → Prop}
    (x : FDDrinCarrier B T)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (r : R) (x : FDDrinCarrier B T), P x → P (r • x))
    (word : ∀ w, P (fdOfWord B T w)) : P x := by
  induction x using Finsupp.induction_linear with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | single w r =>
    rw [show Finsupp.single w r = r • fdOfWord B T w by simp [fdOfWord]]
    exact smul r _ (word w)

variable (B T)

/-- Linear embedding of `B.toDGA.A` into `FDDrinCarrier B T`. -/
def fdOfB : B.toDGA.A →ₗ[R] FDDrinCarrier B T :=
  B.basis.constr R fun α ↦ fdOfWord B T ⟨.nil α, trivial⟩

variable {B T}

lemma fdOfB_basis (α : Fin B.dim) :
    fdOfB B T (B.basis α) = fdOfWord B T ⟨.nil α, trivial⟩ := by
  simp [fdOfB]

variable (B T)

/-- Append a generator `g` and basis element `α` to a valid word `u`, returning `0` if vertices
do not match. -/
def fdSingleSnoc (u : FDDrinBasis B T) (g : FDDrinGen T) (α : Fin B.dim) :
    FDDrinCarrier B T :=
  open Classical in
  if h : u.1.rightV = g.leftV ∧ g.rightV = B.basisSrc α then
    fdOfWord B T ⟨.snoc u.1 g α, ⟨u.2, h.1, h.2⟩⟩
  else 0

/-- Bilinear operation sending `(x, b)` to `x · g · b`. -/
def fdSnocB (g : FDDrinGen T) :
    FDDrinCarrier B T →ₗ[R] B.toDGA.A →ₗ[R] FDDrinCarrier B T :=
  fdLiftWord B T fun u ↦ B.basis.constr R fun α ↦ fdSingleSnoc B T u g α

/-- Right multiplication by `B.toDGA.A` on `FDDrinCarrier B T`. -/
def fdMulRightB : FDDrinCarrier B T →ₗ[R] B.toDGA.A →ₗ[R] FDDrinCarrier B T :=
  fdLiftWord B T fun w ↦ match w with
    | ⟨.nil α, _⟩ => (fdOfB B T).comp (LinearMap.mulLeft R (B.basis α))
    | ⟨.snoc u g α, ⟨hu, _, _⟩⟩ =>
      (fdSnocB B T g (fdOfWord B T ⟨u, hu⟩)).comp (LinearMap.mulLeft R (B.basis α))

/-- Right multiplication by a single word (defined by structural recursion on `FDDrinWord`). -/
def fdMulWordRightAux : FDDrinWord B T → FDDrinCarrier B T →ₗ[R] FDDrinCarrier B T
  | .nil α => (fdMulRightB B T).flip (B.basis α)
  | .snoc u g α => ((fdSnocB B T g).flip (B.basis α)).comp (fdMulWordRightAux u)

/-- Right multiplication by a single valid word. -/
abbrev fdMulWordRight (w : FDDrinBasis B T) : FDDrinCarrier B T →ₗ[R] FDDrinCarrier B T :=
  fdMulWordRightAux B T w.1

/-- Bilinear multiplication on `FDDrinCarrier B T`. -/
def fdMulLin : FDDrinCarrier B T →ₗ[R] FDDrinCarrier B T →ₗ[R] FDDrinCarrier B T :=
  (fdLiftWord B T (fdMulWordRight B T)).flip

/-- A Drinfeld generator element `h_g` in `FDDrinCarrier B T`. -/
def fdOfGen (g : FDDrinGen T) : FDDrinCarrier B T :=
  fdSnocB B T g (fdOfB B T (B.idem g.leftV)) (B.idem g.rightV)

variable {B T}

lemma fdSnocB_ofWord_basis (u : FDDrinBasis B T) (g : FDDrinGen T) (α : Fin B.dim) :
    fdSnocB B T g (fdOfWord B T u) (B.basis α) = fdSingleSnoc B T u g α := by
  simp [fdSnocB, fdLiftWord_ofWord]

lemma fdOfWord_snoc_eq (u : FDDrinWord B T) (g : FDDrinGen T) (α : Fin B.dim)
    (hu : u.Valid) (h1 : u.rightV = g.leftV) (h2 : g.rightV = B.basisSrc α) :
    fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩ =
      fdSnocB B T g (fdOfWord B T ⟨u, hu⟩) (B.basis α) := by
  simp [fdSnocB_ofWord_basis, fdSingleSnoc, h1, h2]

lemma fdSnocB_ofWord_eq_zero_of_ne {u : FDDrinBasis B T} {g : FDDrinGen T}
    (h : u.1.rightV ≠ g.leftV) (b : B.toDGA.A) :
    fdSnocB B T g (fdOfWord B T u) b = 0 := by
  refine fd_basis_linear_ext B (f := fdSnocB B T g (fdOfWord B T u)) (g := 0) (fun α ↦ ?_) b
  simp [fdSnocB_ofWord_basis, fdSingleSnoc, h]

lemma fdSnocB_basis_eq_zero_of_ne (x : FDDrinCarrier B T) {g : FDDrinGen T}
    {α : Fin B.dim} (h : g.rightV ≠ B.basisSrc α) :
    fdSnocB B T g x (B.basis α) = 0 := by
  refine LinearMap.congr_fun (fdCarrier_ext (f := (fdSnocB B T g).flip (B.basis α)) (g := 0)
    fun u ↦ ?_) x
  simp [fdSnocB_ofWord_basis, fdSingleSnoc, h]

lemma fdMulRightB_nil (α : Fin B.dim) (b : B.toDGA.A) :
    fdMulRightB B T (fdOfWord B T ⟨.nil α, trivial⟩) b = fdOfB B T (B.basis α * b) := by
  simp [fdMulRightB, fdLiftWord_ofWord]

lemma fdMulRightB_snoc (u : FDDrinWord B T) (g : FDDrinGen T) (α : Fin B.dim)
    (hu : u.Valid) (h1 : u.rightV = g.leftV) (h2 : g.rightV = B.basisSrc α) (b : B.toDGA.A) :
    fdMulRightB B T (fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩) b =
      fdSnocB B T g (fdOfWord B T ⟨u, hu⟩) (B.basis α * b) := by
  simp [fdMulRightB, fdLiftWord_ofWord]

lemma fdMulRightB_ofB (a b : B.toDGA.A) :
    fdMulRightB B T (fdOfB B T a) b = fdOfB B T (a * b) := by
  refine fd_basis_linear_ext B
    (f := ((fdMulRightB B T).flip b).comp (fdOfB B T))
    (g := (fdOfB B T).comp (LinearMap.mulRight R b)) (fun α ↦ ?_) a
  simp [fdOfB_basis, fdMulRightB_nil]

lemma fdMulRightB_snocB (g : FDDrinGen T) (x : FDDrinCarrier B T) (a b : B.toDGA.A) :
    fdMulRightB B T (fdSnocB B T g x a) b = fdSnocB B T g x (a * b) := by
  refine fdCarrier_induction x (by simp) (fun _ _ h1 h2 ↦ by simp [h1, h2])
    (fun r _ h ↦ by simp [h]) fun u ↦ ?_
  refine fd_basis_linear_ext B
    (f := ((fdMulRightB B T).flip b).comp (fdSnocB B T g (fdOfWord B T u)))
    (g := (fdSnocB B T g (fdOfWord B T u)).comp (LinearMap.mulRight R b)) (fun α ↦ ?_) a
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mulRight_apply,
    fdSnocB_ofWord_basis, fdSingleSnoc]
  split_ifs with h
  · exact fdMulRightB_snoc u.1 g α u.2 h.1 h.2 b
  · rw [map_zero, ← B.basis.sum_repr (B.basis α * b), map_sum]
    refine (Finset.sum_eq_zero fun γ _ ↦ ?_).symm
    by_cases hγ : B.basis.repr (B.basis α * b) γ = 0
    · simp [hγ]
    · rw [map_smul, fdSnocB_ofWord_basis, fdSingleSnoc,
        dif_neg (by rw [fd_repr_mul_left_ne_zero B hγ]; exact h), smul_zero]

lemma fdMulRightB_assoc (x : FDDrinCarrier B T) (a b : B.toDGA.A) :
    fdMulRightB B T (fdMulRightB B T x a) b = fdMulRightB B T x (a * b) := by
  refine fdCarrier_induction x (by simp) (fun _ _ h1 h2 ↦ by simp [h1, h2])
    (fun r _ h ↦ by simp [h]) fun w ↦ ?_
  rcases w with ⟨α | ⟨u, g, α⟩, hw_v⟩
  · simp [fdMulRightB_nil, fdMulRightB_ofB, mul_assoc]
  · rcases hw_v with ⟨hu, h1, h2⟩
    rw [fdMulRightB_snoc u g α hu h1 h2, fdMulRightB_snocB, fdMulRightB_snoc u g α hu h1 h2, mul_assoc]

lemma fdMulRightB_one (x : FDDrinCarrier B T) : fdMulRightB B T x 1 = x := by
  refine fdCarrier_induction x (by simp) (fun _ _ h1 h2 ↦ by simp [h1, h2])
    (fun r _ h ↦ by simp [h]) fun w ↦ ?_
  rcases w with ⟨α | ⟨u, g, α⟩, hw_v⟩
  · simp [fdMulRightB_nil, fdOfB_basis]
  · rcases hw_v with ⟨hu, h1, h2⟩
    rw [fdMulRightB_snoc u g α hu h1 h2, mul_one, fdSnocB_ofWord_basis, fdSingleSnoc, dite_eq_left ⟨h1, h2⟩]

lemma fdMulRightB_ofWord_idem (w : FDDrinBasis B T) (i : Fin B.numVertices) :
    fdMulRightB B T (fdOfWord B T w) (B.idem i) =
      if w.1.rightV = i then fdOfWord B T w else 0 := by
  rcases w with ⟨α | ⟨u, g, α⟩, hw_v⟩
  · simp only [fdMulRightB_nil, fd_basis_mul_idem, FDDrinWord.rightV]
    split_ifs with h <;> simp [h, fdOfB_basis]
  · rcases hw_v with ⟨hu, h1, h2⟩
    rw [fdMulRightB_snoc u g α hu h1 h2, fd_basis_mul_idem]
    simp only [FDDrinWord.rightV]
    split_ifs with h <;> simp [h, fdSnocB_ofWord_basis, fdSingleSnoc, h1, h2]

lemma fdMulRightB_support_rightV (x : FDDrinCarrier B T) {β : Fin B.dim} :
    ∀ w ∈ (fdMulRightB B T x (B.basis β)).support, w.1.rightV = B.basisTgt β := by
  refine fdCarrier_induction x (by simp) (fun x₁ x₂ h₁ h₂ w hw ↦ ?_)
    (fun r x₁ hx w hw ↦ ?_) fun u w hw ↦ ?_
  · rw [map_add, LinearMap.add_apply] at hw
    classical
    exact (Finset.mem_union.mp (Finsupp.support_add hw)).elim (h₁ w) (h₂ w)
  · rw [map_smul, LinearMap.smul_apply] at hw
    exact hx w (Finsupp.support_smul hw)
  · rcases u with ⟨α | ⟨u, g, α⟩, hw_v⟩
    · classical
      rw [fdMulRightB_nil, ← B.basis.sum_repr (B.basis α * B.basis β), map_sum,
        Finsupp.mem_support_iff] at hw
      simp only [map_smul, fdOfB_basis, fdOfWord, fd_finsupp_sum_apply,
        Finsupp.smul_apply, Finsupp.single_apply] at hw
      obtain ⟨γ, _, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      split_ifs at hγ with hEq
      · subst hEq
        exact fd_repr_mul_right_ne_zero B (by simpa using hγ)
      · simp at hγ
    · rcases hw_v with ⟨hu, h1, h2⟩
      rw [fdMulRightB_snoc u g α hu h1 h2, ← B.basis.sum_repr (B.basis α * B.basis β), map_sum,
        Finsupp.mem_support_iff] at hw
      simp only [map_smul, fdSnocB_ofWord_basis, fdSingleSnoc, fd_finsupp_sum_apply,
        Finsupp.smul_apply] at hw
      obtain ⟨γ, _, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      split_ifs at hγ with h
      · classical
        simp only [fdOfWord, Finsupp.single_apply] at hγ
        split_ifs at hγ with hEq
        · subst hEq
          exact fd_repr_mul_right_ne_zero B (by simpa using hγ)
        · simp at hγ
      · simp at hγ

lemma fdMulWordRight_support_rightV (w : FDDrinBasis B T) (x : FDDrinCarrier B T) :
    ∀ z ∈ (fdMulWordRight B T w x).support, z.1.rightV = w.1.rightV := by
  rcases w with ⟨α | ⟨u, g, α⟩, hw_v⟩
  · exact fdMulRightB_support_rightV x
  · rcases hw_v with ⟨hu, h1, h2⟩
    intro z hz
    change z ∈ (fdSnocB B T g (fdMulWordRight B T ⟨u, hu⟩ x) (B.basis α)).support at hz
    revert hz; refine fdCarrier_induction (fdMulWordRight B T ⟨u, hu⟩ x) (by simp) (fun y₁ y₂ h₁ h₂ hy ↦ ?_)
      (fun r y₁ hy₁ hy ↦ ?_) fun v hv ↦ ?_
    · rw [map_add, LinearMap.add_apply] at hy
      classical
      exact (Finset.mem_union.mp (Finsupp.support_add hy)).elim h₁ h₂
    · rw [map_smul, LinearMap.smul_apply] at hy
      exact hy₁ (Finsupp.support_smul hy)
    · rw [fdSnocB_ofWord_basis, fdSingleSnoc] at hv
      split_ifs at hv with h
      · classical
        simp only [fdOfWord, Finsupp.mem_support_iff, Finsupp.single_apply] at hv
        split_ifs at hv with hEq
        · subst hEq; rfl
        · exact absurd rfl hv
      · simp at hv

lemma fdMulLin_ofWord (x : FDDrinCarrier B T) (w : FDDrinBasis B T) :
    fdMulLin B T x (fdOfWord B T w) = fdMulWordRight B T w x := by
  change (fdLiftWord B T (fdMulWordRight B T) (fdOfWord B T w)) x = _
  rw [fdLiftWord_ofWord]

lemma fdMulLin_ofB (x : FDDrinCarrier B T) (b : B.toDGA.A) :
    fdMulLin B T x (fdOfB B T b) = fdMulRightB B T x b := by
  refine fd_basis_linear_ext B
    (f := (fdMulLin B T x).comp (fdOfB B T)) (g := fdMulRightB B T x) (fun α ↦ ?_) b
  simp [fdOfB_basis, fdMulLin_ofWord, fdMulWordRight, fdMulWordRightAux]

lemma fdMulLin_snocB (x y : FDDrinCarrier B T) (g : FDDrinGen T) (b : B.toDGA.A) :
    fdMulLin B T x (fdSnocB B T g y b) = fdSnocB B T g (fdMulLin B T x y) b := by
  refine fdCarrier_induction y (by simp) (fun _ _ h1 h2 ↦ by simp [h1, h2])
    (fun r _ h ↦ by simp [h]) fun u ↦ ?_
  refine fd_basis_linear_ext B
    (f := (fdMulLin B T x).comp (fdSnocB B T g (fdOfWord B T u)))
    (g := fdSnocB B T g (fdMulLin B T x (fdOfWord B T u))) (fun α ↦ ?_) b
  simp only [LinearMap.comp_apply, fdSnocB_ofWord_basis, fdSingleSnoc]
  split_ifs with h
  · simp [fdMulLin_ofWord, fdMulWordRight, fdMulWordRightAux]
  · rw [map_zero, fdMulLin_ofWord]
    have hzero : ∀ z : FDDrinCarrier B T, (∀ v ∈ z.support, v.1.rightV = u.1.rightV) →
        fdSnocB B T g z (B.basis α) = 0 := fun z hz ↦ by
      rw [← Finsupp.sum_single z, Finsupp.sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      rw [show Finsupp.single v (z v) = z v • fdOfWord B T v by simp [fdOfWord],
        map_smul, LinearMap.smul_apply, fdSnocB_ofWord_basis, fdSingleSnoc,
        dif_neg (by rw [hz v hv]; exact h), smul_zero]
    exact (hzero _ (fdMulWordRight_support_rightV u x)).symm

lemma fdSnocB_mulRightB_idem (g : FDDrinGen T) (x : FDDrinCarrier B T) (b : B.toDGA.A) :
    fdSnocB B T g (fdMulRightB B T x (B.idem g.leftV)) b = fdSnocB B T g x b := by
  refine fdCarrier_induction x (by simp) (fun _ _ h1 h2 ↦ by simp [h1, h2])
    (fun r _ h ↦ by simp [h]) fun u ↦ ?_
  rw [fdMulRightB_ofWord_idem]
  split_ifs with h
  · rfl
  · rw [map_zero, LinearMap.zero_apply, fdSnocB_ofWord_eq_zero_of_ne h]

lemma fdSnocB_idem_right (g : FDDrinGen T) (x : FDDrinCarrier B T) (b : B.toDGA.A) :
    fdSnocB B T g x (B.idem g.rightV * b) = fdSnocB B T g x b := by
  refine fd_basis_linear_ext B
    (f := (fdSnocB B T g x).comp (LinearMap.mulLeft R (B.idem g.rightV)))
    (g := fdSnocB B T g x) (fun α ↦ ?_) b
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, fd_idem_mul_basis]
  split_ifs with h
  · rfl
  · rw [map_zero, fdSnocB_basis_eq_zero_of_ne x h]

lemma fdMulLin_ofGen (x : FDDrinCarrier B T) (g : FDDrinGen T) :
    fdMulLin B T x (fdOfGen B T g) = fdSnocB B T g x 1 := by
  rw [fdOfGen, fdMulLin_snocB, fdMulLin_ofB, fdSnocB_mulRightB_idem,
    ← fdSnocB_idem_right g x 1, mul_one]

lemma fdMulLin_assoc (x y z : FDDrinCarrier B T) :
    fdMulLin B T (fdMulLin B T x y) z = fdMulLin B T x (fdMulLin B T y z) := by
  refine fdCarrier_induction z (by simp) (fun _ _ h1 h2 ↦ by simp [h1, h2])
    (fun r _ h ↦ by simp [h]) fun w ↦ ?_
  rcases w with ⟨w, hw⟩
  induction w with
  | nil α =>
    rw [← fdOfB_basis (T := T) α]
    rw [fdMulLin_ofB, fdMulLin_ofB]
    refine fdCarrier_induction y (by simp) (fun _ _ h1 h2 ↦ by simp [h1, h2])
      (fun r _ h ↦ by simp [h]) fun v ↦ ?_
    rcases v with ⟨β | ⟨u, g, β⟩, hw_v⟩
    · rw [← fdOfB_basis β, fdMulLin_ofB, fdMulRightB_assoc, fdMulRightB_ofB, fdMulLin_ofB]
    · rcases hw_v with ⟨hu, h1, h2⟩
      have hv : fdOfWord B T ⟨.snoc u g β, ⟨hu, h1, h2⟩⟩ =
          fdSnocB B T g (fdOfWord B T ⟨u, hu⟩) (B.basis β) := by
        simp [fdSnocB_ofWord_basis, fdSingleSnoc, h1, h2]
      rw [hv, fdMulLin_snocB, fdMulRightB_snocB, fdMulRightB_snocB, fdMulLin_snocB]
  | snoc u g α ih =>
    rcases hw with ⟨hu, h1, h2⟩
    have hw' : fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩ =
        fdSnocB B T g (fdOfWord B T ⟨u, hu⟩) (B.basis α) := by
      simp [fdSnocB_ofWord_basis, fdSingleSnoc, h1, h2]
    rw [hw', fdMulLin_snocB, fdMulLin_snocB, fdMulLin_snocB, ih hu]

lemma fdMulLin_one_left (y : FDDrinCarrier B T) :
    fdMulLin B T (fdOfB B T 1) y = y := by
  refine fdCarrier_induction y (by simp) (fun _ _ h1 h2 ↦ by simp [h1, h2])
    (fun r _ h ↦ by simp [h]) fun w ↦ ?_
  rcases w with ⟨w, hw⟩
  induction w with
  | nil α =>
    rw [← fdOfB_basis α, fdMulLin_ofB, fdMulRightB_ofB, one_mul]
  | snoc u g α ih =>
    rcases hw with ⟨hu, h1, h2⟩
    have hw' : fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩ =
        fdSnocB B T g (fdOfWord B T ⟨u, hu⟩) (B.basis α) := by
      simp [fdSnocB_ofWord_basis, fdSingleSnoc, h1, h2]
    rw [hw', fdMulLin_snocB, ih hu]

lemma fdMulLin_one_right (x : FDDrinCarrier B T) :
    fdMulLin B T x (fdOfB B T 1) = x := by
  rw [fdMulLin_ofB, fdMulRightB_one]

/-- Ring structure on `FDDrinCarrier B T`. -/
@[instance_reducible]
def fdDrinRing (B : FiniteDirectedDGA R) (T : ι → FDDrinfeldTest B) :
    Ring (FDDrinCarrier B T) :=
  { (inferInstance : AddCommGroup (FDDrinCarrier B T)) with
    mul := fun x y ↦ fdMulLin B T x y
    one := fdOfB B T 1
    mul_assoc := fdMulLin_assoc
    one_mul := fdMulLin_one_left
    mul_one := fdMulLin_one_right
    left_distrib := fun x y z ↦ map_add (fdMulLin B T x) y z
    right_distrib := fun x y z ↦ by
      change (fdMulLin B T (x + y)) z = fdMulLin B T x z + fdMulLin B T y z
      rw [map_add, LinearMap.add_apply]
    zero_mul := fun x ↦ by change (fdMulLin B T 0) x = 0; simp
    mul_zero := fun x ↦ map_zero (fdMulLin B T x) }

/-- `R`-algebra structure on `FDDrinCarrier B T`. -/
@[instance_reducible]
def fdDrinAlgebra (B : FiniteDirectedDGA R) (T : ι → FDDrinfeldTest B) :
    letI := fdDrinRing B T
    Algebra R (FDDrinCarrier B T) :=
  letI := fdDrinRing B T
  Algebra.ofModule (fun r x y ↦ by change fdMulLin B T (r • x) y = r • fdMulLin B T x y; simp)
    (fun r x y ↦ by change fdMulLin B T x (r • y) = r • fdMulLin B T x y; simp)

/-- Degree-`m` submodule of `FDDrinCarrier B T`. -/
def fdDrinGrading (B : FiniteDirectedDGA R) (T : ι → FDDrinfeldTest B) (m : ℤ) :
    Submodule R (FDDrinCarrier B T) where
  carrier := { x | ∀ w ∈ x.support, w.1.deg = m }
  zero_mem' _ hw := absurd hw (by simp)
  add_mem' {x y} hx hy w hw := by
    classical
    exact (Finset.mem_union.mp (Finsupp.support_add hw)).elim (hx w) (hy w)
  smul_mem' _ _ hx w hw := hx w (Finsupp.support_smul hw)

lemma fdOfWord_mem (w : FDDrinBasis B T) :
    fdOfWord B T w ∈ fdDrinGrading B T w.1.deg := by
  intro w' hw'
  classical
  rw [fdOfWord, Finsupp.mem_support_iff, Finsupp.single_apply] at hw'
  split_ifs at hw' with h
  · rw [← h]
  · exact absurd rfl hw'

lemma fdSingle_mem (w : FDDrinBasis B T) (r : R) :
    Finsupp.single w r ∈ fdDrinGrading B T w.1.deg := by
  rw [show Finsupp.single w r = r • fdOfWord B T w by simp [fdOfWord]]
  exact Submodule.smul_mem _ r (fdOfWord_mem w)

lemma fdOfB_mem {m : ℤ} {b : B.toDGA.A} (hb : b ∈ B.toDGA.grading m) :
    fdOfB B T b ∈ fdDrinGrading B T m := by
  rw [← B.basis.sum_repr b, map_sum]
  refine Submodule.sum_mem _ fun α _ ↦ ?_
  by_cases h0 : B.basis.repr b α = 0
  · simp [h0]
  · rw [map_smul, fdOfB_basis]
    have hdeg : B.basisDeg α = m := (B.mem_grading_iff_basis m b).mp hb α h0
    exact hdeg ▸ Submodule.smul_mem _ _ (fdOfWord_mem ⟨.nil α, trivial⟩)

lemma fdSnocB_mem {m n : ℤ} {x : FDDrinCarrier B T} {g : FDDrinGen T} {b : B.toDGA.A}
    (hx : x ∈ fdDrinGrading B T m) (hb : b ∈ B.toDGA.grading n) :
    fdSnocB B T g x b ∈ fdDrinGrading B T (m + g.deg + n) := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine Submodule.sum_mem _ fun u hu ↦ ?_
  rw [show Finsupp.single u (x u) = x u • fdOfWord B T u by simp [fdOfWord],
    map_smul, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  rw [← B.basis.sum_repr b, map_sum]
  refine Submodule.sum_mem _ fun α _ ↦ ?_
  by_cases h0 : B.basis.repr b α = 0
  · simp [h0]
  · rw [map_smul, fdSnocB_ofWord_basis, fdSingleSnoc]
    refine Submodule.smul_mem _ _ ?_
    split_ifs with h
    · have hu_d : u.1.deg = m := hx u hu
      have hα_d : B.basisDeg α = n := (B.mem_grading_iff_basis n b).mp hb α h0
      exact (show u.1.deg + g.deg + B.basisDeg α = m + g.deg + n by rw [hu_d, hα_d]) ▸
        fdOfWord_mem ⟨.snoc u.1 g α, ⟨u.2, h.1, h.2⟩⟩
    · exact Submodule.zero_mem _

lemma fdMulRightB_mem {m n : ℤ} {x : FDDrinCarrier B T} {b : B.toDGA.A}
    (hx : x ∈ fdDrinGrading B T m) (hb : b ∈ B.toDGA.grading n) :
    fdMulRightB B T x b ∈ fdDrinGrading B T (m + n) := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • fdOfWord B T w by simp [fdOfWord],
    map_smul, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  have hwd : w.1.deg = m := hx w hw
  rcases w with ⟨α | ⟨u, g, α⟩, hw_v⟩
  · rw [fdMulRightB_nil]
    exact fdOfB_mem (hwd ▸ SetLike.mul_mem_graded (B.basis_mem α) hb)
  · rcases hw_v with ⟨hu, h1, h2⟩
    rw [fdMulRightB_snoc u g α hu h1 h2]
    have hmul := SetLike.mul_mem_graded (B.basis_mem α) hb
    exact (show u.deg + g.deg + (B.basisDeg α + n) = m + n by
      change u.deg + g.deg + B.basisDeg α = m at hwd; omega) ▸
      fdSnocB_mem (fdOfWord_mem ⟨u, hu⟩) hmul

lemma fdMulWordRight_mem (w : FDDrinBasis B T) {m : ℤ} {x : FDDrinCarrier B T}
    (hx : x ∈ fdDrinGrading B T m) :
    fdMulWordRight B T w x ∈ fdDrinGrading B T (m + w.1.deg) := by
  rcases w with ⟨w, hw⟩
  induction w with
  | nil α => exact fdMulRightB_mem hx (B.basis_mem α)
  | snoc u g α ih =>
    rcases hw with ⟨hu, _, _⟩
    exact (show m + u.deg + g.deg + B.basisDeg α = m + (u.deg + g.deg + B.basisDeg α) by omega) ▸
      fdSnocB_mem (ih hu) (B.basis_mem α)

lemma fdMulLin_mem {m n : ℤ} {x y : FDDrinCarrier B T}
    (hx : x ∈ fdDrinGrading B T m) (hy : y ∈ fdDrinGrading B T n) :
    fdMulLin B T x y ∈ fdDrinGrading B T (m + n) := by
  rw [← Finsupp.sum_single y, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [show Finsupp.single w (y w) = y w • fdOfWord B T w by simp [fdOfWord], map_smul,
    fdMulLin_ofWord]
  exact Submodule.smul_mem _ _ (hy w hw ▸ fdMulWordRight_mem w hx)

lemma fdOfGen_mem (g : FDDrinGen T) :
    fdOfGen B T g ∈ fdDrinGrading B T g.deg := by
  have h := fdSnocB_mem (T := T) (g := g) (fdOfB_mem (B.idem_deg0 g.leftV)) (B.idem_deg0 g.rightV)
  simpa [fdOfGen] using h

/-- Direct sum decomposition for `fdDrinGrading B T`. -/
@[instance_reducible]
def fdDrinDecomposition (B : FiniteDirectedDGA R) (T : ι → FDDrinfeldTest B) :
    DirectSum.Decomposition (fdDrinGrading B T) where
  decompose' x := x.sum fun w r ↦
    DirectSum.of (fun m : ℤ ↦ fdDrinGrading B T m) w.1.deg
      ⟨Finsupp.single w r, fdSingle_mem w r⟩
  left_inv x := by
    change DirectSum.coeAddMonoidHom (fdDrinGrading B T) (Finsupp.sum x _) = x
    rw [Finsupp.sum, map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact Finsupp.sum_single x
  right_inv y := by
    let f : FDDrinCarrier B T →+ ⨁ m : ℤ, fdDrinGrading B T m :=
      { toFun := fun x ↦ x.sum fun w r ↦
          DirectSum.of (fun m : ℤ ↦ fdDrinGrading B T m) w.1.deg
            ⟨Finsupp.single w r, fdSingle_mem w r⟩
        map_zero' := by simp
        map_add' := fun a b ↦ by
          rw [Finsupp.sum_add_index']
          · intro w
            rw [show (⟨Finsupp.single w 0, fdSingle_mem w 0⟩ : fdDrinGrading B T w.1.deg) = 0 from
              Subtype.ext (by simp), map_zero]
          · intro w r₁ r₂
            rw [← map_add]; congr 1; exact Subtype.ext (by simp [Finsupp.single_add]) }
    change f (DirectSum.coeAddMonoidHom (fdDrinGrading B T) y) = y
    induction y using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | of m z =>
      rw [DirectSum.coeAddMonoidHom_of]
      change ∑ w ∈ z.1.support, DirectSum.of (fun k : ℤ ↦ fdDrinGrading B T k) w.1.deg
        ⟨Finsupp.single w (z.1 w), fdSingle_mem w (z.1 w)⟩ = _
      have hof : ∀ (k : ℤ) (hk : k = m) (v : FDDrinCarrier B T)
          (hv1 : v ∈ fdDrinGrading B T k) (hv2 : v ∈ fdDrinGrading B T m),
          DirectSum.of (fun j : ℤ ↦ fdDrinGrading B T j) k ⟨v, hv1⟩ =
          DirectSum.of (fun j : ℤ ↦ fdDrinGrading B T j) m ⟨v, hv2⟩ := by
        rintro _ rfl _ _ _; rfl
      rw [← Finset.sum_attach]
      have hterm : ∀ w ∈ z.1.support.attach,
          DirectSum.of (fun k : ℤ ↦ fdDrinGrading B T k) w.1.1.deg
            ⟨Finsupp.single w.1 (z.1 w.1), fdSingle_mem w.1 (z.1 w.1)⟩ =
          DirectSum.of (fun k : ℤ ↦ fdDrinGrading B T k) m
            ⟨Finsupp.single w.1 (z.1 w.1), by
              have hmem := fdSingle_mem w.1 (z.1 w.1); rwa [z.2 w.1 w.2] at hmem⟩ :=
        fun w _ ↦ hof _ (z.2 w.1 w.2) _ _ _
      rw [Finset.sum_congr rfl hterm, ← map_sum]
      congr 1; apply Subtype.ext
      simp only [Submodule.coe_sum, Finset.sum_attach (f := fun w ↦ Finsupp.single w (z.1 w))]
      exact Finsupp.sum_single z.1

/-- Graded algebra instance on `FDDrinCarrier B T`. -/
@[instance_reducible]
def fdDrinGradedAlgebra (B : FiniteDirectedDGA R) (T : ι → FDDrinfeldTest B) :
    letI := fdDrinRing B T
    letI := fdDrinAlgebra B T
    GradedAlgebra (fdDrinGrading B T) :=
  letI := fdDrinRing B T
  letI := fdDrinAlgebra B T
  letI := fdDrinDecomposition B T
  { one_mem := fdOfB_mem (SetLike.one_mem_graded B.toDGA.grading)
    mul_mem := fun _ _ _ _ hx hy ↦ fdMulLin_mem hx hy }

end Algebra

/-! ## Section 3: Differential, Leibniz rule, `d² = 0`, and `fdDrinAlg` -/

section Differential

variable {R : Type} [CommRing R] {B : FiniteDirectedDGA R} {ι : Type} (T : ι → FDDrinfeldTest B)

attribute [local instance] fdDrinRing fdDrinAlgebra fdDrinDecomposition fdDrinGradedAlgebra

/-- Boundary of a Drinfeld generator `h_{k, a, b}` in `FDDrinCarrier B T`. -/
def fdDrinGenBoundary (k : ι) (a b : Fin (T k).size) : FDDrinCarrier B T :=
  (if a = b then fdSign (T k) a • fdOfB B T (B.idem ((T k).vert a)) else 0)
  - fdSign (T k) a • ∑ c, fdMulLin B T (fdOfB B T ((T k).delta a c)) (fdOfGen B T ⟨k, c, b⟩)
  - fdSign (T k) a • ∑ c, fdMulLin B T (fdOfGen B T ⟨k, a, c⟩) (fdOfB B T ((T k).delta c b))

/-- Differential on a valid alternating word, defined recursively via the Leibniz rule. -/
def fdDrinDWordAux : ∀ w : FDDrinWord B T, w.Valid → FDDrinCarrier B T
  | .nil α, _ => fdOfB B T (B.toDGA.d (B.basis α))
  | .snoc u g α, ⟨hu, _, _⟩ =>
    fdSnocB B T g (fdDrinDWordAux u hu) (B.basis α)
    + (u.deg.negOnePow : ℤ) •
        fdMulRightB B T (fdMulLin B T (fdOfWord B T ⟨u, hu⟩) (fdDrinGenBoundary T g.1 g.2.1 g.2.2))
          (B.basis α)
    + ((u.deg + g.deg).negOnePow : ℤ) •
        fdSnocB B T g (fdOfWord B T ⟨u, hu⟩) (B.toDGA.d (B.basis α))

/-- Differential on a valid alternating word. -/
abbrev fdDrinDWord (w : FDDrinBasis B T) : FDDrinCarrier B T :=
  fdDrinDWordAux T w.1 w.2

/-- The `R`-linear differential on `FDDrinCarrier B T`. -/
def fdDrinD : FDDrinCarrier B T →ₗ[R] FDDrinCarrier B T :=
  fdLiftWord B T (fdDrinDWord T)

lemma fdDrinD_ofWord (w : FDDrinBasis B T) :
    fdDrinD T (fdOfWord B T w) = fdDrinDWord T w :=
  fdLiftWord_ofWord _ w

lemma fdDrinD_ofB (b : B.toDGA.A) :
    fdDrinD T (fdOfB B T b) = fdOfB B T (B.toDGA.d b) := by
  refine fd_basis_linear_ext B
    (f := (fdDrinD T).comp (fdOfB B T)) (g := (fdOfB B T).comp B.toDGA.d) (fun α ↦ ?_) b
  simp [fdOfB_basis, fdDrinD_ofWord, fdDrinDWord, fdDrinDWordAux]

lemma fdOfB_mul (a b : B.toDGA.A) :
    fdOfB B T a * fdOfB B T b = fdOfB B T (a * b) :=
  (fdMulLin_ofB _ _).trans (fdMulRightB_ofB a b)

lemma fdMul_ofGen_eq (x : FDDrinCarrier B T) (g : FDDrinGen T) :
    x * fdOfGen B T g = fdSnocB B T g x 1 :=
  fdMulLin_ofGen x g

lemma fdMul_ofB_eq (x : FDDrinCarrier B T) (b : B.toDGA.A) :
    x * fdOfB B T b = fdMulRightB B T x b :=
  fdMulLin_ofB x b

lemma fdSnocB_eq_mul (x : FDDrinCarrier B T) (g : FDDrinGen T) (b : B.toDGA.A) :
    fdSnocB B T g x b = x * fdOfGen B T g * fdOfB B T b := by
  rw [fdMul_ofGen_eq, fdMul_ofB_eq, fdMulRightB_snocB, one_mul]

lemma fdOfGen_left (g : FDDrinGen T) :
    fdOfB B T (B.idem g.leftV) * fdOfGen B T g = fdOfGen B T g := by
  rw [fdMul_ofGen_eq, fdOfGen, ← fdSnocB_idem_right g _ 1, mul_one]

lemma fdOfGen_right (g : FDDrinGen T) :
    fdOfGen B T g * fdOfB B T (B.idem g.rightV) = fdOfGen B T g := by
  rw [fdOfGen, fdMul_ofB_eq, fdMulRightB_snocB, B.idem_self]

lemma fdDrinGenBoundary_left (k : ι) (a b : Fin (T k).size) :
    fdOfB B T (B.idem ((T k).vert a)) * fdDrinGenBoundary T k a b =
      fdDrinGenBoundary T k a b := by
  change fdOfB B T (B.idem ((T k).vert a)) * _ = _
  simp only [fdDrinGenBoundary, mul_sub, mul_smul_comm, Finset.mul_sum]
  congr 1
  · congr 1
    · split_ifs
      · rw [mul_smul_comm, fdOfB_mul, B.idem_self]
      · rw [mul_zero]
    · refine congrArg _ (Finset.sum_congr rfl fun c _ ↦ ?_)
      change fdOfB B T (B.idem _) * (fdOfB B T _ * fdOfGen B T _) = fdOfB B T _ * fdOfGen B T _
      rw [← mul_assoc, fdOfB_mul, (T k).delta_left]
  · refine congrArg _ (Finset.sum_congr rfl fun c _ ↦ ?_)
    change fdOfB B T (B.idem _) * (fdOfGen B T ⟨k, a, c⟩ * fdOfB B T _) =
      fdOfGen B T ⟨k, a, c⟩ * fdOfB B T _
    rw [← mul_assoc, fdOfGen_left T ⟨k, a, c⟩]

lemma fdDrinGenBoundary_right (k : ι) (a b : Fin (T k).size) :
    fdDrinGenBoundary T k a b * fdOfB B T (B.idem ((T k).vert b)) =
      fdDrinGenBoundary T k a b := by
  simp only [fdDrinGenBoundary, sub_mul, smul_mul_assoc, Finset.sum_mul]
  congr 1
  · congr 1
    · split_ifs with h
      · rw [h, smul_mul_assoc, fdOfB_mul, B.idem_self]
      · rw [zero_mul]
    · refine congrArg _ (Finset.sum_congr rfl fun c _ ↦ ?_)
      change (fdOfB B T _ * fdOfGen B T ⟨k, c, b⟩) * fdOfB B T (B.idem _) =
        fdOfB B T _ * fdOfGen B T ⟨k, c, b⟩
      rw [mul_assoc, fdOfGen_right T ⟨k, c, b⟩]
  · refine congrArg _ (Finset.sum_congr rfl fun c _ ↦ ?_)
    change (fdOfGen B T _ * fdOfB B T _) * fdOfB B T (B.idem _) = fdOfGen B T _ * fdOfB B T _
    rw [mul_assoc, fdOfB_mul, (T k).delta_right]

lemma fdDrinGenBoundary_mem (k : ι) (a b : Fin (T k).size) :
    fdDrinGenBoundary T k a b ∈ fdDrinGrading B T ((T k).deg b - (T k).deg a - 1 + 1) := by
  refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
  · split_ifs with h
    · rw [h]
      exact (show (0 : ℤ) = (T k).deg b - (T k).deg b - 1 + 1 by ring) ▸
        Submodule.smul_of_tower_mem _ _ (fdOfB_mem (B.idem_deg0 _))
    · exact Submodule.zero_mem _
  · refine Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun c _ ↦ ?_)
    have hm := fdMulLin_mem (fdOfB_mem ((T k).delta_mem a c)) (fdOfGen_mem (T := T) ⟨k, c, b⟩)
    exact (show (T k).deg c - (T k).deg a + 1 + ((T k).deg b - (T k).deg c - 1) =
      (T k).deg b - (T k).deg a - 1 + 1 by ring) ▸ hm
  · refine Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun c _ ↦ ?_)
    have hm := fdMulLin_mem (fdOfGen_mem (T := T) ⟨k, a, c⟩) (fdOfB_mem ((T k).delta_mem c b))
    exact (show (T k).deg c - (T k).deg a - 1 + ((T k).deg b - (T k).deg c + 1) =
      (T k).deg b - (T k).deg a - 1 + 1 by ring) ▸ hm

lemma fdDrinDWord_support_rightV (w : FDDrinBasis B T) :
    ∀ z ∈ (fdDrinDWord T w).support, z.1.rightV = w.1.rightV := by
  have hsnoc : ∀ (g : FDDrinGen T) (x : FDDrinCarrier B T) (b : B.toDGA.A) (v : Fin B.numVertices),
      (∀ γ, B.basis.repr b γ ≠ 0 → B.basisTgt γ = v) →
      ∀ z ∈ (fdSnocB B T g x b).support, z.1.rightV = v := by
    intro g x b v hv z hz
    rw [← B.basis.sum_repr b, map_sum, Finsupp.mem_support_iff, fd_finsupp_sum_apply] at hz
    obtain ⟨γ, _, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    rw [map_smul, Finsupp.smul_apply] at hγ
    have hγ0 : B.basis.repr b γ ≠ 0 := left_ne_zero_of_mul (by simpa using hγ)
    have hsup : z ∈ (fdSnocB B T g x (B.basis γ)).support :=
      Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul (by simpa using hγ))
    revert hsup; refine fdCarrier_induction x (by simp) (fun _ _ h1 h2 h ↦ ?_) (fun _ _ h1 h ↦ ?_)
      fun u h ↦ ?_
    · rw [map_add, LinearMap.add_apply] at h
      classical
      exact (Finset.mem_union.mp (Finsupp.support_add h)).elim h1 h2
    · rw [map_smul, LinearMap.smul_apply] at h
      exact h1 (Finsupp.support_smul h)
    · rw [fdSnocB_ofWord_basis, fdSingleSnoc] at h
      split_ifs at h with h'
      · classical
        simp only [fdOfWord, Finsupp.mem_support_iff, Finsupp.single_apply] at h
        split_ifs at h with hEq
        · subst hEq; exact hv γ hγ0
        · exact absurd rfl h
      · simp at h
  rcases w with ⟨α | ⟨u, g, α⟩, hw_v⟩
  · intro z hz
    classical
    dsimp only [fdDrinDWord, fdDrinDWordAux] at hz
    rw [← B.basis.sum_repr (B.toDGA.d (B.basis α)), map_sum,
      Finsupp.mem_support_iff, fd_finsupp_sum_apply] at hz
    obtain ⟨β, _, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    rw [map_smul, fdOfB_basis, fdOfWord, Finsupp.smul_apply, Finsupp.single_apply] at hβ
    split_ifs at hβ with hEq
    · subst hEq
      exact (fd_repr_d_basis_ne_zero B (by simpa using hβ)).2.1
    · simp at hβ
  · rcases hw_v with ⟨hu, h1, h2⟩
    intro z hz
    dsimp only [fdDrinDWord, fdDrinDWordAux] at hz
    classical
    rcases Finset.mem_union.mp (Finsupp.support_add hz) with hz1 | hz2
    · rcases Finset.mem_union.mp (Finsupp.support_add hz1) with ha | hb
      · exact hsnoc g _ (B.basis α) (B.basisTgt α) (fun γ hγ ↦ by
          rw [B.basis.repr_self, Finsupp.single_apply] at hγ
          split_ifs at hγ with hEq
          · rw [← hEq]
          · exact absurd rfl hγ) z ha
      · exact fdMulRightB_support_rightV _ z (Finsupp.support_smul hb)
    · exact hsnoc g _ (B.toDGA.d (B.basis α)) (B.basisTgt α)
        (fun γ hγ ↦ (fd_repr_d_basis_ne_zero B hγ).2.1) z (Finsupp.support_smul hz2)

lemma fdDrinD_mem_aux (w : FDDrinBasis B T) :
    fdDrinDWord T w ∈ fdDrinGrading B T (w.1.deg + 1) := by
  rcases w with ⟨w, hw⟩
  induction w with
  | nil α => exact fdOfB_mem (B.toDGA.d_mem _ _ (B.basis_mem α))
  | snoc u g α ih =>
    rcases hw with ⟨hu, _, _⟩
    dsimp only [fdDrinDWord, fdDrinDWordAux]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact (show u.deg + 1 + g.deg + B.basisDeg α = u.deg + g.deg + B.basisDeg α + 1 by ring) ▸
        fdSnocB_mem (ih hu) (B.basis_mem α)
    · refine Submodule.smul_of_tower_mem _ _ ?_
      have hm := fdMulRightB_mem (fdMulLin_mem (fdOfWord_mem ⟨u, hu⟩)
        (fdDrinGenBoundary_mem T g.1 g.2.1 g.2.2)) (B.basis_mem α)
      exact (show u.deg + (g.deg + 1) + B.basisDeg α = u.deg + g.deg + B.basisDeg α + 1 by ring) ▸ hm
    · refine Submodule.smul_of_tower_mem _ _ ?_
      exact (show u.deg + g.deg + (B.basisDeg α + 1) = u.deg + g.deg + B.basisDeg α + 1 by ring) ▸
        fdSnocB_mem (fdOfWord_mem ⟨u, hu⟩) (B.toDGA.d_mem _ _ (B.basis_mem α))

lemma fdDrinD_mem (m : ℤ) (x : FDDrinCarrier B T) (hx : x ∈ fdDrinGrading B T m) :
    fdDrinD T x ∈ fdDrinGrading B T (m + 1) := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • fdOfWord B T w by simp [fdOfWord], map_smul,
    fdDrinD_ofWord]
  exact Submodule.smul_mem _ _ (hx w hw ▸ fdDrinD_mem_aux T w)

lemma fdDrinD_snocB {m : ℤ} {x : FDDrinCarrier B T} (hx : x ∈ fdDrinGrading B T m)
    (g : FDDrinGen T) (b : B.toDGA.A) :
    fdDrinD T (fdSnocB B T g x b) =
      fdSnocB B T g (fdDrinD T x) b
      + (m.negOnePow : ℤ) • (x * fdDrinGenBoundary T g.1 g.2.1 g.2.2 * fdOfB B T b)
      + ((m + g.deg).negOnePow : ℤ) • fdSnocB B T g x (B.toDGA.d b) := by
  rw [← Finsupp.sum_single x, Finsupp.sum]
  simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, Finset.sum_mul, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hud : u.1.deg = m := hx u hu
  rw [show Finsupp.single u (x u) = x u • fdOfWord B T u by simp [fdOfWord]]
  simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, ← smul_comm (x u), ← smul_add]
  congr 1
  rw [← B.basis.sum_repr b]
  simp only [map_sum, mul_add, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [map_smul, mul_smul_comm, ← smul_comm (B.basis.repr b α), ← smul_add]
  congr 1
  rw [fdSnocB_ofWord_basis, fdSingleSnoc, ← hud]
  split_ifs with h
  · rw [fdDrinD_ofWord, fdDrinD_ofWord, fdDrinDWord]
    change fdDrinDWordAux T (u.1.snoc g α) ⟨u.2, h.1, h.2⟩ = _
    simp only [fdDrinDWordAux, fdMul_ofB_eq, fdDrinDWord]
    rfl
  · rw [map_zero]
    by_cases h1 : u.1.rightV = g.leftV
    · have h2 : g.rightV ≠ B.basisSrc α := fun h2 ↦ h ⟨h1, h2⟩
      have t1 : fdSnocB B T g (fdDrinD T (fdOfWord B T u)) (B.basis α) = 0 :=
        fdSnocB_basis_eq_zero_of_ne _ h2
      have t2 : fdOfWord B T u * fdDrinGenBoundary T g.1 g.2.1 g.2.2 *
          fdOfB B T (B.basis α) = 0 := by
        rw [← fdDrinGenBoundary_right T g.1 g.2.1 g.2.2, mul_assoc, mul_assoc _ (fdOfB B T _),
          fdOfB_mul, fd_idem_mul_basis, if_neg h2, map_zero, mul_zero, mul_zero]
      have t3 : fdSnocB B T g (fdOfWord B T u) (B.toDGA.d (B.basis α)) = 0 := by
        rw [← B.basis.sum_repr (B.toDGA.d (B.basis α)), map_sum]
        refine Finset.sum_eq_zero fun β _ ↦ ?_
        by_cases hβ : B.basis.repr (B.toDGA.d (B.basis α)) β = 0
        · simp [hβ]
        · rw [map_smul, fdSnocB_basis_eq_zero_of_ne _ (by
            rw [(fd_repr_d_basis_ne_zero B hβ).1]; exact h2), smul_zero]
      simp [t1, t2, t3]
    · have t1 : fdSnocB B T g (fdDrinD T (fdOfWord B T u)) (B.basis α) = 0 := by
        rw [fdDrinD_ofWord, ← Finsupp.sum_single (fdDrinDWord T u), Finsupp.sum, map_sum,
          LinearMap.coe_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun z hz ↦ ?_
        rw [show Finsupp.single z (fdDrinDWord T u z) = fdDrinDWord T u z • fdOfWord B T z by simp [fdOfWord], map_smul,
          LinearMap.smul_apply, fdSnocB_ofWord_eq_zero_of_ne
            (by rw [fdDrinDWord_support_rightV T u z hz]; exact h1), smul_zero]
      have t2 : fdOfWord B T u * fdDrinGenBoundary T g.1 g.2.1 g.2.2 *
          fdOfB B T (B.basis α) = 0 := by
        rw [← fdDrinGenBoundary_left T g.1 g.2.1 g.2.2, ← mul_assoc (fdOfWord B T u),
          fdMul_ofB_eq (x := fdOfWord B T u), fdMulRightB_ofWord_idem, if_neg h1,
          zero_mul, zero_mul]
      have t3 : fdSnocB B T g (fdOfWord B T u) (B.toDGA.d (B.basis α)) = 0 :=
        fdSnocB_ofWord_eq_zero_of_ne h1 _
      simp [t1, t2, t3]

lemma fdDrinD_ofGen (k : ι) (a b : Fin (T k).size) :
    fdDrinD T (fdOfGen B T ⟨k, a, b⟩) = fdDrinGenBoundary T k a b := by
  rw [fdOfGen, fdDrinD_snocB T (fdOfB_mem (B.idem_deg0 _)), fdDrinD_ofB, B.idem_d, B.idem_d,
    map_zero, map_zero, LinearMap.zero_apply, map_zero, zero_add, smul_zero, add_zero,
    Int.negOnePow_zero, Units.val_one, one_zsmul, fdDrinGenBoundary_left, fdDrinGenBoundary_right]

lemma fdDrinD_mul_ofB {m : ℤ} {x : FDDrinCarrier B T} (hx : x ∈ fdDrinGrading B T m)
    (b : B.toDGA.A) :
    fdDrinD T (x * fdOfB B T b) =
      fdDrinD T x * fdOfB B T b + (m.negOnePow : ℤ) • (x * fdOfB B T (B.toDGA.d b)) := by
  rw [← Finsupp.sum_single x, Finsupp.sum]
  simp only [Finset.sum_mul, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hwd : w.1.deg = m := hx w hw
  rw [show Finsupp.single w (x w) = x w • fdOfWord B T w by simp [fdOfWord]]
  simp only [smul_mul_assoc, map_smul, ← smul_comm (x w), ← smul_add]
  congr 1
  rw [← hwd]
  refine fd_basis_linear_ext B
    (f := (fdDrinD T).comp ((LinearMap.mulLeft R (fdOfWord B T w)).comp (fdOfB B T)))
    (g := ((LinearMap.mulLeft R (fdDrinD T (fdOfWord B T w))).comp (fdOfB B T)) +
      (w.1.deg.negOnePow : ℤ) • ((LinearMap.mulLeft R (fdOfWord B T w)).comp
        ((fdOfB B T).comp B.toDGA.d))) (fun β ↦ ?_) b
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
    LinearMap.smul_apply]
  rcases w with ⟨α | ⟨u, g, α⟩, hw_v⟩
  · rw [← fdOfB_basis (T := T) α]
    change fdDrinD T (fdOfB B T (B.basis α) * fdOfB B T (B.basis β)) =
      fdDrinD T (fdOfB B T (B.basis α)) * fdOfB B T (B.basis β) +
      ((B.basisDeg α).negOnePow : ℤ) • (fdOfB B T (B.basis α) * fdOfB B T (B.toDGA.d (B.basis β)))
    rw [fdOfB_mul, fdDrinD_ofB, fdDrinD_ofB, fdOfB_mul, fdOfB_mul,
      B.toDGA.leibniz _ _ _ _ (B.basis_mem α) (B.basis_mem β), map_add, map_zsmul]
  · rcases hw_v with ⟨hu, h1, h2⟩
    have hw' : fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩ =
        fdSnocB B T g (fdOfWord B T ⟨u, hu⟩) (B.basis α) := by
      simp [fdSnocB_ofWord_basis, fdSingleSnoc, h1, h2]
    rw [hw', fdMul_ofB_eq, fdMulRightB_snocB, fdDrinD_snocB T (fdOfWord_mem ⟨u, hu⟩),
      fdDrinD_snocB T (fdOfWord_mem ⟨u, hu⟩),
      B.toDGA.leibniz _ _ _ _ (B.basis_mem α) (B.basis_mem β),
      map_add, map_zsmul, smul_add, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
      fdMul_ofB_eq (x := fdSnocB B T g _ _), fdMulRightB_snocB,
      fdMul_ofB_eq (x := fdSnocB B T g _ _), fdMulRightB_snocB,
      mul_assoc _ (fdOfB B T (B.basis α)), fdOfB_mul]
    have hsm : fdSnocB B T g (fdOfWord B T ⟨u, hu⟩) (B.toDGA.d (B.basis β)) * fdOfB B T (B.basis α) =
        fdSnocB B T g (fdOfWord B T ⟨u, hu⟩) (B.toDGA.d (B.basis β) * B.basis α) := by
      rw [fdMul_ofB_eq, fdMulRightB_snocB]
    have hsm' : (fdOfB B T (B.basis α) : FDDrinCarrier B T) * fdOfB B T (B.toDGA.d (B.basis β)) =
        fdOfB B T (B.basis α * B.toDGA.d (B.basis β)) := fdOfB_mul T _ _
    simp only [FDDrinWord.deg, smul_smul, ← Units.val_mul, ← Int.negOnePow_add, add_assoc,
      fdSnocB_eq_mul T, mul_assoc, fdOfB_mul]

lemma fdDrinD_leibniz (m n : ℤ) (x y : FDDrinCarrier B T)
    (hx : x ∈ fdDrinGrading B T m) (_ : y ∈ fdDrinGrading B T n) :
    fdDrinD T (x * y) = fdDrinD T x * y + (m.negOnePow : ℤ) • (x * fdDrinD T y) := by
  refine fdCarrier_induction y (by simp) (fun _ _ h1 h2 ↦ by
      simp only [mul_add, map_add, smul_add, add_mul, h1, h2]; abel)
    (fun r _ h ↦ by simp only [mul_smul_comm, map_smul, smul_mul_assoc, ← smul_comm r, ← smul_add, h])
    fun w ↦ ?_
  rcases w with ⟨w, hw⟩
  induction w with
  | nil α =>
    have hnil : fdOfWord B T ⟨.nil α, hw⟩ = fdOfB B T (B.basis α) := (fdOfB_basis α).symm
    rw [hnil, fdDrinD_ofB]; exact fdDrinD_mul_ofB T hx (B.basis α)
  | snoc u g α ih =>
    rcases hw with ⟨hu, h1, h2⟩
    have hw' : fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩ =
        fdSnocB B T g (fdOfWord B T ⟨u, hu⟩) (B.basis α) := by
      simp [fdSnocB_ofWord_basis, fdSingleSnoc, h1, h2]
    have hmul : x * fdSnocB B T g (fdOfWord B T ⟨u, hu⟩) (B.basis α) =
        fdSnocB B T g (x * fdOfWord B T ⟨u, hu⟩) (B.basis α) := fdMulLin_snocB x _ g _
    have hxm : x * fdOfWord B T ⟨u, hu⟩ ∈ fdDrinGrading B T (m + u.deg) :=
      fdMulLin_mem hx (fdOfWord_mem ⟨u, hu⟩)
    rw [hw', hmul, fdDrinD_snocB T hxm, fdDrinD_snocB T (fdOfWord_mem ⟨u, hu⟩), ih hu]
    simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, mul_add,
      mul_smul_comm, smul_add, ← mul_assoc,
      smul_smul, ← Units.val_mul, ← Int.negOnePow_add, add_assoc]
    have hs1 : ∀ (c a : FDDrinCarrier B T) (b : B.toDGA.A),
        c * fdSnocB B T g a b = fdSnocB B T g (c * a) b := fun c a b ↦ fdMulLin_snocB c a g b
    rw [hs1, hs1, hs1]

lemma fdDrinD_genBoundary (k : ι) (a b : Fin (T k).size) :
    fdDrinD T (fdDrinGenBoundary T k a b) = 0 := by
  let δ := fun x y ↦ fdOfB B T ((T k).delta x y)
  let h := fun x y ↦ fdOfGen B T ⟨k, x, y⟩
  have hsq : ∀ (m : ℤ) (x : FDDrinCarrier B T),
      (m.negOnePow : ℤ) • ((m.negOnePow : ℤ) • x) = x := fun m x ↦ by
    rw [smul_smul, dSign_sq, one_zsmul]
  have hd_δ : ∀ x y, fdDrinD T (δ x y) = -(fdSign (T k) x • ∑ c, δ x c * δ c y) := by
    intro x y
    rw [fdDrinD_ofB]
    have hmc := congrArg (fdOfB B T) ((T k).mc x y)
    simp only [map_add, map_sum, ← fdOfB_mul, map_zsmul, map_zero] at hmc
    have h2 := congrArg (fdSign (T k) x • ·) hmc
    rw [smul_zero, smul_add, hsq] at h2
    exact eq_neg_of_add_eq_zero_right h2
  have hd_h : ∀ x y, fdDrinD T (h x y) = fdDrinGenBoundary T k x y := fdDrinD_ofGen T k
  have hδ_l : ∀ x y, fdOfB B T (B.idem ((T k).vert x)) * δ x y = δ x y := fun x y ↦ by
    rw [fdOfB_mul, (T k).delta_left]
  have hδ_r : ∀ x y, δ x y * fdOfB B T (B.idem ((T k).vert y)) = δ x y := fun x y ↦ by
    rw [fdOfB_mul, (T k).delta_right]
  have h0 : fdDrinD T (if a = b then fdSign (T k) a • fdOfB B T (B.idem ((T k).vert a)) else 0) =
      0 := by
    split_ifs
    · rw [map_zsmul, fdDrinD_ofB, B.idem_d, map_zero, smul_zero]
    · exact map_zero _
  have h1 : ∀ c : Fin (T k).size,
      fdSign (T k) a • fdDrinD T (δ a c * h c b) =
        -(∑ r, δ a r * δ r c * h c b)
        - (if c = b then δ a c else 0)
        + (∑ r, δ a c * δ c r * h r b)
        + (∑ r, δ a c * h c r * δ r b) := fun c ↦ by
    rw [fdDrinD_leibniz T _ _ _ _ (fdOfB_mem ((T k).delta_mem a c)) (fdOfGen_mem ⟨k, c, b⟩),
      hd_δ, hd_h, fdDrinGenBoundary, fd_negOnePow_sub_add_one]
    have hsc_e : δ a c * (if c = b then fdSign (T k) c • fdOfB B T (B.idem ((T k).vert c)) else 0) =
        if c = b then fdSign (T k) c • δ a c else 0 := by
      split_ifs with hcb
      · rw [mul_smul_comm, hδ_r]
      · rw [mul_zero]
    change fdSign (T k) a • (-(fdSign (T k) a • ∑ r, δ a r * δ r c) * h c b +
        -(((T k).deg a).negOnePow.1 * ((T k).deg c).negOnePow.1) •
          (δ a c * ((if c = b then fdSign (T k) c • fdOfB B T (B.idem ((T k).vert c)) else 0)
            - fdSign (T k) c • ∑ r, δ c r * h r b
            - fdSign (T k) c • ∑ r, h c r * δ r b))) = _
    rw [neg_mul, smul_add, smul_neg, smul_mul_assoc, hsq, Finset.sum_mul,
      mul_sub, mul_sub, hsc_e, neg_smul, smul_neg, ← smul_smul, hsq,
      smul_sub, smul_sub, mul_smul_comm, mul_smul_comm, hsq, hsq,
      Finset.mul_sum, Finset.mul_sum]
    simp_rw [← mul_assoc]
    split_ifs <;> simp only [hsq, smul_zero] <;> abel
  have h2 : ∀ c : Fin (T k).size,
      fdSign (T k) a • fdDrinD T (h a c * δ c b) =
        (if a = c then δ a b else 0)
        - (∑ r, δ a r * h r c * δ c b)
        - (∑ r, h a r * δ r c * δ c b)
        + (∑ r, h a c * δ c r * δ r b) := fun c ↦ by
    rw [fdDrinD_leibniz T _ _ _ _ (fdOfGen_mem ⟨k, a, c⟩) (fdOfB_mem ((T k).delta_mem c b)),
      hd_h, fdDrinGenBoundary, hd_δ, fd_negOnePow_sub_sub_one]
    have hsa_e : (if a = c then fdSign (T k) a • fdOfB B T (B.idem ((T k).vert a)) else 0) * δ c b =
        if a = c then fdSign (T k) a • δ a b else 0 := by
      split_ifs with hac
      · subst hac; rw [smul_mul_assoc, hδ_l]
      · rw [zero_mul]
    change fdSign (T k) a • (((if a = c then fdSign (T k) a • fdOfB B T (B.idem ((T k).vert a)) else 0)
        - fdSign (T k) a • ∑ r, δ a r * h r c
        - fdSign (T k) a • ∑ r, h a r * δ r c) * δ c b +
      -(((T k).deg a).negOnePow.1 * ((T k).deg c).negOnePow.1) •
        (h a c * -(fdSign (T k) c • ∑ r, δ c r * δ r b))) = _
    rw [sub_mul, sub_mul, hsa_e, smul_add, smul_sub, smul_sub,
      smul_mul_assoc, smul_mul_assoc, hsq, hsq,
      Finset.sum_mul, Finset.sum_mul,
      mul_neg, mul_smul_comm, smul_neg, neg_smul, neg_neg, ← smul_smul, hsq, hsq,
      Finset.mul_sum]
    simp_rw [← mul_assoc]
    split_ifs <;> simp only [hsq, smul_zero] <;> abel
  rw [fdDrinGenBoundary, map_sub, map_sub, h0, zero_sub, map_zsmul, map_zsmul, map_sum, map_sum,
    Finset.smul_sum, Finset.smul_sum]
  change -(∑ c, fdSign (T k) a • fdDrinD T (δ a c * h c b)) -
    ∑ c, fdSign (T k) a • fdDrinD T (h a c * δ c b) = 0
  simp_rw [h1, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun c r ↦ δ a r * δ r c * h c b)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun c r ↦ δ a c * h c r * δ r b)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun c r ↦ h a r * δ r c * δ c b)]
  abel

lemma fdDrinD_comp_d : (fdDrinD T).comp (fdDrinD T) = 0 := by
  refine fdCarrier_ext fun w ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  rcases w with ⟨w, hw⟩
  induction w with
  | nil α =>
    have hdd : B.toDGA.d (B.toDGA.d (B.basis α)) = 0 := LinearMap.congr_fun B.toDGA.d_comp_d _
    rw [← fdOfB_basis (T := T) α, fdDrinD_ofB, fdDrinD_ofB, hdd, map_zero]
  | snoc u g α ih =>
    rcases hw with ⟨hu, h1, h2⟩
    have hw' : fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩ =
        fdSnocB B T g (fdOfWord B T ⟨u, hu⟩) (B.basis α) := by
      simp [fdSnocB_ofWord_basis, fdSingleSnoc, h1, h2]
    have hdu := fdDrinD_mem T u.deg _ (fdOfWord_mem ⟨u, hu⟩)
    have hdd_α : B.toDGA.d (B.toDGA.d (B.basis α)) = 0 :=
      LinearMap.congr_fun B.toDGA.d_comp_d (B.basis α)
    have hdd_u : fdDrinD T (fdDrinD T (fdOfWord B T ⟨u, hu⟩)) = 0 := ih hu
    rw [hw', fdDrinD_snocB T (fdOfWord_mem ⟨u, hu⟩), map_add, map_add, map_zsmul, map_zsmul,
      fdDrinD_snocB T hdu, fdDrinD_snocB T (fdOfWord_mem ⟨u, hu⟩),
      fdDrinD_mul_ofB T (x := fdOfWord B T ⟨u, hu⟩ * fdDrinGenBoundary T g.1 g.2.1 g.2.2)
        (fdMulLin_mem (fdOfWord_mem ⟨u, hu⟩) (fdDrinGenBoundary_mem T g.1 g.2.1 g.2.2)),
      fdDrinD_leibniz T _ _ (fdOfWord B T ⟨u, hu⟩) (fdDrinGenBoundary T g.1 g.2.1 g.2.2)
        (fdOfWord_mem ⟨u, hu⟩) (fdDrinGenBoundary_mem T g.1 g.2.1 g.2.2),
      fdDrinD_genBoundary, mul_zero, smul_zero, add_zero, hdd_u, hdd_α,
      map_zero, LinearMap.zero_apply, map_zero, zero_add, smul_zero, add_zero,
      smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
      show u.deg + 1 + g.deg = u.deg + g.deg + 1 by ring,
      Int.negOnePow_succ, Units.val_neg, neg_smul, smul_add, smul_smul, ← Units.val_mul,
      ← Int.negOnePow_add]
    dsimp only
    rw [show u.deg + (u.deg + ((T g.1).deg g.2.2 - (T g.1).deg g.2.1 - 1 + 1)) =
        (u.deg + g.deg + u.deg) + 1 by dsimp only [FDDrinGen.deg]; ring]
    simp only [Int.negOnePow_succ, Units.val_neg, neg_smul]
    abel

/-- The quotient-free Drinfeld DG quotient `fdDrinAlg B T` of a `FiniteDirectedDGA R`. -/
def fdDrinAlg (B : FiniteDirectedDGA R) {ι : Type} (T : ι → FDDrinfeldTest B) :
    DifferentialGradedAlgebra.{0, 0} R where
  A := FDDrinCarrier B T
  ring := fdDrinRing B T
  isAlg := fdDrinAlgebra B T
  grading := fdDrinGrading B T
  gradedAlg := fdDrinGradedAlgebra B T
  d := fdDrinD T
  d_comp_d := fdDrinD_comp_d T
  d_mem := fdDrinD_mem T
  leibniz := fdDrinD_leibniz T

end Differential

/-! ## Section 4: Public API, universal property, and functoriality -/

section APIAndUniv

variable {R : Type} [CommRing R] {B : FiniteDirectedDGA R} {ι : Type} (T : ι → FDDrinfeldTest B)

/-- The canonical DG algebra inclusion `B.toDGA → fdDrinAlg B T`. -/
def fdDrinHom (B : FiniteDirectedDGA R) (T : ι → FDDrinfeldTest B) :
    B.toDGA.Hom (fdDrinAlg B T) where
  toAlgebraHom := AlgHom.ofLinearMap (fdOfB B T) rfl (fun a b ↦ (fdOfB_mul T a b).symm)
  map_grading _ _ hx := fdOfB_mem hx
  map_d x := (fdDrinD_ofB T x).symm

/-- The Drinfeld generator `h_{k, a, b}` in `(fdDrinAlg B T).A`. -/
def fdDrinGen (k : ι) (a b : Fin (T k).size) : (fdDrinAlg B T).A :=
  fdOfGen B T ⟨k, a, b⟩

/-- The embedded twisted-complex entry `delta a b` in `(fdDrinAlg B T).A`. -/
abbrev fdDrinDelta (k : ι) (a b : Fin (T k).size) : (fdDrinAlg B T).A :=
  (fdDrinHom B T).toAlgebraHom ((T k).delta a b)

theorem fdDrinGen_mem (k : ι) (a b : Fin (T k).size) :
    fdDrinGen T k a b ∈ (fdDrinAlg B T).grading ((T k).deg b - (T k).deg a - 1) :=
  fdOfGen_mem (T := T) ⟨k, a, b⟩

theorem fdDrinGen_left (k : ι) (a b : Fin (T k).size) :
    (fdDrinHom B T).toAlgebraHom (B.idem ((T k).vert a)) * fdDrinGen T k a b =
      fdDrinGen T k a b :=
  fdOfGen_left T ⟨k, a, b⟩

theorem fdDrinGen_right (k : ι) (a b : Fin (T k).size) :
    fdDrinGen T k a b * (fdDrinHom B T).toAlgebraHom (B.idem ((T k).vert b)) =
      fdDrinGen T k a b :=
  fdOfGen_right T ⟨k, a, b⟩

theorem fdDrinDelta_mem (k : ι) (a b : Fin (T k).size) :
    fdDrinDelta T k a b ∈ (fdDrinAlg B T).grading ((T k).deg b - (T k).deg a + 1) :=
  (fdDrinHom B T).map_grading _ _ ((T k).delta_mem a b)

theorem fdDrinDelta_left (k : ι) (a b : Fin (T k).size) :
    (fdDrinHom B T).toAlgebraHom (B.idem ((T k).vert a)) * fdDrinDelta T k a b =
      fdDrinDelta T k a b := by
  rw [fdDrinDelta, ← map_mul, (T k).delta_left]

theorem fdDrinDelta_right (k : ι) (a b : Fin (T k).size) :
    fdDrinDelta T k a b * (fdDrinHom B T).toAlgebraHom (B.idem ((T k).vert b)) =
      fdDrinDelta T k a b := by
  rw [fdDrinDelta, ← map_mul, (T k).delta_right]

theorem fdDrin_d_gen (k : ι) (a b : Fin (T k).size) :
    (fdDrinAlg B T).d (fdDrinGen T k a b) =
      (if a = b then fdSign (T k) a • (fdDrinHom B T).toAlgebraHom (B.idem ((T k).vert a)) else 0)
      - fdSign (T k) a • ∑ c, fdDrinDelta T k a c * fdDrinGen T k c b
      - fdSign (T k) a • ∑ c, fdDrinGen T k a c * fdDrinDelta T k c b :=
  fdDrinD_ofGen T k a b

/-- Algebra-level evaluation data out of `(fdDrinAlg B T).A` into any `R`-algebra `S`. -/
structure FDDrinAlgEval {S : Type*} [Ring S] [Algebra R S] (f : B.toDGA.A →ₐ[R] S) where
  H : ∀ k : ι, Fin (T k).size → Fin (T k).size → S
  H_left : ∀ k a b, f (B.idem ((T k).vert a)) * H k a b = H k a b
  H_right : ∀ k a b, H k a b * f (B.idem ((T k).vert b)) = H k a b

variable {T}

def fdEvalWord {S : Type*} [Ring S] [Algebra R S] {f : B.toDGA.A →ₐ[R] S}
    (ev : FDDrinAlgEval T f) : FDDrinWord B T → S
  | .nil α => f (B.basis α)
  | .snoc u g α => fdEvalWord ev u * ev.H g.1 g.2.1 g.2.2 * f (B.basis α)

def fdEvalLin {S : Type*} [Ring S] [Algebra R S] {f : B.toDGA.A →ₐ[R] S}
    (ev : FDDrinAlgEval T f) : FDDrinCarrier B T →ₗ[R] S :=
  fdLiftWord B T fun w ↦ fdEvalWord ev w.1

lemma fdEvalLin_ofB {S : Type*} [Ring S] [Algebra R S] {f : B.toDGA.A →ₐ[R] S}
    (ev : FDDrinAlgEval T f) (b : B.toDGA.A) :
    fdEvalLin ev (fdOfB B T b) = f b := by
  refine fd_basis_linear_ext B
    (f := (fdEvalLin ev).comp (fdOfB B T)) (g := f.toLinearMap) (fun α ↦ ?_) b
  simp [fdEvalLin, fdOfB_basis, fdLiftWord_ofWord, fdEvalWord]

lemma fdEvalLin_snocB {S : Type*} [Ring S] [Algebra R S] {f : B.toDGA.A →ₐ[R] S}
    (ev : FDDrinAlgEval T f) (g : FDDrinGen T) (x : FDDrinCarrier B T) (b : B.toDGA.A) :
    fdEvalLin ev (fdSnocB B T g x b) = fdEvalLin ev x * ev.H g.1 g.2.1 g.2.2 * f b := by
  refine fdCarrier_induction x (by simp) (fun _ _ h1 h2 ↦ by simp [map_add, add_mul, h1, h2])
    (fun r _ h ↦ by simp [map_smul, smul_mul_assoc, h]) fun u ↦ ?_
  refine fd_basis_linear_ext B
    (f := (fdEvalLin ev).comp (fdSnocB B T g (fdOfWord B T u)))
    (g := (LinearMap.mulLeft R (fdEvalLin ev (fdOfWord B T u) * ev.H g.1 g.2.1 g.2.2)).comp
      f.toLinearMap) (fun α ↦ ?_) b
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
    fdSnocB_ofWord_basis, fdSingleSnoc]
  split_ifs with h
  · simp [fdEvalLin, fdLiftWord_ofWord, fdEvalWord]
  · rw [map_zero]
    by_cases h1 : u.1.rightV = g.leftV
    · have h2 : g.rightV ≠ B.basisSrc α := fun h2 ↦ h ⟨h1, h2⟩
      rw [← ev.H_right g.1 g.2.1 g.2.2, ← mul_assoc, mul_assoc _ (f (B.idem _)), ← map_mul,
        fd_idem_mul_basis, if_neg h2, map_zero, mul_zero]
    · have hu_r : ∀ w : FDDrinWord B T, fdEvalWord ev w * f (B.idem w.rightV) = fdEvalWord ev w
        | .nil β => by simp [fdEvalWord, FDDrinWord.rightV, ← map_mul, fd_basis_idem_right]
        | .snoc _ _ β => by simp [fdEvalWord, FDDrinWord.rightV, mul_assoc, ← map_mul, fd_basis_idem_right]
      simp only [fdEvalLin, fdLiftWord_ofWord]
      rw [← hu_r u.1, ← ev.H_left g.1 g.2.1 g.2.2, mul_assoc (fdEvalWord ev u.1),
        ← mul_assoc (f (B.idem u.1.rightV)), ← map_mul, B.idem_ne_mul h1, map_zero,
        zero_mul, mul_zero, zero_mul]

/-- The extended `R`-algebra homomorphism `(fdDrinAlg B T).A →ₐ[R] S`. -/
def FDDrinAlgEval.algHom {S : Type*} [Ring S] [Algebra R S] {f : B.toDGA.A →ₐ[R] S}
    (ev : FDDrinAlgEval T f) : (fdDrinAlg B T).A →ₐ[R] S :=
  AlgHom.ofLinearMap (fdEvalLin ev)
    ((fdEvalLin_ofB ev 1).trans f.map_one)
    fun (x y : FDDrinCarrier B T) ↦ by
      change fdEvalLin ev (fdMulLin B T x y) = fdEvalLin ev x * fdEvalLin ev y
      refine fdCarrier_induction y (by simp)
        (fun _ _ h1 h2 ↦ by simp [mul_add, map_add, h1, h2])
        (fun r _ h ↦ by simp [mul_smul_comm, map_smul, h]) fun w ↦ ?_
      rcases w with ⟨w, hw⟩
      induction w with
      | nil α =>
        rw [← fdOfB_basis (T := T) α, fdMulLin_ofB]
        rw [fdEvalLin_ofB]
        refine fdCarrier_induction x (by simp)
          (fun _ _ h1 h2 ↦ by simp [add_mul, map_add, h1, h2])
          (fun r _ h ↦ by simp [smul_mul_assoc, map_smul, h]) fun u ↦ ?_
        rcases u with ⟨β | ⟨v, g, β⟩, hw_v⟩
        · rw [← fdOfB_basis (T := T) β, fdMulRightB_ofB, fdEvalLin_ofB, fdEvalLin_ofB, map_mul]
        · rcases hw_v with ⟨hv, h1, h2⟩
          have hu : fdOfWord B T ⟨.snoc v g β, ⟨hv, h1, h2⟩⟩ =
              fdSnocB B T g (fdOfWord B T ⟨v, hv⟩) (B.basis β) := by
            simp [fdSnocB_ofWord_basis, fdSingleSnoc, h1, h2]
          rw [hu, fdMulRightB_snocB, fdEvalLin_snocB, fdEvalLin_snocB, map_mul]; simp only [mul_assoc]
      | snoc u g α ih =>
        rcases hw with ⟨hu, h1, h2⟩
        have hw' : fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩ =
            fdSnocB B T g (fdOfWord B T ⟨u, hu⟩) (B.basis α) := by
          simp [fdSnocB_ofWord_basis, fdSingleSnoc, h1, h2]
        rw [hw', fdMulLin_snocB, fdEvalLin_snocB, fdEvalLin_snocB, ih hu, ← mul_assoc, ← mul_assoc]

theorem FDDrinAlgEval.incl {S : Type*} [Ring S] [Algebra R S] {f : B.toDGA.A →ₐ[R] S}
    (ev : FDDrinAlgEval T f) (b : B.toDGA.A) :
    ev.algHom ((fdDrinHom B T).toAlgebraHom b) = f b :=
  fdEvalLin_ofB ev b

theorem FDDrinAlgEval.gen {S : Type*} [Ring S] [Algebra R S] {f : B.toDGA.A →ₐ[R] S}
    (ev : FDDrinAlgEval T f) (k : ι) (a b : Fin (T k).size) :
    ev.algHom (fdDrinGen T k a b) = ev.H k a b := by
  change fdEvalLin ev (fdOfGen B T ⟨k, a, b⟩) = _
  rw [fdOfGen, fdEvalLin_snocB, fdEvalLin_ofB, ev.H_left, ev.H_right]

/-- Two `R`-algebra homomorphisms out of `(fdDrinAlg B T).A` agreeing on `B` and on all Drinfeld
generators are equal. -/
theorem fdDrinAlg_ext {S : Type*} [Semiring S] [Algebra R S]
    {g₁ g₂ : (fdDrinAlg B T).A →ₐ[R] S}
    (hB : ∀ b : B.toDGA.A,
      g₁ ((fdDrinHom B T).toAlgebraHom b) = g₂ ((fdDrinHom B T).toAlgebraHom b))
    (hG : ∀ k a b, g₁ (fdDrinGen T k a b) = g₂ (fdDrinGen T k a b)) : g₁ = g₂ := by
  apply AlgHom.toLinearMap_injective
  let l₁ : FDDrinCarrier B T →ₗ[R] S := g₁.toLinearMap
  let l₂ : FDDrinCarrier B T →ₗ[R] S := g₂.toLinearMap
  change l₁ = l₂
  refine fdCarrier_ext fun w ↦ ?_
  rcases w with ⟨w, hw⟩
  induction w with
  | nil α =>
    change g₁ (fdOfWord B T ⟨.nil α, trivial⟩) = g₂ (fdOfWord B T ⟨.nil α, trivial⟩)
    rw [← fdOfB_basis (T := T) α]; exact hB (B.basis α)
  | snoc u g α ih =>
    rcases hw with ⟨hu, h1, h2⟩
    let := fdDrinRing B T
    have hw' : fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩ =
        fdOfWord B T ⟨u, hu⟩ * fdOfGen B T g * fdOfB B T (B.basis α) :=
      (fdOfWord_snoc_eq u g α hu h1 h2).trans (fdSnocB_eq_mul T _ _ _)
    let uA : (fdDrinAlg B T).A := fdOfWord B T ⟨u, hu⟩
    let wA : (fdDrinAlg B T).A := fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩
    have hwA : wA = uA * fdDrinGen T g.1 g.2.1 g.2.2 *
        (fdDrinHom B T).toAlgebraHom (B.basis α) := hw'
    change g₁ wA = g₂ wA
    rw [hwA, map_mul, map_mul, map_mul, map_mul, hG, hB]
    exact congrArg (· * _ * _) (ih hu)

variable (T)

/-- A DG-algebra-level solution to the Drinfeld quotient relations in a target DG algebra `C`. -/
structure FDDrinSolution {C : DifferentialGradedAlgebra.{0, 0} R} (f : B.toDGA.Hom C) where
  H : ∀ k : ι, Fin (T k).size → Fin (T k).size → C.A
  H_mem : ∀ k a b, H k a b ∈ C.grading ((T k).deg b - (T k).deg a - 1)
  H_left : ∀ k a b, f.toAlgebraHom (B.idem ((T k).vert a)) * H k a b = H k a b
  H_right : ∀ k a b, H k a b * f.toAlgebraHom (B.idem ((T k).vert b)) = H k a b
  H_d : ∀ k a b, C.d (H k a b) =
    (if a = b then fdSign (T k) a • f.toAlgebraHom (B.idem ((T k).vert a)) else 0)
    - fdSign (T k) a • ∑ c, f.toAlgebraHom ((T k).delta a c) * H k c b
    - fdSign (T k) a • ∑ c, H k a c * f.toAlgebraHom ((T k).delta c b)

variable {T}

/-- The underlying algebra evaluation of an `FDDrinSolution`. -/
def FDDrinSolution.toAlgEval {C : DifferentialGradedAlgebra.{0, 0} R} {f : B.toDGA.Hom C}
    (s : FDDrinSolution T f) : FDDrinAlgEval T f.toAlgebraHom where
  H := s.H
  H_left := s.H_left
  H_right := s.H_right

/-- **Universal property of `fdDrinAlg B T`**: extend `f` and contracting homotopies `s.H` to a
DG algebra homomorphism `(fdDrinAlg B T).Hom C`. -/
def FDDrinSolution.dgHom {C : DifferentialGradedAlgebra.{0, 0} R} {f : B.toDGA.Hom C}
    (s : FDDrinSolution T f) : (fdDrinAlg B T).Hom C where
  toAlgebraHom := s.toAlgEval.algHom
  map_grading m x hx := by
    let x' : FDDrinCarrier B T := x
    have hx' : x' ∈ fdDrinGrading B T m := hx
    change fdEvalLin s.toAlgEval x' ∈ C.grading m
    rw [← Finsupp.sum_single x', Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun w hw ↦ ?_
    rw [show Finsupp.single w (x' w) = x' w • fdOfWord B T w by simp [fdOfWord], map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [← hx' w hw]
    suffices ∀ (v : FDDrinWord B T) (hv : v.Valid),
        fdEvalLin s.toAlgEval (fdOfWord B T ⟨v, hv⟩) ∈ C.grading v.deg from this w.1 w.2
    intro v hv
    induction v with
    | nil α => rw [← fdOfB_basis (T := T) α, fdEvalLin_ofB]; exact f.map_grading _ _ (B.basis_mem α)
    | snoc u g α ih =>
      rcases hv with ⟨hu, h1, h2⟩
      have hEq : fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩ =
          fdSnocB B T g (fdOfWord B T ⟨u, hu⟩) (B.basis α) := by
        simp [fdSnocB_ofWord_basis, fdSingleSnoc, h1, h2]
      change fdEvalLin s.toAlgEval _ ∈ _
      rw [hEq, fdEvalLin_snocB]
      exact SetLike.mul_mem_graded (SetLike.mul_mem_graded (by exact ih hu) (s.H_mem g.1 g.2.1 g.2.2))
        (f.map_grading _ _ (B.basis_mem α))
  map_d x := by
    refine LinearMap.congr_fun (fdCarrier_ext
      (f := (fdEvalLin s.toAlgEval).comp (fdDrinD T))
      (g := C.d.comp (fdEvalLin s.toAlgEval)) fun w ↦ ?_) x
    simp only [LinearMap.comp_apply]
    rcases w with ⟨w, hw⟩
    have hw_mem : ∀ v : FDDrinBasis B T, fdEvalLin s.toAlgEval (fdOfWord B T v) ∈ C.grading v.1.deg := by
      intro ⟨v, hv⟩
      induction v with
      | nil α => rw [← fdOfB_basis (T := T) α, fdEvalLin_ofB]; exact f.map_grading _ _ (B.basis_mem α)
      | snoc u g α ih =>
        rcases hv with ⟨hu, h1, h2⟩
        have hEq : fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩ =
            fdSnocB B T g (fdOfWord B T ⟨u, hu⟩) (B.basis α) := by
          simp [fdSnocB_ofWord_basis, fdSingleSnoc, h1, h2]
        change fdEvalLin s.toAlgEval _ ∈ _
        rw [hEq, fdEvalLin_snocB]
        exact SetLike.mul_mem_graded (SetLike.mul_mem_graded (ih hu) (s.H_mem g.1 g.2.1 g.2.2))
          (f.map_grading _ _ (B.basis_mem α))
    induction w with
    | nil α =>
      rw [← fdOfB_basis (T := T) α, fdDrinD_ofB, fdEvalLin_ofB, fdEvalLin_ofB, f.map_d]
    | snoc u g α ih =>
      rcases hw with ⟨hu, h1, h2⟩
      have hEq : fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩ =
          fdSnocB B T g (fdOfWord B T ⟨u, hu⟩) (B.basis α) := by
        simp [fdSnocB_ofWord_basis, fdSingleSnoc, h1, h2]
      let evL := fdEvalLin s.toAlgEval
      letI := fdDrinRing B T
      have hev_mul : ∀ a b : FDDrinCarrier B T, evL (fdMulLin B T a b) = evL a * evL b :=
        s.toAlgEval.algHom.map_mul'
      have hev_mul' : ∀ a b : FDDrinCarrier B T, evL (a * b) = evL a * evL b := hev_mul
      have hbd : evL (fdDrinGenBoundary T g.1 g.2.1 g.2.2) = C.d (s.H g.1 g.2.1 g.2.2) := by
        rw [fdDrinGenBoundary, s.H_d, map_sub, map_sub, map_zsmul, map_zsmul, map_sum, map_sum]
        congr 1
        · congr 1
          · split_ifs
            · rw [map_zsmul]; exact congrArg _ (fdEvalLin_ofB s.toAlgEval _)
            · exact map_zero _
          · refine congrArg _ (Finset.sum_congr rfl fun c _ ↦ ?_)
            rw [hev_mul, fdEvalLin_ofB]; exact congrArg _ (s.toAlgEval.gen _ _ _)
        · refine congrArg _ (Finset.sum_congr rfl fun c _ ↦ ?_)
          rw [hev_mul, fdEvalLin_ofB]; exact congrArg (· * _) (s.toAlgEval.gen _ _ _)
      have hsnoc_ev : ∀ (z : FDDrinCarrier B T) (b : B.toDGA.A),
          evL (fdSnocB B T g z b) = evL z * s.H g.1 g.2.1 g.2.2 * f.toAlgebraHom b :=
        fdEvalLin_snocB s.toAlgEval g
      change evL (fdDrinD T _) = C.d (evL _)
      rw [hEq, fdDrinD_snocB T (fdOfWord_mem ⟨u, hu⟩), map_add, map_add, map_zsmul, map_zsmul,
        hev_mul', hev_mul', hsnoc_ev, hsnoc_ev, hsnoc_ev, hbd, fdEvalLin_ofB, ih hu, f.map_d,
        C.leibniz _ _ _ _ (SetLike.mul_mem_graded (hw_mem ⟨u, hu⟩) (s.H_mem g.1 g.2.1 g.2.2))
          (f.map_grading _ _ (B.basis_mem α)),
        C.leibniz _ _ _ _ (hw_mem ⟨u, hu⟩) (s.H_mem g.1 g.2.1 g.2.2),
        add_mul, smul_mul_assoc]

theorem FDDrinSolution.dgHom_comp {C : DifferentialGradedAlgebra.{0, 0} R} {f : B.toDGA.Hom C}
    (s : FDDrinSolution T f) : s.dgHom.comp (fdDrinHom B T) = f := by
  apply dgaHom_ext
  intro b
  exact s.toAlgEval.incl b

theorem FDDrinSolution.dgHom_incl {C : DifferentialGradedAlgebra.{0, 0} R} {f : B.toDGA.Hom C}
    (s : FDDrinSolution T f) (b : B.toDGA.A) :
    s.dgHom.toAlgebraHom ((fdDrinHom B T).toAlgebraHom b) = f.toAlgebraHom b :=
  s.toAlgEval.incl b

theorem FDDrinSolution.dgHom_gen {C : DifferentialGradedAlgebra.{0, 0} R} {f : B.toDGA.Hom C}
    (s : FDDrinSolution T f) (k : ι) (a b : Fin (T k).size) :
    s.dgHom.toAlgebraHom (fdDrinGen T k a b) = s.H k a b :=
  s.toAlgEval.gen k a b

/-- Two DG algebra homomorphisms out of `fdDrinAlg B T` agreeing on `B` and on all `fdDrinGen`
are equal. -/
theorem FDDrinSolution.ext {C : DifferentialGradedAlgebra.{0, 0} R}
    {g₁ g₂ : (fdDrinAlg B T).Hom C}
    (hB : ∀ b : B.toDGA.A,
      g₁.toAlgebraHom ((fdDrinHom B T).toAlgebraHom b) =
        g₂.toAlgebraHom ((fdDrinHom B T).toAlgebraHom b))
    (hG : ∀ k a b, g₁.toAlgebraHom (fdDrinGen T k a b) = g₂.toAlgebraHom (fdDrinGen T k a b)) :
    g₁ = g₂ :=
  dgaHom_ext (DFunLike.congr_fun (fdDrinAlg_ext hB hG))

/-- Functoriality of `fdDrinAlg` under pushing forward a test family along an idempotent-preserving
DG algebra map `φ : B₁.toDGA.Hom B₂.toDGA` and reindexing along `u : ι₁ → ι₂`. -/
def fdDrinMap {B₁ B₂ : FiniteDirectedDGA R} (φ : B₁.toDGA.Hom B₂.toDGA)
    (v : Fin B₁.numVertices → Fin B₂.numVertices)
    (hv : ∀ i, φ.toAlgebraHom (B₁.idem i) = B₂.idem (v i))
    {ι₁ ι₂ : Type} (T₁ : ι₁ → FDDrinfeldTest B₁) (T₂ : ι₂ → FDDrinfeldTest B₂)
    (u : ι₁ → ι₂) (hT : ∀ k, T₂ (u k) = (T₁ k).map φ v hv) :
    (fdDrinAlg B₁ T₁).Hom (fdDrinAlg B₂ T₂) := by
  have hdeg : ∀ (k : ι₁) (a : Fin (T₁ k).size),
      (T₂ (u k)).deg (a.cast (congrArg FDDrinfeldTest.size (hT k)).symm) = (T₁ k).deg a := by
    intro k a
    have aux : ∀ (t : FDDrinfeldTest B₂) (h : t = (T₁ k).map φ v hv),
        t.deg (a.cast (congrArg FDDrinfeldTest.size h).symm) = (T₁ k).deg a := by
      rintro _ rfl; rfl
    exact aux (T₂ (u k)) (hT k)
  have hvert : ∀ (k : ι₁) (a : Fin (T₁ k).size),
      (T₂ (u k)).vert (a.cast (congrArg FDDrinfeldTest.size (hT k)).symm) = v ((T₁ k).vert a) := by
    intro k a
    have aux : ∀ (t : FDDrinfeldTest B₂) (h : t = (T₁ k).map φ v hv),
        t.vert (a.cast (congrArg FDDrinfeldTest.size h).symm) = v ((T₁ k).vert a) := by
      rintro _ rfl; rfl
    exact aux (T₂ (u k)) (hT k)
  have hdel : ∀ (k : ι₁) (a b : Fin (T₁ k).size),
      (T₂ (u k)).delta (a.cast (congrArg FDDrinfeldTest.size (hT k)).symm)
        (b.cast (congrArg FDDrinfeldTest.size (hT k)).symm) = φ.toAlgebraHom ((T₁ k).delta a b) := by
    intro k a b
    have aux : ∀ (t : FDDrinfeldTest B₂) (h : t = (T₁ k).map φ v hv),
        t.delta (a.cast (congrArg FDDrinfeldTest.size h).symm)
          (b.cast (congrArg FDDrinfeldTest.size h).symm) = φ.toAlgebraHom ((T₁ k).delta a b) := by
      rintro _ rfl; rfl
    exact aux (T₂ (u k)) (hT k)
  exact FDDrinSolution.dgHom (f := (fdDrinHom B₂ T₂).comp φ)
    { H := fun k a b ↦ fdDrinGen T₂ (u k)
        (a.cast (congrArg FDDrinfeldTest.size (hT k)).symm)
        (b.cast (congrArg FDDrinfeldTest.size (hT k)).symm)
      H_mem := fun k a b ↦ by
        have hm := fdDrinGen_mem T₂ (u k)
          (a.cast (congrArg FDDrinfeldTest.size (hT k)).symm)
          (b.cast (congrArg FDDrinfeldTest.size (hT k)).symm)
        rwa [hdeg k a, hdeg k b] at hm
      H_left := fun k a b ↦ by
        change (fdDrinHom B₂ T₂).toAlgebraHom (φ.toAlgebraHom _) * _ = _
        rw [hv, ← hvert k a]; exact fdDrinGen_left T₂ _ _ _
      H_right := fun k a b ↦ by
        change _ * (fdDrinHom B₂ T₂).toAlgebraHom (φ.toAlgebraHom _) = _
        rw [hv, ← hvert k b]; exact fdDrinGen_right T₂ _ _ _
      H_d := fun k a b ↦ by
        rw [fdDrin_d_gen]
        let e : Fin (T₁ k).size ≃ Fin (T₂ (u k)).size :=
          finCongr (congrArg FDDrinfeldTest.size (hT k)).symm
        have he_eq : ∀ x : Fin (T₁ k).size, e x = x.cast (congrArg FDDrinfeldTest.size (hT k)).symm :=
          fun _ ↦ rfl
        have hsgn : fdSign (T₂ (u k)) (e a) = fdSign (T₁ k) a := by simp only [fdSign, he_eq, hdeg k a]
        change (if e a = e b then fdSign (T₂ (u k)) (e a) •
            (fdDrinHom B₂ T₂).toAlgebraHom (B₂.idem ((T₂ (u k)).vert (e a))) else 0) -
          fdSign (T₂ (u k)) (e a) • ∑ c, fdDrinDelta T₂ (u k) (e a) c * fdDrinGen T₂ (u k) c (e b) -
          fdSign (T₂ (u k)) (e a) • ∑ c, fdDrinGen T₂ (u k) (e a) c * fdDrinDelta T₂ (u k) c (e b) = _
        rw [hsgn,
          ← Equiv.sum_comp e (fun c ↦ fdDrinDelta T₂ (u k) (e a) c * fdDrinGen T₂ (u k) c (e b)),
          ← Equiv.sum_comp e (fun c ↦ fdDrinGen T₂ (u k) (e a) c * fdDrinDelta T₂ (u k) c (e b))]
        congr 1
        · congr 1
          · simp only [e.apply_eq_iff_eq]
            split_ifs
            · congr 1
              change (fdDrinHom B₂ T₂).toAlgebraHom (B₂.idem _) =
                (fdDrinHom B₂ T₂).toAlgebraHom (φ.toAlgebraHom _)
              rw [hv]; exact congrArg (fun x ↦ (fdDrinHom B₂ T₂).toAlgebraHom (B₂.idem x)) (hvert k a)
            · rfl
          · congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
            dsimp only [fdDrinDelta]; rw [he_eq a, he_eq c, hdel k a c]; rfl
        · congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
          dsimp only [fdDrinDelta]; rw [he_eq c, he_eq b, hdel k c b]; rfl }
end APIAndUniv

/-! ## Section 5: Homotopical projectivity of the restriction and homological epimorphism -/

section HomologicalEpi

variable {R : Type} [CommRing R] {B : FiniteDirectedDGA R} {ι : Type} (T : ι → FDDrinfeldTest B)

attribute [local instance] fdDrinRing fdDrinAlgebra fdDrinDecomposition fdDrinGradedAlgebra

/-- Uniform degree-span bound of `B`. -/
def fdSpan (B : FiniteDirectedDGA R) : ℕ := (B.maxDeg - B.minDeg).toNat

/-- Weight of a `B`-basis element: drops by `1` under `B.toDGA.d`. -/
def fdBWt (B : FiniteDirectedDGA R) (α : Fin B.dim) : ℕ := (B.maxDeg - B.basisDeg α).toNat

lemma fdBWt_le (α : Fin B.dim) : fdBWt B α ≤ fdSpan B := by
  have h := B.minDeg_le_basisDeg α
  unfold fdBWt fdSpan; omega

lemma fdBWt_d_lt {α β : Fin B.dim}
    (h : B.basis.repr (B.toDGA.d (B.basis α)) β ≠ 0) : fdBWt B β < fdBWt B α := by
  have hd := (fd_repr_d_basis_ne_zero B h).2.2
  have hm := B.basisDeg_le_maxDeg β
  unfold fdBWt; omega

/-- Weight of a Drinfeld generator `h_{k, a, b}`: drops by at least `fdSpan B + 1` in `d(h)`. -/
def fdGenWt (g : FDDrinGen T) : ℕ :=
  (fdSpan B + 1) * (g.2.2.1 + (T g.1).size - g.2.1.1 + 1)

lemma fdGenWt_ge (g : FDDrinGen T) : fdSpan B + 1 ≤ fdGenWt T g := by
  unfold fdGenWt; nlinarith

/-- Total weight of an alternating word. -/
def fdWordWt : FDDrinWord B T → ℕ
  | .nil α => fdBWt B α
  | .snoc u g α => fdWordWt u + fdGenWt T g + fdBWt B α

/-- Head weight of an alternating word (ignoring the trailing `B`-basis element). -/
def fdHeadWt : FDDrinWord B T → ℕ
  | .nil _ => 0
  | .snoc u g _ => fdWordWt T u + fdGenWt T g

/-- Submodule of elements supported on words of head weight strictly less than `K`. -/
def fdHeadSpan (K : ℕ) : Submodule R (FDDrinCarrier B T) where
  carrier := { x | ∀ w ∈ x.support, fdHeadWt T w.1 < K }
  zero_mem' _ hw := absurd hw (by simp)
  add_mem' hx hy w hw := by
    classical
    exact (Finset.mem_union.mp (Finsupp.support_add hw)).elim (hx w) (hy w)
  smul_mem' _ _ hx w hw := hx w (Finsupp.support_smul hw)

/-- Submodule of elements supported on words of total weight strictly less than `K`. -/
def fdWordSpan (K : ℕ) : Submodule R (FDDrinCarrier B T) where
  carrier := { x | ∀ w ∈ x.support, fdWordWt T w.1 < K }
  zero_mem' _ hw := absurd hw (by simp)
  add_mem' hx hy w hw := by
    classical
    exact (Finset.mem_union.mp (Finsupp.support_add hw)).elim (hx w) (hy w)
  smul_mem' _ _ hx w hw := hx w (Finsupp.support_smul hw)

lemma fdOfWord_mem_headSpan {K : ℕ} (w : FDDrinBasis B T) (h : fdHeadWt T w.1 < K) :
    fdOfWord B T w ∈ fdHeadSpan T K := by
  intro w' hw'
  classical
  rw [fdOfWord, Finsupp.mem_support_iff, Finsupp.single_apply] at hw'
  split_ifs at hw' with hEq
  · rwa [← hEq]
  · exact absurd rfl hw'

lemma fdOfWord_mem_wordSpan {K : ℕ} (w : FDDrinBasis B T) (h : fdWordWt T w.1 < K) :
    fdOfWord B T w ∈ fdWordSpan T K := by
  intro w' hw'
  classical
  rw [fdOfWord, Finsupp.mem_support_iff, Finsupp.single_apply] at hw'
  split_ifs at hw' with hEq
  · rwa [← hEq]
  · exact absurd rfl hw'

lemma fdHeadSpan_mono {K L : ℕ} (h : K ≤ L) : fdHeadSpan T K ≤ fdHeadSpan T L :=
  fun _ hx w hw ↦ lt_of_lt_of_le (hx w hw) h

lemma fdWordSpan_mono {K L : ℕ} (h : K ≤ L) : fdWordSpan T K ≤ fdWordSpan T L :=
  fun _ hx w hw ↦ lt_of_lt_of_le (hx w hw) h

lemma fdOfB_mem_headSpan (b : B.toDGA.A) : fdOfB B T b ∈ fdHeadSpan T 1 := by
  rw [← B.basis.sum_repr b, map_sum]
  refine Submodule.sum_mem _ fun α _ ↦ ?_
  rw [map_smul, fdOfB_basis]
  exact Submodule.smul_mem _ _ (fdOfWord_mem_headSpan T ⟨.nil α, trivial⟩ (by simp [fdHeadWt]))

lemma fdOfB_mem_wordSpan (b : B.toDGA.A) : fdOfB B T b ∈ fdWordSpan T (fdSpan B + 1) := by
  rw [← B.basis.sum_repr b, map_sum]
  refine Submodule.sum_mem _ fun α _ ↦ ?_
  rw [map_smul, fdOfB_basis]
  exact Submodule.smul_mem _ _
    (fdOfWord_mem_wordSpan T ⟨.nil α, trivial⟩ (Nat.lt_succ_of_le (fdBWt_le α)))

lemma fdSnocB_mem_headSpan {K : ℕ} {x : FDDrinCarrier B T} (hx : x ∈ fdWordSpan T K)
    (g : FDDrinGen T) (b : B.toDGA.A) : fdSnocB B T g x b ∈ fdHeadSpan T (K + fdGenWt T g) := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine Submodule.sum_mem _ fun u hu ↦ ?_
  rw [show Finsupp.single u (x u) = x u • fdOfWord B T u by simp [fdOfWord],
    map_smul, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  rw [← B.basis.sum_repr b, map_sum]
  refine Submodule.sum_mem _ fun α _ ↦ ?_
  rw [map_smul, fdSnocB_ofWord_basis, fdSingleSnoc]
  refine Submodule.smul_mem _ _ ?_
  split_ifs with h
  · exact fdOfWord_mem_headSpan T _ (by simp only [fdHeadWt]; have := hx u hu; omega)
  · exact Submodule.zero_mem _

lemma fdSnocB_mem_wordSpan {K L : ℕ} {x : FDDrinCarrier B T} (hx : x ∈ fdWordSpan T K)
    (g : FDDrinGen T) {b : B.toDGA.A} (hb : ∀ α, B.basis.repr b α ≠ 0 → fdBWt B α ≤ L) :
    fdSnocB B T g x b ∈ fdWordSpan T (K + fdGenWt T g + L) := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine Submodule.sum_mem _ fun u hu ↦ ?_
  rw [show Finsupp.single u (x u) = x u • fdOfWord B T u by simp [fdOfWord],
    map_smul, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  rw [← B.basis.sum_repr b, map_sum]
  refine Submodule.sum_mem _ fun α _ ↦ ?_
  by_cases h0 : B.basis.repr b α = 0
  · simp [h0]
  · rw [map_smul, fdSnocB_ofWord_basis, fdSingleSnoc]
    refine Submodule.smul_mem _ _ ?_
    split_ifs with h
    · exact fdOfWord_mem_wordSpan T _ (by
        simp only [fdWordWt]; have := hx u hu; have := hb α h0; omega)
    · exact Submodule.zero_mem _

lemma fdMulRightB_mem_headSpan {K : ℕ} {x : FDDrinCarrier B T} (hx : x ∈ fdHeadSpan T K)
    (b : B.toDGA.A) : fdMulRightB B T x b ∈ fdHeadSpan T K := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • fdOfWord B T w by simp [fdOfWord],
    map_smul, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  have hwk := hx w hw
  rcases w with ⟨α | ⟨u, g, α⟩, hw_v⟩
  · rw [fdMulRightB_nil]
    exact fdHeadSpan_mono T (by simp only [fdHeadWt] at hwk; omega) (fdOfB_mem_headSpan T _)
  · rcases hw_v with ⟨hu, h1, h2⟩
    rw [fdMulRightB_snoc u g α hu h1 h2]
    exact fdSnocB_mem_headSpan T (K := fdWordWt T u + 1)
      (fdOfWord_mem_wordSpan T ⟨u, hu⟩ (Nat.lt_succ_self _)) g _ |> fdHeadSpan_mono T (by dsimp only [fdHeadWt] at hwk; omega)

lemma fdMulRightB_ofWord_mem_wordSpan (u : FDDrinBasis B T) (b : B.toDGA.A) :
    fdMulRightB B T (fdOfWord B T u) b ∈ fdWordSpan T (fdWordWt T u.1 + fdSpan B + 1) := by
  rcases u with ⟨α | ⟨v, g, α⟩, hw_v⟩
  · rw [fdMulRightB_nil]
    exact fdWordSpan_mono T (by simp only [fdWordWt]; omega) (fdOfB_mem_wordSpan T _)
  · rcases hw_v with ⟨hv, h1, h2⟩
    rw [fdMulRightB_snoc v g α hv h1 h2]
    exact fdWordSpan_mono T (by simp only [fdWordWt]; omega)
      (fdSnocB_mem_wordSpan T (L := fdSpan B) (fdOfWord_mem_wordSpan T ⟨v, hv⟩ (Nat.lt_succ_self _)) g
        (fun β _ ↦ fdBWt_le β))

lemma fdDrinD_ofWord_mem_wordSpan (w : FDDrinBasis B T) :
    fdDrinD T (fdOfWord B T w) ∈ fdWordSpan T (fdWordWt T w.1) := by
  rcases w with ⟨w, hw⟩
  induction w with
  | nil α =>
    rw [← fdOfB_basis (T := T) α, fdDrinD_ofB]
    rw [← B.basis.sum_repr (B.toDGA.d (B.basis α)), map_sum]
    refine Submodule.sum_mem _ fun β _ ↦ ?_
    by_cases h0 : B.basis.repr (B.toDGA.d (B.basis α)) β = 0
    · simp [h0]
    · rw [map_smul, fdOfB_basis]
      exact Submodule.smul_mem _ _ (fdOfWord_mem_wordSpan T ⟨.nil β, trivial⟩ (fdBWt_d_lt h0))
  | snoc u g α ih =>
    rcases hw with ⟨hu, h1, h2⟩
    have hw' : fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩ =
        fdSnocB B T g (fdOfWord B T ⟨u, hu⟩) (B.basis α) := by
      simp [fdSnocB_ofWord_basis, fdSingleSnoc, h1, h2]
    rw [hw', fdDrinD_snocB T (fdOfWord_mem ⟨u, hu⟩)]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact fdWordSpan_mono T (by dsimp only [fdWordWt]; omega)
        (fdSnocB_mem_wordSpan T (L := fdBWt B α) (ih hu) g (fun β hβ ↦ by
          rw [B.basis.repr_self, Finsupp.single_apply] at hβ
          split_ifs at hβ with hEq
          · rw [← hEq]
          · exact absurd rfl hβ))
    · refine Submodule.smul_of_tower_mem _ _ ?_
      rcases g with ⟨k, a, b⟩
      change fdOfWord B T ⟨u, hu⟩ * fdDrinGenBoundary T k a b * fdOfB B T (B.basis α) ∈ _
      simp only [fdDrinGenBoundary, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
        Finset.mul_sum, Finset.sum_mul]
      refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
      · split_ifs
        · rw [mul_smul_comm, smul_mul_assoc]
          refine Submodule.smul_of_tower_mem _ _ ?_
          rw [mul_assoc, fdOfB_mul, fdMul_ofB_eq]
          exact fdWordSpan_mono T (by
            have hg := fdGenWt_ge T ⟨k, a, b⟩; simp only [fdWordWt]; omega)
            (fdMulRightB_ofWord_mem_wordSpan T ⟨u, hu⟩ _)
        · rw [mul_zero, zero_mul]; exact Submodule.zero_mem _
      · refine Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun c _ ↦ ?_)
        change fdOfWord B T ⟨u, hu⟩ * (fdOfB B T ((T k).delta a c) * fdOfGen B T ⟨k, c, b⟩) *
          fdOfB B T (B.basis α) ∈ _
        by_cases hca : c ≤ a
        · rw [(T k).delta_upper a c hca, map_zero, zero_mul, mul_zero, zero_mul]
          exact Submodule.zero_mem _
        · rw [← mul_assoc (fdOfWord B T _), ← fdSnocB_eq_mul, fdMul_ofB_eq]
          have hdrop : fdGenWt T ⟨k, c, b⟩ + (fdSpan B + 1) ≤ fdGenWt T ⟨k, a, b⟩ := by
            simp only [fdGenWt]
            have ha := a.2; have hc := c.2; have hlt : a.1 < c.1 := not_le.mp hca
            have : b.1 + (T k).size - c.1 + 1 + 1 ≤ b.1 + (T k).size - a.1 + 1 := by omega
            nlinarith
          exact fdWordSpan_mono T (by dsimp only [fdWordWt]; omega)
            (fdSnocB_mem_wordSpan T (L := fdBWt B α) (fdMulRightB_ofWord_mem_wordSpan T ⟨u, hu⟩ _) ⟨k, c, b⟩
              (fun β hβ ↦ by
                rw [B.basis.repr_self, Finsupp.single_apply] at hβ
                split_ifs at hβ with hEq
                · rw [← hEq]
                · exact absurd rfl hβ))
      · refine Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun c _ ↦ ?_)
        change fdOfWord B T ⟨u, hu⟩ * (fdOfGen B T ⟨k, a, c⟩ * fdOfB B T ((T k).delta c b)) *
          fdOfB B T (B.basis α) ∈ _
        by_cases hbc : b ≤ c
        · rw [(T k).delta_upper c b hbc, map_zero, mul_zero, mul_zero, zero_mul]
          exact Submodule.zero_mem _
        · rw [← mul_assoc (fdOfWord B T _), mul_assoc (_ * fdOfGen B T _), fdOfB_mul,
            ← fdSnocB_eq_mul]
          have hdrop : fdGenWt T ⟨k, a, c⟩ + (fdSpan B + 1) ≤ fdGenWt T ⟨k, a, b⟩ := by
            simp only [fdGenWt]
            have ha := a.2; have hc := c.2; have hlt : c.1 < b.1 := not_le.mp hbc
            have : c.1 + (T k).size - a.1 + 1 + 1 ≤ b.1 + (T k).size - a.1 + 1 := by omega
            nlinarith
          exact fdWordSpan_mono T (by dsimp only [fdWordWt]; omega)
            (fdSnocB_mem_wordSpan T (L := fdSpan B) (fdOfWord_mem_wordSpan T ⟨u, hu⟩ (Nat.lt_succ_self _))
              ⟨k, a, c⟩ (fun β _ ↦ fdBWt_le β))
    · refine Submodule.smul_of_tower_mem _ _ ?_
      by_cases hα0 : fdBWt B α = 0
      · rw [show B.toDGA.d (B.basis α) = 0 from B.basis.repr.injective (by
          ext β; rw [map_zero, Finsupp.zero_apply]; by_contra hβ
          have := fdBWt_d_lt hβ; omega), map_zero]
        exact Submodule.zero_mem _
      · exact fdWordSpan_mono T (by dsimp only [fdWordWt]; omega)
          (fdSnocB_mem_wordSpan T (L := fdBWt B α - 1) (fdOfWord_mem_wordSpan T ⟨u, hu⟩ (Nat.lt_succ_self _)) g
            (fun β hβ ↦ Nat.le_sub_one_of_lt (fdBWt_d_lt hβ)))

lemma fdDrinD_ofWord_mul_gen_mem_headSpan (u : FDDrinBasis B T) (g : FDDrinGen T) :
    fdDrinD T (fdOfWord B T u * fdOfGen B T g) ∈ fdHeadSpan T (fdWordWt T u.1 + fdGenWt T g) := by
  have hword_to_head : ∀ {K : ℕ} {x : FDDrinCarrier B T},
      x ∈ fdWordSpan T K → x ∈ fdHeadSpan T K := by
    intro K x hx w hw
    have hle : fdHeadWt T w.1 ≤ fdWordWt T w.1 := by
      cases w.1 with
      | nil _ => simp [fdHeadWt]
      | snoc _ _ _ => simp only [fdHeadWt, fdWordWt]; omega
    exact lt_of_le_of_lt hle (hx w hw)
  rw [fdMul_ofGen_eq, fdDrinD_snocB T (fdOfWord_mem u), d_one B.toDGA, map_zero, smul_zero,
    add_zero, fdMul_ofB_eq, fdMulRightB_one]
  refine Submodule.add_mem _ ?_ (Submodule.smul_of_tower_mem _ _ ?_)
  · exact fdSnocB_mem_headSpan T (fdDrinD_ofWord_mem_wordSpan T u) g 1
  · rcases g with ⟨k, a, b⟩
    simp only [fdDrinGenBoundary, mul_sub, mul_smul_comm, Finset.mul_sum]
    refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
    · split_ifs
      · rw [mul_smul_comm]
        refine Submodule.smul_of_tower_mem (fdHeadSpan T _) _ ?_
        rw [fdMul_ofB_eq]
        exact fdHeadSpan_mono T (by have := fdGenWt_ge T ⟨k, a, b⟩; omega)
          (fdMulRightB_mem_headSpan T
            (hword_to_head (fdOfWord_mem_wordSpan T u (Nat.lt_succ_self _))) _)
      · rw [mul_zero]; exact Submodule.zero_mem _
    · refine Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun c _ ↦ ?_)
      change fdOfWord B T u * (fdOfB B T ((T k).delta a c) * fdOfGen B T ⟨k, c, b⟩) ∈ _
      by_cases hca : c ≤ a
      · rw [(T k).delta_upper a c hca, map_zero, zero_mul, mul_zero]; exact Submodule.zero_mem _
      · rw [← mul_assoc, fdMul_ofB_eq, fdMul_ofGen_eq]
        have hdrop : fdGenWt T ⟨k, c, b⟩ + (fdSpan B + 1) ≤ fdGenWt T ⟨k, a, b⟩ := by
          simp only [fdGenWt]
          have ha := a.2; have hc := c.2; have hlt : a.1 < c.1 := not_le.mp hca
          have : b.1 + (T k).size - c.1 + 1 + 1 ≤ b.1 + (T k).size - a.1 + 1 := by omega
          nlinarith
        exact fdHeadSpan_mono T (by omega)
          (fdSnocB_mem_headSpan T (fdMulRightB_ofWord_mem_wordSpan T u _) ⟨k, c, b⟩ 1)
    · refine Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun c _ ↦ ?_)
      change fdOfWord B T u * (fdOfGen B T ⟨k, a, c⟩ * fdOfB B T ((T k).delta c b)) ∈ _
      by_cases hbc : b ≤ c
      · rw [(T k).delta_upper c b hbc, map_zero, mul_zero, mul_zero]; exact Submodule.zero_mem _
      · rw [← mul_assoc, ← fdSnocB_eq_mul]
        have hdrop : fdGenWt T ⟨k, a, c⟩ + 1 ≤ fdGenWt T ⟨k, a, b⟩ := by
          simp only [fdGenWt]
          have ha := a.2; have hc := c.2; have hlt : c.1 < b.1 := not_le.mp hbc
          have : c.1 + (T k).size - a.1 + 1 + 1 ≤ b.1 + (T k).size - a.1 + 1 := by omega
          nlinarith
        exact fdHeadSpan_mono T (by omega)
          (fdSnocB_mem_headSpan T (fdOfWord_mem_wordSpan T u (Nat.lt_succ_self _)) ⟨k, a, c⟩ _)

lemma fdDrinD_mem_headSpan {K : ℕ} {x : FDDrinCarrier B T} (hx : x ∈ fdHeadSpan T K) :
    fdDrinD T x ∈ fdHeadSpan T K := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • fdOfWord B T w by simp [fdOfWord], map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hwk := hx w hw
  rcases w with ⟨α | ⟨u, g, α⟩, hw_v⟩
  · rw [← fdOfB_basis (T := T) α, fdDrinD_ofB]
    have hK : 0 < K := hwk
    exact fdHeadSpan_mono T (by omega) (fdOfB_mem_headSpan T _)
  · rcases hw_v with ⟨hu, h1, h2⟩
    have hw' : fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩ =
        (fdOfWord B T ⟨u, hu⟩ * fdOfGen B T g) * fdOfB B T (B.basis α) := by
      have : fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩ =
          fdSnocB B T g (fdOfWord B T ⟨u, hu⟩) (B.basis α) := by
        simp [fdSnocB_ofWord_basis, fdSingleSnoc, h1, h2]
      exact this.trans (fdSnocB_eq_mul T _ _ _)
    rw [hw', fdDrinD_mul_ofB T (x := fdOfWord B T ⟨u, hu⟩ * fdOfGen B T g)
      (fdMulLin_mem (fdOfWord_mem ⟨u, hu⟩) (fdOfGen_mem g))]
    refine Submodule.add_mem _ ?_ (Submodule.smul_of_tower_mem _ _ ?_)
    · rw [fdMul_ofB_eq]
      have hlt : fdWordWt T u + fdGenWt T g < K := by simpa [fdHeadWt] using hwk
      exact fdMulRightB_mem_headSpan T (fdHeadSpan_mono T (le_of_lt hlt)
        (fdDrinD_ofWord_mul_gen_mem_headSpan T ⟨u, hu⟩ g)) _
    · rw [fdMul_ofB_eq]
      refine fdMulRightB_mem_headSpan T ?_ _
      rw [fdMul_ofGen_eq]
      have hlt : fdWordWt T u + fdGenWt T g < K := by simpa [fdHeadWt] using hwk
      exact fdHeadSpan_mono T (K := fdWordWt T u + 1 + fdGenWt T g) (by omega)
        (fdSnocB_mem_headSpan T (fdOfWord_mem_wordSpan T ⟨u, hu⟩ (Nat.lt_succ_self _)) g 1)

lemma fd_d_bound (N : DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (hN : N.toCochainComplex.Acyclic) {m : ℤ} {y : N.M} (hy : y ∈ N.grading m) (hdy : N.d y = 0) :
    N.d (bound N m y) = y := by
  by_cases h0 : y = 0
  · subst h0; rw [bound_zero, map_zero]
  · unfold bound
    obtain ⟨z, hz, hdz⟩ := exists_d_eq_of_isZero_homology N m (hN m).isZero_homology y hy hdy
    rw [dif_pos ⟨h0, z, hz, hdz⟩]
    exact (Exists.choose_spec (⟨z, hz, hdz⟩ : ∃ z ∈ N.grading (m - 1), N.d z = y)).2 |> fun _ ↦
      (Exists.choose_spec (⟨h0, z, hz, hdz⟩ : y ≠ 0 ∧ ∃ z ∈ N.grading (m - 1), N.d z = y).2).2

/-- One step of the weight-by-weight null-homotopy for `fdDrinAlg B T → N` (`N` acyclic). -/
def fdHeadStep (N : DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (f : FDDrinCarrier B T →ₗ[R] N.M) : FDDrinCarrier B T →ₗ[R] N.M :=
  fdLiftWord B T fun w ↦ match w with
    | ⟨.nil α, _⟩ => op (B.basis α) • bound N 0 (f (fdOfB B T (B.idem (B.basisSrc α))))
    | ⟨.snoc u g α, ⟨hu, _, _⟩⟩ =>
      op (B.basis α) • bound N (u.deg + g.deg) (f (fdOfWord B T ⟨u, hu⟩ * fdOfGen B T g))

lemma fdHeadStep_snocB (N : DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (f : FDDrinCarrier B T →ₗ[R] N.M) (u : FDDrinBasis B T) (g : FDDrinGen T)
    (h1 : u.1.rightV = g.leftV) (b : B.toDGA.A) :
    fdHeadStep T N f (fdSnocB B T g (fdOfWord B T u) b) =
      op (B.idem g.rightV * b) • bound N (u.1.deg + g.deg) (f (fdOfWord B T u * fdOfGen B T g)) := by
  refine fd_basis_linear_ext B
    (f := (fdHeadStep T N f).comp (fdSnocB B T g (fdOfWord B T u)))
    (g := { toFun := fun b ↦ op (B.idem g.rightV * b) •
              bound N (u.1.deg + g.deg) (f (fdOfWord B T u * fdOfGen B T g))
            map_add' := fun x y ↦ by rw [mul_add, MulOpposite.op_add, add_smul]
            map_smul' := fun r x ↦ by rw [mul_smul_comm, op_smul, smul_assoc]; rfl })
    (fun α ↦ ?_) b
  simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, fdSnocB_ofWord_basis,
    fdSingleSnoc, fd_idem_mul_basis]
  split_ifs with ha hb hb
  · simp [fdHeadStep, fdLiftWord_ofWord]
  · exact absurd ha.2 hb
  · exact absurd ⟨h1, hb⟩ ha
  · simp

lemma fdHeadStep_ofB_idem (N : DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (f : FDDrinCarrier B T →ₗ[R] N.M) (v : Fin B.numVertices) :
    fdHeadStep T N f (fdOfB B T (B.idem v)) =
      op (B.idem v) • bound N 0 (f (fdOfB B T (B.idem v))) := by
  conv_lhs => rw [← B.basis.sum_repr (B.idem v)]
  conv_rhs => arg 1; rw [← B.basis.sum_repr (B.idem v), fd_op_sum]
  rw [Finset.sum_smul]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases h0 : B.basis.repr (B.idem v) α = 0
  · simp [h0]
  · rw [map_smul, map_smul, fdOfB_basis, fdHeadStep, fdLiftWord_ofWord]; dsimp only
    rw [op_smul, smul_assoc, (fd_repr_idem_ne_zero B h0).1]

lemma fdHeadStep_mul_ofB (N : DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (f : FDDrinCarrier B T →ₗ[R] N.M) (x : FDDrinCarrier B T) (b : B.toDGA.A) :
    fdHeadStep T N f (x * fdOfB B T b) = op b • fdHeadStep T N f x := by
  refine fdCarrier_induction x (by simp) (fun _ _ h1 h2 ↦ by simp [add_mul, map_add, smul_add, h1, h2])
    (fun r _ h ↦ by simp [smul_mul_assoc, map_smul, h, op_smul_rsmul']) fun w ↦ ?_
  rcases w with ⟨α | ⟨u, g, α⟩, hw_v⟩
  · rw [← fdOfB_basis (T := T) α, fdOfB_mul, ← B.basis.sum_repr (B.basis α * b), map_sum,
      map_sum, fdOfB_basis, fdHeadStep, fdLiftWord_ofWord]
    dsimp only
    rw [← mul_smul, ← op_mul]
    conv_rhs => rw [← B.basis.sum_repr (B.basis α * b)]
    rw [fd_op_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    by_cases h0 : B.basis.repr (B.basis α * b) γ = 0
    · simp [h0]
    · rw [map_smul, map_smul, fdOfB_basis, fdLiftWord_ofWord]
      dsimp only
      rw [op_smul, smul_assoc, fd_repr_mul_left_ne_zero B h0]
  · rcases hw_v with ⟨hu, h1, h2⟩
    rw [fdMul_ofB_eq, fdMulRightB_snoc u g α hu h1 h2, fdHeadStep_snocB T N f ⟨u, hu⟩ g h1,
      ← mul_assoc, fd_idem_mul_basis, if_pos h2, op_mul, mul_smul]
    symm; exact congrArg (op b • ·) (fdLiftWord_ofWord _ _)

lemma fdHeadStep_mem (N : DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (f : FDDrinCarrier B T →ₗ[R] N.M) {m : ℤ} {x : FDDrinCarrier B T}
    (hx : x ∈ fdDrinGrading B T m) : fdHeadStep T N f x ∈ N.grading (m - 1) := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • fdOfWord B T w by simp [fdOfWord], map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hwd := hx w hw
  rcases w with ⟨α | ⟨u, g, α⟩, hw_v⟩
  · rw [fdHeadStep, fdLiftWord_ofWord]
    exact N.mem_grading_congr (by change B.basisDeg α = m at hwd; omega)
      (N.smul_mem _ _ _ _ (bound_mem N 0 _) (B.basis_mem α))
  · rcases hw_v with ⟨hu, h1, h2⟩
    rw [fdHeadStep, fdLiftWord_ofWord]
    exact N.mem_grading_congr (by change u.deg + g.deg + B.basisDeg α = m at hwd; omega)
      (N.smul_mem _ _ _ _ (bound_mem N _ _) (B.basis_mem α))

lemma fdHeadStep_eq_zero (N : DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (f : FDDrinCarrier B T →ₗ[R] N.M) {K : ℕ}
    (hf : ∀ x ∈ fdHeadSpan T K, f x = 0) {x : FDDrinCarrier B T} (hx : x ∈ fdHeadSpan T K) :
    fdHeadStep T N f x = 0 := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • fdOfWord B T w by simp [fdOfWord], map_smul]
  have hwk := hx w hw
  rcases w with ⟨α | ⟨u, g, α⟩, hw_v⟩
  · rw [fdHeadStep, fdLiftWord_ofWord]; dsimp only
    rw [hf _ (fdHeadSpan_mono T (by dsimp only [fdHeadWt] at hwk; omega) (fdOfB_mem_headSpan T _)),
      bound_zero, smul_zero, smul_zero]
  · rcases hw_v with ⟨hu, h1, h2⟩
    rw [fdHeadStep, fdLiftWord_ofWord]; dsimp only
    rw [hf _ (by
        rw [fdMul_ofGen_eq]
        have hlt : fdWordWt T u + fdGenWt T g < K := by simpa [fdHeadWt] using hwk
        exact fdHeadSpan_mono T (K := fdWordWt T u + 1 + fdGenWt T g) (by omega)
          (fdSnocB_mem_headSpan T (fdOfWord_mem_wordSpan T ⟨u, hu⟩ (Nat.lt_succ_self _)) g 1)),
      bound_zero, smul_zero, smul_zero]

lemma fdHeadStep_comm_eq (N : DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (hN : N.toCochainComplex.Acyclic)
    (f : restrictScalars (fdDrinHom B T) (regularModule (fdDrinAlg B T)) ⟶ N)
    {K : ℕ} (hf0 : ∀ x ∈ fdHeadSpan T K, f.toFun x = 0)
    {x : FDDrinCarrier B T} (hx : x ∈ fdHeadSpan T (K + 1)) :
    N.d (fdHeadStep T N f.toFun x) + fdHeadStep T N f.toFun (fdDrinD T x) = f.toFun x := by
  let fF : FDDrinCarrier B T →ₗ[R] N.M := f.toFun
  change N.d (fdHeadStep T N fF x) + fdHeadStep T N fF (fdDrinD T x) = fF x
  rw [← Finsupp.sum_single x, Finsupp.sum]
  simp only [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • fdOfWord B T w by simp [fdOfWord]]
  simp only [map_smul, ← smul_add]
  congr 1
  have hwk := hx w hw
  have hfr : ∀ (z : FDDrinCarrier B T) (b : B.toDGA.A),
      fF (z * fdOfB B T b) = op b • fF z := fun z b ↦ f.map_smul z b
  have hfd : ∀ z : FDDrinCarrier B T, fF (fdDrinD T z) = N.d (fF z) := fun z ↦
    LinearMap.congr_fun f.map_d z
  rcases w with ⟨α | ⟨u, g, α⟩, hw_v⟩
  · have hα : fdOfWord B T ⟨.nil α, trivial⟩ =
        fdOfB B T (B.idem (B.basisSrc α)) * fdOfB B T (B.basis α) := by
      rw [fdOfB_mul, fd_basis_idem_left, fdOfB_basis]
    have hde : fdDrinD T (fdOfB B T (B.idem (B.basisSrc α))) = 0 := by
      rw [fdDrinD_ofB, B.idem_d, map_zero]
    have hfe_m : fF (fdOfB B T (B.idem (B.basisSrc α))) ∈ N.grading 0 :=
      f.map_grading 0 _ (fdOfB_mem (B.idem_deg0 _))
    have hdfe : N.d (fF (fdOfB B T (B.idem (B.basisSrc α)))) = 0 := by
      rw [← hfd, hde, map_zero]
    rw [hα, fdHeadStep_mul_ofB, fdHeadStep_ofB_idem, fdDrinD_mul_ofB T (fdOfB_mem (B.idem_deg0 _)),
      hde, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul, fdHeadStep_mul_ofB,
      fdHeadStep_ofB_idem, hfr,
      N.leibniz _ _ _ _ (N.smul_mem _ _ _ _ (bound_mem N 0 _) (B.idem_deg0 _)) (B.basis_mem α),
      fd_d_mod_smul_idem, fd_d_bound N hN hfe_m hdfe, ← hfr, fdOfB_mul, B.idem_self,
      show (0 - 1 + 0 : ℤ) = -1 by ring,
      Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul,
      neg_add_cancel_right]
  · rcases hw_v with ⟨hu, h1, h2⟩
    set h := fdOfWord B T ⟨u, hu⟩ * fdOfGen B T g
    have hw' : fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩ = h * fdOfB B T (B.basis α) := by
      have : fdOfWord B T ⟨.snoc u g α, ⟨hu, h1, h2⟩⟩ =
          fdSnocB B T g (fdOfWord B T ⟨u, hu⟩) (B.basis α) := by
        simp [fdSnocB_ofWord_basis, fdSingleSnoc, h1, h2]
      exact this.trans (fdSnocB_eq_mul T _ _ _)
    have hm : h ∈ fdDrinGrading B T (u.deg + g.deg) := fdMulLin_mem (fdOfWord_mem ⟨u, hu⟩) (fdOfGen_mem g)
    have hltK : fdWordWt T u + fdGenWt T g ≤ K := by change fdWordWt T u + fdGenWt T g < K + 1 at hwk; omega
    have hdh_K : fdDrinD T h ∈ fdHeadSpan T K :=
      fdHeadSpan_mono T hltK (fdDrinD_ofWord_mul_gen_mem_headSpan T ⟨u, hu⟩ g)
    have hsh : fdHeadStep T N fF h = op (B.idem g.rightV) • bound N (u.deg + g.deg) (fF h) := by
      change fdHeadStep T N fF (fdOfWord B T ⟨u, hu⟩ * fdOfGen B T g) = _
      rw [fdMul_ofGen_eq, fdHeadStep_snocB T N fF ⟨u, hu⟩ g h1 1, mul_one]
    have hfh_m : fF h ∈ N.grading (u.deg + g.deg) := f.map_grading _ _ hm
    have hdfh : N.d (fF h) = 0 := by rw [← hfd]; exact hf0 _ hdh_K
    have hsh_m : fdHeadStep T N fF h ∈ N.grading (u.deg + g.deg - 1) := fdHeadStep_mem T N fF hm
    have hcomm_h : N.d (fdHeadStep T N fF h) + fdHeadStep T N fF (fdDrinD T h) = fF h := by
      rw [fdHeadStep_eq_zero T N fF hf0 hdh_K, add_zero, hsh, fd_d_mod_smul_idem,
        fd_d_bound N hN hfh_m hdfh, ← hfr, show h * fdOfB B T (B.idem g.rightV) = h from by
          dsimp only [h]; rw [mul_assoc, fdOfGen_right]]
    rw [hw', fdHeadStep_mul_ofB, fdDrinD_mul_ofB T hm, map_add, map_zsmul,
      fdHeadStep_mul_ofB, fdHeadStep_mul_ofB, N.leibniz _ _ _ _ hsh_m (B.basis_mem α),
      hfr, ← hcomm_h, smul_add, Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul,
      Units.val_neg, Units.val_one, mul_neg, mul_one, neg_smul]
    abel

def fdNextHom (N : DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (f : restrictScalars (fdDrinHom B T) (regularModule (fdDrinAlg B T)) ⟶ N) :
    restrictScalars (fdDrinHom B T) (regularModule (fdDrinAlg B T)) ⟶ N :=
  let fF : FDDrinCarrier B T →ₗ[R] N.M := f.toFun
  { toFun := fF - (N.d ∘ₗ fdHeadStep T N fF + fdHeadStep T N fF ∘ₗ fdDrinD T)
    map_smul := fun x b ↦ by
      let x' : FDDrinCarrier B T := x
      have hfm : fF (x' * fdOfB B T b) = op b • fF x' := f.map_smul x' b
      change fF (x' * fdOfB B T b) -
          (N.d (fdHeadStep T N fF (x' * fdOfB B T b)) +
            fdHeadStep T N fF (fdDrinD T (x' * fdOfB B T b))) =
        op b • (fF x' - (N.d (fdHeadStep T N fF x') + fdHeadStep T N fF (fdDrinD T x')))
      rw [hfm, fdHeadStep_mul_ofB, smul_sub, smul_add]
      clear hfm
      congr 1
      induction x' using DirectSum.Decomposition.inductionOn (fdDrinGrading B T) with
      | zero => simp
      | add x₁ x₂ h₁ h₂ =>
        simp only [add_mul, map_add, smul_add]
        calc _ = (N.d (op b • fdHeadStep T N fF x₁) + fdHeadStep T N fF (fdDrinD T (x₁ * fdOfB B T b))) +
            (N.d (op b • fdHeadStep T N fF x₂) + fdHeadStep T N fF (fdDrinD T (x₂ * fdOfB B T b))) := by abel
          _ = _ := by rw [h₁, h₂]; abel
      | @homogeneous m x =>
        induction b using DirectSum.Decomposition.inductionOn B.toDGA.grading with
        | zero => simp
        | add b₁ b₂ h₁ h₂ =>
          simp only [mul_add, map_add, MulOpposite.op_add, add_smul]
          calc _ = (N.d (op b₁ • fdHeadStep T N fF x.1) + fdHeadStep T N fF (fdDrinD T (x.1 * fdOfB B T b₁))) +
              (N.d (op b₂ • fdHeadStep T N fF x.1) + fdHeadStep T N fF (fdDrinD T (x.1 * fdOfB B T b₂))) := by abel
            _ = _ := by rw [h₁, h₂]; abel
        | @homogeneous n b =>
          rw [fdDrinD_mul_ofB T x.2 b.1, map_add, map_zsmul, fdHeadStep_mul_ofB, fdHeadStep_mul_ofB,
            N.leibniz _ _ _ _ (fdHeadStep_mem T N fF x.2) b.2,
            Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one,
            mul_neg, mul_one, neg_smul]
          abel
    map_grading := fun m x hx ↦
      Submodule.sub_mem _ (f.map_grading m x hx) (Submodule.add_mem _
        (N.mem_grading_congr (by omega) (N.d_mem _ _ (fdHeadStep_mem T N fF hx)))
        (N.mem_grading_congr (by omega) (fdHeadStep_mem T N fF (fdDrinD_mem T m x hx))))
    map_d := LinearMap.ext fun x ↦ by
      let x' : FDDrinCarrier B T := x
      change fF (fdDrinD T x') - (N.d (fdHeadStep T N fF (fdDrinD T x')) +
          fdHeadStep T N fF (fdDrinD T (fdDrinD T x'))) =
        N.d (fF x' - (N.d (fdHeadStep T N fF x') + fdHeadStep T N fF (fdDrinD T x')))
      have hdd1 : fdDrinD T (fdDrinD T x') = 0 := LinearMap.congr_fun (fdDrinD_comp_d T) x'
      have hdd2 : N.d (N.d (fdHeadStep T N fF x')) = 0 := LinearMap.congr_fun N.d_comp_d _
      have hfd : fF (fdDrinD T x') = N.d (fF x') := LinearMap.congr_fun f.map_d x'
      rw [hfd, hdd1, map_zero, add_zero, map_sub, map_add, hdd2, zero_add] }

def fdHomSeq (N : DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (g : restrictScalars (fdDrinHom B T) (regularModule (fdDrinAlg B T)) ⟶ N) :
    ℕ → (restrictScalars (fdDrinHom B T) (regularModule (fdDrinAlg B T)) ⟶ N)
  | 0 => g
  | k + 1 => fdNextHom T N (fdHomSeq N g k)

def fdTotalHeadHom (N : DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (g : restrictScalars (fdDrinHom B T) (regularModule (fdDrinAlg B T)) ⟶ N) :
    FDDrinCarrier B T →ₗ[R] N.M :=
  fdLiftWord B T fun w ↦ ∑ k ∈ Finset.range (fdHeadWt T w.1 + 1),
    fdHeadStep T N (fdHomSeq T N g k).toFun (fdOfWord B T w)

/-- **The restriction of `fdDrinAlg B T` to `B` is homotopically projective.** -/
theorem leftOrthogonal_restrictScalars_fdDrin :
    (acyclic' B.toDGA).leftOrthogonal
      ((toHomotopyCategory B.toDGA).obj
        (restrictScalars (fdDrinHom B T) (regularModule (fdDrinAlg B T)))) := by
  rw [leftOrthogonal_acyclic_iff]
  intro N hN g
  have hseq0 : ∀ K, ∀ x ∈ fdHeadSpan T K, (fdHomSeq T N g K).toFun x = 0 := by
    intro K; induction K with
    | zero =>
      intro x hx
      have hx0 : x = 0 := by
        ext w; rw [Finsupp.zero_apply]; by_contra h
        exact absurd (hx w (Finsupp.mem_support_iff.mpr h)) (Nat.not_lt_zero _)
      change g.toFun x = 0; rw [hx0]; exact g.toFun.map_zero
    | succ K ih =>
      intro x hx
      exact sub_eq_zero.mpr (fdHeadStep_comm_eq T N hN _ ih hx).symm
  have hsum : ∀ {L : ℕ} {x : FDDrinCarrier B T}, x ∈ fdHeadSpan T L →
      fdTotalHeadHom T N g x =
        ∑ k ∈ Finset.range L, fdHeadStep T N (fdHomSeq T N g k).toFun x := by
    intro L x hx
    rw [← Finsupp.sum_single x, Finsupp.sum]
    simp only [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [show Finsupp.single w (x w) = x w • fdOfWord B T w by simp [fdOfWord]]
    simp only [map_smul, ← Finset.smul_sum]
    congr 1
    rw [fdTotalHeadHom, fdLiftWord_ofWord]
    have hwl := hx w hw
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k _ hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    exact fdHeadStep_eq_zero T N _ (hseq0 k) (fdOfWord_mem_headSpan T w (by omega))
  refine ⟨{ toLinearMap :=
              { toFun := fdTotalHeadHom T N g
                map_add' := map_add _
                map_smul' := fun b x ↦ by
                  let x' : FDDrinCarrier B T := x
                  change fdTotalHeadHom T N g (x' * fdOfB B T b.unop) =
                    b • fdTotalHeadHom T N g x'
                  refine fdCarrier_induction x' (by simp)
                    (fun _ _ h1 h2 ↦ by simp [add_mul, map_add, smul_add, h1, h2])
                    (fun r _ h ↦ by simp [smul_mul_assoc, map_smul, h, smul_comm b r])
                    fun w ↦ ?_
                  have hw := fdOfWord_mem_headSpan T w (Nat.lt_succ_self _)
                  rw [hsum hw, hsum (fdMul_ofB_eq T _ _ ▸ fdMulRightB_mem_headSpan T hw _),
                    Finset.smul_sum]
                  exact Finset.sum_congr rfl fun k _ ↦ fdHeadStep_mul_ofB T N _ _ _ }
            map_grading := fun m x hx ↦ by
              let x' : FDDrinCarrier B T := x
              have hx' : x' ∈ fdDrinGrading B T m := hx
              change fdTotalHeadHom T N g x' ∈ N.grading (m - 1)
              rw [← Finsupp.sum_single x', Finsupp.sum, map_sum]
              refine Submodule.sum_mem _ fun w hw ↦ ?_
              rw [show Finsupp.single w (x' w) = x' w • fdOfWord B T w by simp [fdOfWord], map_smul,
                fdTotalHeadHom, fdLiftWord_ofWord]
              exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦
                fdHeadStep_mem T N _ (hx' w hw ▸ fdOfWord_mem w))
            homotopy_eq := fun x ↦ by
              let x' : FDDrinCarrier B T := x
              let gF : FDDrinCarrier B T →ₗ[R] N.M := g.toFun
              change gF x' - 0 = N.d (fdTotalHeadHom T N g x') + fdTotalHeadHom T N g (fdDrinD T x')
              rw [sub_zero]
              refine fdCarrier_induction x' (by simp)
                (fun _ _ h1 h2 ↦ by simp only [map_add]; rw [h1, h2]; abel)
                (fun r _ h ↦ by simp only [map_smul, ← smul_add, h]) fun w ↦ ?_
              have hw := fdOfWord_mem_headSpan T w (Nat.lt_succ_self _)
              rw [hsum hw, hsum (fdDrinD_mem_headSpan T hw), map_sum, ← Finset.sum_add_distrib]
              have hst : ∀ k, N.d (fdHeadStep T N (fdHomSeq T N g k).toFun (fdOfWord B T w)) +
                  fdHeadStep T N (fdHomSeq T N g k).toFun (fdDrinD T (fdOfWord B T w)) =
                  (fdHomSeq T N g k).toFun (fdOfWord B T w) -
                    (fdHomSeq T N g (k + 1)).toFun (fdOfWord B T w) := fun k ↦
                (sub_sub_cancel _ _).symm
              simp_rw [hst]
              rw [Finset.sum_range_sub', hseq0 _ _ hw, sub_zero]
              rfl }⟩

/-- Submodule of elements supported on words with at most `K` Drinfeld generators. -/
def fdCountSpan (K : ℕ) : Submodule R (FDDrinCarrier B T) where
  carrier := { x | ∀ w ∈ x.support, w.1.genCount ≤ K }
  zero_mem' _ hw := absurd hw (by simp)
  add_mem' hx hy w hw := by
    classical
    exact (Finset.mem_union.mp (Finsupp.support_add hw)).elim (hx w) (hy w)
  smul_mem' _ _ hx w hw := hx w (Finsupp.support_smul hw)

lemma fdCountSpan_mono {K L : ℕ} (h : K ≤ L) : fdCountSpan T K ≤ fdCountSpan T L :=
  fun _ hx w hw ↦ le_trans (hx w hw) h

lemma fdOfWord_mem_countSpan {K : ℕ} (w : FDDrinBasis B T) (h : w.1.genCount ≤ K) :
    fdOfWord B T w ∈ fdCountSpan T K := by
  intro w' hw'
  classical
  rw [fdOfWord, Finsupp.mem_support_iff, Finsupp.single_apply] at hw'
  split_ifs at hw' with hEq
  · rwa [← hEq]
  · exact absurd rfl hw'

lemma fdOfB_mem_countSpan (b : B.toDGA.A) : fdOfB B T b ∈ fdCountSpan T 0 := by
  rw [← B.basis.sum_repr b, map_sum]
  refine Submodule.sum_mem _ fun α _ ↦ ?_
  rw [map_smul, fdOfB_basis]
  exact Submodule.smul_mem _ _ (fdOfWord_mem_countSpan T _ le_rfl)

lemma fdSnocB_mem_countSpan {K : ℕ} {x : FDDrinCarrier B T} (hx : x ∈ fdCountSpan T K)
    (g : FDDrinGen T) (b : B.toDGA.A) : fdSnocB B T g x b ∈ fdCountSpan T (K + 1) := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine Submodule.sum_mem _ fun u hu ↦ ?_
  rw [show Finsupp.single u (x u) = x u • fdOfWord B T u by simp [fdOfWord],
    map_smul, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  rw [← B.basis.sum_repr b, map_sum]
  refine Submodule.sum_mem _ fun α _ ↦ ?_
  rw [map_smul, fdSnocB_ofWord_basis, fdSingleSnoc]
  refine Submodule.smul_mem _ _ ?_
  split_ifs with h
  · exact fdOfWord_mem_countSpan T _ (Nat.add_le_add_right (hx u hu) 1)
  · exact Submodule.zero_mem _

lemma fdMul_ofB_mem_countSpan {K : ℕ} {x : FDDrinCarrier B T} (hx : x ∈ fdCountSpan T K)
    (b : B.toDGA.A) : x * fdOfB B T b ∈ fdCountSpan T K := by
  rw [← Finsupp.sum_single x, Finsupp.sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • fdOfWord B T w by simp [fdOfWord], smul_mul_assoc,
    fdMul_ofB_eq]
  refine Submodule.smul_mem _ _ ?_
  have hwk := hx w hw
  rcases w with ⟨α | ⟨u, g, α⟩, hw_v⟩
  · rw [fdMulRightB_nil]; exact fdCountSpan_mono T (Nat.zero_le K) (fdOfB_mem_countSpan T _)
  · rcases hw_v with ⟨hu, h1, h2⟩
    rw [fdMulRightB_snoc u g α hu h1 h2]
    have hgc : u.genCount + 1 ≤ K := hwk
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    exact fdSnocB_mem_countSpan T (fdOfWord_mem_countSpan T ⟨u, hu⟩ (by change u.genCount ≤ K'; omega)) g _

lemma fdDrinD_mem_countSpan {K : ℕ} {x : FDDrinCarrier B T} (hx : x ∈ fdCountSpan T K) :
    fdDrinD T x ∈ fdCountSpan T K := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • fdOfWord B T w by simp [fdOfWord], map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hwk := hx w hw
  suffices ∀ (w : FDDrinWord B T) (hwf : w.Valid) (K : ℕ), w.genCount ≤ K →
      fdDrinD T (fdOfWord B T ⟨w, hwf⟩) ∈ fdCountSpan T K from this w.1 w.2 K hwk
  intro w; induction w with
  | nil α =>
    intro hwf K _
    rw [← fdOfB_basis (T := T) α, fdDrinD_ofB]
    exact fdCountSpan_mono T (Nat.zero_le K) (fdOfB_mem_countSpan T _)
  | snoc u g α ih =>
    intro ⟨hu, h1, h2⟩ K hwk
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by simp only [FDDrinWord.genCount] at hwk; omega⟩
    have huK' : u.genCount ≤ K' := by simp only [FDDrinWord.genCount] at hwk; omega
    rw [fdOfWord_snoc_eq u g α hu h1 h2, fdDrinD_snocB T (fdOfWord_mem ⟨u, hu⟩)]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact fdSnocB_mem_countSpan T (ih hu K' huK') g _
    · refine Submodule.smul_of_tower_mem _ _ (fdMul_ofB_mem_countSpan T ?_ _)
      rcases g with ⟨k, a, b⟩
      simp only [fdDrinGenBoundary, mul_sub, mul_smul_comm, Finset.mul_sum]
      refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
      · split_ifs
        · rw [mul_smul_comm]
          exact Submodule.smul_of_tower_mem _ _
            (fdCountSpan_mono T (Nat.le_succ K')
              (fdMul_ofB_mem_countSpan T (fdOfWord_mem_countSpan T ⟨u, hu⟩ huK') _))
        · rw [mul_zero]; exact Submodule.zero_mem _
      · refine Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun c _ ↦ ?_)
        change fdOfWord B T ⟨u, hu⟩ * (fdOfB B T _ * fdOfGen B T ⟨k, c, b⟩) ∈ _
        rw [← mul_assoc, fdMul_ofGen_eq]
        exact fdSnocB_mem_countSpan T
          (fdMul_ofB_mem_countSpan T (fdOfWord_mem_countSpan T ⟨u, hu⟩ huK') _) ⟨k, c, b⟩ 1
      · refine Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun c _ ↦ ?_)
        change fdOfWord B T ⟨u, hu⟩ * (fdOfGen B T ⟨k, a, c⟩ * fdOfB B T _) ∈ _
        rw [← mul_assoc, ← fdSnocB_eq_mul]
        exact fdSnocB_mem_countSpan T (fdOfWord_mem_countSpan T ⟨u, hu⟩ huK') ⟨k, a, c⟩ _
    · exact Submodule.smul_of_tower_mem _ _
        (fdSnocB_mem_countSpan T (fdOfWord_mem_countSpan T ⟨u, hu⟩ huK') g _)

/-- One step of the contracting homotopy proving `isHomologicalEpi_fdDrinHom`. -/
def fdStep (Y : DifferentialGradedModule.{0, 0, 0} (fdDrinAlg B T))
    (δ : FDDrinCarrier B T →ₗ[R] Y.M) : FDDrinCarrier B T →ₗ[R] Y.M :=
  fdLiftWord B T fun w ↦ match w with
    | ⟨.nil _, _⟩ => 0
    | ⟨.snoc u g α, ⟨hu, _, _⟩⟩ =>
      letI : Module (FDDrinCarrier B T)ᵐᵒᵖ Y.M := Y.rmodule
      (-((u.deg.negOnePow : ℤ) * fdSign (T g.1) g.2.1)) •
        ∑ c : Fin (T g.1).size,
          op (fdOfGen B T ⟨g.1, c, g.2.2⟩ * fdOfB B T (B.basis α)) •
            δ (fdOfWord B T ⟨u, hu⟩ * fdOfGen B T ⟨g.1, g.2.1, c⟩)

lemma fdStep_snocB (Y : DifferentialGradedModule.{0, 0, 0} (fdDrinAlg B T))
    (δ : FDDrinCarrier B T →ₗ[R] Y.M) {m : ℤ} {x : FDDrinCarrier B T}
    (hx : x ∈ fdDrinGrading B T m) (k : ι) (a b : Fin (T k).size) (w : B.toDGA.A) :
    letI : Module (FDDrinCarrier B T)ᵐᵒᵖ Y.M := Y.rmodule
    fdStep T Y δ (fdSnocB B T ⟨k, a, b⟩ x w) =
      (-((m.negOnePow : ℤ) * fdSign (T k) a)) •
        ∑ c : Fin (T k).size,
          op (fdOfGen B T ⟨k, c, b⟩ * fdOfB B T w) • δ (x * fdOfGen B T ⟨k, a, c⟩) := by
  letI : Module (FDDrinCarrier B T)ᵐᵒᵖ Y.M := Y.rmodule
  haveI : IsScalarTower R (FDDrinCarrier B T)ᵐᵒᵖ Y.M := Y.isScalarTower
  rw [← Finsupp.sum_single x, Finsupp.sum]
  simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, Finset.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hud : u.1.deg = m := hx u hu
  rw [show Finsupp.single u (x u) = x u • fdOfWord B T u by simp [fdOfWord]]
  simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, ← smul_comm (x u), ← Finset.smul_sum]
  congr 1
  rw [← B.basis.sum_repr w]
  simp only [map_sum, Finset.mul_sum, show ∀ (f : Fin B.dim → FDDrinCarrier B T),
      op (∑ α, f α) = ∑ α, op (f α) from fun f ↦ map_sum opAddEquiv f Finset.univ,
    Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [map_smul, mul_smul_comm, op_smul, smul_assoc, ← smul_comm (B.basis.repr w α),
    ← Finset.smul_sum]
  congr 1
  rw [fdSnocB_ofWord_basis, fdSingleSnoc, ← hud]
  split_ifs with h
  · simp [fdStep, fdLiftWord_ofWord]
  · rw [map_zero]; symm; rw [Finset.sum_eq_zero, smul_zero]; intro c _
    by_cases h1 : u.1.rightV = (T k).vert a
    · have h2 : (T k).vert b ≠ B.basisSrc α := fun h2 ↦ h ⟨h1, h2⟩
      have hz : fdOfGen B T ⟨k, c, b⟩ * fdOfB B T (B.basis α) = 0 := by
        rw [← fdOfGen_right T ⟨k, c, b⟩, mul_assoc, fdOfB_mul, fd_idem_mul_basis, if_neg h2,
          map_zero, mul_zero]
      rw [hz, op_zero, zero_smul]
    · have hz : fdOfWord B T u * fdOfGen B T ⟨k, a, c⟩ = 0 := by
        rw [← fdOfGen_left T ⟨k, a, c⟩, ← mul_assoc, fdMul_ofB_eq, fdMulRightB_ofWord_idem,
          if_neg h1, zero_mul]
      rw [hz, map_zero, smul_zero]

lemma fdStep_mul_ofB (Y : DifferentialGradedModule.{0, 0, 0} (fdDrinAlg B T))
    (δ : FDDrinCarrier B T →ₗ[R] Y.M) (x : FDDrinCarrier B T) (b : B.toDGA.A) :
    letI : Module (FDDrinCarrier B T)ᵐᵒᵖ Y.M := Y.rmodule
    fdStep T Y δ (x * fdOfB B T b) = op (fdOfB B T b) • fdStep T Y δ x := by
  letI : Module (FDDrinCarrier B T)ᵐᵒᵖ Y.M := Y.rmodule
  haveI : IsScalarTower R (FDDrinCarrier B T)ᵐᵒᵖ Y.M := Y.isScalarTower
  refine fdCarrier_induction x (by simp)
    (fun _ _ h1 h2 ↦ by simp [add_mul, map_add, smul_add, h1, h2])
    (fun r _ h ↦ by simp [smul_mul_assoc, map_smul, h, smul_comm (op (fdOfB B T b)) r]) fun w ↦ ?_
  rcases w with ⟨α | ⟨u, ⟨k, a, c⟩, α⟩, hw_v⟩
  · rw [← fdOfB_basis (T := T) α, fdOfB_mul, ← B.basis.sum_repr (B.basis α * b), map_sum,
      map_sum, fdOfB_basis]
    simp [fdStep, fdOfB_basis, fdLiftWord_ofWord]
  · rcases hw_v with ⟨hu, h1, h2⟩
    rw [fdOfWord_snoc_eq u ⟨k, a, c⟩ α hu h1 h2, fdMul_ofB_eq, fdMulRightB_snocB,
      fdStep_snocB T Y δ (fdOfWord_mem ⟨u, hu⟩) k a c (B.basis α * b),
      fdStep_snocB T Y δ (fdOfWord_mem ⟨u, hu⟩) k a c (B.basis α),
      smul_comm (op _)]
    congr 1; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← fdOfB_mul, ← mul_assoc, op_mul, mul_smul]

lemma fdStep_mem (Y : DifferentialGradedModule.{0, 0, 0} (fdDrinAlg B T))
    (δ : FDDrinCarrier B T →ₗ[R] Y.M)
    (hδm : ∀ m (x : FDDrinCarrier B T), x ∈ fdDrinGrading B T m → δ x ∈ Y.grading m)
    {m : ℤ} {x : FDDrinCarrier B T} (hx : x ∈ fdDrinGrading B T m) :
    fdStep T Y δ x ∈ Y.grading (m - 1) := by
  letI : Module (FDDrinCarrier B T)ᵐᵒᵖ Y.M := Y.rmodule
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • fdOfWord B T w by simp [fdOfWord], map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hwd := hx w hw
  rcases w with ⟨α | ⟨u, ⟨k, a, b⟩, α⟩, hw_v⟩
  · simp [fdStep, fdLiftWord_ofWord]
  · rcases hw_v with ⟨hu, _, _⟩
    rw [fdStep, fdLiftWord_ofWord]; dsimp only
    refine Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun c _ ↦ ?_)
    have h1 := hδm _ _ (fdMulLin_mem (fdOfWord_mem ⟨u, hu⟩) (fdOfGen_mem (T := T) ⟨k, a, c⟩))
    have h2 := fdMulLin_mem (fdOfGen_mem (T := T) ⟨k, c, b⟩) (fdOfB_mem (T := T) (B.basis_mem α))
    exact Y.mem_grading_congr (by
      change u.deg + ((T k).deg b - (T k).deg a - 1) + B.basisDeg α = m at hwd
      dsimp only [FDDrinGen.deg]; omega)
      (Y.smul_mem _ _ _ _ h1 h2)

lemma fdStep_eq_zero (Y : DifferentialGradedModule.{0, 0, 0} (fdDrinAlg B T))
    (δ : FDDrinCarrier B T →ₗ[R] Y.M) {K : ℕ}
    (hδ0 : ∀ x ∈ fdCountSpan T K, δ x = 0) {x : FDDrinCarrier B T} (hx : x ∈ fdCountSpan T K) :
    fdStep T Y δ x = 0 := by
  letI : Module (FDDrinCarrier B T)ᵐᵒᵖ Y.M := Y.rmodule
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • fdOfWord B T w by simp [fdOfWord], map_smul]
  have hwk := hx w hw
  rcases w with ⟨α | ⟨u, ⟨k, a, b⟩, α⟩, hw_v⟩
  · simp [fdStep, fdLiftWord_ofWord]
  · rcases hw_v with ⟨hu, _, _⟩
    rw [fdStep, fdLiftWord_ofWord]; dsimp only
    rw [Finset.sum_eq_zero, smul_zero, smul_zero]
    intro c _
    have hmem : fdOfWord B T ⟨u, hu⟩ * fdOfGen B T ⟨k, a, c⟩ ∈ fdCountSpan T K := by
      rw [fdMul_ofGen_eq]
      exact fdCountSpan_mono T (by dsimp only [FDDrinWord.genCount] at hwk; omega)
        (fdSnocB_mem_countSpan T (fdOfWord_mem_countSpan T ⟨u, hu⟩ le_rfl) ⟨k, a, c⟩ 1)
    rw [hδ0 _ hmem, smul_zero]

lemma fdStep_comm_gen (Y : DifferentialGradedModule.{0, 0, 0} (fdDrinAlg B T))
    (δ : FDDrinCarrier B T →ₗ[R] Y.M)
    (hδr : ∀ (x : FDDrinCarrier B T) (b : B.toDGA.A), δ (x * fdOfB B T b) =
      @SMul.smul (FDDrinCarrier B T)ᵐᵒᵖ Y.M Y.rmodule.toSMul (op (fdOfB B T b)) (δ x))
    (hδm : ∀ m (x : FDDrinCarrier B T), x ∈ fdDrinGrading B T m → δ x ∈ Y.grading m)
    (hδd : ∀ (x : FDDrinCarrier B T), δ (fdDrinD T x) = Y.d (δ x))
    {K : ℕ} (hδ0 : ∀ x ∈ fdCountSpan T K, δ x = 0)
    (k : ι) (a b : Fin (T k).size) {m : ℤ} {u : FDDrinCarrier B T}
    (hu : u ∈ fdDrinGrading B T m) (huK : u ∈ fdCountSpan T K) :
    Y.d (fdStep T Y δ (u * fdOfGen B T ⟨k, a, b⟩)) +
      fdStep T Y δ (fdDrinD T (u * fdOfGen B T ⟨k, a, b⟩)) =
      δ (u * fdOfGen B T ⟨k, a, b⟩) := by
  letI : Module (FDDrinCarrier B T)ᵐᵒᵖ Y.M := Y.rmodule
  haveI : IsScalarTower R (FDDrinCarrier B T)ᵐᵒᵖ Y.M := Y.isScalarTower
  have hδr' : ∀ (x : FDDrinCarrier B T) (b : B.toDGA.A), δ (x * fdOfB B T b) = op (fdOfB B T b) • δ x :=
    hδr
  have hYleib : ∀ (p q : ℤ) (y : Y.M) (z : FDDrinCarrier B T),
      y ∈ Y.grading p → z ∈ fdDrinGrading B T q →
      Y.d (op z • y) = op z • Y.d y + (p.negOnePow : ℤ) • (op (fdDrinD T z) • y) :=
    Y.leibniz
  let g : Fin (T k).size → Fin (T k).size → FDDrinCarrier B T := fun x y ↦ fdOfGen B T ⟨k, x, y⟩
  let Δ : Fin (T k).size → Fin (T k).size → FDDrinCarrier B T := fun x y ↦ fdOfB B T ((T k).delta x y)
  have hbd : ∀ x y, fdDrinD T (g x y) =
      (if x = y then fdSign (T k) x • fdOfB B T (B.idem ((T k).vert x)) else 0)
      - fdSign (T k) x • ∑ c, Δ x c * g c y
      - fdSign (T k) x • ∑ c, g x c * Δ c y := fdDrinD_ofGen T k
  have hs_u : ∀ x y, fdStep T Y δ (u * g x y) =
      (-((m.negOnePow : ℤ) * fdSign (T k) x)) • ∑ c, op (g c y) • δ (u * g x c) := fun x y ↦ by
    change fdStep T Y δ (u * fdOfGen B T ⟨k, x, y⟩) = _
    rw [fdMul_ofGen_eq, fdStep_snocB T Y δ hu k x y 1]
    simp only [fdMul_ofB_eq, fdMulRightB_one]; rfl
  have hdu : fdDrinD T u ∈ fdDrinGrading B T (m + 1) := fdDrinD_mem T m u hu
  have hd_u : fdDrinD T (u * g a b) =
      fdDrinD T u * g a b + (m.negOnePow : ℤ) • (u * fdDrinD T (g a b)) :=
    fdDrinD_leibniz T m _ u (g a b) hu (fdOfGen_mem ⟨k, a, b⟩)
  have hstep_du : fdStep T Y δ (fdDrinD T u * g a b) =
      ((m.negOnePow : ℤ) * fdSign (T k) a) • ∑ c, op (g c b) • δ (fdDrinD T u * g a c) := by
    change fdStep T Y δ (fdDrinD T u * fdOfGen B T ⟨k, a, b⟩) = _
    rw [fdMul_ofGen_eq, fdStep_snocB T Y δ hdu k a b 1]
    simp only [fdMul_ofB_eq, fdMulRightB_one, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul,
      Units.val_neg, Units.val_one, mul_neg, mul_one, neg_mul, neg_neg]; rfl
  have hite_d : ∀ c, δ (u *
      if a = c then fdSign (T k) a • fdOfB B T (B.idem ((T k).vert a)) else 0) = 0 := fun c ↦ by
    split_ifs
    · rw [mul_smul_comm, map_zsmul, hδ0 _ (fdMul_ofB_mem_countSpan T huK _), smul_zero]
    · simp
  have hite_s : fdStep T Y δ (u *
      if a = b then fdSign (T k) a • fdOfB B T (B.idem ((T k).vert a)) else 0) = 0 := by
    split_ifs
    · rw [mul_smul_comm, map_zsmul,
        fdStep_eq_zero T Y δ hδ0 (fdMul_ofB_mem_countSpan T huK _), smul_zero]
    · simp
  have hstep_dh : (m.negOnePow : ℤ) • fdStep T Y δ (u * fdDrinD T (g a b)) =
      -(∑ r, ∑ c, op (g c b) • δ (u * Δ a r * g r c))
      + ∑ r, ∑ c, op (g c r * Δ r b) • δ (u * g a c) := by
    rw [hbd a b]
    simp only [mul_sub, mul_smul_comm, Finset.mul_sum, map_sub, map_zsmul, map_sum, hite_s, zero_sub]
    have ht1 : (m.negOnePow : ℤ) • fdSign (T k) a • ∑ r, fdStep T Y δ (u * (Δ a r * g r b)) =
        ∑ r, ∑ c, op (g c b) • δ (u * Δ a r * g r c) := by
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← mul_assoc]
      have hud : u * Δ a r ∈ fdDrinGrading B T (m + ((T k).deg r - (T k).deg a + 1)) :=
        fdMulLin_mem hu (fdOfB_mem ((T k).delta_mem a r))
      have hs := fdStep_snocB T Y δ hud k r b 1
      rw [← fdMul_ofGen_eq] at hs
      simp only [fdMul_ofB_eq, fdMulRightB_one, fd_negOnePow_add_sub, neg_mul, neg_neg] at hs
      change (m.negOnePow : ℤ) • fdSign (T k) a • fdStep T Y δ (u * Δ a r * fdOfGen B T ⟨k, r, b⟩) = _
      rw [hs, smul_smul, smul_smul]
      have hm2 := dSign_sq m; have ha2 := dSign_sq ((T k).deg a); have hr2 := dSign_sq ((T k).deg r)
      rw [show (m.negOnePow : ℤ) * fdSign (T k) a *
          ((m.negOnePow : ℤ) * fdSign (T k) a * fdSign (T k) r * fdSign (T k) r) = 1 from by
        dsimp only [fdSign]
        calc _ = ((m.negOnePow : ℤ) * (m.negOnePow : ℤ)) *
            ((((T k).deg a).negOnePow : ℤ) * (((T k).deg a).negOnePow : ℤ)) *
            ((((T k).deg r).negOnePow : ℤ) * (((T k).deg r).negOnePow : ℤ)) := by ring
          _ = 1 := by rw [hm2, ha2, hr2]; ring, one_zsmul]
    have ht2 : (m.negOnePow : ℤ) • fdSign (T k) a • ∑ r, fdStep T Y δ (u * (g a r * Δ r b)) =
        -(∑ r, ∑ c, op (g c r * Δ r b) • δ (u * g a c)) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← mul_assoc]
      change (m.negOnePow : ℤ) • fdSign (T k) a •
        fdStep T Y δ (u * fdOfGen B T ⟨k, a, r⟩ * fdOfB B T ((T k).delta r b)) = _
      rw [← fdSnocB_eq_mul, fdStep_snocB T Y δ hu k a r ((T k).delta r b), smul_smul, smul_smul,
        show (m.negOnePow : ℤ) * fdSign (T k) a * -((m.negOnePow : ℤ) * fdSign (T k) a) = -1 from by
          dsimp only [fdSign]
          calc _ = -(((m.negOnePow : ℤ) * (m.negOnePow : ℤ)) *
              ((((T k).deg a).negOnePow : ℤ) * (((T k).deg a).negOnePow : ℤ))) := by ring
            _ = -1 := by rw [dSign_sq m, dSign_sq ((T k).deg a)]; ring,
        neg_one_zsmul]
    rw [smul_sub, smul_neg, ht1, ht2, sub_neg_eq_add]
  have hd_step : Y.d (fdStep T Y δ (u * g a b)) =
      -((m.negOnePow : ℤ) * fdSign (T k) a) • ∑ c, op (g c b) • δ (fdDrinD T u * g a c)
      + ∑ c, ∑ r, op (g c b) • δ (u * Δ a r * g r c)
      + ∑ c, ∑ r, op (Δ r c * g c b) • δ (u * g a r)
      + δ (u * g a b)
      - ∑ c, ∑ r, op (Δ c r * g r b) • δ (u * g a c)
      - ∑ c, ∑ r, op (g c r * Δ r b) • δ (u * g a c) := by
    rw [hs_u a b, map_zsmul, map_sum, neg_smul, neg_smul, Finset.smul_sum]
    have hsq : ∀ y : Y.M, ((m.negOnePow : ℤ) * fdSign (T k) a) •
        (((m.negOnePow : ℤ) * fdSign (T k) a) • y) = y := fun y ↦ by
      rw [smul_smul]
      have hm2 := dSign_sq m; have ha2 := dSign_sq ((T k).deg a)
      rw [show ((m.negOnePow : ℤ) * fdSign (T k) a) * ((m.negOnePow : ℤ) * fdSign (T k) a) = 1 from by
        nlinarith [show fdSign (T k) a = ((T k).deg a).negOnePow from rfl], one_zsmul]
    have hper : ∀ c : Fin (T k).size,
        -((m.negOnePow : ℤ) * fdSign (T k) a) • Y.d (op (g c b) • δ (u * g a c)) =
        -((m.negOnePow : ℤ) * fdSign (T k) a) • (op (g c b) • δ (fdDrinD T u * g a c))
        + ∑ r, op (g c b) • δ (u * Δ a r * g r c)
        + ∑ r, op (Δ r c * g c b) • δ (u * g a r)
        + (if c = b then δ (u * g a c) else 0)
        - ∑ r, op (Δ c r * g r b) • δ (u * g a c)
        - ∑ r, op (g c r * Δ r b) • δ (u * g a c) := fun c ↦ by
      have huc : δ (u * g a c) ∈ Y.grading (m + ((T k).deg c - (T k).deg a - 1)) :=
        hδm _ _ (fdMulLin_mem hu (fdOfGen_mem (T := T) ⟨k, a, c⟩))
      rw [hYleib _ _ (δ (u * g a c)) (g c b) huc (fdOfGen_mem (T := T) ⟨k, c, b⟩), ← hδd,
        fdDrinD_leibniz T m _ u (g a c) hu (fdOfGen_mem ⟨k, a, c⟩), hbd a c]
      simp only [mul_sub, mul_smul_comm, Finset.mul_sum, map_add, map_sub, map_zsmul, map_sum,
        hite_d c, zero_sub]
      rw [hbd c b, fd_negOnePow_add_sub', MulOpposite.op_sub, MulOpposite.op_sub,
        sub_smul, sub_smul, op_smul, op_smul,
        show op (∑ r, Δ c r * g r b) = ∑ r, op (Δ c r * g r b) from map_sum opAddEquiv _ _,
        show op (∑ r, g c r * Δ r b) = ∑ r, op (g c r * Δ r b) from map_sum opAddEquiv _ _,
        smul_assoc, smul_assoc, Finset.sum_smul, Finset.sum_smul]
      have hsc : ∀ y : Y.M, ((m.negOnePow : ℤ) * fdSign (T k) a) •
          (((m.negOnePow : ℤ) * fdSign (T k) a * fdSign (T k) c) • (fdSign (T k) c • y)) = y := by
        intro y; simp only [smul_smul]
        rw [show (m.negOnePow : ℤ) * fdSign (T k) a *
            ((m.negOnePow : ℤ) * fdSign (T k) a * fdSign (T k) c * fdSign (T k) c) = 1 from by
          dsimp only [fdSign]
          calc _ = ((m.negOnePow : ℤ) * (m.negOnePow : ℤ)) *
              ((((T k).deg a).negOnePow : ℤ) * (((T k).deg a).negOnePow : ℤ)) *
              ((((T k).deg c).negOnePow : ℤ) * (((T k).deg c).negOnePow : ℤ)) := by ring
            _ = 1 := by rw [dSign_sq m, dSign_sq ((T k).deg a), dSign_sq ((T k).deg c)]; ring,
          one_zsmul]
      have hite_cb : ((m.negOnePow : ℤ) * fdSign (T k) a) •
          (((m.negOnePow : ℤ) * fdSign (T k) a * fdSign (T k) c) •
            (op (if c = b then fdSign (T k) c • fdOfB B T (B.idem ((T k).vert c)) else 0) •
              δ (u * g a c))) = if c = b then δ (u * g a c) else 0 := by
        split_ifs
        · rw [op_smul, smul_assoc, hsc, ← hδr', mul_assoc, fdOfGen_right T ⟨k, a, c⟩]
        · simp
      have hr_rew : ∀ r, op (g c b) • δ (u * (g a r * Δ r c)) =
          op (Δ r c * g c b) • δ (u * g a r) := fun r ↦ by
        rw [← mul_assoc, hδr' _ ((T k).delta r c), op_mul, mul_smul]
      have hl_rew : ∀ r, u * (Δ a r * g r c) = u * Δ a r * g r c := fun _ ↦ (mul_assoc _ _ _).symm
      have hsc_sum : ∀ (f : Fin (T k).size → Y.M),
          ((m.negOnePow : ℤ) * fdSign (T k) a) •
            (((m.negOnePow : ℤ) * fdSign (T k) a * fdSign (T k) c) •
              (fdSign (T k) c • ∑ r, f r)) = ∑ r, f r := fun f ↦ hsc _
      have hsq_op : ∀ (f : Fin (T k).size → Y.M),
          ((m.negOnePow : ℤ) * fdSign (T k) a) •
            (op (g c b) • ((m.negOnePow : ℤ) • fdSign (T k) a • ∑ r, f r)) =
            ∑ r, op (g c b) • f r := fun f ↦ by
        rw [smul_smul, ← smul_comm ((m.negOnePow : ℤ) * fdSign (T k) a) (op _), hsq, Finset.smul_sum]
      simp only [smul_add, smul_sub, smul_neg, neg_smul, neg_neg, hite_cb, hsc_sum, hsq_op,
        hl_rew, hr_rew]
      abel
    rw [show -(∑ c, ((m.negOnePow : ℤ) * fdSign (T k) a) • Y.d (op (g c b) • δ (u * g a c))) =
        ∑ c, -((m.negOnePow : ℤ) * fdSign (T k) a) • Y.d (op (g c b) • δ (u * g a c)) from by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (neg_smul _ _).symm]
    simp_rw [hper, Finset.sum_sub_distrib, Finset.sum_add_distrib, neg_smul,
      Finset.sum_neg_distrib, Finset.smul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change Y.d (fdStep T Y δ (u * g a b)) + fdStep T Y δ (fdDrinD T (u * g a b)) = δ (u * g a b)
  rw [hd_step, hd_u, map_add, map_zsmul, hstep_du, hstep_dh, neg_smul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun r c ↦ op (g c b) • δ (u * Δ a r * g r c))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun c r ↦ op (Δ r c * g c b) • δ (u * g a r))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun r c ↦ op (g c r * Δ r b) • δ (u * g a c))]
  abel

lemma fdStep_comm_eq (Y : DifferentialGradedModule.{0, 0, 0} (fdDrinAlg B T))
    (δ : FDDrinCarrier B T →ₗ[R] Y.M)
    (hδr : ∀ (x : FDDrinCarrier B T) (b : B.toDGA.A), δ (x * fdOfB B T b) =
      @SMul.smul (FDDrinCarrier B T)ᵐᵒᵖ Y.M Y.rmodule.toSMul (op (fdOfB B T b)) (δ x))
    (hδm : ∀ m (x : FDDrinCarrier B T), x ∈ fdDrinGrading B T m → δ x ∈ Y.grading m)
    (hδd : ∀ (x : FDDrinCarrier B T), δ (fdDrinD T x) = Y.d (δ x))
    {K : ℕ} (hδ0 : ∀ x ∈ fdCountSpan T K, δ x = 0)
    {x : FDDrinCarrier B T} (hx : x ∈ fdCountSpan T (K + 1)) :
    Y.d (fdStep T Y δ x) + fdStep T Y δ (fdDrinD T x) = δ x := by
  letI : Module (FDDrinCarrier B T)ᵐᵒᵖ Y.M := Y.rmodule
  have hYleib : ∀ (p q : ℤ) (y : Y.M) (z : FDDrinCarrier B T),
      y ∈ Y.grading p → z ∈ fdDrinGrading B T q →
      Y.d (op z • y) = op z • Y.d y + (p.negOnePow : ℤ) • (op (fdDrinD T z) • y) :=
    Y.leibniz
  rw [← Finsupp.sum_single x, Finsupp.sum]
  simp only [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [show Finsupp.single w (x w) = x w • fdOfWord B T w by simp [fdOfWord]]
  simp only [map_smul, ← smul_add]
  congr 1
  have hwk := hx w hw
  rcases w with ⟨α | ⟨u, ⟨k, a, b⟩, α⟩, hw_v⟩
  · have hα0 : fdOfWord B T ⟨.nil α, trivial⟩ ∈ fdCountSpan T 0 := fdOfWord_mem_countSpan T _ le_rfl
    rw [fdStep_eq_zero T Y δ hδ0 (fdCountSpan_mono T (Nat.zero_le K) hα0),
      fdStep_eq_zero T Y δ hδ0 (fdCountSpan_mono T (Nat.zero_le K) (fdDrinD_mem_countSpan T hα0)),
      hδ0 _ (fdCountSpan_mono T (Nat.zero_le K) hα0), map_zero, add_zero]
  · rcases hw_v with ⟨hu, h1, h2⟩
    set ug : FDDrinCarrier B T := fdOfWord B T ⟨u, hu⟩ * fdOfGen B T ⟨k, a, b⟩
    have hw' : fdOfWord B T ⟨.snoc u ⟨k, a, b⟩ α, ⟨hu, h1, h2⟩⟩ = ug * fdOfB B T (B.basis α) :=
      (fdOfWord_snoc_eq u ⟨k, a, b⟩ α hu h1 h2).trans (fdSnocB_eq_mul T _ _ _)
    have hug_m : ug ∈ fdDrinGrading B T (u.deg + ((T k).deg b - (T k).deg a - 1)) :=
      fdMulLin_mem (fdOfWord_mem ⟨u, hu⟩) (fdOfGen_mem ⟨k, a, b⟩)
    have hcomm := fdStep_comm_gen T Y δ hδr hδm hδd hδ0 k a b (fdOfWord_mem ⟨u, hu⟩)
      (fdOfWord_mem_countSpan T ⟨u, hu⟩ (by change u.genCount + 1 ≤ K + 1 at hwk; show u.genCount ≤ K; omega))
    rw [hw', fdStep_mul_ofB, fdDrinD_mul_ofB T hug_m, map_add, map_zsmul,
      fdStep_mul_ofB, fdStep_mul_ofB,
      hYleib _ _ _ _ (fdStep_mem T Y δ hδm hug_m) (fdOfB_mem (T := T) (B.basis_mem α)),
      fdDrinD_ofB, show δ (ug * fdOfB B T (B.basis α)) = op (fdOfB B T (B.basis α)) • δ ug from hδr _ _, ← hcomm, smul_add,
      Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one,
      mul_neg, mul_one, neg_smul]
    abel

def fdStepSeq (Y : DifferentialGradedModule.{0, 0, 0} (fdDrinAlg B T))
    (δ : FDDrinCarrier B T →ₗ[R] Y.M) : ℕ → (FDDrinCarrier B T →ₗ[R] Y.M)
  | 0 => δ
  | k + 1 =>
    let s := fdStepSeq Y δ k
    s - (Y.d ∘ₗ fdStep T Y s + fdStep T Y s ∘ₗ fdDrinD T)

def fdTotalStepHom (Y : DifferentialGradedModule.{0, 0, 0} (fdDrinAlg B T))
    (δ : FDDrinCarrier B T →ₗ[R] Y.M) : FDDrinCarrier B T →ₗ[R] Y.M :=
  fdLiftWord B T fun w ↦ ∑ k ∈ Finset.range (w.1.genCount + 1),
    fdStep T Y (fdStepSeq T Y δ k) (fdOfWord B T w)

/-- **Adjoining Drinfeld contracting homotopies to any `FiniteDirectedDGA R` is a homological
epimorphism.** -/
theorem isHomologicalEpi_fdDrinHom (B : FiniteDirectedDGA R) {ι : Type}
    (T : ι → FDDrinfeldTest B) : IsHomologicalEpi (fdDrinHom B T) := by
  refine isHomologicalEpi_of_restriction (fdDrinHom B T) (leftOrthogonal_restrictScalars_fdDrin T)
    fun N g g' h1 ↦ ?_
  letI : Module (FDDrinCarrier B T)ᵐᵒᵖ N.M := N.rmodule
  haveI : IsScalarTower R (FDDrinCarrier B T)ᵐᵒᵖ N.M := N.isScalarTower
  have hNleib : ∀ (p q : ℤ) (y : N.M) (z : FDDrinCarrier B T),
      y ∈ N.grading p → z ∈ fdDrinGrading B T q →
      N.d (op z • y) = op z • N.d y + (p.negOnePow : ℤ) • (op (fdDrinD T z) • y) :=
    N.leibniz
  let δ : FDDrinCarrier B T →ₗ[R] N.M :=
    (g.toFun : FDDrinCarrier B T →ₗ[R] N.M) - (g'.toFun : FDDrinCarrier B T →ₗ[R] N.M)
  have hδr : ∀ (x : FDDrinCarrier B T) (b : B.toDGA.A), δ (x * fdOfB B T b) =
      op (fdOfB B T b) • δ x := fun x b ↦ by
    let gF : FDDrinCarrier B T →ₗ[R] N.M := g.toFun
    let gF' : FDDrinCarrier B T →ₗ[R] N.M := g'.toFun
    have e1 : gF (x * fdOfB B T b) = op (fdOfB B T b) • gF x := g.map_smul x b
    have e2 : gF' (x * fdOfB B T b) = op (fdOfB B T b) • gF' x := g'.map_smul x b
    change gF _ - gF' _ = op (fdOfB B T b) • (gF x - gF' x)
    rw [e1, e2, smul_sub]
  have hδm : ∀ m (x : FDDrinCarrier B T), x ∈ fdDrinGrading B T m → δ x ∈ N.grading m := fun m x hx ↦
    Submodule.sub_mem _ (g.map_grading m x hx) (g'.map_grading m x hx)
  have hδd : ∀ (x : FDDrinCarrier B T), δ (fdDrinD T x) = N.d (δ x) := fun x ↦ by
    change g.toFun _ - g'.toFun _ = N.d (g.toFun x - g'.toFun x)
    have e1 : g.toFun (fdDrinD T x) = N.d (g.toFun x) := LinearMap.congr_fun g.map_d x
    have e2 : g'.toFun (fdDrinD T x) = N.d (g'.toFun x) := LinearMap.congr_fun g'.map_d x
    rw [map_sub, e1, e2]
  have hδ0 : ∀ x ∈ fdCountSpan T 0, δ x = 0 := by
    intro x hx
    rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    rw [show Finsupp.single w (x w) = x w • fdOfWord B T w by simp [fdOfWord], map_smul]
    have hwk := hx w hw
    rcases w with ⟨α | ⟨_, _, _⟩, _⟩
    · rw [← fdOfB_basis (T := T) α, ← one_mul (fdOfB B T (B.basis α)), hδr 1 (B.basis α),
        show δ 1 = 0 from sub_eq_zero.mpr h1, smul_zero, smul_zero]
    · simp [FDDrinWord.genCount] at hwk
  let sq := fdStepSeq T N δ
  have hcyc : ∀ k,
      (∀ (x : FDDrinCarrier B T) (b : B.toDGA.A), sq k (x * fdOfB B T b) =
        op (fdOfB B T b) • sq k x) ∧
      (∀ m (x : FDDrinCarrier B T), x ∈ fdDrinGrading B T m → sq k x ∈ N.grading m) ∧
      (∀ (x : FDDrinCarrier B T), sq k (fdDrinD T x) = N.d (sq k x)) := by
    intro k; induction k with
    | zero => exact ⟨hδr, hδm, hδd⟩
    | succ k ih =>
      obtain ⟨hr, hm, hd⟩ := ih
      refine ⟨fun x b ↦ ?_, fun m x hx ↦ ?_, fun x ↦ ?_⟩
      · change sq k (x * fdOfB B T b) -
            (N.d (fdStep T N (sq k) (x * fdOfB B T b)) +
              fdStep T N (sq k) (fdDrinD T (x * fdOfB B T b))) =
          op (fdOfB B T b) • (sq k x - (N.d (fdStep T N (sq k) x) + fdStep T N (sq k) (fdDrinD T x)))
        rw [hr x b, fdStep_mul_ofB, smul_sub, smul_add]
        congr 1
        induction x using DirectSum.Decomposition.inductionOn (fdDrinGrading B T) with
        | zero => simp
        | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, smul_add]; calc _ = (N.d (op (fdOfB B T b) • fdStep T N (sq k) x₁) + fdStep T N (sq k) (fdDrinD T (x₁ * fdOfB B T b))) + (N.d (op (fdOfB B T b) • fdStep T N (sq k) x₂) + fdStep T N (sq k) (fdDrinD T (x₂ * fdOfB B T b))) := by abel
          _ = _ := by rw [h₁, h₂]; abel
        | @homogeneous m x =>
          induction b using DirectSum.Decomposition.inductionOn B.toDGA.grading with
          | zero => simp
          | add b₁ b₂ h₁ h₂ =>
            simp only [map_add, mul_add, MulOpposite.op_add, add_smul]; calc _ = (N.d (op (fdOfB B T b₁) • fdStep T N (sq k) x.1) + fdStep T N (sq k) (fdDrinD T (x.1 * fdOfB B T b₁))) + (N.d (op (fdOfB B T b₂) • fdStep T N (sq k) x.1) + fdStep T N (sq k) (fdDrinD T (x.1 * fdOfB B T b₂))) := by abel
              _ = _ := by rw [h₁, h₂]; abel
          | @homogeneous n b =>
            rw [fdDrinD_mul_ofB T x.2 b.1, map_add, map_zsmul, fdStep_mul_ofB, fdStep_mul_ofB,
              hNleib _ _ _ _ (fdStep_mem T N _ hm x.2) (fdOfB_mem b.2), fdDrinD_ofB,
              Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one,
              mul_neg, mul_one, neg_smul]
            abel
      · exact Submodule.sub_mem _ (hm m x hx) (Submodule.add_mem _
          (N.mem_grading_congr (by omega) (N.d_mem _ _ (fdStep_mem T N _ hm hx)))
          (N.mem_grading_congr (by omega) (fdStep_mem T N _ hm (fdDrinD_mem T m x hx))))
      · change sq k (fdDrinD T x) -
            (N.d (fdStep T N (sq k) (fdDrinD T x)) + fdStep T N (sq k) (fdDrinD T (fdDrinD T x))) =
          N.d (sq k x - (N.d (fdStep T N (sq k) x) + fdStep T N (sq k) (fdDrinD T x)))
        have hdd1 : fdDrinD T (fdDrinD T x) = 0 := LinearMap.congr_fun (fdDrinD_comp_d T) x
        have hdd2 : N.d (N.d (fdStep T N (sq k) x)) = 0 := LinearMap.congr_fun N.d_comp_d _
        rw [hd x, hdd1, map_zero, add_zero, map_sub, map_add, hdd2, zero_add]
  have hseq0 : ∀ k, ∀ x ∈ fdCountSpan T k, sq k x = 0 := by
    intro k; induction k with
    | zero => exact hδ0
    | succ k ih =>
      intro x hx
      obtain ⟨hr, hm, hd⟩ := hcyc k
      exact sub_eq_zero.mpr (fdStep_comm_eq T N (sq k) hr hm hd ih hx).symm
  have hsum : ∀ {K : ℕ} {x : FDDrinCarrier B T}, x ∈ fdCountSpan T K →
      fdTotalStepHom T N δ x = ∑ k ∈ Finset.range (K + 1), fdStep T N (sq k) x := by
    intro K x hx
    rw [← Finsupp.sum_single x, Finsupp.sum]
    simp only [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [show Finsupp.single w (x w) = x w • fdOfWord B T w by simp [fdOfWord]]
    simp only [map_smul, ← Finset.smul_sum]
    congr 1
    rw [fdTotalStepHom, fdLiftWord_ofWord]
    have hwk := hx w hw
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k _ hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    exact fdStep_eq_zero T N (sq k) (hseq0 k) (fdOfWord_mem_countSpan T w (by omega))
  refine ⟨{ toLinearMap :=
              { toFun := fdTotalStepHom T N δ
                map_add' := map_add _
                map_smul' := fun b x ↦ by
                  let x' : FDDrinCarrier B T := x
                  change fdTotalStepHom T N δ (x' * fdOfB B T b.unop) =
                    op (fdOfB B T b.unop) • fdTotalStepHom T N δ x'
                  refine fdCarrier_induction x' (by simp)
                    (fun _ _ h1 h2 ↦ by simp [add_mul, map_add, smul_add, h1, h2])
                    (fun r _ h ↦ by simp [smul_mul_assoc, map_smul, h,
                      smul_comm (op (fdOfB B T b.unop)) r]) fun w ↦ ?_
                  have hw := fdOfWord_mem_countSpan T w le_rfl
                  rw [hsum hw, hsum (fdMul_ofB_mem_countSpan T hw _), Finset.smul_sum]
                  exact Finset.sum_congr rfl fun k _ ↦ fdStep_mul_ofB T N (sq k) _ _ }
            map_grading := fun m x hx ↦ by
              let x' : FDDrinCarrier B T := x
              have hx' : x' ∈ fdDrinGrading B T m := hx
              change fdTotalStepHom T N δ x' ∈ N.grading (m - 1)
              rw [← Finsupp.sum_single x', Finsupp.sum, map_sum]
              refine Submodule.sum_mem _ fun w hw ↦ ?_
              rw [show Finsupp.single w (x' w) = x' w • fdOfWord B T w by simp [fdOfWord], map_smul,
                fdTotalStepHom, fdLiftWord_ofWord]
              exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦
                fdStep_mem T N (sq k) (hcyc k).2.1 (hx' w hw ▸ fdOfWord_mem w))
            homotopy_eq := fun x ↦ by
              let x' : FDDrinCarrier B T := x
              change δ x' = N.d (fdTotalStepHom T N δ x') + fdTotalStepHom T N δ (fdDrinD T x')
              refine fdCarrier_induction x' (by simp)
                (fun _ _ h1 h2 ↦ by simp only [map_add]; rw [h1, h2]; abel)
                (fun r _ h ↦ by simp only [map_smul, ← smul_add, h]) fun w ↦ ?_
              have hw := fdOfWord_mem_countSpan T w le_rfl
              rw [hsum hw, hsum (fdDrinD_mem_countSpan T hw), map_sum, ← Finset.sum_add_distrib]
              have hst : ∀ k, N.d (fdStep T N (sq k) (fdOfWord B T w)) +
                  fdStep T N (sq k) (fdDrinD T (fdOfWord B T w)) =
                  sq k (fdOfWord B T w) - sq (k + 1) (fdOfWord B T w) := fun k ↦
                (sub_sub_cancel _ _).symm
              simp_rw [hst]
              rw [Finset.sum_range_sub', hseq0 _ _ (fdCountSpan_mono T (Nat.le_succ _) hw), sub_zero]
              rfl }⟩

end HomologicalEpi

end IntegralARC.Kernel
