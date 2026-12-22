/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.PointAlgebra
public import IntegralARC.Kernel.TableMap

/-! # The letter table of a twisted complex with a left action

Let `T` be a finite twisted complex over `A` and `σ : C → End T` a left action. A table of letters
of `A`, a table of letters of `C`, and the matrices of some letters of `C` on `T` give a table in
`PointAlg.alg T`. Its letters are those of `A`, those of `C`, and the cells of `T`; the matrices give
two-letter relations for a cell times a letter of `C`. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open DifferentialGraded WordPoly
open scoped BigOperators

namespace LetterSys

/-! ### Sparse rows -/

/-- A row of polynomials, listed by position. -/
abbrev SRow := List (ℕ × Poly)

namespace SRow

/-- The entry at `i`. -/
def ent (r : SRow) (i : ℕ) : Poly := r.flatMap fun t ↦ bif t.1 == i then t.2 else []

/-- All positions are below `n`. -/
def bd (n : ℕ) (r : SRow) : Bool := r.all fun t ↦ decide (t.1 < n)

/-- Multiply the entry at `i` by the letter `s + i` on the right, and add. -/
def cells (s : ℕ) (r : SRow) : Poly := r.flatMap fun t ↦ mul t.2 [(1, [s + t.1])]

variable {A : Type*} [Ring A] (ρ : ℕ → A)

@[simp] lemma ent_nil (i : ℕ) : ent [] i = [] := rfl

lemma eval_ent_cons (j : ℕ) (p : Poly) (r : SRow) (i : ℕ) :
    eval ρ (ent ((j, p) :: r) i) = (if j = i then eval ρ p else 0) + eval ρ (ent r i) := by
  change eval ρ ((bif j == i then p else []) ++ ent r i) = _
  rw [eval_append]
  by_cases h : j = i
  · simp [h]
  · simp [h, beq_eq_false_iff_ne.mpr h]

lemma eval_ent_append (r s : SRow) (i : ℕ) :
    eval ρ (ent (r ++ s) i) = eval ρ (ent r i) + eval ρ (ent s i) := by
  unfold ent; rw [List.flatMap_append, eval_append]

/-- A sum over all positions is a sum over the listed ones. -/
lemma sum_ent {B : Type*} [AddCommMonoid B] {n : ℕ} (g : Fin n → A → B) (hg0 : ∀ i, g i 0 = 0)
    (hg : ∀ i x y, g i (x + y) = g i x + g i y) : ∀ r : SRow, bd n r = true →
      ∑ i : Fin n, g i (eval ρ (ent r i)) =
        (r.map fun t ↦ if h : t.1 < n then g ⟨t.1, h⟩ (eval ρ t.2) else 0).sum
  | [], _ => by simp [hg0]
  | (j, p) :: r, h => by
    simp only [bd, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.map_cons, List.sum_cons, ← sum_ent g hg0 hg r h.2, dite_eq_left h.1]
    simp only [eval_ent_cons, hg, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨j, h.1⟩]
    · simp
    · intro i _ hi
      rw [ite_eq_right (fun h' ↦ hi (Fin.ext h'.symm)), hg0]
    · simp

lemma eval_cells (s : ℕ) {n : ℕ} (r : SRow) (hr : bd n r = true) :
    eval ρ (cells s r) = ∑ i : Fin n, eval ρ (ent r i) * ρ (s + i) := by
  rw [sum_ent ρ (fun i x ↦ x * ρ (s + i)) (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _) r hr]
  induction r with
  | nil => rfl
  | cons t r ih =>
    obtain ⟨j, p⟩ := t
    simp only [bd, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hr
    change eval ρ (mul p [(1, [s + j])] ++ cells s r) = _
    rw [eval_append, List.map_cons, List.sum_cons, ← ih hr.2, eval_mul, dite_eq_left hr.1]
    simp

end SRow

/-! ### The union -/

/-- Finite data of a twisted complex with action: numbers of letters, matrices and positions. -/
structure UData where
  /-- number of letters of `A` -/
  nA : ℕ
  /-- number of letters of `C` -/
  nC : ℕ
  /-- number of cells -/
  nc : ℕ
  /-- `k + 1` if the matrix of the letter is the `k`-th one, `0` if it is not listed -/
  act : ℕ → ℕ
  /-- rows of the matrices -/
  M : ℕ → ℕ → SRow
  /-- rows of the differential -/
  δ : ℕ → SRow
  dg : ℕ → ℤ
  base : ℕ → ℕ
  vert : ℕ → ℕ

namespace UData

variable (u : UData) (SA SC : LetterSys)

/-- First cell. -/
abbrev n1 : ℕ := u.nA + u.nC
/-- Number of letters. -/
abbrev n0 : ℕ := u.nA + u.nC + u.nc

/-- Records of the union. -/
def sys : LetterSys where
  deg a := if a < u.nA then SA.deg a else if a < u.n1 then SC.deg (a - u.nA) else -u.dg (a - u.n1)
  l a := if a < u.nA then SA.l a else if a < u.n1 then u.nA + SC.l (a - u.nA) else u.base (a - u.n1)
  r a := if a < u.nA then SA.r a else if a < u.n1 then u.nA + SC.r (a - u.nA)
    else u.nA + u.vert (a - u.n1)
  D a := if a < u.nA then SA.D a else if a < u.n1 then rename (u.nA + ·) (SC.D (a - u.nA))
    else scale (-sgz (u.dg (a - u.n1))) (SRow.cells u.n1 (u.δ (a - u.n1)))
  T a b := if u.n1 ≤ a ∧ a < u.n0 ∧ u.nA ≤ b ∧ b < u.n1 then
      match u.act (b - u.nA) with
      | 0 => none
      | k + 1 => some (SRow.cells u.n1 (u.M k (a - u.n1)))
    else none

/-- The records of a table are closed and contain no empty word. -/
def tabOK (S : LetterSys) (n : ℕ) : Bool := (List.range n).all fun a ↦
  decide (S.l a < n) && decide (S.r a < n) && below n (S.D a) && noNil (S.D a)

def rowOK (r : SRow) : Bool := SRow.bd u.nc r && r.all fun t ↦ below u.nA t.2 && noNil t.2

/-- The finite conditions; `m` is the number of matrices. -/
def ok (m : ℕ) : Bool := tabOK SA u.nA && tabOK SC u.nC &&
  ((List.range u.nc).all fun a ↦ decide (u.base a < u.nA) && decide (u.vert a < u.nC) && u.rowOK (u.δ a)) &&
  ((List.range m).all fun k ↦ (List.range u.nc).all fun a ↦ u.rowOK (u.M k a)) &&
  ((List.range u.nC).all fun c ↦ decide (u.act c ≤ m))

end UData

lemma below_spec {n : ℕ} {p : Poly} (h : below n p = true) : ∀ t ∈ p, ∀ a ∈ t.2, a < n := by
  simpa [below, List.all_eq_true] using h

lemma noNil_mul {p q : Poly} (hp : noNil p = true) : noNil (mul p q) = true := by
  simp only [noNil, mul, scale, wrap, List.all_eq_true, List.mem_flatMap, List.mem_map] at hp ⊢
  rintro x ⟨t, ht, y, ⟨z, hz, rfl⟩, rfl⟩
  have := hp t ht
  rcases h : t.2 with _ | ⟨b, w⟩
  · simp [h] at this
  · simp

namespace UData

variable {k : Type} [CommRing k] {A C : DifferentialGradedAlgebra.{0, 0} k}
  {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data A ι) (σ : C.Hom (TwistEnd.dga T))
  (u : UData) (SA SC : LetterSys) (ρA : ℕ → A.A) (ρC : ℕ → C.A) (E : Fin u.nc ≃ ι)

/-- The letters of the union. -/
def rho (a : ℕ) : (PointAlg.alg T).A :=
  if a < u.nA then PointAlg.pt T (ρA a)
  else if a < u.n1 then PointAlg.blk T (σ.toAlgebraHom (ρC (a - u.nA)))
  else if h : a - u.n1 < u.nc then PointAlg.cell T (E ⟨a - u.n1, h⟩) else 0

/-- The two tables and the matrices are correct. -/
structure Spec : Prop where
  gA : SA.Good ρA u.nA
  gC : SC.Good ρC u.nC
  M : ∀ c < u.nC, ∀ k, u.act c = k + 1 → ∀ a i : Fin u.nc,
    TwistEnd.val T (σ.toAlgebraHom (ρC c)) (E a) (E i) = eval ρA (SRow.ent (u.M k a) i)
  δ : ∀ a i : Fin u.nc, T.δ (E a) (E i) = eval ρA (SRow.ent (u.δ a) i)
  f : ∀ a : Fin u.nc, T.f (E a) = ρA (u.base a)
  dg : ∀ a : Fin u.nc, T.deg (E a) = u.dg a
  vert : ∀ a i : Fin u.nc, TwistEnd.val T (σ.toAlgebraHom (ρC (u.vert a))) (E a) (E i) =
    if a = i then T.f (E a) else 0

variable {T σ u SA SC ρA ρC E}

lemma rho_A {a : ℕ} (h : a < u.nA) : u.rho T σ ρA ρC E a = PointAlg.pt T (ρA a) := ite_eq_left h

lemma rho_C {a : ℕ} (h1 : u.nA ≤ a) (h2 : a < u.n1) :
    u.rho T σ ρA ρC E a = PointAlg.blk T (σ.toAlgebraHom (ρC (a - u.nA))) :=
  (ite_eq_right (not_lt.mpr h1)).trans (ite_eq_left h2)

lemma rho_C' {c : ℕ} (h : c < u.nC) :
    u.rho T σ ρA ρC E (u.nA + c) = PointAlg.blk T (σ.toAlgebraHom (ρC c)) := by
  rw [rho_C (Nat.le_add_right _ _) (by unfold n1; omega), Nat.add_sub_cancel_left]

lemma rho_cell (a : Fin u.nc) : u.rho T σ ρA ρC E (u.n1 + a) = PointAlg.cell T (E a) := by
  have h1 : ¬ u.n1 + a.1 < u.nA := by unfold n1; omega
  have h2 : ¬ u.n1 + a.1 < u.n1 := by omega
  have h3 : u.n1 + a.1 - u.n1 = a.1 := Nat.add_sub_cancel_left _ _
  unfold rho
  rw [ite_eq_right h1, ite_eq_right h2, dite_eq_left (by rw [h3]; exact a.2)]
  congr 2; exact Fin.ext h3

lemma eval_A (p : Poly) (hp : below u.nA p = true) (hn : noNil p = true) :
    eval (u.rho T σ ρA ρC E) p = PointAlg.pt T (eval ρA p) := by
  have h := eval_rename (C := PointAlg.alg T) (PointAlg.pt T) (ρ := u.rho T σ ρA ρC E) (ρ' := ρA)
    (ψ := id) (Q := fun a ↦ a < u.nA) (fun a ha ↦ rho_A ha) p hn (below_spec hp)
  have hr : rename id p = p := by simp [rename]
  rwa [hr] at h

/-- The letters of `C` in the union. -/
def toC (u : UData) (p : Poly) : Poly := rename (u.nA + ·) p

/-- The composite `C → End T → alg T`. -/
def blkσ (T : TwistCol.Data A ι) (σ : C.Hom (TwistEnd.dga T)) : C.A →ₙ+* (PointAlg.alg T).A where
  toFun x := PointAlg.blk T (σ.toAlgebraHom x)
  map_mul' x y := by rw [map_mul, map_mul]
  map_zero' := by rw [map_zero, map_zero]
  map_add' x y := by rw [map_add, map_add]

lemma rename_toC (u : UData) (p : Poly) : rename (· - u.nA) (u.toC p) = p := by
  simp only [rename, toC, List.map_map]
  conv_rhs => rw [← List.map_id p]
  refine List.map_congr_left fun t _ ↦ Prod.ext rfl ?_
  simp [Function.comp_def]

lemma eval_C (p : Poly) (hp : below u.nC p = true) (hn : noNil p = true) :
    eval (u.rho T σ ρA ρC E) (u.toC p) = blkσ T σ (eval ρC p) := by
  have h := eval_rename (C := PointAlg.alg T) (blkσ T σ) (ρ := u.rho T σ ρA ρC E) (ρ' := ρC)
    (ψ := (· - u.nA)) (Q := fun a ↦ u.nA ≤ a ∧ a < u.n1) (fun a ha ↦ rho_C ha.1 ha.2) (u.toC p)
    (by
      simp only [noNil, List.all_eq_true, toC, rename, List.mem_map] at hn ⊢
      rintro x ⟨t, ht, rfl⟩
      simpa using hn t ht)
    (fun t ht a ha ↦ by
      simp only [toC, rename, List.mem_map] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      simp only [List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      have := below_spec hp t' ht' b hb
      exact ⟨Nat.le_add_right _ _, by unfold n1; omega⟩)
  rwa [rename_toC] at h

lemma nuPt (T : TwistCol.Data A ι) : NUHom (C := PointAlg.alg T) (PointAlg.pt T) :=
  ⟨fun h ↦ PointAlg.pt_mem T h, PointAlg.d_pt T⟩

lemma nuBlk (T : TwistCol.Data A ι) (σ : C.Hom (TwistEnd.dga T)) : NUHom (C := PointAlg.alg T) (blkσ T σ) :=
  ⟨fun h ↦ PointAlg.blk_mem T (σ.map_grading _ _ h), fun x ↦
    (PointAlg.d_blk T _).trans (congrArg (PointAlg.blk T) (σ.map_d x).symm)⟩

lemma tabOK_spec {S : LetterSys} {n : ℕ} (h : tabOK S n = true) (a : ℕ) (ha : a < n) :
    S.l a < n ∧ S.r a < n ∧ below n (S.D a) = true ∧ noNil (S.D a) = true := by
  simp only [tabOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h a ha
  exact ⟨h1, h2, h3, h4⟩

lemma rowOK_spec {r : SRow} (h : u.rowOK r = true) : SRow.bd u.nc r = true ∧ ∀ t ∈ r,
    below u.nA t.2 = true ∧ noNil t.2 = true := by
  simp only [rowOK, Bool.and_eq_true, List.all_eq_true] at h; exact h

lemma ent_ok {r : SRow} (h : u.rowOK r = true) (i : ℕ) :
    below u.nA (SRow.ent r i) = true ∧ noNil (SRow.ent r i) = true := by
  have h2 := (rowOK_spec h).2
  simp only [below, noNil, SRow.ent, List.all_eq_true, List.mem_flatMap] at h2 ⊢
  constructor <;> rintro x ⟨t, ht, hx⟩ <;> cases hb : (t.1 == i) <;> simp only [hb, Bool.cond_true, Bool.cond_false] at hx
  · simp at hx
  · exact (h2 t ht).1 x hx
  · simp at hx
  · exact (h2 t ht).2 x hx

/-- Value of a listed row followed by the cells. -/
lemma eval_cells (r : SRow) (hr : u.rowOK r = true) (m : ι → A.A)
    (hm : ∀ i : Fin u.nc, m (E i) = eval ρA (SRow.ent r i)) :
    eval (u.rho T σ ρA ρC E) (SRow.cells u.n1 r) = ∑ i : ι, PointAlg.pt T (m i) * PointAlg.cell T i := by
  rw [SRow.eval_cells _ _ r (rowOK_spec hr).1, ← Equiv.sum_comp E]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rho_cell, hm, eval_A _ (ent_ok hr i).1 (ent_ok hr i).2]

/-- The union is a letter table. -/
theorem good (h : u.Spec T σ SA SC ρA ρC E) {m : ℕ} (hc : u.ok SA SC m = true) :
    (u.sys SA SC).Good (u.rho T σ ρA ρC E) u.n0 := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨cA, cC⟩, cc⟩, cM⟩, cact⟩ := hc
  have split : ∀ a < u.n0, a < u.nA ∨ (∃ c < u.nC, a = u.nA + c) ∨ ∃ i : Fin u.nc, a = u.n1 + i := fun a ha ↦ by
    unfold n0 n1 at *
    rcases lt_or_ge a u.nA with h1 | h1
    · exact .inl h1
    · rcases lt_or_ge a (u.nA + u.nC) with h2 | h2
      · exact .inr (.inl ⟨a - u.nA, by omega, by omega⟩)
      · exact .inr (.inr ⟨⟨a - (u.nA + u.nC), by omega⟩, by simp; omega⟩)
  refine Good.of_ok (fun a ha ↦ ?_) (fun a ha b hb q hq ↦ ?_)
  · rcases split a ha with h1 | ⟨c, hcC, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨t1, t2, t3, t4⟩ := tabOK_spec cA a h1
      have o := h.gA.ok a h1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [rho_A h1, show (u.sys SA SC).deg a = SA.deg a from ite_eq_left h1]; exact (nuPt T).mem o.mem
      · rw [show (u.sys SA SC).l a = SA.l a from ite_eq_left h1, rho_A h1, rho_A t1, ← map_mul, o.left]
      · rw [show (u.sys SA SC).r a = SA.r a from ite_eq_left h1, rho_A h1, rho_A t2, ← map_mul, o.right]
      · rw [show (u.sys SA SC).D a = SA.D a from ite_eq_left h1, rho_A h1, (nuPt T).d, o.d, eval_A _ t3 t4]
    · obtain ⟨t1, t2, t3, t4⟩ := tabOK_spec cC c hcC
      have o := h.gC.ok c hcC
      have n1' : ¬ u.nA + c < u.nA := by omega
      have n2' : u.nA + c < u.n1 := by unfold n1; omega
      have e : u.nA + c - u.nA = c := Nat.add_sub_cancel_left _ _
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [rho_C' hcC, show (u.sys SA SC).deg (u.nA + c) = SC.deg c from
          (ite_eq_right n1').trans ((ite_eq_left n2').trans (by rw [e]))]
        exact (nuBlk T σ).mem o.mem
      · rw [show (u.sys SA SC).l (u.nA + c) = u.nA + SC.l c from
          (ite_eq_right n1').trans ((ite_eq_left n2').trans (by rw [e])), rho_C' hcC, rho_C' t1]
        exact ((map_mul (blkσ T σ) _ _).symm).trans (congrArg _ o.left)
      · rw [show (u.sys SA SC).r (u.nA + c) = u.nA + SC.r c from
          (ite_eq_right n1').trans ((ite_eq_left n2').trans (by rw [e])), rho_C' hcC, rho_C' t2]
        exact ((map_mul (blkσ T σ) _ _).symm).trans (congrArg _ o.right)
      · rw [show (u.sys SA SC).D (u.nA + c) = u.toC (SC.D c) from
          (ite_eq_right n1').trans ((ite_eq_left n2').trans (by rw [e]; rfl)), rho_C' hcC]
        exact ((nuBlk T σ).d _).trans ((congrArg _ o.d).trans (eval_C _ t3 t4).symm)
    · obtain ⟨⟨b1, b2⟩, b3⟩ := cc i i.2
      have n1' : ¬ u.n1 + i.1 < u.nA := by unfold n1; omega
      have n2' : ¬ u.n1 + i.1 < u.n1 := by omega
      have e : u.n1 + i.1 - u.n1 = i := Nat.add_sub_cancel_left _ _
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [rho_cell, show (u.sys SA SC).deg (u.n1 + i) = -u.dg i from
          (ite_eq_right n1').trans ((ite_eq_right n2').trans (by rw [e])), ← h.dg]
        exact PointAlg.cell_mem T (E i)
      · rw [show (u.sys SA SC).l (u.n1 + i) = u.base i from
          (ite_eq_right n1').trans ((ite_eq_right n2').trans (by rw [e])), rho_cell, rho_A b1, ← h.f]
        exact PointAlg.pt_mul_cell T (E i)
      · rw [show (u.sys SA SC).r (u.n1 + i) = u.nA + u.vert i from
          (ite_eq_right n1').trans ((ite_eq_right n2').trans (by rw [e])), rho_cell, rho_C' b2]
        refine (PointAlg.cell_mul_blk T (E i) _).trans ?_
        rw [Finset.sum_eq_single (E i)]
        · rw [h.vert i i, ite_eq_left rfl]; exact PointAlg.pt_mul_cell T (E i)
        · intro j _ hj
          have := h.vert i (E.symm j)
          rw [E.apply_symm_apply, ite_eq_right (fun h' ↦ hj (by rw [h', E.apply_symm_apply]))] at this
          rw [this, map_zero, zero_mul]
        · simp
      · rw [show (u.sys SA SC).D (u.n1 + i) = scale (-sgz (u.dg i)) (SRow.cells u.n1 (u.δ i)) from
          (ite_eq_right n1').trans ((ite_eq_right n2').trans (by rw [e])), rho_cell, eval_scale, sgz_eq,
          eval_cells (u.δ i) b3 (T.δ (E i)) (h.δ i), ← h.dg]
        exact PointAlg.d_cell T (E i)
  · change (if _ then _ else _) = _ at hq
    split_ifs at hq with hab
    obtain ⟨h1, h2, h3, h4⟩ := hab
    obtain ⟨i, rfl⟩ : ∃ i : Fin u.nc, a = u.n1 + i := ⟨⟨a - u.n1, by unfold n0 n1 at *; omega⟩, by simp; omega⟩
    obtain ⟨c, hcC, rfl⟩ : ∃ c < u.nC, b = u.nA + c := ⟨b - u.nA, by unfold n1 at *; omega, by omega⟩
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hq
    cases hk : u.act c with
    | zero => rw [hk] at hq; cases hq
    | succ k =>
      rw [hk] at hq
      obtain rfl := Option.some.inj hq
      rw [rho_cell, rho_C' hcC, eval_cells (u.M k i) (cM k (by have := cact c hcC; omega) i i.2)
        (TwistEnd.val T (σ.toAlgebraHom (ρC c)) (E i)) (h.M c hcC k hk i)]
      exact PointAlg.cell_mul_blk T (E i) _

end UData

end LetterSys

end IntegralARC.Kernel
