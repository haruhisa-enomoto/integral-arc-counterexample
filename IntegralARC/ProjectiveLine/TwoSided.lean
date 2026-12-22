/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.UnionTable
public import IntegralARC.Kernel.TableSteps
public import IntegralARC.ProjectiveLine.DivisionCore

/-! # Columns of a composite of two twisted complexes

Let `N` be a twisted complex over `C` with a left action of `W`, and `T` one over `A` with a left
action of `C`. A functional on the composite with values in `A` is a row of elements of
`PointAlg.alg T`, one for each cell of `N`. The equations of a bimodule map from the diagonal
resolution become equations between polynomials in the letters of the union table. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open DifferentialGraded WordPoly ProjectiveLine
open scoped BigOperators

namespace LetterSys

/-- Finite data of the outer complex. The entries of `N`, `δ` are polynomials in the letters of `C`,
those of `π`, `F` in the letters of the union. Labels of `W` are numbered by `k`. -/
structure OData where
  no : ℕ
  nl : ℕ
  /-- letter of the label `k` in the union -/
  lc : ℕ → ℕ
  /-- differential of a label, as a polynomial in labels -/
  dl : ℕ → Poly
  dgl : ℕ → ℤ
  src : ℕ → ℕ
  tgt : ℕ → ℕ
  N : ℕ → ℕ → SRow
  δ : ℕ → SRow
  dgo : ℕ → ℤ
  vt : ℕ → ℕ
  /-- letter of `C` cutting a cell on the right -/
  bs : ℕ → ℕ
  π : ℕ → SRow
  F : ℕ → SRow

namespace OData

variable (o : OData) (u : UData)

/-- Product of a row with a matrix. -/
def star (r : SRow) (M : ℕ → SRow) : SRow :=
  r.flatMap fun t ↦ (M t.1).map fun s ↦ (s.1, mul t.2 (u.toC s.2))

/-- Multiply all entries on the left by a letter. -/
def lmul (c : ℤ) (a : ℕ) (r : SRow) : SRow := r.map fun t ↦ (t.1, scale c (wrap [a] [] t.2))

/-- Derivative of a word of labels. -/
def foxW : Word → SRow
  | [] => []
  | k :: w => w.foldl (fun r a ↦ star u r (o.N a)) (o.F k) ++ lmul (sgz (o.dgl k)) (o.lc k) (foxW w)

/-- Derivative of a polynomial in labels. -/
def foxP (p : Poly) : SRow := p.flatMap fun t ↦ (foxW o u t.2).map fun s ↦ (s.1, scale t.1 s.2)

/-- Rows of the listed kind: positions below `no`, entries in the letters of `C`. -/
def matOK (M : ℕ → SRow) : Bool := (List.range o.no).all fun b ↦
  SRow.bd o.no (M b) && (M b).all fun t ↦ below u.nC t.2 && noNil t.2

/-- `r` is homogeneous: its entry at `b` has degree `m + dgo b`, left cut `lv`, right cut that of
the cell `b`, and vanishes unless `b` has vertex `v`. -/
def rowOK (S : LetterSys) (n : ℕ) (m : ℤ) (lv v : ℕ) (r : SRow) : Bool := SRow.bd o.no r &&
  (List.range o.no).all fun b ↦ S.homog n (m + o.dgo b) lv (u.nA + o.bs b) (SRow.ent r b) &&
    (decide (o.vt b = v) || (SRow.ent r b).isEmpty)

/-- The equation for a label `k` at the cell `b`. -/
def eqn (S : LetterSys) (k b : ℕ) : Poly :=
  dP S.D S.odd (SRow.ent (o.F k) b) ++ (scale (-sgz (o.dgl k - 1)) (SRow.ent (star u (o.F k) o.δ) b) ++
    (scale (-1) (SRow.ent (star u (o.π (o.tgt k)) (o.N k)) b) ++
      (wrap [o.lc k] [] (SRow.ent (o.π (o.src k)) b) ++ SRow.ent (foxP o u (o.dl k)) b)))

/-- The equation for `π v` at the cell `b`. -/
def eqnπ (S : LetterSys) (v b : ℕ) : Poly :=
  dP S.D S.odd (SRow.ent (o.π v) b) ++ scale (-1) (SRow.ent (star u (o.π v) o.δ) b)

end OData

namespace OData

variable {R : Type} [CommRing R] {W A C : DifferentialGradedAlgebra.{0, 0} R}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (T : TwistCol.Data A ι) (σ : C.Hom (TwistEnd.dga T)) (N : TwistCol.Data C κ)
  (keep : κ → ι → Prop) [∀ b a, Decidable (keep b a)]
  (hdiag : ∀ b a' a, TwistEnd.val T (σ.toAlgebraHom (N.f b)) a' a =
    if a' = a ∧ keep b a' then T.f a' else 0)
  (ρN : W.Hom (TwistEnd.dga N))
  (o : OData) (u : UData) (S : LetterSys) (ρC : ℕ → C.A) (Eo : Fin o.no ≃ κ)
  (ρ : ℕ → (PointAlg.alg T).A) (n : ℕ)

/-- The functional on the composite given by a row. -/
def rowF (r : SRow) (g : CompIdx keep) : A.A :=
  PointAlg.row T (eval ρ (SRow.ent r (Eo.symm g.1.1))) g.1.2

/-- Polynomials in the letters of `C` have the expected value in the union. -/
def EvC : Prop := ∀ p, below u.nC p = true → noNil p = true →
  eval ρ (u.toC p) = UData.blkσ T σ (eval ρC p)

/-- `M` lists the matrix `m`. -/
def Lists (M : ℕ → SRow) (m : κ → κ → C.A) : Prop :=
  ∀ b' b : Fin o.no, m (Eo b') (Eo b) = eval ρC (SRow.ent (M b') b)

variable {T σ N keep hdiag ρN o u S ρC Eo ρ n}

lemma eval_star (hC : EvC T σ u ρC ρ) {M : ℕ → SRow} {m : κ → κ → C.A} (hM : Lists o ρC Eo M m)
    (hok : o.matOK u M = true) (b : Fin o.no) : ∀ r : SRow, SRow.bd o.no r = true →
    eval ρ (SRow.ent (star u r M) b) =
      ∑ b' : Fin o.no, eval ρ (SRow.ent r b') * UData.blkσ T σ (m (Eo b') (Eo b))
  | [], _ => by simp [star]
  | (j, p) :: r, h => by
    simp only [SRow.bd, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : eval ρ (SRow.ent ((M j).map fun s ↦ (s.1, mul p (u.toC s.2))) b) =
        eval ρ p * UData.blkσ T σ (m (Eo ⟨j, h.1⟩) (Eo b)) := by
      simp only [matOK, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hok
      have hj := (hok j h.1).2
      rw [hM ⟨j, h.1⟩ b]
      change _ = _ * UData.blkσ T σ (eval ρC (SRow.ent (M j) b))
      generalize M j = q at hj ⊢
      induction q with
      | nil => simp
      | cons t q ih =>
        obtain ⟨i, x⟩ := t
        have hx := hj (i, x) (by simp)
        rw [List.map_cons, SRow.eval_ent_cons, SRow.eval_ent_cons, map_add, mul_add,
          ih fun t ht ↦ hj t (by simp [ht])]
        congr 1
        split_ifs
        · rw [eval_mul, hC x hx.1 hx.2]
        · rw [map_zero, mul_zero]
    change eval ρ (SRow.ent (_ ++ star u r M) b) = _
    rw [SRow.eval_ent_append, h1, eval_star hC hM hok b r h.2]
    simp only [SRow.eval_ent_cons, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨j, h.1⟩]
    · simp
    · intro i _ hi
      rw [ite_eq_right (fun h' ↦ hi (Fin.ext h'.symm)), zero_mul]
    · simp

lemma bd_star {M : ℕ → SRow} (hok : o.matOK u M = true) {r : SRow} (h : SRow.bd o.no r = true) :
    SRow.bd o.no (star u r M) = true := by
  simp only [SRow.bd, star, List.all_eq_true, List.mem_flatMap, List.mem_map, decide_eq_true_eq] at h ⊢
  rintro _ ⟨t, ht, s, hs, rfl⟩
  simp only [matOK, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hok
  have := (hok t.1 (h t ht)).1
  simp only [SRow.bd, List.all_eq_true, decide_eq_true_eq] at this
  exact this s hs

lemma rowF_right (r : SRow) (g : CompIdx keep) : rowF T keep o Eo ρ r g * T.f g.1.2 = rowF T keep o Eo ρ r g :=
  PointAlg.row_right T _ _

/-- A sum over the composite. -/
lemma sum_comp {B : Type*} [AddCommMonoid B] (f : κ → ι → B) (h0 : ∀ b a, ¬ keep b a → f b a = 0) :
    ∑ g : CompIdx keep, f g.1.1 g.1.2 = ∑ b, ∑ a, f b a := by
  rw [← Fintype.sum_prod_type']
  exact (TwistCol.sum_subtype_of_zero (fun p : κ × ι ↦ keep p.1 p.2) (fun p ↦ f p.1 p.2) fun p hp ↦ h0 _ _ hp).symm

include hdiag in
/-- A row times a matrix over `C`. -/
lemma rowF_star (hC : EvC T σ u ρC ρ) {M : ℕ → SRow} {m : κ → κ → C.A} (hM : Lists o ρC Eo M m)
    (hm : ∀ b' b, N.f b' * m b' b = m b' b) (hok : o.matOK u M = true) {r : SRow} (hr : SRow.bd o.no r = true)
    (g : CompIdx keep) : rowF T keep o Eo ρ (star u r M) g =
      ∑ g' : CompIdx keep, rowF T keep o Eo ρ r g' *
        TwistEnd.val T (σ.toAlgebraHom (m g'.1.1 g.1.1)) g'.1.2 g.1.2 := by
  unfold rowF
  rw [eval_star hC hM hok _ r hr, PointAlg.row_sum, Equiv.apply_symm_apply,
    sum_comp (keep := keep) (fun b' a' ↦ PointAlg.row T (eval ρ (SRow.ent r (Eo.symm b'))) a' *
      TwistEnd.val T (σ.toAlgebraHom (m b' g.1.1)) a' g.1.2) (fun b' a' h ↦ by
        rw [compTwist_entry_eq_zero_of_not_keep_left T σ N keep hdiag (hm b' _) h, mul_zero]),
    ← Equiv.sum_comp Eo]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [Equiv.symm_apply_apply]
  exact PointAlg.row_mul_blk T _ _ _

lemma rowF_append (r s : SRow) (g : CompIdx keep) :
    rowF T keep o Eo ρ (r ++ s) g = rowF T keep o Eo ρ r g + rowF T keep o Eo ρ s g := by
  unfold rowF; rw [SRow.eval_ent_append, PointAlg.row_add]

lemma rowF_nil (g : CompIdx keep) : rowF T keep o Eo ρ [] g = 0 := PointAlg.row_zero T _

lemma ent_map (f : Poly → Poly) (h0 : ∀ p q, eval ρ (f (p ++ q)) = eval ρ (f p) + eval ρ (f q))
    (h1 : eval ρ (f []) = 0) (i : ℕ) : ∀ r : SRow,
    eval ρ (SRow.ent (r.map fun t ↦ (t.1, f t.2)) i) = eval ρ (f (SRow.ent r i))
  | [] => h1.symm
  | (j, p) :: r => by
    change eval ρ (SRow.ent ((j, f p) :: r.map _) i) = eval ρ (f ((bif j == i then p else []) ++ SRow.ent r i))
    rw [SRow.eval_ent_cons, ent_map f h0 h1 i r, h0]
    by_cases h : j = i
    · simp [h]
    · simp [h, beq_eq_false_iff_ne.mpr h, h1]

lemma rowF_scale (c : ℤ) (r : SRow) (g : CompIdx keep) :
    rowF T keep o Eo ρ (r.map fun s ↦ (s.1, scale c s.2)) g = c • rowF T keep o Eo ρ r g := by
  unfold rowF
  rw [ent_map (scale c) (fun p q ↦ by rw [eval_scale, eval_append, smul_add, eval_scale, eval_scale]) rfl,
    eval_scale, PointAlg.row_zsmul]

lemma rowF_lmul {a : ℕ} {x : A.A} (ha : ρ a = PointAlg.pt T x) (c : ℤ) (r : SRow) (g : CompIdx keep) :
    rowF T keep o Eo ρ (lmul c a r) g = c • (x * rowF T keep o Eo ρ r g) := by
  have hw : ∀ p, eval ρ (scale c (wrap [a] [] p)) = c • (ρ a * eval ρ p) := fun p ↦ by
    rw [eval_scale, eval_wrap]; simp
  unfold rowF lmul
  rw [ent_map (fun p ↦ scale c (wrap [a] [] p)) (fun p q ↦ by
    rw [hw, hw, hw, eval_append, mul_add, smul_add]) (by rw [hw]; simp), hw, PointAlg.row_zsmul, ha,
    PointAlg.row_pt_mul]

/-! ### Words of labels -/

variable (hdiag ρN) in
/-- The left action on the composite. -/
abbrev tot : W.Hom (TwistEnd.dga (compTwistData T σ N keep hdiag)) := compTwistHom T σ N keep hdiag ρN

variable {ρL : ℕ → W.A} {φ : W.Hom A}

/-- The matrices of the labels and the letters of the labels are correct. -/
structure LabSpec (T : TwistCol.Data A ι) (ρN : W.Hom (TwistEnd.dga N)) (o : OData) (u : UData)
    (ρC : ℕ → C.A) (Eo : Fin o.no ≃ κ) (ρ : ℕ → (PointAlg.alg T).A) (ρL : ℕ → W.A) (φ : W.Hom A) : Prop where
  mem : ∀ k < o.nl, ρL k ∈ W.grading (o.dgl k)
  lists : ∀ k < o.nl, Lists o ρC Eo (o.N k) fun b' b ↦ TwistEnd.val N (ρN.toAlgebraHom (ρL k)) b' b
  ok : ∀ k < o.nl, o.matOK u (o.N k) = true
  letter : ∀ k < o.nl, ρ (o.lc k) = PointAlg.pt T (φ.toAlgebraHom (ρL k))
  bd : ∀ k < o.nl, SRow.bd o.no (o.F k) = true

lemma rowF_foldl (hC : EvC T σ u ρC ρ) (hL : LabSpec T ρN o u ρC Eo ρ ρL φ) :
    ∀ (w : Word), (∀ a ∈ w, a < o.nl) → ∀ (r : SRow), SRow.bd o.no r = true → ∀ g : CompIdx keep,
      rowF T keep o Eo ρ (w.foldl (fun r a ↦ star u r (o.N a)) r) g =
        ∑ g' : CompIdx keep, rowF T keep o Eo ρ r g' *
          TwistEnd.val _ ((tot hdiag ρN).toAlgebraHom (evalW ρL w)) g' g
  | [], _, r, _, g => by
    rw [evalW_nil, map_one, Finset.sum_eq_single g]
    · exact ((congrArg (rowF T keep o Eo ρ r g * ·) (Matrix.diagonal_apply_eq (compTwistData T σ N keep hdiag).f g)).trans (rowF_right r g)).symm
    · intro g' _ hg
      exact (congrArg (rowF T keep o Eo ρ r g' * ·) (Matrix.diagonal_apply_ne _ hg)).trans (mul_zero _)
    · simp
  | a :: w, hw, r, hr, g => by
    have ha := hw a (by simp)
    rw [List.foldl_cons, rowF_foldl hC hL w (fun b hb ↦ hw b (by simp [hb])) _ (bd_star (hL.ok a ha) hr),
      evalW_cons, map_mul (tot hdiag ρN).toAlgebraHom]
    have h1 : ∀ h : CompIdx keep, rowF T keep o Eo ρ (star u r (o.N a)) h = ∑ g' : CompIdx keep,
        rowF T keep o Eo ρ r g' * TwistEnd.val _ ((tot hdiag ρN).toAlgebraHom (ρL a)) g' h := fun h ↦
      rowF_star (hdiag := hdiag) hC (hL.lists a ha)
        (fun b' b ↦ ((ρN.toAlgebraHom (ρL a)).cut b' b).1) (hL.ok a ha) hr h
    simp only [h1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g' _ ↦ ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    rfl

/-- The properties of the Fox derivative that are used. -/
structure IsFox (tot' : W.Hom (TwistEnd.dga (compTwistData T σ N keep hdiag))) (φ : W.Hom A)
    (fx : W.A → CompIdx keep → A.A) : Prop where
  zero : ∀ g, fx 0 g = 0
  add : ∀ x y g, fx (x + y) g = fx x g + fx y g
  mul : ∀ {p q : ℤ} {a b : W.A}, a ∈ W.grading p → b ∈ W.grading q → ∀ g, fx (a * b) g =
    (∑ g', fx a g' * TwistEnd.val _ (tot'.toAlgebraHom b) g' g) +
      (p.negOnePow : ℤ) • (φ.toAlgebraHom a * fx b g)

variable {fx : W.A → CompIdx keep → A.A}

lemma evalW_homog (hL : LabSpec T ρN o u ρC Eo ρ ρL φ) : ∀ w : Word, (∀ a ∈ w, a < o.nl) →
    ∃ q, evalW ρL w ∈ W.grading q
  | [], _ => ⟨0, SetLike.one_mem_graded _⟩
  | a :: w, h => by
    obtain ⟨q, hq⟩ := evalW_homog hL w fun b hb ↦ h b (by simp [hb])
    exact ⟨_, SetLike.mul_mem_graded (hL.mem a (h a (by simp))) hq⟩

lemma fx_one (hf : IsFox (tot hdiag ρN) φ fx) (g : CompIdx keep) : fx 1 g * T.f g.1.2 = 0 := by
  have h := hf.mul (SetLike.one_mem_graded W.grading) (SetLike.one_mem_graded W.grading) g
  have h1 : ∑ g', fx 1 g' * TwistEnd.val _ ((tot hdiag ρN).toAlgebraHom 1) g' g = fx 1 g * T.f g.1.2 := by
    rw [map_one, Finset.sum_eq_single g]
    · exact congrArg (fx 1 g * ·) (Matrix.diagonal_apply_eq _ _)
    · intro g' _ hg
      exact (congrArg (fx 1 g' * ·) (Matrix.diagonal_apply_ne _ hg)).trans (mul_zero _)
    · simp
  rw [h1, mul_one, map_one, one_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
  simpa using h

lemma fx_word (hC : EvC T σ u ρC ρ) (hL : LabSpec T ρN o u ρC Eo ρ ρL φ) (hf : IsFox (tot hdiag ρN) φ fx)
    (hF : ∀ k < o.nl, ∀ g, fx (ρL k) g = rowF T keep o Eo ρ (o.F k) g) :
    ∀ (w : Word), w ≠ [] → (∀ a ∈ w, a < o.nl) → ∀ g : CompIdx keep,
      fx (evalW ρL w) g = rowF T keep o Eo ρ (foxW o u w) g
  | [], h, _, _ => absurd rfl h
  | [k], _, hw, g => by
    have hk := hw k (by simp)
    rw [evalW_cons, evalW_nil, mul_one, hF k hk]
    change _ = rowF T keep o Eo ρ (o.F k ++ []) g
    rw [List.append_nil]
  | k :: b :: w, _, hw, g => by
    have hk := hw k (by simp)
    have hw' : ∀ a ∈ b :: w, a < o.nl := fun a ha ↦ hw a (by simp [List.mem_cons.mp ha])
    obtain ⟨q, hq⟩ := evalW_homog hL (b :: w) hw'
    rw [evalW_cons, hf.mul (hL.mem k hk) hq, fx_word hC hL hf hF (b :: w) (by simp) hw' g]
    change _ = rowF T keep o Eo ρ ((b :: w).foldl (fun r a ↦ star u r (o.N a)) (o.F k) ++
      lmul (sgz (o.dgl k)) (o.lc k) (foxW o u (b :: w))) g
    rw [rowF_append, rowF_lmul (hL.letter k hk), sgz_eq, rowF_foldl (hdiag := hdiag) hC hL (b :: w) hw' _ (hL.bd k hk)]
    simp only [hF k hk]

lemma fx_zsmul (hf : IsFox (tot hdiag ρN) φ fx) (c : ℤ) (x : W.A) (g : CompIdx keep) :
    fx (c • x) g = c • fx x g :=
  map_zsmul (⟨⟨fun x ↦ fx x g, hf.zero g⟩, fun x y ↦ hf.add x y g⟩ : W.A →+ A.A) c x

lemma fx_poly (hC : EvC T σ u ρC ρ) (hL : LabSpec T ρN o u ρC Eo ρ ρL φ) (hf : IsFox (tot hdiag ρN) φ fx)
    (hF : ∀ k < o.nl, ∀ g, fx (ρL k) g = rowF T keep o Eo ρ (o.F k) g) (g : CompIdx keep) :
    ∀ p : Poly, below o.nl p = true → noNil p = true → fx (eval ρL p) g = rowF T keep o Eo ρ (foxP o u p) g
  | [], _, _ => (hf.zero g).trans (rowF_nil g).symm
  | (c, w) :: p, h1, h2 => by
    simp only [below, noNil, List.all_cons, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', List.isEmpty_eq_false_iff] at h1 h2
    change _ = rowF T keep o Eo ρ (((foxW o u w).map fun s ↦ (s.1, scale c s.2)) ++ foxP o u p) g
    rw [eval_cons, hf.add, fx_zsmul hf, rowF_append, rowF_scale, fx_word hC hL hf hF w h2.1 h1.1,
      fx_poly hC hL hf hF g p (by simpa [below] using h1.2) (by simpa [noNil] using h2.2)]

/-! ### The equations -/

/-- What is used about the cells of the outer complex. -/
structure CellSpec (T : TwistCol.Data A ι) (σ : C.Hom (TwistEnd.dga T)) (N : TwistCol.Data C κ)
    (o : OData) (u : UData) (ρC : ℕ → C.A) (Eo : Fin o.no ≃ κ) (ρ : ℕ → (PointAlg.alg T).A) : Prop where
  δ : Lists o ρC Eo o.δ N.δ
  ok : o.matOK u o.δ = true
  dg : ∀ b : Fin o.no, N.deg (Eo b) = o.dgo b
  bs : ∀ b : Fin o.no, ρ (u.nA + o.bs b) = UData.blkσ T σ (N.f (Eo b))

lemma rowOK_spec {m : ℤ} {lv v : ℕ} {r : SRow} (ρ : ℕ → (PointAlg.alg T).A) (h : o.rowOK u S n m lv v r = true)
    (b : Fin o.no) : S.homog n (m + o.dgo b) lv (u.nA + o.bs b) (SRow.ent r b) = true ∧
      (o.vt b ≠ v → eval ρ (SRow.ent r b) = 0) := by
  simp only [rowOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.isEmpty_iff] at h
  refine ⟨(h.2 b b.2).1, fun hb ↦ ?_⟩
  rcases (h.2 b b.2).2 with h' | h'
  · exact absurd h' hb
  · rw [h']; rfl

include hdiag in
lemma row_not_keep (hc : CellSpec T σ N o u ρC Eo ρ) (b : Fin o.no) {x : (PointAlg.alg T).A}
    (hx : x * ρ (u.nA + o.bs b) = x) {a : ι} (h : ¬ keep (Eo b) a) : PointAlg.row T x a = 0 := by
  rw [← hx, hc.bs]
  refine (PointAlg.row_mul_blk T x _ a).trans (Finset.sum_eq_zero fun c _ ↦ ?_)
  rw [hdiag, ite_eq_right (fun h' : c = a ∧ keep (Eo b) c ↦ h (h'.1 ▸ h'.2)), mul_zero]

/-- The differential of a homogeneous row. -/
lemma d_rowF (hg : S.Good ρ n) (hC : EvC T σ u ρC ρ) (hc : CellSpec T σ N o u ρC Eo ρ) {m : ℤ} {lv v : ℕ}
    {r : SRow} (hr : o.rowOK u S n m lv v r = true) (g : CompIdx keep) :
    A.d (rowF T keep o Eo ρ r g) - (m.negOnePow : ℤ) •
        ∑ g' : CompIdx keep, rowF T keep o Eo ρ r g' * (compTwistData T σ N keep hdiag).δ g' g =
      PointAlg.row T (eval ρ (dP S.D S.odd (SRow.ent r (Eo.symm g.1.1)) ++
        scale (-sgz m) (SRow.ent (star u r o.δ) (Eo.symm g.1.1)))) g.1.2 := by
  obtain ⟨⟨b₀, a⟩, hk⟩ := g
  obtain ⟨b, rfl⟩ := Eo.surjective b₀
  have hb := (rowOK_spec ρ hr b).1
  obtain ⟨x1, x2, x3⟩ := hg.of_homog hb
  have hbd : SRow.bd o.no r = true := by
    simp only [rowOK, Bool.and_eq_true] at hr; exact hr.1
  have hst := rowF_star (hdiag := hdiag) hC hc.δ N.δ_left hc.ok hbd ⟨(Eo b, a), hk⟩
  have hbl : below n (SRow.ent r b) = true := by
    simp only [homog, Bool.and_eq_true] at hb; exact hb.1
  have hd := PointAlg.row_d T x1 a
  have hsg : ((m + o.dgo b).negOnePow : ℤ) = (m.negOnePow : ℤ) * TwistCol.sgn N (Eo b) := by
    unfold TwistCol.sgn; rw [hc.dg, Int.negOnePow_add, Units.val_mul]
  have e1 : ∑ g' : CompIdx keep, rowF T keep o Eo ρ r g' *
      (compTwistData T σ N keep hdiag).δ g' ⟨(Eo b, a), hk⟩ =
      rowF T keep o Eo ρ (star u r o.δ) ⟨(Eo b, a), hk⟩ +
        TwistCol.sgn N (Eo b) • ∑ c : ι, PointAlg.row T (eval ρ (SRow.ent r b)) c * T.δ c a := by
    rw [hst]
    change ∑ g' : CompIdx keep, rowF T keep o Eo ρ r g' * (_ + _) = _
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    refine (sum_comp (keep := keep) (fun b' a' ↦ PointAlg.row T (eval ρ (SRow.ent r (Eo.symm b'))) a' *
        (if b' = Eo b then TwistCol.sgn N (Eo b) • T.δ a' a else 0)) (fun b' a' h ↦ ?_)).trans ?_
    rotate_left
    · rw [Finset.sum_eq_single (Eo b)]
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [ite_eq_left rfl, mul_smul_comm, Equiv.symm_apply_apply]
      · intro b' _ h
        exact Finset.sum_eq_zero fun c _ ↦ by rw [ite_eq_right h, mul_zero]
      · simp
    · split_ifs with h'
      · subst h'
        rw [Equiv.symm_apply_apply, row_not_keep (hdiag := hdiag) hc b x3 h, zero_mul]
      · exact mul_zero _
  rw [e1]
  change _ = PointAlg.row T (eval ρ (dP S.D S.odd (SRow.ent r (Eo.symm (Eo b))) ++
    scale (-sgz m) (SRow.ent (star u r o.δ) (Eo.symm (Eo b))))) a
  rw [eval_append, eval_scale, PointAlg.row_add, PointAlg.row_zsmul, sgz_eq]
  unfold rowF
  simp only [Equiv.symm_apply_apply]
  rw [← hg.eval_d hbl, hd, hsg, smul_add, smul_smul, neg_smul]
  abel

/-- Closedness of `π v`. -/
theorem chain_π (hg : S.Good ρ n) (hC : EvC T σ u ρC ρ) (hc : CellSpec T σ N o u ρC Eo ρ) (v lv v' : ℕ)
    (hr : o.rowOK u S n 0 lv v' (o.π v) = true) (hk : ∀ b < o.no, eval ρ (eqnπ o u S v b) = 0) (g : CompIdx keep) :
    A.d (rowF T keep o Eo ρ (o.π v) g) =
      ∑ g' : CompIdx keep, rowF T keep o Eo ρ (o.π v) g' * (compTwistData T σ N keep hdiag).δ g' g := by
  have h := d_rowF (hdiag := hdiag) hg hC hc hr g
  have h0 : eval ρ (eqnπ o u S v (Eo.symm g.1.1)) = 0 := hk _ (Eo.symm g.1.1).2
  rw [Int.negOnePow_zero, Units.val_one, one_zsmul] at h
  rw [← sub_eq_zero, h]
  exact (congrArg (fun x ↦ PointAlg.row T x g.1.2) h0).trans (PointAlg.row_zero T _)

/-- The equation of the label `k`. -/
theorem d_label (hg : S.Good ρ n) (hC : EvC T σ u ρC ρ) (hc : CellSpec T σ N o u ρC Eo ρ)
    (hL : LabSpec T ρN o u ρC Eo ρ ρL φ) (hf : IsFox (tot hdiag ρN) φ fx)
    (hF : ∀ k < o.nl, ∀ g, fx (ρL k) g = rowF T keep o Eo ρ (o.F k) g) {k : ℕ} (hk : k < o.nl) {lv v : ℕ}
    (hr : o.rowOK u S n (o.dgl k - 1) lv v (o.F k) = true) (hπ : SRow.bd o.no (o.π (o.tgt k)) = true)
    (hd : W.d (ρL k) = eval ρL (o.dl k)) (hb : below o.nl (o.dl k) = true) (hn : noNil (o.dl k) = true)
    (g : CompIdx keep) (hq : eval ρ (eqn o u S k (Eo.symm g.1.1)) = 0) :
    A.d (rowF T keep o Eo ρ (o.F k) g) - ((o.dgl k - 1).negOnePow : ℤ) •
        ∑ g' : CompIdx keep, rowF T keep o Eo ρ (o.F k) g' * (compTwistData T σ N keep hdiag).δ g' g =
      (∑ g' : CompIdx keep, rowF T keep o Eo ρ (o.π (o.tgt k)) g' *
        TwistEnd.val _ ((tot hdiag ρN).toAlgebraHom (ρL k)) g' g) -
      φ.toAlgebraHom (ρL k) * rowF T keep o Eo ρ (o.π (o.src k)) g - fx (W.d (ρL k)) g := by
  have h0 : eval ρ (eqn o u S k (Eo.symm g.1.1)) = 0 := hq
  have h1 := rowF_star (hdiag := hdiag) hC (hL.lists k hk)
    (fun b' b ↦ ((ρN.toAlgebraHom (ρL k)).cut b' b).1) (hL.ok k hk) hπ g
  rw [d_rowF (hdiag := hdiag) hg hC hc hr g, hd, fx_poly hC hL hf hF g _ hb hn]
  refine Eq.trans ?_ (congrArg (· - _ - _) h1)
  have h2 := congrArg (fun x ↦ PointAlg.row T x g.1.2) h0
  simp only [eqn, eval_append, eval_scale, eval_wrap, PointAlg.row_add, PointAlg.row_zsmul, PointAlg.row_zero,
    evalW_cons, evalW_nil, mul_one, hL.letter k hk, PointAlg.row_pt_mul] at h2 ⊢
  unfold rowF
  rw [← sub_eq_zero, ← h2]
  simp only [neg_smul, one_smul]
  abel

end OData

end LetterSys

end IntegralARC.Kernel
