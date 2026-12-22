module

public import IntegralARC.Kernel.MatrixBlocks
public import IntegralARC.Kernel.BlockHomotopy

/-! # Maps out of a matrix block algebra vanishing on the old part are null-homotopic

The matrix version of `BlockHomotopy.lean`. The arrows of the path DG algebra are old arrows or
entries `y′(a, b), h(a, a′), κ(b, b′), t(b, a)` of matrix inverse blocks for closed degree-zero
old matrices `σₖ`. For a chain map `δ : S → Y`, linear for the old subalgebra on the right and
vanishing on it, the homotopy step on a path `u′·g·pre` with first block entry `g` is

    u′·y′(a, b) ↦ ±(∑_{a′} δ(u′h(a, a′))·y′(a′, b) − ∑_{b′} δ(u′y′(a, b′))·κ(b′, b)),
    u′·h(a, a′) ↦ ±(∑_{a″} δ(u′h(a, a″))·h(a″, a′) − ∑_b δ(u′y′(a, b))·t(b, a′)),
    u′·κ(b, b′) ↦ ±(∑_{b″} δ(u′κ(b, b″))·κ(b″, b′) − ∑_a δ(u′t(b, a))·y′(a, b′)),
    u′·t(b, a) ↦ ±(∑_{b′} δ(u′κ(b, b′))·t(b′, a) − ∑_{a′} δ(u′t(b, a′))·h(a′, a)),

with sign `(−1)^{|u′|}`. It removes the paths with one more block letter.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.Mat

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel

open MulOpposite

variable {R : Type} [CommRing R] {n : ℕ} [Quiver.{0} (Fin n)] {ι : Type} {A B : ι → Type}
  [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  {xs : ∀ k, A k → Fin n} {ys : ∀ k, B k → Fin n}
  {H₀ : Fin n → Fin n → Type}
  (cls : ∀ {i j : Fin n}, (i ⟶ j) ≃ (H₀ i j ⊕ MatArrow xs ys i j))

local notation "P" => pathAlgebra R (Fin n)
local notation "e" => vertexIdempotent R

variable (R) in
/-- The block entry `l` in block `k`. -/
def gen (k : ι) (l : MatLetter (A k) (B k)) : P :=
  ofArrow (cls.symm (.inr ⟨k, l, rfl, rfl⟩) : matSrc xs ys k l ⟶ matTgt xs ys k l)

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem ofArrow_cls_inr {i j : Fin n} (g : MatArrow xs ys i j) :
    (ofArrow (cls.symm (.inr g)) : P) = gen R cls g.k g.l := by
  obtain ⟨k, l, rfl, rfl⟩ := g; rfl

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem gen_mul_e (k : ι) (l : MatLetter (A k) (B k)) :
    gen R cls k l * e (matSrc xs ys k l) = gen R cls k l :=
  ofArrow_mul_vertexIdempotent_self _

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem e_mul_gen (k : ι) (l : MatLetter (A k) (B k)) :
    e (matTgt xs ys k l) * gen R cls k l = gen R cls k l :=
  vertexIdempotent_mul_ofArrow_self _

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem ofPath_mul_gen_of_ne {a b : Fin n} (q : Quiver.Path a b) (k : ι)
    (l : MatLetter (A k) (B k)) (h : a ≠ matTgt xs ys k l) :
    (ofPath ⟨a, b, q⟩ * gen R cls k l : P) = 0 := by
  rw [gen, ofArrow_eq_ofPath]
  exact ofPath_mul_ofPath_of_not_composable (Ne.symm h)

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem gen_mem_countSpan (k : ι) (l : MatLetter (A k) (B k)) :
    gen R cls k l ∈ countSpan R cls 1 := by
  refine countSpan_mono cls (le_of_eq ?_) (ofArrow_mem_countSpan cls _)
  rw [arrowCount, Equiv.apply_symm_apply]; rfl

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem e_mem_countSpan (v : Fin n) : e v ∈ countSpan R cls 0 := by
  rw [vertexIdempotent_eq_ofPath]
  exact ofPath_mem_countSpan (R := R) cls (Quiver.Path.nil : Quiver.Path v v) (by rw [newCount_nil])

section units

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]

variable (k : ι)

theorem gen_inv_mul_e (a : A k) (b : B k) :
    gen R cls k (.inv a b) * e (ys k b) = gen R cls k (.inv a b) := gen_mul_e cls k _
theorem gen_left_mul_e (a a' : A k) :
    gen R cls k (.left a a') * e (xs k a') = gen R cls k (.left a a') := gen_mul_e cls k _
theorem gen_right_mul_e (b b' : B k) :
    gen R cls k (.right b b') * e (ys k b') = gen R cls k (.right b b') := gen_mul_e cls k _
theorem gen_top_mul_e (b : B k) (a : A k) :
    gen R cls k (.top b a) * e (xs k a) = gen R cls k (.top b a) := gen_mul_e cls k _
theorem e_mul_gen_inv (a : A k) (b : B k) :
    e (xs k a) * gen R cls k (.inv a b) = gen R cls k (.inv a b) := e_mul_gen cls k _
theorem e_mul_gen_left (a a' : A k) :
    e (xs k a) * gen R cls k (.left a a') = gen R cls k (.left a a') := e_mul_gen cls k _
theorem e_mul_gen_right (b b' : B k) :
    e (ys k b) * gen R cls k (.right b b') = gen R cls k (.right b b') := e_mul_gen cls k _
theorem e_mul_gen_top (b : B k) (a : A k) :
    e (ys k b) * gen R cls k (.top b a) = gen R cls k (.top b a) := e_mul_gen cls k _

variable {v w : Fin n} (q : Quiver.Path v w)

theorem ofPath_mul_gen_inv {a : A k} (b : B k) (h : v ≠ xs k a) :
    (ofPath ⟨v, w, q⟩ * gen R cls k (.inv a b) : P) = 0 := ofPath_mul_gen_of_ne cls q k _ h
theorem ofPath_mul_gen_left {a : A k} (a' : A k) (h : v ≠ xs k a) :
    (ofPath ⟨v, w, q⟩ * gen R cls k (.left a a') : P) = 0 := ofPath_mul_gen_of_ne cls q k _ h
theorem ofPath_mul_gen_right {b : B k} (b' : B k) (h : v ≠ ys k b) :
    (ofPath ⟨v, w, q⟩ * gen R cls k (.right b b') : P) = 0 := ofPath_mul_gen_of_ne cls q k _ h
theorem ofPath_mul_gen_top {b : B k} (a : A k) (h : v ≠ ys k b) :
    (ofPath ⟨v, w, q⟩ * gen R cls k (.top b a) : P) = 0 := ofPath_mul_gen_of_ne cls q k _ h

end units

variable {D : QuiverDGData R (n := n)} {Y : DifferentialGradedModule D.algebra}

attribute [local instance] dgModuleP dgTowerP

/-- The bracket of the homotopy step at a block entry, as a function of the part of the path
after the entry. -/
def matBracket (δ : P →ₗ[R] Y.M) (k : ι) : MatLetter (A k) (B k) → P →ₗ[R] Y.M
  | .inv a b => ∑ a', term δ (gen R cls k (.inv a' b)) (gen R cls k (.left a a')) -
      ∑ b', term δ (gen R cls k (.right b' b)) (gen R cls k (.inv a b'))
  | .left a a' => ∑ a'', term δ (gen R cls k (.left a'' a')) (gen R cls k (.left a a'')) -
      ∑ b, term δ (gen R cls k (.top b a')) (gen R cls k (.inv a b))
  | .right b b' => ∑ b'', term δ (gen R cls k (.right b'' b')) (gen R cls k (.right b b'')) -
      ∑ a, term δ (gen R cls k (.inv a b')) (gen R cls k (.top b a))
  | .top b a => ∑ b', term δ (gen R cls k (.top b' a)) (gen R cls k (.right b b')) -
      ∑ a', term δ (gen R cls k (.left a' a)) (gen R cls k (.top b a'))

omit [∀ k, DecidableEq (A k)] [∀ k, DecidableEq (B k)] in
theorem e_act_matBracket (δ : P →ₗ[R] Y.M) (k : ι) (l : MatLetter (A k) (B k)) (x : P) :
    op (e (matSrc xs ys k l)) • matBracket cls δ k l x = matBracket cls δ k l x := by
  cases l <;>
  · simp only [matSrc, matBracket, LinearMap.sub_apply, LinearMap.sum_apply, smul_sub,
      Finset.smul_sum, term_apply, smul_smul, ← op_mul, gen_inv_mul_e, gen_left_mul_e,
      gen_right_mul_e, gen_top_mul_e]

omit [∀ k, DecidableEq (A k)] [∀ k, DecidableEq (B k)] in
theorem matBracket_ofPath_of_ne (δ : P →ₗ[R] Y.M) {a b : Fin n} (q : Quiver.Path a b) (k : ι)
    (l : MatLetter (A k) (B k)) (h : a ≠ matTgt xs ys k l) :
    matBracket cls δ k l (ofPath ⟨a, b, q⟩) = 0 := by
  cases l with
  | inv a' b' =>
    simp only [matTgt] at h
    simp only [matBracket, LinearMap.sub_apply, LinearMap.sum_apply, term_apply,
      ofPath_mul_gen_inv cls _ q _ h, ofPath_mul_gen_left cls _ q _ h, map_zero, smul_zero,
      Finset.sum_const_zero, sub_zero]
  | left a' a'' =>
    simp only [matTgt] at h
    simp only [matBracket, LinearMap.sub_apply, LinearMap.sum_apply, term_apply,
      ofPath_mul_gen_inv cls _ q _ h, ofPath_mul_gen_left cls _ q _ h, map_zero, smul_zero,
      Finset.sum_const_zero, sub_zero]
  | right b' b'' =>
    simp only [matTgt] at h
    simp only [matBracket, LinearMap.sub_apply, LinearMap.sum_apply, term_apply,
      ofPath_mul_gen_right cls _ q _ h, ofPath_mul_gen_top cls _ q _ h, map_zero, smul_zero,
      Finset.sum_const_zero, sub_zero]
  | top b' a' =>
    simp only [matTgt] at h
    simp only [matBracket, LinearMap.sub_apply, LinearMap.sum_apply, term_apply,
      ofPath_mul_gen_right cls _ q _ h, ofPath_mul_gen_top cls _ q _ h, map_zero, smul_zero,
      Finset.sum_const_zero, sub_zero]

/-- The value of the homotopy step on a path `post · g · pre` with first block entry `g`. -/
def stepOnPath (δ : P →ₗ[R] Y.M) (x : Quiver.TotalPath (Fin n)) : Y.M :=
  match splitPath cls x.2.2 with
  | .inl _ => 0
  | .inr fb => op (ofPath ⟨_, _, liftOld cls fb.pre⟩ : P) •
      (((fb.post.addWeight D.degree).negOnePow : ℤ) •
        matBracket cls δ fb.g.k fb.g.l (ofPath ⟨_, _, fb.post⟩))

/-- The homotopy step. -/
def step (δ : P →ₗ[R] Y.M) : P →ₗ[R] Y.M := liftLinear R (stepOnPath cls δ)

omit [∀ k, DecidableEq (A k)] [∀ k, DecidableEq (B k)] in
theorem step_ofPath_of_inl (δ : P →ₗ[R] Y.M) {a b : Fin n} {p : Quiver.Path a b} {q}
    (h : splitPath cls p = .inl q) : step cls δ (ofPath ⟨a, b, p⟩) = 0 := by
  rw [step, liftLinear_ofPath, stepOnPath]
  simp only [h]

omit [∀ k, DecidableEq (A k)] [∀ k, DecidableEq (B k)] in
theorem step_ofPath_of_inr (δ : P →ₗ[R] Y.M) {a b : Fin n} {p : Quiver.Path a b} {fb}
    (h : splitPath cls p = .inr fb) : step cls δ (ofPath ⟨a, b, p⟩) =
      op (ofPath ⟨_, _, liftOld cls fb.pre⟩ : P) •
        (((fb.post.addWeight D.degree).negOnePow : ℤ) •
          matBracket cls δ fb.g.k fb.g.l (ofPath ⟨_, _, fb.post⟩)) := by
  rw [step, liftLinear_ofPath, stepOnPath]
  simp only [h]

omit [∀ k, DecidableEq (A k)] [∀ k, DecidableEq (B k)] in
theorem e_smul_step_ofPath (δ : P →ₗ[R] Y.M) {a b : Fin n} (p : Quiver.Path a b) :
    op (e a) • step cls δ (ofPath ⟨a, b, p⟩) = step cls δ (ofPath ⟨a, b, p⟩) := by
  rcases h : splitPath cls p with q | fb
  · rw [step_ofPath_of_inl cls δ h, smul_zero]
  · rw [step_ofPath_of_inr cls δ h, smul_smul, ← op_mul, ofPath_mul_vertexIdempotent]

omit [∀ k, DecidableEq (A k)] [∀ k, DecidableEq (B k)] in
theorem step_ofPath_mul_gen (δ : P →ₗ[R] Y.M) {a b : Fin n} (q : Quiver.Path a b) (k : ι)
    (l : MatLetter (A k) (B k)) :
    step cls δ (ofPath ⟨a, b, q⟩ * gen R cls k l) =
      ((q.addWeight D.degree).negOnePow : ℤ) • matBracket cls δ k l (ofPath ⟨a, b, q⟩) := by
  by_cases h : a = matTgt xs ys k l
  · subst h
    have hs := splitPath_assemble_inr cls
      (@Quiver.Path.nil (Fin n) (oldQuiver H₀) (matSrc xs ys k l)) ⟨k, l, rfl, rfl⟩ q
    rw [liftOld_nil, Quiver.Path.nil_comp, newArrow] at hs
    rw [gen, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]
    rw [step_ofPath_of_inr cls δ hs]
    dsimp only
    rw [liftOld_nil, ← vertexIdempotent_eq_ofPath, smul_comm, e_act_matBracket]
  · rw [ofPath_mul_gen_of_ne cls q k l h, map_zero, matBracket_ofPath_of_ne cls δ q k l h,
      smul_zero]

omit [∀ k, DecidableEq (A k)] [∀ k, DecidableEq (B k)] in
theorem step_mul_gen (δ : P →ₗ[R] Y.M) {j : ℤ} {x : P} (hx : x ∈ gradeBy R D.degree j) (k : ι)
    (l : MatLetter (A k) (B k)) :
    step cls δ (x * gen R cls k l) = (j.negOnePow : ℤ) • matBracket cls δ k l x := by
  rw [gradeBy_eq_span_range] at hx
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨⟨a, b, q⟩, hq⟩, rfl⟩ := hu
    rw [step_ofPath_mul_gen, show q.addWeight D.degree = j from hq]
  | zero => rw [zero_mul, map_zero, map_zero, smul_zero]
  | add u w _ _ hu hw => rw [add_mul, map_add, hu, hw, map_add, smul_add]
  | smul r u _ hu => rw [smul_mul_assoc, map_smul, hu, map_smul, smul_comm]

omit [∀ k, DecidableEq (A k)] [∀ k, DecidableEq (B k)] in
theorem step_ofPath_mul_ofPath_old (δ : P →ₗ[R] Y.M) {a b a' : Fin n} (p : Quiver.Path a b)
    (q : Quiver.Path a' a) (hq : newCount cls q = 0) :
    step cls δ (ofPath ⟨a, b, p⟩ * ofPath ⟨a', a, q⟩) =
      op (ofPath ⟨a', a, q⟩ : P) • step cls δ (ofPath ⟨a, b, p⟩) := by
  obtain ⟨q', rfl, hq'⟩ := exists_liftOld_of_newCount_eq_zero cls hq
  rw [ofPath_mul_ofPath_of_comp]
  rcases h : splitPath cls p with p' | fb
  · rw [step_ofPath_of_inl cls δ (splitPath_comp_inl cls hq' h), step_ofPath_of_inl cls δ h,
      smul_zero]
  · rw [step_ofPath_of_inr cls δ (splitPath_liftOld_comp_inr cls q' h), step_ofPath_of_inr cls δ h,
      smul_smul, ← op_mul]
    dsimp only
    rw [liftOld_comp, ofPath_mul_ofPath_of_comp]

omit [∀ k, DecidableEq (A k)] [∀ k, DecidableEq (B k)] in
theorem step_mul_old (δ : P →ₗ[R] Y.M) (x : P) {c : P} (hc : c ∈ countSpan R cls 0) :
    step cls δ (x * c) = op c • step cls δ x := by
  induction hc using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨a', b', q⟩, hq, rfl⟩ := hu
    have key : step cls δ ∘ₗ LinearMap.mulRight R (ofPath ⟨a', b', q⟩ : P) =
        actL Y (ofPath ⟨a', b', q⟩ : P) ∘ₗ step cls δ := by
      refine (pathAlgebraBasis R (Fin n)).ext fun x ↦ ?_
      obtain ⟨a, b, p⟩ := x
      simp only [coe_pathAlgebraBasis, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.mulRight_apply, actL_apply]
      by_cases hb : b' = a
      · subst hb
        exact step_ofPath_mul_ofPath_old cls δ p q (Nat.le_zero.mp hq)
      · rw [ofPath_mul_ofPath_of_not_composable hb, map_zero, ← e_smul_step_ofPath, smul_smul,
          ← op_mul, vertexIdempotent_mul_ofPath_of_ne _ (Ne.symm hb), op_zero, zero_smul]
    exact LinearMap.congr_fun key x
  | zero => rw [mul_zero, map_zero, op_zero, zero_smul]
  | add u w _ _ hu hw => rw [mul_add, map_add, hu, hw, op_add, add_smul]
  | smul r u _ hu => rw [mul_smul_comm, map_smul, hu, op_smul, smul_assoc]

omit [∀ k, DecidableEq (A k)] [∀ k, DecidableEq (B k)] in
theorem matBracket_eq_zero (δ : P →ₗ[R] Y.M) (k : ι) (l : MatLetter (A k) (B k)) {x : P}
    (h : ∀ l', δ (x * gen R cls k l') = 0) : matBracket cls δ k l x = 0 := by
  cases l <;> simp only [matBracket, LinearMap.sub_apply, LinearMap.sum_apply,
    term_apply, h, smul_zero, Finset.sum_const_zero, sub_zero]

omit [∀ k, DecidableEq (A k)] [∀ k, DecidableEq (B k)] in
theorem step_eq_zero (δ : P →ₗ[R] Y.M) {m : ℕ} (hδ : ∀ x ∈ countSpan R cls m, δ x = 0) {x : P}
    (hx : x ∈ countSpan R cls m) : step cls δ x = 0 := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨a, b, p⟩, hp, rfl⟩ := hu
    rcases h : splitPath cls p with p' | fb
    · exact step_ofPath_of_inl cls δ h
    · rw [step_ofPath_of_inr cls δ h, matBracket_eq_zero, smul_zero, smul_zero]
      intro c
      refine hδ _ (countSpan_mono cls ?_ (mul_mem_countSpan cls
        (ofPath_mem_countSpan cls fb.post le_rfl) (gen_mem_countSpan cls _ c)))
      have := newCount_post_lt cls h
      change newCount cls p ≤ m at hp
      omega
  | zero => rw [map_zero]
  | add u w _ _ hu hw => rw [map_add, hu, hw, add_zero]
  | smul r u _ hu => rw [map_smul, hu, smul_zero]

variable (hdeg : ∀ {i j : Fin n} (g : MatArrow xs ys i j),
  D.degree (cls.symm (.inr g)) = matDegree g.l)

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
include hdeg in
theorem gen_mem_gradeBy (k : ι) (l : MatLetter (A k) (B k)) :
    gen R cls k l ∈ gradeBy R D.degree (matDegree l) := by
  rw [← hdeg ⟨k, l, rfl, rfl⟩]
  exact ofArrow_mem_gradeBy _ _

omit [∀ k, DecidableEq (A k)] [∀ k, DecidableEq (B k)] in
include hdeg in
theorem matBracket_mem (δ : P →ₗ[R] Y.M)
    (hδ : ∀ m x, x ∈ gradeBy R D.degree m → δ x ∈ Y.grading m) (k : ι)
    (l : MatLetter (A k) (B k)) {j : ℤ} {x : P} (hx : x ∈ gradeBy R D.degree j) :
    matBracket cls δ k l x ∈ Y.grading (j + matDegree l - 1) := by
  have hterm : ∀ c c' : MatLetter (A k) (B k),
      j + matDegree c + matDegree c' = j + matDegree l - 1 →
      term δ (gen R cls k c') (gen R cls k c) x ∈ Y.grading (j + matDegree l - 1) := by
    intro c c' hcc
    rw [term_apply, ← hcc]
    exact op_smul_mem (gen_mem_gradeBy cls hdeg k c')
      (hδ _ _ (mul_mem_gradeBy hx (gen_mem_gradeBy cls hdeg k c) rfl))
  cases l <;>
  · simp only [matBracket, LinearMap.sub_apply, LinearMap.sum_apply]
    exact Submodule.sub_mem _
      (Submodule.sum_mem _ fun _ _ ↦ hterm _ _ (by simp only [matDegree]; ring))
      (Submodule.sum_mem _ fun _ _ ↦ hterm _ _ (by simp only [matDegree]; ring))

omit [∀ k, DecidableEq (A k)] [∀ k, DecidableEq (B k)] in
include hdeg in
theorem step_mem (δ : P →ₗ[R] Y.M)
    (hδ : ∀ m x, x ∈ gradeBy R D.degree m → δ x ∈ Y.grading m) {m : ℤ} {x : P}
    (hx : x ∈ gradeBy R D.degree m) : step cls δ x ∈ Y.grading (m - 1) := by
  rw [gradeBy_eq_span_range] at hx
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨⟨a, b, p⟩, hp⟩, rfl⟩ := hu
    change p.addWeight D.degree = m at hp
    rcases h : splitPath cls p with p' | fb
    · rw [step_ofPath_of_inl cls δ h]; exact Submodule.zero_mem _
    · rw [step_ofPath_of_inr cls δ h]
      have hw : p.addWeight D.degree = (liftOld cls fb.pre).addWeight D.degree +
          (matDegree fb.g.l + fb.post.addWeight D.degree) := by
        rw [← assemble_splitPath cls p, h, assemble, Quiver.Path.addWeight_comp,
          Quiver.Path.addWeight_comp, newArrow, Quiver.Hom.toPath, Quiver.Path.addWeight_cons,
          Quiver.Path.addWeight_nil, zero_add, hdeg]
      have hb := matBracket_mem cls hdeg δ hδ fb.g.k fb.g.l
        (ofPath_mem_gradeBy D.degree ⟨_, _, fb.post⟩)
      refine Y.mem_grading_congr ?_ (op_smul_mem (ofPath_mem_gradeBy D.degree ⟨_, _, _⟩)
        (Submodule.smul_of_tower_mem _ _ hb))
      dsimp only at hw ⊢
      omega
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
  | smul r u _ hu => rw [map_smul]; exact Submodule.smul_mem _ r hu

local notation "d" => liftDerivation R D.degree D.boundary

/-- The boundaries of the block entries. -/
def matBd (τ : ∀ k, B k → A k → pathAlgebra R (Fin n)) (k : ι) : MatLetter (A k) (B k) → P
  | .inv _ _ => 0
  | .left a a' => ∑ b, gen R cls k (.inv a b) * τ k b a' - if a = a' then e (xs k a) else 0
  | .right b b' => ∑ a, τ k b a * gen R cls k (.inv a b') - if b = b' then e (ys k b) else 0
  | .top b a => ∑ a', τ k b a' * gen R cls k (.left a' a) -
      ∑ b', gen R cls k (.right b b') * τ k b' a

variable (τ : ∀ k, B k → A k → pathAlgebra R (Fin n))
  (hbd : ∀ {i j : Fin n} (g : MatArrow xs ys i j),
    D.boundary (cls.symm (.inr g)) = matBd cls τ g.k g.l)

include hbd in
theorem d_gen (k : ι) (l : MatLetter (A k) (B k)) : d (gen R cls k l) = matBd cls τ k l := by
  rw [gen, liftDerivation_ofArrow _ _ _ D.boundary_right, hbd]

theorem op_finset_sum {β : Type} (s : Finset β) (f : β → P) :
    op (∑ i ∈ s, f i) = ∑ i ∈ s, op (f i) :=
  map_sum (MulOpposite.opAddEquiv : P ≃+ Pᵐᵒᵖ) f s

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem δ_mul_ite (δ : P →ₗ[R] Y.M) (hδB : ∀ x c, c ∈ countSpan R cls 0 → δ (x * c) = op c • δ x)
    {u : P} (hu0 : δ u = 0) {p : Prop} [Decidable p] (v : Fin n) :
    δ (u * if p then e v else 0) = 0 := by
  split_ifs
  · rw [hδB u _ (e_mem_countSpan cls v), hu0, smul_zero]
  · rw [mul_zero, map_zero]

theorem op_ite_smul {p : Prop} [Decidable p] (v : Fin n) (m : Y.M) :
    op (if p then e v else 0 : P) • m = if p then op (e v) • m else 0 := by
  split_ifs
  · rfl
  · rw [op_zero, zero_smul]

include hbd hdeg in
theorem key_inv (δ : P →ₗ[R] Y.M) (hτ0 : ∀ k b a, τ k b a ∈ countSpan R cls 0)
    (hδB : ∀ x c, c ∈ countSpan R cls 0 → δ (x * c) = op c • δ x)
    (hδgr : ∀ m x, x ∈ gradeBy R D.degree m → δ x ∈ Y.grading m)
    (hδd : ∀ x, δ (d x) = Y.d (δ x)) {j : ℤ} {u : P} (hu : u ∈ gradeBy R D.degree j)
    (hu0 : δ u = 0) (k : ι) (a : A k) (b : B k) :
    δ (u * gen R cls k (.inv a b)) = Y.d (step cls δ (u * gen R cls k (.inv a b))) +
      step cls δ (d (u * gen R cls k (.inv a b))) := by
  have hg := fun l ↦ gen_mem_gradeBy cls hdeg k l
  have hdt : ∀ l l', Y.d (term δ (gen R cls k l') (gen R cls k l) u) =
      term δ (gen R cls k l') (gen R cls k l) (d u) +
        (j.negOnePow : ℤ) • term δ (gen R cls k l') (d (gen R cls k l)) u +
        ((j + matDegree l).negOnePow : ℤ) • term δ (d (gen R cls k l')) (gen R cls k l) u :=
    fun l l' ↦ d_term δ hδgr hδd hu (hg l') (hg l)
  rw [step_mul_gen cls δ hu, map_zsmul, d_mul hu, d_gen cls τ hbd, map_add, map_zsmul,
    step_mul_gen cls δ (d_mem hu)]
  simp only [matBd, mul_zero, smul_zero, map_zero, add_zero, matBracket, LinearMap.sub_apply,
    LinearMap.sum_apply, map_sub, map_sum, hdt, d_gen cls τ hbd]
  simp only [term_apply, mul_sub, Finset.mul_sum, map_sub, map_sum, ← mul_assoc,
    hδB _ _ (hτ0 _ _ _), δ_mul_ite cls δ hδB hu0, op_zero, zero_smul, mul_zero, map_zero,
    smul_zero, add_zero, sub_zero, op_sub, sub_smul, op_finset_sum, Finset.sum_smul, smul_sub,
    Finset.smul_sum]
  have he : ∀ x, op (e (ys k x)) • δ (u * gen R cls k (.inv a x)) = δ (u * gen R cls k (.inv a x)) :=
    fun x ↦ by rw [← hδB _ _ (e_mem_countSpan cls _), mul_assoc, gen_inv_mul_e]
  simp only [smul_smul, ← op_mul, matDegree, add_zero, negOnePow_add_one, op_ite_smul, smul_ite,
    smul_zero, 
    neg_smul, he]
  simp only [smul_add, smul_sub, Finset.smul_sum, smul_smul, negOnePow_sq, one_smul, smul_ite,
    smul_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun x x_1 ↦ op (τ k x_1 x * gen R cls k (MatLetter.inv x b)) •
      δ (u * gen R cls k (MatLetter.inv a x_1)))]
  abel

omit [∀ k, DecidableEq (A k)] [∀ k, DecidableEq (B k)] in
theorem step_mul_ite (δ : P →ₗ[R] Y.M) {u : P} (hus : step cls δ u = 0) {p : Prop} [Decidable p]
    (v : Fin n) : step cls δ (u * if p then e v else 0) = 0 := by
  split_ifs
  · rw [step_mul_old cls δ u (e_mem_countSpan cls v), hus, smul_zero]
  · rw [mul_zero, map_zero]

include hbd hdeg in
theorem key_left (δ : P →ₗ[R] Y.M) (hτ0 : ∀ k b a, τ k b a ∈ countSpan R cls 0)
    (hδB : ∀ x c, c ∈ countSpan R cls 0 → δ (x * c) = op c • δ x)
    (hδgr : ∀ m x, x ∈ gradeBy R D.degree m → δ x ∈ Y.grading m)
    (hδd : ∀ x, δ (d x) = Y.d (δ x)) {j : ℤ} {u : P} (hu : u ∈ gradeBy R D.degree j)
    (hu0 : δ u = 0) (hus : step cls δ u = 0) (k : ι) (a a' : A k) :
    δ (u * gen R cls k (.left a a')) = Y.d (step cls δ (u * gen R cls k (.left a a'))) +
      step cls δ (d (u * gen R cls k (.left a a'))) := by
  have hg := fun l ↦ gen_mem_gradeBy cls hdeg k l
  have hdt : ∀ l l', Y.d (term δ (gen R cls k l') (gen R cls k l) u) =
      term δ (gen R cls k l') (gen R cls k l) (d u) +
        (j.negOnePow : ℤ) • term δ (gen R cls k l') (d (gen R cls k l)) u +
        ((j + matDegree l).negOnePow : ℤ) • term δ (d (gen R cls k l')) (gen R cls k l) u :=
    fun l l' ↦ d_term δ hδgr hδd hu (hg l') (hg l)
  rw [step_mul_gen cls δ hu, map_zsmul, d_mul hu, d_gen cls τ hbd, map_add, map_zsmul,
    step_mul_gen cls δ (d_mem hu)]
  simp only [matBd, matBracket, LinearMap.sub_apply, LinearMap.sum_apply, map_sub, map_sum, hdt,
    d_gen cls τ hbd, mul_sub, Finset.mul_sum, ← mul_assoc, step_mul_old cls δ _ (hτ0 _ _ _),
    step_mul_ite cls δ hus, step_mul_gen cls δ hu]
  simp only [term_apply, mul_sub, Finset.mul_sum, map_sub, map_sum, ← mul_assoc,
    hδB _ _ (hτ0 _ _ _), δ_mul_ite cls δ hδB hu0, mul_zero, map_zero,
    smul_zero, add_zero, sub_zero, op_sub, sub_smul, op_finset_sum, Finset.sum_smul, smul_sub,
    Finset.smul_sum]
  have he : ∀ x, op (e (xs k x)) • δ (u * gen R cls k (.left a x)) =
      δ (u * gen R cls k (.left a x)) :=
    fun x ↦ by rw [← hδB _ _ (e_mem_countSpan cls _), mul_assoc, gen_left_mul_e]
  simp only [smul_smul, ← op_mul, matDegree, add_zero, negOnePow_add_one, negOnePow_add_neg_one,
    op_ite_smul, smul_ite, smul_zero, Finset.sum_sub_distrib,
    neg_smul, he]
  simp only [smul_add, smul_sub, Finset.smul_sum, smul_smul, negOnePow_sq, one_smul, smul_ite,
    smul_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_neg_distrib, smul_neg]
  simp only [op_smul_zsmul, smul_smul, ← op_mul, negOnePow_sq, one_smul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x x_1 ↦ op (τ k x_1 x * gen R cls k (.left x a')) •
        δ (u * gen R cls k (.inv a x_1))),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x x_1 ↦ op (gen R cls k (.inv x x_1) * τ k x_1 a') •
        δ (u * gen R cls k (.left a x))),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x x_1 ↦ op (gen R cls k (.right x x_1) * τ k x_1 a') •
        δ (u * gen R cls k (.inv a x)))]
  abel

include hbd hdeg in
theorem key_right (δ : P →ₗ[R] Y.M) (hτ0 : ∀ k b a, τ k b a ∈ countSpan R cls 0)
    (hτdeg : ∀ k b a, τ k b a ∈ gradeBy R D.degree 0)
    (hδB : ∀ x c, c ∈ countSpan R cls 0 → δ (x * c) = op c • δ x)
    (hδgr : ∀ m x, x ∈ gradeBy R D.degree m → δ x ∈ Y.grading m)
    (hδd : ∀ x, δ (d x) = Y.d (δ x)) {j : ℤ} {u : P} (hu : u ∈ gradeBy R D.degree j)
    (hu0 : δ u = 0) (hus : step cls δ u = 0) (k : ι) (b b' : B k) :
    δ (u * gen R cls k (.right b b')) = Y.d (step cls δ (u * gen R cls k (.right b b'))) +
      step cls δ (d (u * gen R cls k (.right b b'))) := by
  have hg := fun l ↦ gen_mem_gradeBy cls hdeg k l
  have hdt : ∀ l l', Y.d (term δ (gen R cls k l') (gen R cls k l) u) =
      term δ (gen R cls k l') (gen R cls k l) (d u) +
        (j.negOnePow : ℤ) • term δ (gen R cls k l') (d (gen R cls k l)) u +
        ((j + matDegree l).negOnePow : ℤ) • term δ (d (gen R cls k l')) (gen R cls k l) u :=
    fun l l' ↦ d_term δ hδgr hδd hu (hg l') (hg l)
  have hsτ : ∀ b'' a'' l, step cls δ (u * τ k b'' a'' * gen R cls k l) =
      (j.negOnePow : ℤ) • matBracket cls δ k l (u * τ k b'' a'') :=
    fun b'' a'' l ↦ step_mul_gen cls δ (mul_mem_gradeBy hu (hτdeg k b'' a'') (add_zero j)) k l
  rw [step_mul_gen cls δ hu, map_zsmul, d_mul hu, d_gen cls τ hbd, map_add, map_zsmul,
    step_mul_gen cls δ (d_mem hu)]
  simp only [matBd, matBracket, LinearMap.sub_apply, LinearMap.sum_apply, map_sub, map_sum, hdt,
    d_gen cls τ hbd, mul_sub, Finset.mul_sum, ← mul_assoc, 
    step_mul_ite cls δ hus, hsτ]
  simp only [term_apply, mul_sub, Finset.mul_sum, map_sub, map_sum, ← mul_assoc,
    hδB _ _ (hτ0 _ _ _), δ_mul_ite cls δ hδB hu0, op_zero, zero_smul, 
    smul_zero, add_zero, sub_zero, op_sub, sub_smul, op_finset_sum, Finset.sum_smul, smul_sub,
    Finset.smul_sum]
  have he : ∀ x, op (e (ys k x)) • δ (u * gen R cls k (.right b x)) = δ (u * gen R cls k (.right b x)) :=
    fun x ↦ by rw [← hδB _ _ (e_mem_countSpan cls _), mul_assoc, gen_right_mul_e]
  simp only [smul_smul, ← op_mul, matDegree, negOnePow_add_one, negOnePow_add_neg_one,
    op_ite_smul, smul_ite, smul_zero, 
    Finset.sum_sub_distrib, neg_smul, he]
  simp only [smul_add, smul_sub, Finset.smul_sum, smul_smul, negOnePow_sq, one_smul, smul_ite,
    smul_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', 
    Finset.mem_univ, ite_true, Finset.sum_neg_distrib, smul_neg]
  simp only [mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x x_1 ↦ op (gen R cls k (.inv x b')) •
        δ (u * (τ k b x_1 * gen R cls k (.left x_1 x)))),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x x_1 ↦ op (τ k x x_1 * gen R cls k (.inv x_1 b')) •
        δ (u * gen R cls k (.right b x))),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x x_1 ↦ op (gen R cls k (.right x b')) •
        δ (u * (τ k b x_1 * gen R cls k (.inv x_1 x))))]
  abel

include hbd hdeg in
theorem key_top (δ : P →ₗ[R] Y.M) (hτ0 : ∀ k b a, τ k b a ∈ countSpan R cls 0)
    (hτdeg : ∀ k b a, τ k b a ∈ gradeBy R D.degree 0)
    (hδB : ∀ x c, c ∈ countSpan R cls 0 → δ (x * c) = op c • δ x)
    (hδgr : ∀ m x, x ∈ gradeBy R D.degree m → δ x ∈ Y.grading m)
    (hδd : ∀ x, δ (d x) = Y.d (δ x)) {j : ℤ} {u : P} (hu : u ∈ gradeBy R D.degree j)
    (hu0 : δ u = 0) (_hus : step cls δ u = 0) (k : ι) (b : B k) (a : A k) :
    δ (u * gen R cls k (.top b a)) = Y.d (step cls δ (u * gen R cls k (.top b a))) +
      step cls δ (d (u * gen R cls k (.top b a))) := by
  have hg := fun l ↦ gen_mem_gradeBy cls hdeg k l
  have hdt : ∀ l l', Y.d (term δ (gen R cls k l') (gen R cls k l) u) =
      term δ (gen R cls k l') (gen R cls k l) (d u) +
        (j.negOnePow : ℤ) • term δ (gen R cls k l') (d (gen R cls k l)) u +
        ((j + matDegree l).negOnePow : ℤ) • term δ (d (gen R cls k l')) (gen R cls k l) u :=
    fun l l' ↦ d_term δ hδgr hδd hu (hg l') (hg l)
  have hsτ : ∀ b'' a'' l, step cls δ (u * τ k b'' a'' * gen R cls k l) =
      (j.negOnePow : ℤ) • matBracket cls δ k l (u * τ k b'' a'') :=
    fun b'' a'' l ↦ step_mul_gen cls δ (mul_mem_gradeBy hu (hτdeg k b'' a'') (add_zero j)) k l
  rw [step_mul_gen cls δ hu, map_zsmul, d_mul hu, d_gen cls τ hbd, map_add, map_zsmul,
    step_mul_gen cls δ (d_mem hu)]
  simp only [matBd, matBracket, LinearMap.sub_apply, LinearMap.sum_apply, map_sub, map_sum, hdt,
    d_gen cls τ hbd, mul_sub, Finset.mul_sum, ← mul_assoc, step_mul_old cls δ _ (hτ0 _ _ _),
    step_mul_gen cls δ hu, hsτ]
  simp only [term_apply, mul_sub, Finset.mul_sum, map_sub, map_sum, ← mul_assoc,
    hδB _ _ (hτ0 _ _ _), δ_mul_ite cls δ hδB hu0, 
    sub_zero, op_sub, sub_smul, op_finset_sum, Finset.sum_smul, smul_sub,
    Finset.smul_sum]
  have he : ∀ x, op (e (xs k x)) • δ (u * gen R cls k (.top b x)) = δ (u * gen R cls k (.top b x)) :=
    fun x ↦ by rw [← hδB _ _ (e_mem_countSpan cls _), mul_assoc, gen_top_mul_e]
  simp only [smul_smul, ← op_mul, matDegree, negOnePow_add_one, negOnePow_add_neg_one,
    negOnePow_add_neg_two, op_ite_smul, smul_ite, smul_zero, 
    Finset.sum_sub_distrib, neg_smul, he]
  simp only [smul_add, smul_sub, Finset.smul_sum, smul_smul, negOnePow_sq, one_smul, smul_ite,
    smul_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', 
    Finset.mem_univ, ite_true, Finset.sum_neg_distrib, smul_neg]
  simp only [op_smul_zsmul, smul_smul, ← op_mul, negOnePow_sq, one_smul, mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x x_1 ↦ op (gen R cls k (.top x a)) • δ (u * (τ k b x_1 * gen R cls k (.inv x_1 x)))),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x x_1 ↦ op (τ k x x_1 * gen R cls k (.left x_1 a)) • δ (u * gen R cls k (.right b x))),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x x_1 ↦ op (gen R cls k (.right x x_1) * τ k x_1 a) • δ (u * gen R cls k (.right b x))),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x x_1 ↦ op (gen R cls k (.left x a)) • δ (u * (τ k b x_1 * gen R cls k (.left x_1 x)))),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x x_1 ↦ op (gen R cls k (.inv x x_1) * τ k x_1 a) • δ (u * gen R cls k (.top b x)))]
  abel



include hbd hdeg in
theorem key_gen (δ : P →ₗ[R] Y.M) (hτ0 : ∀ k b a, τ k b a ∈ countSpan R cls 0)
    (hτdeg : ∀ k b a, τ k b a ∈ gradeBy R D.degree 0)
    (hδB : ∀ x c, c ∈ countSpan R cls 0 → δ (x * c) = op c • δ x)
    (hδgr : ∀ m x, x ∈ gradeBy R D.degree m → δ x ∈ Y.grading m)
    (hδd : ∀ x, δ (d x) = Y.d (δ x)) {j : ℤ} {u : P} (hu : u ∈ gradeBy R D.degree j)
    (hu0 : δ u = 0) (hus : step cls δ u = 0) (k : ι) (l : MatLetter (A k) (B k)) :
    δ (u * gen R cls k l) =
      Y.d (step cls δ (u * gen R cls k l)) + step cls δ (d (u * gen R cls k l)) := by
  cases l
  · exact key_inv cls hdeg τ hbd δ hτ0 hδB hδgr hδd hu hu0 k _ _
  · exact key_left cls hdeg τ hbd δ hτ0 hδB hδgr hδd hu hu0 hus k _ _
  · exact key_right cls hdeg τ hbd δ hτ0 hτdeg hδB hδgr hδd hu hu0 hus k _ _
  · exact key_top cls hdeg τ hbd δ hτ0 hτdeg hδB hδgr hδd hu hu0 hus k _ _

variable (hτ0 : ∀ k b a, τ k b a ∈ countSpan R cls 0)
  (hbd_old : ∀ {i j : Fin n} (a : H₀ i j), D.boundary (cls.symm (.inl a)) ∈ countSpan R cls 0)

include hτ0 hbd hbd_old in
theorem boundary_mem_countSpan {i j : Fin n} (a : i ⟶ j) :
    D.boundary a ∈ countSpan R cls (arrowCount cls a) := by
  obtain ⟨x, rfl⟩ : ∃ x, a = cls.symm x := ⟨cls a, (Equiv.symm_apply_apply _ _).symm⟩
  rcases x with a | g
  · rw [arrowCount, Equiv.apply_symm_apply]; exact hbd_old a
  · rw [arrowCount, Equiv.apply_symm_apply, hbd]
    change _ ∈ countSpan R cls 1
    obtain ⟨k, l, rfl, rfl⟩ := g
    have h1 := gen_mem_countSpan (R := R) cls k
    have h0 : ∀ v, e v ∈ countSpan R cls 1 :=
      fun v ↦ countSpan_mono cls zero_le_one (e_mem_countSpan cls v)
    have hgτ : ∀ l b a, gen R cls k l * τ k b a ∈ countSpan R cls 1 :=
      fun l b a ↦ mul_mem_countSpan (m := 1) (m' := 0) cls (h1 l) (hτ0 k b a)
    have hτg : ∀ l b a, τ k b a * gen R cls k l ∈ countSpan R cls 1 := fun l b a ↦ by
      simpa using mul_mem_countSpan (m := 0) (m' := 1) cls (hτ0 k b a) (h1 l)
    have hite : ∀ (p : Prop) [Decidable p] v, (if p then e v else 0 : P) ∈ countSpan R cls 1 :=
      fun p _ v ↦ by split_ifs; exacts [h0 v, Submodule.zero_mem _]
    cases l
    · exact Submodule.zero_mem _
    · exact Submodule.sub_mem _ (Submodule.sum_mem _ fun _ _ ↦ hgτ _ _ _) (hite _ _)
    · exact Submodule.sub_mem _ (Submodule.sum_mem _ fun _ _ ↦ hτg _ _ _) (hite _ _)
    · exact Submodule.sub_mem _ (Submodule.sum_mem _ fun _ _ ↦ hτg _ _ _)
        (Submodule.sum_mem _ fun _ _ ↦ hgτ _ _ _)

include hτ0 hbd hbd_old in
theorem d_mem_countSpan' {m : ℕ} {x : P} (hx : x ∈ countSpan R cls m) : d x ∈ countSpan R cls m :=
  d_mem_countSpan cls D (boundary_mem_countSpan cls τ hbd hτ0 hbd_old) hx

/-- The commutator of the differentials with a homotopy step. -/
def stepComm (δ : P →ₗ[R] Y.M) : P →ₗ[R] Y.M :=
  Y.d ∘ₗ step cls δ + step cls δ ∘ₗ liftDerivation R D.degree D.boundary

omit [∀ k, DecidableEq (A k)] [∀ k, DecidableEq (B k)] in
theorem stepComm_apply (δ : P →ₗ[R] Y.M) (x : P) :
    stepComm cls δ x = Y.d (step cls δ x) + step cls δ (d x) := rfl

include hdeg hτ0 hbd hbd_old in
theorem stepComm_mul_old (δ : P →ₗ[R] Y.M)
    (hδgr : ∀ m x, x ∈ gradeBy R D.degree m → δ x ∈ Y.grading m) (x : P) {c : P}
    (hc : c ∈ countSpan R cls 0) : stepComm cls δ (x * c) = op c • stepComm cls δ x := by
  induction hc using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨a', b', q⟩, hq, rfl⟩ := hw
    have hqc : (ofPath ⟨a', b', q⟩ : P) ∈ countSpan R cls 0 := ofPath_mem_countSpan cls q hq
    have hdq := d_mem_countSpan' cls τ hbd hτ0 hbd_old hqc
    have hqg := ofPath_mem_gradeBy D.degree (k := R) ⟨a', b', q⟩
    have key : stepComm cls δ ∘ₗ LinearMap.mulRight R (ofPath ⟨a', b', q⟩ : P) =
        actL Y (ofPath ⟨a', b', q⟩ : P) ∘ₗ stepComm cls δ := by
      refine (pathAlgebraBasis R (Fin n)).ext fun x ↦ ?_
      simp only [coe_pathAlgebraBasis, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.mulRight_apply, actL_apply, stepComm_apply]
      have hxg := ofPath_mem_gradeBy D.degree (k := R) x
      rw [step_mul_old cls δ _ hqc, d_mul hxg, map_add, map_zsmul, step_mul_old cls δ _ hqc,
        step_mul_old cls δ _ hdq,
        d_op_smul hqg (step_mem cls hdeg δ hδgr hxg), smul_add, sub_eq_add_neg,
        negOnePow_add_neg_one]
      rw [neg_smul]
      abel
    exact LinearMap.congr_fun key x
  | zero => rw [mul_zero, map_zero, op_zero, zero_smul]
  | add u w _ _ hu hw => rw [mul_add, map_add, hu, hw, op_add, add_smul]
  | smul r u _ hu => rw [mul_smul_comm, map_smul, hu, op_smul, smul_assoc]


include hdeg hτ0 hbd hbd_old in
theorem stepComm_eq (δ : P →ₗ[R] Y.M) (hτdeg : ∀ k b a, τ k b a ∈ gradeBy R D.degree 0)
    (hδB : ∀ x c, c ∈ countSpan R cls 0 → δ (x * c) = op c • δ x)
    (hδgr : ∀ m x, x ∈ gradeBy R D.degree m → δ x ∈ Y.grading m)
    (hδd : ∀ x, δ (d x) = Y.d (δ x)) {m : ℕ} (hδm : ∀ x ∈ countSpan R cls m, δ x = 0) {x : P}
    (hx : x ∈ countSpan R cls (m + 1)) : δ x = stepComm cls δ x := by
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨a, b, p⟩, hp, rfl⟩ := hw
    change newCount cls p ≤ m + 1 at hp
    dsimp only
    by_cases hpm : newCount cls p ≤ m
    · have hpc := ofPath_mem_countSpan (R := R) cls p hpm
      rw [hδm _ hpc, stepComm_apply, step_eq_zero cls δ hδm hpc, map_zero,
        step_eq_zero cls δ hδm (d_mem_countSpan' cls τ hbd hτ0 hbd_old hpc), add_zero]
    rcases h : splitPath cls p with q | fb
    · obtain ⟨q', hq', -⟩ := exists_liftOld_of_newCount_eq_zero cls (p := p) (by
        rw [← assemble_splitPath cls p, h, assemble, newCount_liftOld])
      exact absurd (by rw [hq', newCount_liftOld]; omega) hpm
    have hpost : newCount cls fb.post = m := by
      have := newCount_pos_of_splitPath_inr cls h; omega
    have hp_eq : (ofPath ⟨a, b, p⟩ : P) =
        ofPath ⟨_, _, fb.post⟩ * gen R cls fb.g.k fb.g.l * ofPath ⟨_, _, liftOld cls fb.pre⟩ := by
      rw [← ofArrow_cls_inr, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp,
        ofPath_mul_ofPath_of_comp]
      conv_lhs => rw [← assemble_splitPath cls p, h]
      rfl
    have hc : (ofPath ⟨_, _, liftOld cls fb.pre⟩ : P) ∈ countSpan R cls 0 :=
      ofPath_mem_countSpan cls _ (by rw [newCount_liftOld])
    have hu := ofPath_mem_countSpan (R := R) cls fb.post hpost.le
    rw [hp_eq, hδB _ _ hc, stepComm_mul_old cls hdeg τ hbd hτ0 hbd_old δ hδgr _ hc, stepComm_apply,
      ← key_gen cls hdeg τ hbd δ hτ0 hτdeg hδB hδgr hδd (ofPath_mem_gradeBy D.degree _)
        (hδm _ hu) (step_eq_zero cls δ hδm hu)]
  | zero => rw [map_zero, map_zero]
  | add u w _ _ hu hw => rw [map_add, hu, hw, map_add]
  | smul r u _ hu => rw [map_smul, hu, map_smul]

/-- The properties of a map out of the path algebra that the homotopy steps preserve: linear for
the old part on the right, of degree zero, and a chain map. -/
structure IsRelCycle (δ : P →ₗ[R] Y.M) : Prop where
  mul_old : ∀ x c, c ∈ countSpan R cls 0 → δ (x * c) = op c • δ x
  mem : ∀ m x, x ∈ gradeBy R D.degree m → δ x ∈ Y.grading m
  map_d : ∀ x, δ (d x) = Y.d (δ x)

include hdeg hτ0 hbd hbd_old in
theorem IsRelCycle.sub_stepComm {δ : P →ₗ[R] Y.M} (hδ : IsRelCycle cls δ) :
    IsRelCycle cls (δ - stepComm cls δ) where
  mul_old x c hc := by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, hδ.mul_old x c hc,
      stepComm_mul_old cls hdeg τ hbd hτ0 hbd_old δ hδ.mem x hc, smul_sub]
  mem m x hx := by
    rw [LinearMap.sub_apply, stepComm_apply]
    refine Submodule.sub_mem _ (hδ.mem m x hx) (Submodule.add_mem _ ?_ ?_)
    · have := Y.d_mem _ _ (step_mem cls hdeg δ hδ.mem hx)
      rwa [sub_add_cancel] at this
    · have := step_mem cls hdeg δ hδ.mem (d_mem hx)
      rwa [add_sub_cancel_right] at this
  map_d x := by
    have hdd : ∀ y, d (d y) = 0 := (isDGAlgebra_liftDerivation R D.degree D.boundary
      D.boundary_left D.boundary_right D.boundary_degree D.boundary_closed).sq_zero
    have hYdd : ∀ y, Y.d (Y.d y) = 0 := fun y ↦ LinearMap.congr_fun Y.d_comp_d y
    simp only [LinearMap.sub_apply, stepComm_apply, hdd, map_zero, add_zero, map_sub, map_add,
      hYdd, zero_add, hδ.map_d]

/-- The maps left after the successive homotopy steps. -/
def stepSeq (δ : P →ₗ[R] Y.M) : ℕ → (P →ₗ[R] Y.M)
  | 0 => δ
  | k + 1 => stepSeq δ k - stepComm cls (stepSeq δ k)

include hdeg hτ0 hbd hbd_old in
theorem isRelCycle_stepSeq {δ : P →ₗ[R] Y.M} (hδ : IsRelCycle cls δ) (k : ℕ) :
    IsRelCycle cls (stepSeq cls δ k) := by
  induction k with
  | zero => exact hδ
  | succ k ih => exact ih.sub_stepComm cls hdeg τ hbd hτ0 hbd_old

include hdeg hτ0 hbd hbd_old in
theorem stepSeq_eq_zero {δ : P →ₗ[R] Y.M} (hτdeg : ∀ k b a, τ k b a ∈ gradeBy R D.degree 0)
    (hδ : IsRelCycle cls δ) (h0 : ∀ x ∈ countSpan R cls 0, δ x = 0) (k : ℕ) :
    ∀ x ∈ countSpan R cls k, stepSeq cls δ k x = 0 := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro x hx
    have hk := isRelCycle_stepSeq cls hdeg τ hbd hτ0 hbd_old hδ k
    rw [stepSeq, LinearMap.sub_apply, sub_eq_zero]
    exact stepComm_eq cls hdeg τ hbd hτ0 hbd_old _ hτdeg hk.mul_old hk.mem hk.map_d ih hx


/-- The total homotopy on a path: the sum of the homotopy steps that can be nonzero on it. -/
def totalOnPath (δ : P →ₗ[R] Y.M) (x : Quiver.TotalPath (Fin n)) : Y.M :=
  ∑ k ∈ Finset.range (newCount cls x.2.2 + 1), step cls (stepSeq cls δ k) (ofPath x)

/-- The total homotopy. -/
def totalHom (δ : P →ₗ[R] Y.M) : P →ₗ[R] Y.M := liftLinear R (totalOnPath cls δ)

include hdeg hτ0 hbd hbd_old in
theorem totalHom_eq_sum {δ : P →ₗ[R] Y.M} (hτdeg : ∀ k b a, τ k b a ∈ gradeBy R D.degree 0)
    (hδ : IsRelCycle cls δ) (h0 : ∀ x ∈ countSpan R cls 0, δ x = 0) {K : ℕ} {x : P}
    (hx : x ∈ countSpan R cls K) :
    totalHom cls δ x = ∑ k ∈ Finset.range (K + 1), step cls (stepSeq cls δ k) x := by
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨a, b, p⟩, hp, rfl⟩ := hw
    change newCount cls p ≤ K at hp
    dsimp only
    rw [totalHom, liftLinear_ofPath, totalOnPath]
    dsimp only
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k _ hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    have hpk := ofPath_mem_countSpan (R := R) cls p (m := k) (by omega)
    exact step_eq_zero cls _ (stepSeq_eq_zero cls hdeg τ hbd hτ0 hbd_old hτdeg hδ h0 k) hpk
  | zero => simp only [map_zero, Finset.sum_const_zero]
  | add u w _ _ hu hw => rw [map_add, hu, hw, ← Finset.sum_add_distrib]; simp only [map_add]
  | smul r u _ hu => rw [map_smul, hu, Finset.smul_sum]; simp only [map_smul]

include hdeg hτ0 hbd hbd_old in
/-- **A relative cycle vanishing on the old part is null-homotopic**, by a homotopy linear for the
old part. -/
theorem exists_nullHomotopy {δ : P →ₗ[R] Y.M} (hτdeg : ∀ k b a, τ k b a ∈ gradeBy R D.degree 0)
    (hδ : IsRelCycle cls δ) (h0 : ∀ x ∈ countSpan R cls 0, δ x = 0) :
    ∃ H : P →ₗ[R] Y.M, (∀ x c, c ∈ countSpan R cls 0 → H (x * c) = op c • H x) ∧
      (∀ m x, x ∈ gradeBy R D.degree m → H x ∈ Y.grading (m - 1)) ∧
      ∀ x, δ x = Y.d (H x) + H (d x) := by
  have hsum := fun {K : ℕ} {x : P} (hx : x ∈ countSpan R cls K) ↦
    totalHom_eq_sum cls hdeg τ hbd hτ0 hbd_old hτdeg hδ h0 hx
  have hseq := isRelCycle_stepSeq cls hdeg τ hbd hτ0 hbd_old hδ
  refine ⟨totalHom cls δ, fun x c hc ↦ ?_, fun m x hx ↦ ?_, fun x ↦ ?_⟩
  · have key : totalHom cls δ ∘ₗ LinearMap.mulRight R c = actL Y c ∘ₗ totalHom cls δ := by
      refine (pathAlgebraBasis R (Fin n)).ext fun x ↦ ?_
      obtain ⟨a, b, p⟩ := x
      simp only [coe_pathAlgebraBasis, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.mulRight_apply, actL_apply]
      have hp := ofPath_mem_countSpan (R := R) cls p le_rfl
      rw [hsum hp, hsum (mul_mem_countSpan (m' := 0) cls hp hc), Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ step_mul_old cls _ _ hc
    exact LinearMap.congr_fun key x
  · rw [gradeBy_eq_span_range] at hx
    induction hx using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨⟨a, b, p⟩, hp⟩, rfl⟩ := hw
      dsimp only
      rw [totalHom, liftLinear_ofPath, totalOnPath]
      exact Submodule.sum_mem _ fun k _ ↦ step_mem cls hdeg _ (hseq k).mem
        (ofPath_mem_gradeBy_of_addWeight hp)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
    | smul r u _ hu => rw [map_smul]; exact Submodule.smul_mem _ r hu
  · have key : δ = Y.d ∘ₗ totalHom cls δ +
        totalHom cls δ ∘ₗ liftDerivation R D.degree D.boundary := by
      refine (pathAlgebraBasis R (Fin n)).ext fun x ↦ ?_
      obtain ⟨a, b, p⟩ := x
      simp only [coe_pathAlgebraBasis, LinearMap.add_apply, LinearMap.coe_comp,
        Function.comp_apply]
      have hp := ofPath_mem_countSpan (R := R) cls p le_rfl
      rw [hsum hp, hsum (d_mem_countSpan' cls τ hbd hτ0 hbd_old hp), map_sum,
        ← Finset.sum_add_distrib]
      have hstep : ∀ k, Y.d (step cls (stepSeq cls δ k) (ofPath ⟨a, b, p⟩)) +
          step cls (stepSeq cls δ k) (d (ofPath ⟨a, b, p⟩)) =
          stepSeq cls δ k (ofPath ⟨a, b, p⟩) - stepSeq cls δ (k + 1) (ofPath ⟨a, b, p⟩) := by
        intro k
        rw [stepSeq, LinearMap.sub_apply, sub_sub_cancel, stepComm_apply]
      simp only [hstep]
      rw [Finset.sum_range_sub', stepSeq_eq_zero cls hdeg τ hbd hτ0 hbd_old hτdeg hδ h0 _ _
        (countSpan_mono cls (Nat.le_succ _) hp), sub_zero]
      rfl
    exact LinearMap.congr_fun key x



end IntegralARC.Kernel.Mat
