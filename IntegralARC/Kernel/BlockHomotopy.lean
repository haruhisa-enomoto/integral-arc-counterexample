module

public import IntegralARC.Kernel.BlockPaths

/-! # Maps out of a block algebra vanishing on the old part are null-homotopic

Let `S` be a path DG algebra whose arrows are old arrows or the letters `y′, h, κ, t` of inverse
blocks for closed degree-zero old elements `σₖ`. Let `Y` be a DG `S`-module and `δ : S → Y` a
chain map, linear for the old subalgebra on the right, vanishing on the old subalgebra. Then `δ`
is null-homotopic by an old-linear homotopy.

The homotopy is built in steps along the number of block letters. On a path `u′·g·b` with first
block letter `g`, old tail `b` and `δ` vanishing on paths with fewer block letters, the step is

    u′·y′ ↦ ±(δ(u′h)·y′ − δ(u′y′)·κ),      u′·h ↦ ±(−δ(u′y′)·t + δ(u′h)·h),
    u′·κ ↦ ±(−δ(u′t)·y′ + δ(u′κ)·κ),       u′·t ↦ ±(δ(u′κ)·t − δ(u′t)·h),

with sign `(−1)^{|u′|}`. It removes the paths with one more block letter.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift

section Filtration

variable {R : Type} [CommRing R] {n : ℕ} [Quiver.{0} (Fin n)] {H₀ H₁ : Fin n → Fin n → Type}
  (cls : ∀ {i j : Fin n}, (i ⟶ j) ≃ (H₀ i j ⊕ H₁ i j))

variable (R) in
/-- The span of the paths with at most `m` new letters. -/
def countSpan (m : ℕ) : Submodule R (pathAlgebra R (Fin n)) :=
  Submodule.span R ((fun x : Quiver.TotalPath (Fin n) ↦ (ofPath x : pathAlgebra R (Fin n))) ''
    {x | newCount cls x.2.2 ≤ m})

theorem ofPath_mem_countSpan {m : ℕ} {a b : Fin n} (p : Quiver.Path a b)
    (h : newCount cls p ≤ m) : (ofPath ⟨a, b, p⟩ : pathAlgebra R (Fin n)) ∈ countSpan R cls m :=
  Submodule.subset_span ⟨⟨a, b, p⟩, h, rfl⟩

theorem countSpan_mono {m m' : ℕ} (h : m ≤ m') : countSpan R cls m ≤ countSpan R cls m' :=
  Submodule.span_mono (Set.image_mono fun _ hx ↦ le_trans hx h)

theorem ofPath_mul_ofPath_mem_countSpan {m m' : ℕ} {a b c d : Fin n} (p : Quiver.Path a b)
    (q : Quiver.Path c d) (hp : newCount cls p ≤ m) (hq : newCount cls q ≤ m') :
    (ofPath ⟨a, b, p⟩ * ofPath ⟨c, d, q⟩ : pathAlgebra R (Fin n)) ∈ countSpan R cls (m + m') := by
  by_cases h : d = a
  · subst h
    rw [ofPath_mul_ofPath_of_comp]
    exact ofPath_mem_countSpan cls _ (by rw [newCount_comp]; omega)
  · rw [ofPath_mul_ofPath_of_not_composable (by simpa using h)]
    exact Submodule.zero_mem _

theorem mul_mem_countSpan {m m' : ℕ} {x y : pathAlgebra R (Fin n)} (hx : x ∈ countSpan R cls m)
    (hy : y ∈ countSpan R cls m') : x * y ∈ countSpan R cls (m + m') := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨a, b, p⟩, hp, rfl⟩ := hu
    induction hy using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨c, d, q⟩, hq, rfl⟩ := hv
      exact ofPath_mul_ofPath_mem_countSpan cls p q hp hq
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add v w _ _ hv hw => rw [mul_add]; exact Submodule.add_mem _ hv hw
    | smul r v _ hv => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hv
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add u w _ _ hu hw => rw [add_mul]; exact Submodule.add_mem _ hu hw
  | smul r u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

/-- The number of new letters in a single arrow. -/
def arrowCount {i j : Fin n} (e : i ⟶ j) : ℕ := (cls e).elim (fun _ ↦ 0) (fun _ ↦ 1)

theorem newCount_cons {a b c : Fin n} (p : Quiver.Path a b) (e : b ⟶ c) :
    newCount cls (p.cons e) = newCount cls p + arrowCount cls e := by
  simp only [newCount, arrowCount]
  rcases cls e with _ | _ <;> rfl

theorem ofArrow_mem_countSpan {i j : Fin n} (e : i ⟶ j) :
    (ofArrow e : pathAlgebra R (Fin n)) ∈ countSpan R cls (arrowCount cls e) := by
  rw [ofArrow_eq_ofPath]
  refine ofPath_mem_countSpan cls _ ?_
  rw [show e.toPath = Quiver.Path.nil.cons e from rfl, newCount_cons, newCount_nil, zero_add]

variable (D : QuiverDGData R (n := n))
  (hbd : ∀ {i j : Fin n} (e : i ⟶ j), D.boundary e ∈ countSpan R cls (arrowCount cls e))

include hbd in
theorem d_ofPath_mem_countSpan {a b : Fin n} (p : Quiver.Path a b) :
    liftDerivation R D.degree D.boundary (ofPath ⟨a, b, p⟩) ∈ countSpan R cls (newCount cls p) := by
  induction p with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath, liftDerivation_vertexIdempotent]
    exact Submodule.zero_mem _
  | @cons b c p e ih =>
    rw [← ofArrow_mul_ofPath, liftDerivation_mul R D.degree D.boundary D.boundary_left
      D.boundary_right (ofArrow_mem_gradeBy D.degree e),
      liftDerivation_ofArrow R D.degree D.boundary D.boundary_right, newCount_cons, add_comm]
    refine Submodule.add_mem _ (mul_mem_countSpan cls (hbd e)
      (ofPath_mem_countSpan cls p le_rfl)) ?_
    rw [Units.smul_def]
    exact zsmul_mem (mul_mem_countSpan cls (ofArrow_mem_countSpan cls e) ih) _

include hbd in
theorem d_mem_countSpan {m : ℕ} {x : pathAlgebra R (Fin n)} (hx : x ∈ countSpan R cls m) :
    liftDerivation R D.degree D.boundary x ∈ countSpan R cls m := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨a, b, p⟩, hp, rfl⟩ := hu
    exact countSpan_mono cls hp (d_ofPath_mem_countSpan cls D hbd p)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
  | smul r u _ hu => rw [map_smul]; exact Submodule.smul_mem _ r hu

end Filtration

section Blocks

open MulOpposite

variable {R : Type} [CommRing R] {n : ℕ} [Quiver.{0} (Fin n)] {ι : Type} {src tgt : ι → Fin n}
  {H₀ : Fin n → Fin n → Type}
  (cls : ∀ {i j : Fin n}, (i ⟶ j) ≃ (H₀ i j ⊕ BlockArrow src tgt i j))

local notation "P" => pathAlgebra R (Fin n)
local notation "e" => vertexIdempotent R

variable (R) in
/-- The block letter of kind `b` in block `k`. -/
def gen (k : ι) (b : BlockKind) : P :=
  ofArrow (cls.symm (.inr ⟨k, b, rfl, rfl⟩) : blockSrc src tgt k b ⟶ blockTgt src tgt k b)

theorem ofArrow_cls_inr {i j : Fin n} (g : BlockArrow src tgt i j) :
    (ofArrow (cls.symm (.inr g)) : P) = gen R cls g.k g.b := by
  obtain ⟨k, b, rfl, rfl⟩ := g; rfl

theorem gen_mul_e (k : ι) (b : BlockKind) :
    gen R cls k b * e (blockSrc src tgt k b) = gen R cls k b :=
  ofArrow_mul_vertexIdempotent_self _

section units

variable (k : ι)

theorem gen_inv_mul_e : gen R cls k .inv * e (tgt k) = gen R cls k .inv := gen_mul_e cls k _
theorem gen_left_mul_e : gen R cls k .left * e (src k) = gen R cls k .left := gen_mul_e cls k _
theorem gen_right_mul_e : gen R cls k .right * e (tgt k) = gen R cls k .right := gen_mul_e cls k _
theorem gen_top_mul_e : gen R cls k .top * e (src k) = gen R cls k .top := gen_mul_e cls k _
theorem e_mul_gen_inv : e (src k) * gen R cls k .inv = gen R cls k .inv :=
  vertexIdempotent_mul_ofArrow_self _
theorem e_mul_gen_left : e (src k) * gen R cls k .left = gen R cls k .left :=
  vertexIdempotent_mul_ofArrow_self _
theorem e_mul_gen_right : e (tgt k) * gen R cls k .right = gen R cls k .right :=
  vertexIdempotent_mul_ofArrow_self _
theorem e_mul_gen_top : e (tgt k) * gen R cls k .top = gen R cls k .top :=
  vertexIdempotent_mul_ofArrow_self _

end units

theorem e_mul_gen (k : ι) (b : BlockKind) :
    e (blockTgt src tgt k b) * gen R cls k b = gen R cls k b :=
  vertexIdempotent_mul_ofArrow_self _

theorem ofPath_mul_gen_of_ne {a b : Fin n} (q : Quiver.Path a b) (k : ι) (c : BlockKind)
    (h : a ≠ blockTgt src tgt k c) : (ofPath ⟨a, b, q⟩ * gen R cls k c : P) = 0 := by
  rw [gen, ofArrow_eq_ofPath]
  exact ofPath_mul_ofPath_of_not_composable (Ne.symm h)

theorem gen_mem_countSpan (k : ι) (b : BlockKind) : gen R cls k b ∈ countSpan R cls 1 := by
  refine countSpan_mono cls (le_of_eq ?_) (ofArrow_mem_countSpan cls _)
  rw [arrowCount, Equiv.apply_symm_apply]; rfl

theorem e_mem_countSpan (v : Fin n) : e v ∈ countSpan R cls 0 := by
  rw [vertexIdempotent_eq_ofPath]
  exact ofPath_mem_countSpan (R := R) cls (Quiver.Path.nil : Quiver.Path v v) (by rw [newCount_nil])

variable {D : QuiverDGData R (n := n)} {Y : DifferentialGradedModule D.algebra}


/-- The right action on a differential graded module over a path algebra, seen from the path
algebra itself; instance search does not see through `D.algebra.A`. -/
@[reducible] def dgModuleP (Y : DifferentialGradedModule D.algebra) :
    Module (MulOpposite (pathAlgebra R (Fin n))) Y.M := Y.rmodule

attribute [local instance] dgModuleP

theorem dgTowerP (Y : DifferentialGradedModule D.algebra) :
    IsScalarTower R (MulOpposite (pathAlgebra R (Fin n))) Y.M := Y.isScalarTower

attribute [local instance] dgTowerP

theorem op_smul_rsmul (a : P) (r : R) (y : Y.M) : op a • (r • y) = r • (op a • y) := by
  rw [← smul_one_smul (MulOpposite P) r y, ← smul_one_smul (MulOpposite P) r (op a • y),
    smul_smul, smul_smul]
  congr 1
  apply MulOpposite.unop_injective
  simp only [unop_op, MulOpposite.unop_smul, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

theorem op_smul_mem {m j : ℤ} {a : P} {y : Y.M} (ha : a ∈ gradeBy R D.degree j)
    (hy : y ∈ Y.grading m) : op a • y ∈ Y.grading (m + j) := Y.smul_mem m j y a hy ha

theorem d_op_smul {m j : ℤ} {a : P} (ha : a ∈ gradeBy R D.degree j) {y : Y.M}
    (hy : y ∈ Y.grading m) :
    Y.d (op a • y) = op a • Y.d y +
      (m.negOnePow : ℤ) • (op (liftDerivation R D.degree D.boundary a) • y) :=
  Y.leibniz m j y a hy ha

variable (Y) in
/-- The right action of `a` on a differential graded module, as an `R`-linear map. -/
def actL (a : P) : Y.M →ₗ[R] Y.M where
  toFun y := op a • y
  map_add' := smul_add _
  map_smul' r y := op_smul_rsmul a r y

@[simp] theorem actL_apply (a : P) (y : Y.M) : actL Y a y = op a • y := rfl

/-- `x ↦ (δ (x c)) a`. -/
def term (δ : P →ₗ[R] Y.M) (a c : P) : P →ₗ[R] Y.M :=
  actL Y a ∘ₗ δ ∘ₗ LinearMap.mulRight R c

@[simp] theorem term_apply (δ : P →ₗ[R] Y.M) (a c x : P) : term δ a c x = op a • δ (x * c) :=
  rfl

/-- The bracket of the homotopy step at a block letter, as a function of the part of the path
after the letter. -/
def blockBracket (δ : P →ₗ[R] Y.M) (k : ι) : BlockKind → P →ₗ[R] Y.M
  | .inv => term δ (gen R cls k .inv) (gen R cls k .left) -
      term δ (gen R cls k .right) (gen R cls k .inv)
  | .left => term δ (gen R cls k .left) (gen R cls k .left) -
      term δ (gen R cls k .top) (gen R cls k .inv)
  | .right => term δ (gen R cls k .right) (gen R cls k .right) -
      term δ (gen R cls k .inv) (gen R cls k .top)
  | .top => term δ (gen R cls k .top) (gen R cls k .right) -
      term δ (gen R cls k .left) (gen R cls k .top)

theorem e_act_blockBracket (δ : P →ₗ[R] Y.M) (k : ι) (b : BlockKind) (x : P) :
    op (e (blockSrc src tgt k b)) • blockBracket cls δ k b x = blockBracket cls δ k b x := by
  cases b <;>
  · simp only [blockBracket, LinearMap.sub_apply, term_apply, smul_sub, smul_smul, ← op_mul]
    simp only [blockSrc, gen_inv_mul_e, gen_left_mul_e, gen_right_mul_e, gen_top_mul_e]

theorem blockBracket_ofPath_of_ne (δ : P →ₗ[R] Y.M) {a b : Fin n} (q : Quiver.Path a b) (k : ι)
    (c : BlockKind) (h : a ≠ blockTgt src tgt k c) :
    blockBracket cls δ k c (ofPath ⟨a, b, q⟩) = 0 := by
  cases c
  · simp only [blockBracket, LinearMap.sub_apply, term_apply]
    rw [ofPath_mul_gen_of_ne cls q k .left h, ofPath_mul_gen_of_ne cls q k .inv h]
    simp only [map_zero, smul_zero, sub_zero]
  · simp only [blockBracket, LinearMap.sub_apply, term_apply]
    rw [ofPath_mul_gen_of_ne cls q k .left h, ofPath_mul_gen_of_ne cls q k .inv h]
    simp only [map_zero, smul_zero, sub_zero]
  · simp only [blockBracket, LinearMap.sub_apply, term_apply]
    rw [ofPath_mul_gen_of_ne cls q k .right h, ofPath_mul_gen_of_ne cls q k .top h]
    simp only [map_zero, smul_zero, sub_zero]
  · simp only [blockBracket, LinearMap.sub_apply, term_apply]
    rw [ofPath_mul_gen_of_ne cls q k .right h, ofPath_mul_gen_of_ne cls q k .top h]
    simp only [map_zero, smul_zero, sub_zero]

/-- The value of the homotopy step on a path `post · g · pre` with first block letter `g`. -/
def stepOnPath (δ : P →ₗ[R] Y.M) (x : Quiver.TotalPath (Fin n)) : Y.M :=
  match splitPath cls x.2.2 with
  | .inl _ => 0
  | .inr fb => op (ofPath ⟨_, _, liftOld cls fb.pre⟩ : P) •
      (((fb.post.addWeight D.degree).negOnePow : ℤ) •
        blockBracket cls δ fb.g.k fb.g.b (ofPath ⟨_, _, fb.post⟩))

/-- The homotopy step. -/
def step (δ : P →ₗ[R] Y.M) : P →ₗ[R] Y.M := liftLinear R (stepOnPath cls δ)

theorem step_ofPath_of_inl (δ : P →ₗ[R] Y.M) {a b : Fin n} {p : Quiver.Path a b} {q}
    (h : splitPath cls p = .inl q) : step cls δ (ofPath ⟨a, b, p⟩) = 0 := by
  rw [step, liftLinear_ofPath, stepOnPath]
  simp only [h]

theorem step_ofPath_of_inr (δ : P →ₗ[R] Y.M) {a b : Fin n} {p : Quiver.Path a b} {fb}
    (h : splitPath cls p = .inr fb) : step cls δ (ofPath ⟨a, b, p⟩) =
      op (ofPath ⟨_, _, liftOld cls fb.pre⟩ : P) •
        (((fb.post.addWeight D.degree).negOnePow : ℤ) •
          blockBracket cls δ fb.g.k fb.g.b (ofPath ⟨_, _, fb.post⟩)) := by
  rw [step, liftLinear_ofPath, stepOnPath]
  simp only [h]

theorem e_smul_step_ofPath (δ : P →ₗ[R] Y.M) {a b : Fin n} (p : Quiver.Path a b) :
    op (e a) • step cls δ (ofPath ⟨a, b, p⟩) = step cls δ (ofPath ⟨a, b, p⟩) := by
  rcases h : splitPath cls p with q | fb
  · rw [step_ofPath_of_inl cls δ h, smul_zero]
  · rw [step_ofPath_of_inr cls δ h, smul_smul, ← op_mul, ofPath_mul_vertexIdempotent]

theorem step_ofPath_mul_gen (δ : P →ₗ[R] Y.M) {a b : Fin n} (q : Quiver.Path a b) (k : ι)
    (c : BlockKind) :
    step cls δ (ofPath ⟨a, b, q⟩ * gen R cls k c) =
      ((q.addWeight D.degree).negOnePow : ℤ) • blockBracket cls δ k c (ofPath ⟨a, b, q⟩) := by
  by_cases h : a = blockTgt src tgt k c
  · subst h
    have hs := splitPath_assemble_inr cls
      (@Quiver.Path.nil (Fin n) (oldQuiver H₀) (blockSrc src tgt k c)) ⟨k, c, rfl, rfl⟩ q
    rw [liftOld_nil, Quiver.Path.nil_comp, newArrow] at hs
    rw [gen, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]
    rw [step_ofPath_of_inr cls δ hs]
    dsimp only
    rw [liftOld_nil, ← vertexIdempotent_eq_ofPath, smul_comm, e_act_blockBracket]
  · rw [ofPath_mul_gen_of_ne cls q k c h, map_zero, blockBracket_ofPath_of_ne cls δ q k c h,
      smul_zero]

theorem step_mul_gen (δ : P →ₗ[R] Y.M) {j : ℤ} {x : P} (hx : x ∈ gradeBy R D.degree j) (k : ι)
    (c : BlockKind) :
    step cls δ (x * gen R cls k c) = (j.negOnePow : ℤ) • blockBracket cls δ k c x := by
  rw [gradeBy_eq_span_range] at hx
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨⟨a, b, q⟩, hq⟩, rfl⟩ := hu
    rw [step_ofPath_mul_gen, show q.addWeight D.degree = j from hq]
  | zero => rw [zero_mul, map_zero, map_zero, smul_zero]
  | add u w _ _ hu hw => rw [add_mul, map_add, hu, hw, map_add, smul_add]
  | smul r u _ hu => rw [smul_mul_assoc, map_smul, hu, map_smul, smul_comm]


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

theorem blockBracket_eq_zero (δ : P →ₗ[R] Y.M) (k : ι) (b : BlockKind) {x : P}
    (h : ∀ c, δ (x * gen R cls k c) = 0) : blockBracket cls δ k b x = 0 := by
  cases b <;> simp only [blockBracket, LinearMap.sub_apply, term_apply, h, smul_zero, sub_zero]

theorem step_eq_zero (δ : P →ₗ[R] Y.M) {m : ℕ} (hδ : ∀ x ∈ countSpan R cls m, δ x = 0) {x : P}
    (hx : x ∈ countSpan R cls m) : step cls δ x = 0 := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨a, b, p⟩, hp, rfl⟩ := hu
    rcases h : splitPath cls p with p' | fb
    · exact step_ofPath_of_inl cls δ h
    · rw [step_ofPath_of_inr cls δ h, blockBracket_eq_zero, smul_zero, smul_zero]
      intro c
      refine hδ _ (countSpan_mono cls ?_ (mul_mem_countSpan cls
        (ofPath_mem_countSpan cls fb.post le_rfl) (gen_mem_countSpan cls _ c)))
      have := newCount_post_lt cls h
      change newCount cls p ≤ m at hp
      omega
  | zero => rw [map_zero]
  | add u w _ _ hu hw => rw [map_add, hu, hw, add_zero]
  | smul r u _ hu => rw [map_smul, hu, smul_zero]

variable (hdeg : ∀ {i j : Fin n} (g : BlockArrow src tgt i j),
  D.degree (cls.symm (.inr g)) = blockDegree g.b)

include hdeg in
theorem gen_mem_gradeBy (k : ι) (b : BlockKind) :
    gen R cls k b ∈ gradeBy R D.degree (blockDegree b) := by
  rw [← hdeg ⟨k, b, rfl, rfl⟩]
  exact ofArrow_mem_gradeBy _ _

theorem mul_mem_gradeBy {x y : P} {i j l : ℤ} (hx : x ∈ gradeBy R D.degree i)
    (hy : y ∈ gradeBy R D.degree j) (h : i + j = l) : x * y ∈ gradeBy R D.degree l := by
  subst h
  exact gradeBy_mul_gradeBy_le (k := R) (wt := D.degree) i j (Submodule.mul_mem_mul hx hy)

include hdeg in
theorem blockBracket_mem (δ : P →ₗ[R] Y.M)
    (hδ : ∀ m x, x ∈ gradeBy R D.degree m → δ x ∈ Y.grading m) (k : ι) (b : BlockKind)
    {j : ℤ} {x : P} (hx : x ∈ gradeBy R D.degree j) :
    blockBracket cls δ k b x ∈ Y.grading (j + blockDegree b - 1) := by
  have hterm : ∀ c c' : BlockKind, j + blockDegree c + blockDegree c' = j + blockDegree b - 1 →
      term δ (gen R cls k c') (gen R cls k c) x ∈ Y.grading (j + blockDegree b - 1) := by
    intro c c' hcc
    rw [term_apply, ← hcc]
    exact op_smul_mem (gen_mem_gradeBy cls hdeg k c')
      (hδ _ _ (mul_mem_gradeBy hx (gen_mem_gradeBy cls hdeg k c) rfl))
  cases b <;>
  · simp only [blockBracket, LinearMap.sub_apply]
    exact Submodule.sub_mem _ (hterm _ _ (by simp only [blockDegree]; ring))
      (hterm _ _ (by simp only [blockDegree]; ring))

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
          (blockDegree fb.g.b + fb.post.addWeight D.degree) := by
        rw [← assemble_splitPath cls p, h, assemble, Quiver.Path.addWeight_comp,
          Quiver.Path.addWeight_comp, newArrow, Quiver.Hom.toPath, Quiver.Path.addWeight_cons,
          Quiver.Path.addWeight_nil, zero_add, hdeg]
      have hb := blockBracket_mem cls hdeg δ hδ fb.g.k fb.g.b
        (ofPath_mem_gradeBy D.degree ⟨_, _, fb.post⟩)
      refine Y.mem_grading_congr ?_ (op_smul_mem (ofPath_mem_gradeBy D.degree ⟨_, _, _⟩)
        (Submodule.smul_of_tower_mem _ _ hb))
      dsimp only at hw ⊢
      omega
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
  | smul r u _ hu => rw [map_smul]; exact Submodule.smul_mem _ r hu


local notation "d" => liftDerivation R D.degree D.boundary

theorem d_mul {j : ℤ} {x : P} (hx : x ∈ gradeBy R D.degree j) (y : P) :
    d (x * y) = d x * y + (j.negOnePow : ℤ) • (x * d y) := by
  rw [(isDGAlgebra_liftDerivation R D.degree D.boundary D.boundary_left D.boundary_right
    D.boundary_degree D.boundary_closed).leibniz hx y, Units.smul_def]

theorem d_mem {j : ℤ} {x : P} (hx : x ∈ gradeBy R D.degree j) : d x ∈ gradeBy R D.degree (j + 1) :=
  (isDGAlgebra_liftDerivation R D.degree D.boundary D.boundary_left D.boundary_right
    D.boundary_degree D.boundary_closed).map_mem hx

theorem d_term (δ : P →ₗ[R] Y.M) (hδgr : ∀ m x, x ∈ gradeBy R D.degree m → δ x ∈ Y.grading m)
    (hδd : ∀ x, δ (d x) = Y.d (δ x)) {j α γ : ℤ} {u a c : P} (hu : u ∈ gradeBy R D.degree j)
    (ha : a ∈ gradeBy R D.degree α) (hc : c ∈ gradeBy R D.degree γ) :
    Y.d (term δ a c u) = term δ a c (d u) + (j.negOnePow : ℤ) • term δ a (d c) u +
      ((j + γ).negOnePow : ℤ) • term δ (d a) c u := by
  simp only [term_apply]
  rw [d_op_smul ha (hδgr _ _ (mul_mem_gradeBy hu hc rfl)), ← hδd, d_mul hu, map_add, map_zsmul,
    smul_add, smul_comm (op a) (j.negOnePow : ℤ)]

/-- The boundaries of the block letters. -/
def blockBd (τ : ι → pathAlgebra R (Fin n)) (k : ι) : BlockKind → P
  | .inv => 0
  | .left => gen R cls k .inv * τ k - e (src k)
  | .right => τ k * gen R cls k .inv - e (tgt k)
  | .top => τ k * gen R cls k .left - gen R cls k .right * τ k

variable (τ : ι → pathAlgebra R (Fin n))
  (hbd : ∀ {i j : Fin n} (g : BlockArrow src tgt i j),
    D.boundary (cls.symm (.inr g)) = blockBd cls τ g.k g.b)

include hbd in
theorem d_gen (k : ι) (b : BlockKind) : d (gen R cls k b) = blockBd cls τ k b := by
  rw [gen, liftDerivation_ofArrow _ _ _ D.boundary_right, hbd]

theorem op_smul_zsmul (a : P) (z : ℤ) (y : Y.M) : op a • (z • y) = z • (op a • y) :=
  smul_comm _ _ _

theorem negOnePow_add_neg_one (j : ℤ) : ((j + -1).negOnePow : ℤ) = -(j.negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one, mul_neg, mul_one, Units.val_neg]

theorem negOnePow_add_neg_two (j : ℤ) : ((j + -2).negOnePow : ℤ) = (j.negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_even _ even_two, mul_one]

theorem negOnePow_add_one (j : ℤ) : ((j + 1).negOnePow : ℤ) = -(j.negOnePow : ℤ) := by
  rw [Int.negOnePow_succ, Units.val_neg]

theorem negOnePow_sq (j : ℤ) : (j.negOnePow : ℤ) * (j.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul, Units.val_one]

theorem negOnePow_cases (j : ℤ) : (j.negOnePow : ℤ) = 1 ∨ (j.negOnePow : ℤ) = -1 := by
  rcases Int.units_eq_one_or j.negOnePow with h | h <;> simp [h]

include hbd hdeg in
theorem key_inv (δ : P →ₗ[R] Y.M) (hτ0 : ∀ k, τ k ∈ countSpan R cls 0)
    (hδB : ∀ x c, c ∈ countSpan R cls 0 → δ (x * c) = op c • δ x)
    (hδgr : ∀ m x, x ∈ gradeBy R D.degree m → δ x ∈ Y.grading m)
    (hδd : ∀ x, δ (d x) = Y.d (δ x)) {j : ℤ} {u : P} (hu : u ∈ gradeBy R D.degree j)
    (hu0 : δ u = 0) (k : ι) :
    δ (u * gen R cls k .inv) =
      Y.d (step cls δ (u * gen R cls k .inv)) + step cls δ (d (u * gen R cls k .inv)) := by
  have hg := fun b ↦ gen_mem_gradeBy cls hdeg k b
  rw [step_mul_gen cls δ hu, map_zsmul, d_mul hu, d_gen cls τ hbd, map_add, map_zsmul,
    step_mul_gen cls δ (d_mem hu)]
  simp only [blockBd, mul_zero, smul_zero, map_zero, add_zero, blockBracket, LinearMap.sub_apply,
    map_sub]
  rw [d_term δ hδgr hδd hu (hg _) (hg _), d_term δ hδgr hδd hu (hg _) (hg _)]
  simp only [d_gen cls τ hbd, blockBd, term_apply, mul_sub, map_sub, smul_sub, sub_smul, op_sub,
    mul_zero, map_zero, smul_zero, op_zero, zero_smul, add_zero]
  have he : op (e (tgt k)) • δ (u * gen R cls k .inv) = δ (u * gen R cls k .inv) := by
    rw [← hδB _ _ (e_mem_countSpan cls _), mul_assoc, gen_inv_mul_e]
  rw [← mul_assoc, hδB _ _ (hτ0 k), hδB u _ (e_mem_countSpan cls _), hu0, smul_zero, he,
    smul_smul (op _) (op _), ← op_mul]
  simp only [blockDegree, add_zero, Int.negOnePow_succ, Units.val_neg]
  rcases negOnePow_cases j with h | h <;>
  · simp only [h, one_smul, neg_smul, neg_neg, smul_zero, sub_zero]
    abel


include hbd hdeg in
theorem key_left (δ : P →ₗ[R] Y.M) (hτ0 : ∀ k, τ k ∈ countSpan R cls 0)
    (hδB : ∀ x c, c ∈ countSpan R cls 0 → δ (x * c) = op c • δ x)
    (hδgr : ∀ m x, x ∈ gradeBy R D.degree m → δ x ∈ Y.grading m)
    (hδd : ∀ x, δ (d x) = Y.d (δ x)) {j : ℤ} {u : P} (hu : u ∈ gradeBy R D.degree j)
    (hu0 : δ u = 0) (hus : step cls δ u = 0) (k : ι) :
    δ (u * gen R cls k .left) =
      Y.d (step cls δ (u * gen R cls k .left)) + step cls δ (d (u * gen R cls k .left)) := by
  have hg := fun b ↦ gen_mem_gradeBy cls hdeg k b
  rw [step_mul_gen cls δ hu, map_zsmul, d_mul hu, d_gen cls τ hbd, map_add, map_zsmul,
    step_mul_gen cls δ (d_mem hu)]
  simp only [blockBd, blockBracket, LinearMap.sub_apply, map_sub, mul_sub]
  rw [d_term δ hδgr hδd hu (hg _) (hg _), d_term δ hδgr hδd hu (hg _) (hg _), ← mul_assoc u,
    step_mul_old cls δ _ (hτ0 k), step_mul_old cls δ _ (e_mem_countSpan cls _), hus,
    step_mul_gen cls δ hu]
  simp only [d_gen cls τ hbd, blockBd, blockBracket, term_apply, mul_sub, map_sub, smul_sub,
    sub_smul, op_sub, mul_zero, map_zero, smul_zero, add_zero, LinearMap.sub_apply]
  have he : op (e (src k)) • δ (u * gen R cls k .left) = δ (u * gen R cls k .left) := by
    rw [← hδB _ _ (e_mem_countSpan cls _), mul_assoc, gen_left_mul_e]
  rw [← mul_assoc u, hδB _ _ (hτ0 k), hδB u _ (e_mem_countSpan cls _), hu0, smul_zero, he]
  simp only [op_smul_zsmul, smul_smul, ← op_mul, blockDegree, negOnePow_add_neg_one, add_zero,
    negOnePow_add_one]
  rcases negOnePow_cases j with h | h <;>
  · simp only [h, one_smul, neg_smul, neg_neg, smul_zero, sub_zero, mul_one, mul_neg]
    abel


include hbd hdeg in
theorem key_right (δ : P →ₗ[R] Y.M) (hτ0 : ∀ k, τ k ∈ countSpan R cls 0)
    (hτdeg : ∀ k, τ k ∈ gradeBy R D.degree 0)
    (hδB : ∀ x c, c ∈ countSpan R cls 0 → δ (x * c) = op c • δ x)
    (hδgr : ∀ m x, x ∈ gradeBy R D.degree m → δ x ∈ Y.grading m)
    (hδd : ∀ x, δ (d x) = Y.d (δ x)) {j : ℤ} {u : P} (hu : u ∈ gradeBy R D.degree j)
    (hu0 : δ u = 0) (hus : step cls δ u = 0) (k : ι) :
    δ (u * gen R cls k .right) =
      Y.d (step cls δ (u * gen R cls k .right)) + step cls δ (d (u * gen R cls k .right)) := by
  have hg := fun b ↦ gen_mem_gradeBy cls hdeg k b
  have huτ : u * τ k ∈ gradeBy R D.degree j := mul_mem_gradeBy hu (hτdeg k) (add_zero j)
  rw [step_mul_gen cls δ hu, map_zsmul, d_mul hu, d_gen cls τ hbd, map_add, map_zsmul,
    step_mul_gen cls δ (d_mem hu)]
  simp only [blockBd, blockBracket, LinearMap.sub_apply, map_sub, mul_sub]
  rw [d_term δ hδgr hδd hu (hg _) (hg _), d_term δ hδgr hδd hu (hg _) (hg _), ← mul_assoc u (τ k),
    step_mul_gen cls δ huτ, step_mul_old cls δ _ (e_mem_countSpan cls _), hus]
  simp only [d_gen cls τ hbd, blockBd, blockBracket, term_apply, mul_sub, map_sub, smul_sub,
    sub_smul, op_sub, smul_zero, LinearMap.sub_apply]
  have he : op (e (tgt k)) • δ (u * gen R cls k .right) = δ (u * gen R cls k .right) := by
    rw [← hδB _ _ (e_mem_countSpan cls _), mul_assoc, gen_right_mul_e]
  have e1 : δ (u * (gen R cls k .right * τ k)) = op (τ k) • δ (u * gen R cls k .right) := by
    rw [← mul_assoc, hδB _ _ (hτ0 k)]
  rw [e1, hδB u _ (e_mem_countSpan cls _), hu0, smul_zero, he]
  simp only [smul_smul, ← op_mul, mul_assoc, blockDegree, negOnePow_add_neg_one,
    negOnePow_add_neg_two, negOnePow_add_one]
  rcases negOnePow_cases j with h | h <;>
  · simp only [h, one_smul, neg_smul, neg_neg, smul_zero, sub_zero, mul_one, mul_neg, op_zero,
      zero_smul, add_zero]
    abel

include hbd hdeg in
theorem key_top (δ : P →ₗ[R] Y.M) (hτ0 : ∀ k, τ k ∈ countSpan R cls 0)
    (hτdeg : ∀ k, τ k ∈ gradeBy R D.degree 0)
    (hδB : ∀ x c, c ∈ countSpan R cls 0 → δ (x * c) = op c • δ x)
    (hδgr : ∀ m x, x ∈ gradeBy R D.degree m → δ x ∈ Y.grading m)
    (hδd : ∀ x, δ (d x) = Y.d (δ x)) {j : ℤ} {u : P} (hu : u ∈ gradeBy R D.degree j)
    (hu0 : δ u = 0) (k : ι) :
    δ (u * gen R cls k .top) =
      Y.d (step cls δ (u * gen R cls k .top)) + step cls δ (d (u * gen R cls k .top)) := by
  have hg := fun b ↦ gen_mem_gradeBy cls hdeg k b
  have huτ : u * τ k ∈ gradeBy R D.degree j := mul_mem_gradeBy hu (hτdeg k) (add_zero j)
  rw [step_mul_gen cls δ hu, map_zsmul, d_mul hu, d_gen cls τ hbd, map_add, map_zsmul,
    step_mul_gen cls δ (d_mem hu)]
  simp only [blockBd, blockBracket, LinearMap.sub_apply, map_sub, mul_sub]
  rw [d_term δ hδgr hδd hu (hg _) (hg _), d_term δ hδgr hδd hu (hg _) (hg _), ← mul_assoc u (τ k),
    step_mul_gen cls δ huτ, ← mul_assoc u (gen R cls k .right), step_mul_old cls δ _ (hτ0 k),
    step_mul_gen cls δ hu]
  simp only [d_gen cls τ hbd, blockBd, blockBracket, term_apply, mul_sub, map_sub, smul_sub,
    sub_smul, op_sub, LinearMap.sub_apply]
  have he : op (e (src k)) • δ (u * gen R cls k .top) = δ (u * gen R cls k .top) := by
    rw [← hδB _ _ (e_mem_countSpan cls _), mul_assoc, gen_top_mul_e]
  have e1 : δ (u * (gen R cls k .right * τ k)) = op (τ k) • δ (u * gen R cls k .right) := by
    rw [← mul_assoc, hδB _ _ (hτ0 k)]
  rw [e1, hδB u _ (e_mem_countSpan cls _), hu0, smul_zero, he]
  simp only [op_smul_zsmul, smul_smul, ← op_mul, mul_assoc, blockDegree, negOnePow_add_neg_one,
    negOnePow_add_neg_two, negOnePow_add_one]
  rcases negOnePow_cases j with h | h <;>
  · simp only [h, one_smul, neg_smul, neg_neg, smul_zero, sub_zero, mul_one, mul_neg]
    abel


include hbd hdeg in
theorem key_gen (δ : P →ₗ[R] Y.M) (hτ0 : ∀ k, τ k ∈ countSpan R cls 0)
    (hτdeg : ∀ k, τ k ∈ gradeBy R D.degree 0)
    (hδB : ∀ x c, c ∈ countSpan R cls 0 → δ (x * c) = op c • δ x)
    (hδgr : ∀ m x, x ∈ gradeBy R D.degree m → δ x ∈ Y.grading m)
    (hδd : ∀ x, δ (d x) = Y.d (δ x)) {j : ℤ} {u : P} (hu : u ∈ gradeBy R D.degree j)
    (hu0 : δ u = 0) (hus : step cls δ u = 0) (k : ι) (b : BlockKind) :
    δ (u * gen R cls k b) =
      Y.d (step cls δ (u * gen R cls k b)) + step cls δ (d (u * gen R cls k b)) := by
  cases b
  · exact key_inv cls hdeg τ hbd δ hτ0 hδB hδgr hδd hu hu0 k
  · exact key_left cls hdeg τ hbd δ hτ0 hδB hδgr hδd hu hu0 hus k
  · exact key_right cls hdeg τ hbd δ hτ0 hτdeg hδB hδgr hδd hu hu0 hus k
  · exact key_top cls hdeg τ hbd δ hτ0 hτdeg hδB hδgr hδd hu hu0 k

variable (hτ0 : ∀ k, τ k ∈ countSpan R cls 0)
  (hbd_old : ∀ {i j : Fin n} (a : H₀ i j), D.boundary (cls.symm (.inl a)) ∈ countSpan R cls 0)

include hτ0 hbd hbd_old in
theorem boundary_mem_countSpan {i j : Fin n} (a : i ⟶ j) :
    D.boundary a ∈ countSpan R cls (arrowCount cls a) := by
  obtain ⟨x, rfl⟩ : ∃ x, a = cls.symm x := ⟨cls a, (Equiv.symm_apply_apply _ _).symm⟩
  rcases x with a | g
  · rw [arrowCount, Equiv.apply_symm_apply]; exact hbd_old a
  · rw [arrowCount, Equiv.apply_symm_apply, hbd]
    change _ ∈ countSpan R cls 1
    obtain ⟨k, b, rfl, rfl⟩ := g
    have h1 := gen_mem_countSpan (R := R) cls k
    have h0 : ∀ v, e v ∈ countSpan R cls 1 :=
      fun v ↦ countSpan_mono cls zero_le_one (e_mem_countSpan cls v)
    have hgτ : ∀ b, gen R cls k b * τ k ∈ countSpan R cls 1 :=
      fun b ↦ mul_mem_countSpan (m := 1) (m' := 0) cls (h1 b) (hτ0 k)
    have hτg : ∀ b, τ k * gen R cls k b ∈ countSpan R cls 1 := fun b ↦ by
      simpa using mul_mem_countSpan (m := 0) (m' := 1) cls (hτ0 k) (h1 b)
    cases b
    · exact Submodule.zero_mem _
    · exact Submodule.sub_mem _ (hgτ _) (h0 _)
    · exact Submodule.sub_mem _ (hτg _) (h0 _)
    · exact Submodule.sub_mem _ (hτg _) (hgτ _)

include hτ0 hbd hbd_old in
theorem d_mem_countSpan' {m : ℕ} {x : P} (hx : x ∈ countSpan R cls m) : d x ∈ countSpan R cls m :=
  d_mem_countSpan cls D (boundary_mem_countSpan cls τ hbd hτ0 hbd_old) hx

/-- The commutator of the differentials with a homotopy step. -/
def stepComm (δ : P →ₗ[R] Y.M) : P →ₗ[R] Y.M :=
  Y.d ∘ₗ step cls δ + step cls δ ∘ₗ liftDerivation R D.degree D.boundary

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
theorem stepComm_eq (δ : P →ₗ[R] Y.M) (hτdeg : ∀ k, τ k ∈ gradeBy R D.degree 0)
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
        ofPath ⟨_, _, fb.post⟩ * gen R cls fb.g.k fb.g.b * ofPath ⟨_, _, liftOld cls fb.pre⟩ := by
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
theorem stepSeq_eq_zero {δ : P →ₗ[R] Y.M} (hτdeg : ∀ k, τ k ∈ gradeBy R D.degree 0)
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
theorem totalHom_eq_sum {δ : P →ₗ[R] Y.M} (hτdeg : ∀ k, τ k ∈ gradeBy R D.degree 0)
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
theorem exists_nullHomotopy {δ : P →ₗ[R] Y.M} (hτdeg : ∀ k, τ k ∈ gradeBy R D.degree 0)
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


end Blocks

end IntegralARC.Kernel
