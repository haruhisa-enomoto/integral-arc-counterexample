module

public import IntegralARC.Kernel.BlockHomotopy
public import StacksFrontier.Algebra.DifferentialGraded.Module.HomotopyExtension
public import StacksFrontier.Algebra.DifferentialGraded.Module.CompactCohomologyWindow
public import StacksFrontier.Algebra.DifferentialGraded.Module.Restriction
public import StacksFrontier.Algebra.DifferentialGraded.Module.EvaluationAtOne

/-! # Weighted presentations give homotopically projective restrictions

A presentation is *weighted* by `wt : arrows → ℕ` when the boundary of each arrow is a combination
of paths of smaller total weight. Let the arrows split into old and new ones, and let `B` be the
DG algebra on the old arrows, mapping to `S` path by path. As a right `B`-module `S` is free on
the paths whose first letter is new, together with the trivial paths. The differential of such a
head path lies in strictly smaller weight, so filtering by the weight of the head gives a
semifree filtration. Hence `S|_B` is orthogonal on the left to the acyclic `B`-modules.

The null-homotopy of a map `S|_B → N` into an acyclic `N` is built one weight at a time.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift DifferentialGradedModule MulOpposite

section Weight

variable {R : Type} [CommRing R] {n : ℕ} [Quiver.{0} (Fin n)]
  (wt : ∀ {i j : Fin n}, (i ⟶ j) → ℕ)

variable (R) in
/-- The span of the paths of weight less than `K`. -/
def ltSpan (K : ℕ) : Submodule R (pathAlgebra R (Fin n)) :=
  Submodule.span R ((fun x : Quiver.TotalPath (Fin n) ↦ (ofPath x : pathAlgebra R (Fin n))) ''
    {x | x.2.2.addWeight wt < K})

theorem ofPath_mem_ltSpan {K : ℕ} {a b : Fin n} (p : Quiver.Path a b) (h : p.addWeight wt < K) :
    (ofPath ⟨a, b, p⟩ : pathAlgebra R (Fin n)) ∈ ltSpan R wt K :=
  Submodule.subset_span ⟨⟨a, b, p⟩, h, rfl⟩

theorem ltSpan_mono {K K' : ℕ} (h : K ≤ K') : ltSpan R wt K ≤ ltSpan R wt K' :=
  Submodule.span_mono (Set.image_mono fun _ hx ↦ lt_of_lt_of_le hx h)

theorem ofPath_mul_mem_ltSpan {K : ℕ} {a b : Fin n} (p : Quiver.Path a b)
    {x : pathAlgebra R (Fin n)} (hx : x ∈ ltSpan R wt K) :
    ofPath ⟨a, b, p⟩ * x ∈ ltSpan R wt (p.addWeight wt + K) := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨c, d, q⟩, hq, rfl⟩ := hu
    change q.addWeight wt < K at hq
    by_cases h : d = a
    · subst h
      rw [ofPath_mul_ofPath_of_comp]
      exact ofPath_mem_ltSpan wt _ (by rw [Quiver.Path.addWeight_comp]; omega)
    · rw [ofPath_mul_ofPath_of_not_composable (by simpa using h)]
      exact Submodule.zero_mem _
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add v w _ _ hv hw => rw [mul_add]; exact Submodule.add_mem _ hv hw
  | smul r v _ hv => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hv

theorem mul_ofPath_mem_ltSpan {K : ℕ} {a b : Fin n} (p : Quiver.Path a b)
    {x : pathAlgebra R (Fin n)} (hx : x ∈ ltSpan R wt K) :
    x * ofPath ⟨a, b, p⟩ ∈ ltSpan R wt (K + p.addWeight wt) := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨c, d, q⟩, hq, rfl⟩ := hu
    change q.addWeight wt < K at hq
    by_cases h : b = c
    · subst h
      rw [ofPath_mul_ofPath_of_comp]
      exact ofPath_mem_ltSpan wt _ (by rw [Quiver.Path.addWeight_comp]; omega)
    · rw [ofPath_mul_ofPath_of_not_composable (by simpa using h)]
      exact Submodule.zero_mem _
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add v w _ _ hv hw => rw [add_mul]; exact Submodule.add_mem _ hv hw
  | smul r v _ hv => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hv

variable (R) in
/-- A presentation is weighted by `wt` when each boundary has smaller weight than its arrow. -/
def IsWeighted (D : QuiverDGData R (n := n)) : Prop :=
  ∀ {i j : Fin n} (e : i ⟶ j), D.boundary e ∈ ltSpan R wt (wt e)

theorem d_ofPath_mem_ltSpan {D : QuiverDGData R (n := n)} (hw : IsWeighted R wt D)
    {a b : Fin n} (p : Quiver.Path a b) :
    liftDerivation R D.degree D.boundary (ofPath ⟨a, b, p⟩) ∈ ltSpan R wt (p.addWeight wt) := by
  induction p with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath, liftDerivation_vertexIdempotent]
    exact Submodule.zero_mem _
  | @cons b c p e ih =>
    rw [← ofArrow_mul_ofPath, liftDerivation_mul R D.degree D.boundary D.boundary_left
      D.boundary_right (ofArrow_mem_gradeBy D.degree e),
      liftDerivation_ofArrow R D.degree D.boundary D.boundary_right, Quiver.Path.addWeight_cons]
    refine Submodule.add_mem _ ?_ ?_
    · rw [add_comm]; exact mul_ofPath_mem_ltSpan wt p (hw e)
    · rw [Units.smul_def]
      refine zsmul_mem ?_ _
      have h := ofPath_mul_mem_ltSpan (R := R) wt e.toPath ih
      rw [← ofArrow_eq_ofPath] at h
      rwa [show e.toPath.addWeight wt = wt e by
        rw [show e.toPath = Quiver.Path.nil.cons e from rfl, Quiver.Path.addWeight_cons,
          Quiver.Path.addWeight_nil, zero_add], add_comm] at h

theorem d_mem_ltSpan {D : QuiverDGData R (n := n)} (hw : IsWeighted R wt D) {K : ℕ}
    {x : pathAlgebra R (Fin n)} (hx : x ∈ ltSpan R wt K) :
    liftDerivation R D.degree D.boundary x ∈ ltSpan R wt K := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨a, b, p⟩, hp, rfl⟩ := hu
    exact ltSpan_mono wt (le_of_lt hp) (d_ofPath_mem_ltSpan wt hw p)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
  | smul r u _ hu => rw [map_smul]; exact Submodule.smul_mem _ r hu

end Weight

section Head

variable {R : Type} [CommRing R] {n : ℕ} [Quiver.{0} (Fin n)] {H₀ H₁ : Fin n → Fin n → Type}
  (cls : ∀ {i j : Fin n}, (i ⟶ j) ≃ (H₀ i j ⊕ H₁ i j)) (wt : ∀ {i j : Fin n}, (i ⟶ j) → ℕ)

/-- The weight of the head of a path: of the part from its first new letter on. -/
def headWt {a b : Fin n} (p : Quiver.Path a b) : ℕ :=
  match splitPath cls p with
  | .inl _ => 0
  | .inr fb => ((newArrow cls fb.g).toPath.comp fb.post).addWeight wt

theorem headWt_of_inl {a b : Fin n} {p : Quiver.Path a b} {q} (h : splitPath cls p = .inl q) :
    headWt cls wt p = 0 := by
  rw [headWt, h]

theorem headWt_of_inr {a b : Fin n} {p : Quiver.Path a b} {fb} (h : splitPath cls p = .inr fb) :
    headWt cls wt p = ((newArrow cls fb.g).toPath.comp fb.post).addWeight wt := by
  rw [headWt, h]

theorem headWt_le {a b : Fin n} (p : Quiver.Path a b) : headWt cls wt p ≤ p.addWeight wt := by
  rcases h : splitPath cls p with q | fb
  · rw [headWt_of_inl cls wt h]; exact Nat.zero_le _
  · rw [headWt_of_inr cls wt h]
    have hp : p = assemble cls (.inr fb) := by rw [← h, assemble_splitPath]
    have := congrArg (Quiver.Path.addWeight wt) hp
    rw [assemble, Quiver.Path.addWeight_comp] at this
    omega

theorem headWt_liftOld_comp {a' a b : Fin n} (q : @Quiver.Path (Fin n) (oldQuiver H₀) a' a)
    (p : Quiver.Path a b) : headWt cls wt ((liftOld cls q).comp p) = headWt cls wt p := by
  rcases h : splitPath cls p with p' | fb
  · rw [headWt_of_inl cls wt h,
      headWt_of_inl cls wt (splitPath_comp_inl cls (splitPath_liftOld cls q) h)]
  · rw [headWt_of_inr cls wt h, headWt_of_inr cls wt (splitPath_liftOld_comp_inr cls q h)]

variable (R) in
/-- The span of the paths whose head has weight less than `K`. -/
def headSpan (K : ℕ) : Submodule R (pathAlgebra R (Fin n)) :=
  Submodule.span R ((fun x : Quiver.TotalPath (Fin n) ↦ (ofPath x : pathAlgebra R (Fin n))) ''
    {x | headWt cls wt x.2.2 < K})

theorem ofPath_mem_headSpan {K : ℕ} {a b : Fin n} (p : Quiver.Path a b)
    (h : headWt cls wt p < K) : (ofPath ⟨a, b, p⟩ : pathAlgebra R (Fin n)) ∈ headSpan R cls wt K :=
  Submodule.subset_span ⟨⟨a, b, p⟩, h, rfl⟩

theorem headSpan_mono {K K' : ℕ} (h : K ≤ K') : headSpan R cls wt K ≤ headSpan R cls wt K' :=
  Submodule.span_mono (Set.image_mono fun _ hx ↦ lt_of_lt_of_le hx h)

theorem headSpan_zero : headSpan R cls wt 0 = ⊥ := by
  rw [headSpan, Submodule.span_eq_bot]
  rintro _ ⟨x, hx, rfl⟩
  exact absurd hx (Nat.not_lt_zero _)

theorem ltSpan_le_headSpan (K : ℕ) : ltSpan R wt K ≤ headSpan R cls wt K :=
  Submodule.span_mono (Set.image_mono fun x hx ↦ lt_of_le_of_lt (headWt_le cls wt x.2.2) hx)

theorem mul_mem_headSpan {K : ℕ} {x c : pathAlgebra R (Fin n)} (hx : x ∈ headSpan R cls wt K)
    (hc : c ∈ countSpan R cls 0) : x * c ∈ headSpan R cls wt K := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨a, b, p⟩, hp, rfl⟩ := hu
    change headWt cls wt p < K at hp
    induction hc using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨c, d, q⟩, hq, rfl⟩ := hv
      change newCount cls q ≤ 0 at hq
      obtain ⟨q', rfl, -⟩ := exists_liftOld_of_newCount_eq_zero cls (Nat.le_zero.mp hq)
      by_cases h : d = a
      · subst h
        rw [ofPath_mul_ofPath_of_comp]
        exact ofPath_mem_headSpan cls wt _ (by rwa [headWt_liftOld_comp])
      · rw [ofPath_mul_ofPath_of_not_composable (by simpa using h)]
        exact Submodule.zero_mem _
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add v w _ _ hv hw => rw [mul_add]; exact Submodule.add_mem _ hv hw
    | smul r v _ hv => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hv
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add u w _ _ hu hw => rw [add_mul]; exact Submodule.add_mem _ hu hw
  | smul r u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

end Head

section Projective

variable {R : Type} [CommRing R] {n : ℕ} [Quiver.{0} (Fin n)] {H₀ H₁ : Fin n → Fin n → Type}
  (cls : ∀ {i j : Fin n}, (i ⟶ j) ≃ (H₀ i j ⊕ H₁ i j)) (wt : ∀ {i j : Fin n}, (i ⟶ j) → ℕ)
  (D : QuiverDGData R (n := n)) {D₀ : @QuiverDGData R _ n (oldQuiver H₀)}

local notation "P" => pathAlgebra R (Fin n)

theorem op_smul_rsmul' {A : DifferentialGradedAlgebra R} {N : DifferentialGradedModule A}
    (a : A.A) (r : R) (y : N.M) : op a • (r • y) = r • (op a • y) := by
  rw [← smul_one_smul (MulOpposite A.A) r y, ← smul_one_smul (MulOpposite A.A) r (op a • y),
    smul_smul, smul_smul]
  congr 1
  apply MulOpposite.unop_injective
  simp only [unop_op, MulOpposite.unop_smul, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- The DG algebra of the old presentation. -/
def oldAlg (D₀ : @QuiverDGData R _ n (oldQuiver H₀)) : DifferentialGradedAlgebra R :=
  @QuiverDGData.algebra R _ n (oldQuiver H₀) D₀

variable (D₀) in
/-- An old path as an element of the old algebra. -/
def oldPath {a b : Fin n} (q : @Quiver.Path (Fin n) (oldQuiver H₀) a b) : (oldAlg D₀).A :=
  @ofPath R (Fin n) _ (oldQuiver H₀) (⟨a, b, q⟩ : @Quiver.TotalPath (Fin n) (oldQuiver H₀))

omit [Quiver (Fin n)] in
theorem oldPath_comp {a b c : Fin n} (q : @Quiver.Path (Fin n) (oldQuiver H₀) a b)
    (q' : @Quiver.Path (Fin n) (oldQuiver H₀) b c) :
    oldPath D₀ (@Quiver.Path.comp (Fin n) (oldQuiver H₀) _ _ _ q q') =
      oldPath D₀ q' * oldPath D₀ q :=
  (@ofPath_mul_ofPath_of_comp R (Fin n) _ (oldQuiver H₀) b c a q' q).symm

omit [Quiver (Fin n)] in
theorem oldPath_mul_of_ne {a b c d : Fin n} (q : @Quiver.Path (Fin n) (oldQuiver H₀) a b)
    (q' : @Quiver.Path (Fin n) (oldQuiver H₀) c d) (h : d ≠ a) :
    oldPath D₀ q * oldPath D₀ q' = 0 :=
  @ofPath_mul_ofPath_of_not_composable R (Fin n) _ (oldQuiver H₀)
    (⟨a, b, q⟩ : @Quiver.TotalPath (Fin n) (oldQuiver H₀))
    (⟨c, d, q'⟩ : @Quiver.TotalPath (Fin n) (oldQuiver H₀)) h

omit [Quiver (Fin n)] in
theorem induction_old {motive : (oldAlg D₀).A → Prop} (y : (oldAlg D₀).A) (zero : motive 0)
    (add : ∀ y z, motive y → motive z → motive (y + z))
    (smul : ∀ (c : R) {a b : Fin n} (q : @Quiver.Path (Fin n) (oldQuiver H₀) a b),
      motive (c • oldPath D₀ q)) : motive y := by
  refine @induction_linear R (Fin n) _ (oldQuiver H₀) motive y zero add fun x c ↦ ?_
  obtain ⟨a, b, q⟩ := x
  rw [@single_eq_smul_ofPath R (Fin n) _ (oldQuiver H₀)]
  exact smul c q

variable {D}
variable (φ : (oldAlg D₀).Hom D.algebra)
  (hφ : ∀ {a b : Fin n} (q : @Quiver.Path (Fin n) (oldQuiver H₀) a b),
    φ.toAlgebraHom (oldPath D₀ q) = ofPath ⟨a, b, liftOld cls q⟩)

include hφ in
theorem hom_mem_countSpan (y : (oldAlg D₀).A) : φ.toAlgebraHom y ∈ countSpan R cls 0 := by
  induction y using induction_old with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c q =>
    rw [map_smul, hφ]
    exact Submodule.smul_mem _ c (ofPath_mem_countSpan cls _ (by rw [newCount_liftOld]))

/-- A chosen primitive of degree `m - 1`, zero when the element is zero or has none. -/
def bound {A : DifferentialGradedAlgebra R} (N : DifferentialGradedModule A) (m : ℤ) (y : N.M) :
    N.M :=
  open Classical in
  if h : y ≠ 0 ∧ ∃ z ∈ N.grading (m - 1), N.d z = y then h.2.choose else 0

theorem bound_mem {A : DifferentialGradedAlgebra R} (N : DifferentialGradedModule A) (m : ℤ)
    (y : N.M) : bound N m y ∈ N.grading (m - 1) := by
  unfold bound
  split_ifs with h
  · exact h.2.choose_spec.1
  · exact Submodule.zero_mem _

theorem bound_zero {A : DifferentialGradedAlgebra R} (N : DifferentialGradedModule A) (m : ℤ) :
    bound N m 0 = 0 := by
  unfold bound
  split_ifs with h
  · exact absurd rfl h.1
  · rfl

omit [Quiver (Fin n)] in
theorem d_bound (N : DifferentialGradedModule.{0, 0, 0} (oldAlg D₀)) (hN : N.toCochainComplex.Acyclic)
    {m : ℤ} {y : N.M} (hy : y ∈ N.grading m) (hdy : N.d y = 0) : N.d (bound N m y) = y := by
  by_cases h0 : y = 0
  · subst h0
    rw [bound_zero, map_zero]
  · unfold bound
    obtain ⟨z, hz, hdz⟩ := exists_d_eq_of_isZero_homology N m
      ((hN m).isZero_homology) y hy hdy
    split_ifs with h
    · exact h.2.choose_spec.2
    · exact absurd ⟨h0, z, hz, hdz⟩ h

variable (N : DifferentialGradedModule.{0, 0, 0} (oldAlg D₀))

variable (D) in
/-- The step value on a head path `r`: a primitive of `f r`. -/
def headVal (f : P →ₗ[R] N.M) {c b : Fin n} (r : Quiver.Path c b) : N.M :=
  bound N (r.addWeight D.degree) (f (ofPath ⟨c, b, r⟩))

variable (D) in
/-- The step on a path `pre·r` with old prefix `pre` and head `r`. -/
def headStepOnPath (f : P →ₗ[R] N.M) (x : Quiver.TotalPath (Fin n)) : N.M :=
  match splitPath cls x.2.2 with
  | .inl q => op (oldPath D₀ q) • headVal D N f (Quiver.Path.nil : Quiver.Path x.2.1 x.2.1)
  | .inr fb => op (oldPath D₀ fb.pre) • headVal D N f ((newArrow cls fb.g).toPath.comp fb.post)

variable (D) in
/-- One step of the null-homotopy. -/
def headStep (f : P →ₗ[R] N.M) : P →ₗ[R] N.M := liftLinear R (headStepOnPath cls D N f)

theorem headStep_ofPath_of_inl (f : P →ₗ[R] N.M) {a b : Fin n} {p : Quiver.Path a b} {q}
    (h : splitPath cls p = .inl q) :
    headStep cls D N f (ofPath ⟨a, b, p⟩) =
      op (oldPath D₀ q) • headVal D N f (Quiver.Path.nil : Quiver.Path b b) := by
  rw [headStep, liftLinear_ofPath, headStepOnPath]
  dsimp only
  rw [h]

theorem headStep_ofPath_of_inr (f : P →ₗ[R] N.M) {a b : Fin n} {p : Quiver.Path a b} {fb}
    (h : splitPath cls p = .inr fb) :
    headStep cls D N f (ofPath ⟨a, b, p⟩) =
      op (oldPath D₀ fb.pre) • headVal D N f ((newArrow cls fb.g).toPath.comp fb.post) := by
  rw [headStep, liftLinear_ofPath, headStepOnPath]
  dsimp only
  rw [h]

theorem headStep_liftOld_comp (f : P →ₗ[R] N.M) {a' a b : Fin n}
    (q : @Quiver.Path (Fin n) (oldQuiver H₀) a' a) (p : Quiver.Path a b) :
    headStep cls D N f (ofPath ⟨a', b, (liftOld cls q).comp p⟩) =
      op (oldPath D₀ q) • headStep cls D N f (ofPath ⟨a, b, p⟩) := by
  rcases h : splitPath cls p with p' | fb
  · rw [headStep_ofPath_of_inl cls N f h,
      headStep_ofPath_of_inl cls N f (splitPath_comp_inl cls (splitPath_liftOld cls q) h),
      oldPath_comp, op_mul, mul_smul]
  · rw [headStep_ofPath_of_inr cls N f h,
      headStep_ofPath_of_inr cls N f (splitPath_liftOld_comp_inr cls q h)]
    dsimp only
    rw [oldPath_comp, op_mul, mul_smul]

theorem headStep_ofPath_eq_e_smul (f : P →ₗ[R] N.M) {a b : Fin n} (p : Quiver.Path a b) :
    headStep cls D N f (ofPath ⟨a, b, p⟩) =
      op (oldPath D₀ (@Quiver.Path.nil (Fin n) (oldQuiver H₀) a)) •
        headStep cls D N f (ofPath ⟨a, b, p⟩) := by
  have h := headStep_liftOld_comp cls (D := D) N f (@Quiver.Path.nil (Fin n) (oldQuiver H₀) a) p
  rwa [liftOld_nil, Quiver.Path.nil_comp] at h

include hφ in
theorem headStep_mul (f : P →ₗ[R] N.M) (x : P) (y : (oldAlg D₀).A) :
    headStep cls D N f (x * φ.toAlgebraHom y) = op y • headStep cls D N f x := by
  induction y using induction_old with
  | zero => rw [map_zero, mul_zero, map_zero, op_zero, zero_smul]
  | add y z hy hz => rw [map_add, mul_add, map_add, hy, hz, op_add, add_smul]
  | smul c q =>
    rename_i a' a
    rw [map_smul, mul_smul_comm, map_smul, hφ, op_smul, smul_assoc]
    congr 1
    induction x using induction_linear with
    | zero => rw [zero_mul, map_zero, smul_zero]
    | add x z hx hz => rw [add_mul, map_add, hx, hz, map_add, smul_add]
    | single x c' =>
      obtain ⟨b₁, b₂, p⟩ := x
      rw [single_eq_smul_ofPath, smul_mul_assoc, map_smul, map_smul, op_smul_rsmul']
      congr 1
      by_cases hab : a = b₁
      · subst hab
        rw [ofPath_mul_ofPath_of_comp, headStep_liftOld_comp]
      · rw [ofPath_mul_ofPath_of_not_composable (by simpa using hab), map_zero,
          headStep_ofPath_eq_e_smul cls N f p, ← mul_smul, ← op_mul, oldPath_mul_of_ne _ _ hab,
          op_zero, zero_smul]

theorem splitPath_head {c d b : Fin n} (g : H₁ c d) (post : Quiver.Path d b) :
    splitPath cls ((newArrow cls g).toPath.comp post) =
      .inr ⟨c, d, @Quiver.Path.nil (Fin n) (oldQuiver H₀) c, g, post⟩ := by
  have h := splitPath_assemble_inr cls (@Quiver.Path.nil (Fin n) (oldQuiver H₀) c) g post
  rwa [liftOld_nil, Quiver.Path.nil_comp] at h

theorem headWt_nil (b : Fin n) : headWt cls wt (Quiver.Path.nil : Quiver.Path b b) = 0 :=
  headWt_of_inl cls wt (splitPath_liftOld cls (@Quiver.Path.nil (Fin n) (oldQuiver H₀) b))

include hφ in
/-- Every path is a head path times an element of the old algebra. -/
theorem exists_head {a b : Fin n} (p : Quiver.Path a b) :
    ∃ (c : Fin n) (r : Quiver.Path c b) (y : (oldAlg D₀).A),
      (ofPath ⟨a, b, p⟩ : P) = ofPath ⟨c, b, r⟩ * φ.toAlgebraHom y ∧
      r.addWeight wt = headWt cls wt p ∧ headWt cls wt r = r.addWeight wt ∧
      ∀ (N : DifferentialGradedModule.{0, 0, 0} (oldAlg D₀)) (f : P →ₗ[R] N.M),
        headStep cls D N f (ofPath ⟨c, b, r⟩) =
        op (oldPath D₀ (@Quiver.Path.nil (Fin n) (oldQuiver H₀) c)) • headVal D N f r := by
  rcases h : splitPath cls p with q | ⟨c, d, pre, g, post⟩
  · have hp : p = liftOld cls q := by rw [← assemble_splitPath cls p, h]; rfl
    subst hp
    refine ⟨b, .nil, oldPath D₀ q, ?_, ?_, by rw [headWt_nil, Quiver.Path.addWeight_nil],
      fun N f ↦ ?_⟩
    · rw [hφ, ofPath_mul_ofPath_of_comp, Quiver.Path.comp_nil]
    · rw [headWt_of_inl cls wt h, Quiver.Path.addWeight_nil]
    · exact headStep_ofPath_of_inl cls N f
        (splitPath_liftOld cls (@Quiver.Path.nil (Fin n) (oldQuiver H₀) b))
  · have hp : p = (liftOld cls pre).comp ((newArrow cls g).toPath.comp post) := by
      rw [← assemble_splitPath cls p, h]; rfl
    subst hp
    refine ⟨c, (newArrow cls g).toPath.comp post, oldPath D₀ pre, ?_, ?_, ?_, fun N f ↦ ?_⟩
    · rw [hφ, ofPath_mul_ofPath_of_comp]
    · rw [headWt_of_inr cls wt h]
    · rw [headWt_of_inr cls wt (splitPath_head cls g post)]
    · exact headStep_ofPath_of_inr cls N f (splitPath_head cls g post)

/-- The step as a map of right modules over the old algebra. -/
def headStepB (f : P →ₗ[R] N.M) :
    (restrictScalars φ (regularModule D.algebra)).M →ₗ[MulOpposite (oldAlg D₀).A] N.M where
  toFun := headStep cls D N f
  map_add' := map_add _
  map_smul' b x := by
    have h := headStep_mul cls φ hφ N f x b.unop
    rw [op_unop] at h
    exact h

theorem headStepB_apply (f : P →ₗ[R] N.M) (x : P) :
    headStepB cls φ hφ N f x = headStep cls D N f x := rfl

/-- The degrees of the old presentation. -/
abbrev oldDeg (D₀ : @QuiverDGData R _ n (oldQuiver H₀)) {i j : Fin n} (a : H₀ i j) : ℤ :=
  @QuiverDGData.degree R _ n (oldQuiver H₀) D₀ i j a

variable (hdeg₀ : ∀ {i j : Fin n} (a : H₀ i j), D.degree (cls.symm (.inl a)) = oldDeg D₀ a)

include hdeg₀ in
theorem addWeight_liftOld {a b : Fin n} (q : @Quiver.Path (Fin n) (oldQuiver H₀) a b) :
    (liftOld cls q).addWeight D.degree = @Quiver.Path.addWeight (Fin n) (oldQuiver H₀) ℤ _
      (fun {_ _} a ↦ oldDeg D₀ a) a b q := by
  induction q using oldPath_rec with
  | nil => rw [liftOld_nil, Quiver.Path.addWeight_nil, @Quiver.Path.addWeight_nil (Fin n) (oldQuiver H₀)]
  | cons q e ih =>
    rw [liftOld_cons, Quiver.Path.addWeight_cons, ih, hdeg₀,
      @Quiver.Path.addWeight_cons (Fin n) (oldQuiver H₀)]

omit [Quiver (Fin n)] in
theorem oldPath_mem {a b : Fin n} (q : @Quiver.Path (Fin n) (oldQuiver H₀) a b) :
    oldPath D₀ q ∈ (oldAlg D₀).grading
      (@Quiver.Path.addWeight (Fin n) (oldQuiver H₀) ℤ _ (fun {_ _} a ↦ oldDeg D₀ a) a b q) :=
  @ofPath_mem_gradeBy_of_addWeight R _ (Fin n) (oldQuiver H₀) ℤ _ (fun {_ _} a ↦ oldDeg D₀ a) _
    (⟨a, b, q⟩ : @Quiver.TotalPath (Fin n) (oldQuiver H₀)) rfl

include hdeg₀ in
theorem headStep_mem (f : P →ₗ[R] N.M) {m : ℤ} {x : P} (hx : x ∈ gradeBy R D.degree m) :
    headStep cls D N f x ∈ N.grading (m - 1) := by
  rw [gradeBy_eq_span_range] at hx
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨⟨a, b, p⟩, hp⟩, rfl⟩ := hw
    change p.addWeight D.degree = m at hp
    dsimp only
    rcases h : splitPath cls p with q | fb
    · rw [headStep_ofPath_of_inl cls N f h]
      have hp' : p = liftOld cls q := by rw [← assemble_splitPath cls p, h]; rfl
      rw [hp', addWeight_liftOld cls hdeg₀] at hp
      refine N.mem_grading_congr ?_ (N.smul_mem _ _ _ _ (bound_mem N _ _) (oldPath_mem q))
      rw [Quiver.Path.addWeight_nil, ← hp]; ring
    · rw [headStep_ofPath_of_inr cls N f h]
      have hp' : p = assemble cls (.inr fb) := by rw [← h, assemble_splitPath]
      rw [hp', assemble, Quiver.Path.addWeight_comp, addWeight_liftOld cls hdeg₀] at hp
      refine N.mem_grading_congr ?_ (N.smul_mem _ _ _ _ (bound_mem N _ _) (oldPath_mem fb.pre))
      rw [← hp]; ring
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
  | smul r u _ hu => rw [map_smul]; exact Submodule.smul_mem _ r hu

theorem headStep_eq_zero (f : P →ₗ[R] N.M) {K : ℕ}
    (hf : ∀ x ∈ headSpan R cls wt K, f x = 0) {x : P} (hx : x ∈ headSpan R cls wt K) :
    headStep cls D N f x = 0 := by
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨a, b, p⟩, hp, rfl⟩ := hw
    change headWt cls wt p < K at hp
    dsimp only
    rcases h : splitPath cls p with q | fb
    · rw [headStep_ofPath_of_inl cls N f h, headVal, hf _ (ofPath_mem_headSpan cls wt _
        (by rw [headWt_nil]; rw [headWt_of_inl cls wt h] at hp; exact hp)), bound_zero, smul_zero]
    · rw [headStep_ofPath_of_inr cls N f h, headVal, hf _ (ofPath_mem_headSpan cls wt _
        (by rw [headWt_of_inr cls wt (splitPath_head cls fb.g fb.post)]
            rw [headWt_of_inr cls wt h] at hp; exact hp)), bound_zero, smul_zero]
  | zero => rw [map_zero]
  | add u w _ _ hu hw => rw [map_add, hu, hw, add_zero]
  | smul r u _ hu => rw [map_smul, hu, smul_zero]

include hφ in
theorem d_mem_headSpan (hw : IsWeighted R wt D) {K : ℕ} {x : P} (hx : x ∈ headSpan R cls wt K) :
    liftDerivation R D.degree D.boundary x ∈ headSpan R cls wt K := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨a, b, p⟩, hp, rfl⟩ := hu
    change headWt cls wt p < K at hp
    obtain ⟨c, r, y, hpr, hr, -, -⟩ := exists_head cls wt φ hφ p
    dsimp only
    rw [hpr, liftDerivation_mul R D.degree D.boundary D.boundary_left D.boundary_right
      (ofPath_mem_gradeBy_of_addWeight (rfl : (⟨c, b, r⟩ : Quiver.TotalPath (Fin n)).2.2.addWeight
        D.degree = _))]
    refine Submodule.add_mem _ (mul_mem_headSpan cls wt ?_ (hom_mem_countSpan cls φ hφ y)) ?_
    · exact headSpan_mono cls wt (by omega) (ltSpan_le_headSpan cls wt _
        (d_ofPath_mem_ltSpan wt hw r))
    · rw [Units.smul_def]
      refine zsmul_mem (mul_mem_headSpan cls wt (ofPath_mem_headSpan cls wt r ?_) ?_) _
      · exact lt_of_le_of_lt (headWt_le cls wt r) (by omega)
      · have := φ.map_d y
        change φ.toAlgebraHom ((oldAlg D₀).d y) = liftDerivation R D.degree D.boundary _ at this
        rw [← this]
        exact hom_mem_countSpan cls φ hφ _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
  | smul r u _ hu => rw [map_smul]; exact Submodule.smul_mem _ r hu

include hdeg₀ in
theorem headStepB_mem (f : P →ₗ[R] N.M) (m : ℤ)
    (x : (restrictScalars φ (regularModule D.algebra)).M)
    (hx : x ∈ (restrictScalars φ (regularModule D.algebra)).grading m) :
    headStepB cls φ hφ N f x ∈ N.grading (m - 1) :=
  headStep_mem cls N hdeg₀ f hx

variable (hN : N.toCochainComplex.Acyclic)

/-- The map left after one step. -/
def nextHom (g : restrictScalars φ (regularModule D.algebra) ⟶ N) :
    restrictScalars φ (regularModule D.algebra) ⟶ N :=
  g - commutatorHom (headStepB cls φ hφ N g.toFun) (headStepB_mem cls φ hφ N hdeg₀ g.toFun)

theorem nextHom_apply (g : restrictScalars φ (regularModule D.algebra) ⟶ N) (x : P) :
    (nextHom cls φ hφ N hdeg₀ g).toFun x = g.toFun x -
      (N.d (headStep cls D N g.toFun x) +
        headStep cls D N g.toFun (liftDerivation R D.degree D.boundary x)) := by
  rw [nextHom, Hom.hom_sub_toFun, LinearMap.sub_apply, commutatorHom_toFun_apply]
  rfl

include hN in
theorem nextHom_eq_zero (hw : IsWeighted R wt D)
    (g : restrictScalars φ (regularModule D.algebra) ⟶ N) {K : ℕ}
    (hg : ∀ x ∈ headSpan R cls wt K, g.toFun x = 0) {x : P} (hx : x ∈ headSpan R cls wt (K + 1)) :
    (nextHom cls φ hφ N hdeg₀ g).toFun x = 0 := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨a, b, p⟩, hp, rfl⟩ := hu
    change headWt cls wt p < K + 1 at hp
    obtain ⟨c, r, y, hpr, hr, hrr, hstep⟩ := exists_head cls wt φ hφ p
    dsimp only
    have hsmul := (nextHom cls φ hφ N hdeg₀ g).map_smul (ofPath ⟨c, b, r⟩ : P) y
    change (nextHom cls φ hφ N hdeg₀ g).toFun (ofPath ⟨c, b, r⟩ * φ.toAlgebraHom y) = _ at hsmul
    rw [hpr, hsmul, nextHom_apply]
    have hdr : headStep cls D N g.toFun
        (liftDerivation R D.degree D.boundary (ofPath ⟨c, b, r⟩)) = 0 :=
      headStep_eq_zero cls wt N _ hg (headSpan_mono cls wt (by omega)
        (ltSpan_le_headSpan cls wt _ (d_ofPath_mem_ltSpan wt hw r)))
    rw [hdr, add_zero]
    rcases Nat.lt_or_ge (r.addWeight wt) K with hK | hK
    · have hmem : (ofPath ⟨c, b, r⟩ : P) ∈ headSpan R cls wt K :=
        ofPath_mem_headSpan cls wt r (by omega)
      rw [hg _ hmem, headStep_eq_zero cls wt N _ hg hmem, map_zero, sub_zero, smul_zero]
    · have hdmem : liftDerivation R D.degree D.boundary (ofPath ⟨c, b, r⟩) ∈ headSpan R cls wt K :=
        headSpan_mono cls wt (by omega) (ltSpan_le_headSpan cls wt _ (d_ofPath_mem_ltSpan wt hw r))
      have hgr : g.toFun (ofPath ⟨c, b, r⟩) ∈ N.grading (r.addWeight D.degree) :=
        g.map_grading _ _ (ofPath_mem_gradeBy_of_addWeight rfl)
      have hcyc : N.d (g.toFun (ofPath ⟨c, b, r⟩)) = 0 := by
        have := LinearMap.congr_fun g.map_d (ofPath ⟨c, b, r⟩ : P)
        simp only [LinearMap.coe_comp, Function.comp_apply] at this
        rw [← this]
        exact hg _ hdmem
      rw [hstep N g.toFun, headVal]
      have hz := bound_mem N (r.addWeight D.degree) (g.toFun (ofPath ⟨c, b, r⟩))
      have he0 : oldPath D₀ (@Quiver.Path.nil (Fin n) (oldQuiver H₀) c) ∈ (oldAlg D₀).grading 0 := by
        have := oldPath_mem (D₀ := D₀) (@Quiver.Path.nil (Fin n) (oldQuiver H₀) c)
        rwa [@Quiver.Path.addWeight_nil (Fin n) (oldQuiver H₀)] at this
      rw [N.leibniz _ 0 _ _ hz he0, d_bound N hN hgr hcyc]
      have hde : (oldAlg D₀).d (oldPath D₀ (@Quiver.Path.nil (Fin n) (oldQuiver H₀) c)) = 0 := by
        unfold oldAlg oldPath
        convert @liftDerivation_vertexIdempotent R _ (Fin n) (oldQuiver H₀) _
            (fun {_ _} a ↦ oldDeg D₀ a) (@QuiverDGData.boundary R _ n (oldQuiver H₀) D₀) c
        exact (@vertexIdempotent_eq_ofPath R (Fin n) _ (oldQuiver H₀) c).symm
      rw [hde, op_zero, zero_smul, smul_zero, add_zero]
      have hge := g.map_smul (ofPath ⟨c, b, r⟩ : P)
        (oldPath D₀ (@Quiver.Path.nil (Fin n) (oldQuiver H₀) c))
      change g.toFun (ofPath ⟨c, b, r⟩ * φ.toAlgebraHom (oldPath D₀ _)) = _ at hge
      rw [← hge, hφ, liftOld_nil, ofPath_mul_ofPath_of_comp, Quiver.Path.nil_comp, sub_self,
        smul_zero]
  | zero => rw [map_zero]
  | add u w _ _ hu hw => rw [map_add, hu, hw, add_zero]
  | smul r u _ hu => rw [map_smul, hu, smul_zero]

/-- The maps left after the successive steps. -/
def homSeq (g : restrictScalars φ (regularModule D.algebra) ⟶ N) :
    ℕ → (restrictScalars φ (regularModule D.algebra) ⟶ N)
  | 0 => g
  | K + 1 => nextHom cls φ hφ N hdeg₀ (homSeq g K)

include hN in
theorem homSeq_eq_zero (hw : IsWeighted R wt D)
    (g : restrictScalars φ (regularModule D.algebra) ⟶ N) (K : ℕ) :
    ∀ x ∈ headSpan R cls wt K, (homSeq cls φ hφ N hdeg₀ g K).toFun x = 0 := by
  induction K with
  | zero =>
    intro x hx
    rw [headSpan_zero, Submodule.mem_bot] at hx
    rw [hx, map_zero]
  | succ K ih => exact fun x hx ↦ nextHom_eq_zero cls wt φ hφ N hdeg₀ hN hw _ ih hx

/-- The total homotopy on a path. -/
def totalOnPath' (g : restrictScalars φ (regularModule D.algebra) ⟶ N)
    (x : Quiver.TotalPath (Fin n)) : N.M :=
  ∑ K ∈ Finset.range (headWt cls wt x.2.2 + 1),
    headStep cls D N (homSeq cls φ hφ N hdeg₀ g K).toFun (ofPath x)

/-- The total homotopy. -/
def totalHom' (g : restrictScalars φ (regularModule D.algebra) ⟶ N) : P →ₗ[R] N.M :=
  liftLinear R (totalOnPath' cls wt φ hφ N hdeg₀ g)

include hN in
theorem totalHom'_eq_sum (hw : IsWeighted R wt D)
    (g : restrictScalars φ (regularModule D.algebra) ⟶ N) {L : ℕ} {x : P}
    (hx : x ∈ headSpan R cls wt L) :
    totalHom' cls wt φ hφ N hdeg₀ g x =
      ∑ K ∈ Finset.range L, headStep cls D N (homSeq cls φ hφ N hdeg₀ g K).toFun x := by
  induction hx using Submodule.span_induction with
  | mem w hw' =>
    obtain ⟨⟨a, b, p⟩, hp, rfl⟩ := hw'
    change headWt cls wt p < L at hp
    dsimp only
    rw [totalHom', liftLinear_ofPath, totalOnPath']
    dsimp only
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun K _ hK ↦ ?_
    rw [Finset.mem_range, not_lt] at hK
    exact headStep_eq_zero cls wt N _ (homSeq_eq_zero cls wt φ hφ N hdeg₀ hN hw g K)
      (ofPath_mem_headSpan cls wt p (by omega))
  | zero => simp only [map_zero, Finset.sum_const_zero]
  | add u w _ _ hu hw => rw [map_add, hu, hw, ← Finset.sum_add_distrib]; simp only [map_add]
  | smul r u _ hu => rw [map_smul, hu, Finset.smul_sum]; simp only [map_smul]

include cls hφ hdeg₀ hN in
/-- **A map from `S|_B` into an acyclic module is null-homotopic.** -/
theorem homotopic_zero_of_isWeighted (hw : IsWeighted R wt D)
    (g : restrictScalars φ (regularModule D.algebra) ⟶ N) : Homotopic g 0 := by
  have hsum := fun {L : ℕ} {x : P} (hx : x ∈ headSpan R cls wt L) ↦
    totalHom'_eq_sum cls wt φ hφ N hdeg₀ hN hw g hx
  have hlin : ∀ (b : MulOpposite (oldAlg D₀).A) (x : P),
      totalHom' cls wt φ hφ N hdeg₀ g (x * φ.toAlgebraHom b.unop) =
        b • totalHom' cls wt φ hφ N hdeg₀ g x := by
    intro b x
    induction x using induction_linear with
    | zero => rw [zero_mul, map_zero, smul_zero]
    | add x z hx hz => rw [add_mul, map_add, hx, hz, map_add, smul_add]
    | single x c =>
      obtain ⟨a, a', p⟩ := x
      rw [single_eq_smul_ofPath, smul_mul_assoc, map_smul, map_smul]
      have hp := ofPath_mem_headSpan (R := R) cls wt p (Nat.lt_succ_self _)
      rw [hsum hp, hsum (mul_mem_headSpan cls wt hp (hom_mem_countSpan cls φ hφ _)),
        Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [headStep_mul cls φ hφ, op_unop]
      exact (op_smul_rsmul' (N := N) b.unop c _).symm
  refine ⟨{ toLinearMap :=
              { toFun := totalHom' cls wt φ hφ N hdeg₀ g
                map_add' := map_add _
                map_smul' := hlin }
            map_grading := fun m x hx ↦ ?_
            homotopy_eq := fun x ↦ ?_ }⟩
  · change x ∈ gradeBy R D.degree m at hx
    change totalHom' cls wt φ hφ N hdeg₀ g x ∈ N.grading (m - 1)
    rw [gradeBy_eq_span_range] at hx
    induction hx using Submodule.span_induction with
    | mem w hw' =>
      obtain ⟨⟨⟨a, b, p⟩, hp⟩, rfl⟩ := hw'
      dsimp only
      rw [totalHom', liftLinear_ofPath, totalOnPath']
      exact Submodule.sum_mem _ fun K _ ↦ headStep_mem cls N hdeg₀ _
        (ofPath_mem_gradeBy_of_addWeight hp)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
    | smul r u _ hu => rw [map_smul]; exact Submodule.smul_mem _ r hu
  · change g.toFun x - (0 : restrictScalars φ (regularModule D.algebra) ⟶ N).toFun x =
      N.d (totalHom' cls wt φ hφ N hdeg₀ g x) +
        totalHom' cls wt φ hφ N hdeg₀ g (liftDerivation R D.degree D.boundary x)
    rw [Hom.hom_zero_toFun, LinearMap.zero_apply, sub_zero]
    have key : g.toFun = N.d ∘ₗ totalHom' cls wt φ hφ N hdeg₀ g +
        totalHom' cls wt φ hφ N hdeg₀ g ∘ₗ liftDerivation R D.degree D.boundary := by
      refine (pathAlgebraBasis R (Fin n)).ext fun x ↦ ?_
      obtain ⟨a, b, p⟩ := x
      simp only [coe_pathAlgebraBasis, LinearMap.add_apply, LinearMap.coe_comp,
        Function.comp_apply]
      have hp := ofPath_mem_headSpan (R := R) cls wt p (Nat.lt_succ_self _)
      rw [hsum hp, hsum (d_mem_headSpan cls wt φ hφ hw hp), map_sum, ← Finset.sum_add_distrib]
      have hstep : ∀ K, N.d (headStep cls D N (homSeq cls φ hφ N hdeg₀ g K).toFun
            (ofPath ⟨a, b, p⟩)) +
          headStep cls D N (homSeq cls φ hφ N hdeg₀ g K).toFun
            (liftDerivation R D.degree D.boundary (ofPath ⟨a, b, p⟩)) =
          (homSeq cls φ hφ N hdeg₀ g K).toFun (ofPath ⟨a, b, p⟩) -
            (homSeq cls φ hφ N hdeg₀ g (K + 1)).toFun (ofPath ⟨a, b, p⟩) := by
        intro K
        rw [homSeq, nextHom_apply, sub_sub_cancel]
      simp only [hstep]
      rw [Finset.sum_range_sub', homSeq_eq_zero cls wt φ hφ N hdeg₀ hN hw g _ _ hp, sub_zero]
      rfl
    exact LinearMap.congr_fun key x

omit N in
include hφ hdeg₀ in
/-- **Weighted presentations give homotopically projective restrictions.** If the presentation
of `S` is weighted and the old algebra maps to `S` path by path, then `S|_B` is orthogonal on the
left to the acyclic `B`-modules. -/
theorem leftOrthogonal_restrictScalars_of_isWeighted (hw : IsWeighted R wt D) :
    (acyclic' (oldAlg D₀)).leftOrthogonal
      ((toHomotopyCategory (oldAlg D₀)).obj (restrictScalars φ (regularModule D.algebra))) := by
  rw [leftOrthogonal_acyclic_iff]
  intro N hN g
  exact homotopic_zero_of_isWeighted cls wt φ hφ N hdeg₀ hN hw g

end Projective

end IntegralARC.Kernel
