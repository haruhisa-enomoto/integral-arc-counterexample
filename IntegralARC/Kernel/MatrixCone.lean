module

public import IntegralARC.Kernel.CoindAcyclic
public import IntegralARC.Kernel.MatrixBlocksCoherence

/-! # Homotopy inverses from acyclic matrix cones

Let `σ` be a matrix of closed degree-zero elements `σ b a ∈ e_{y b} P e_{x a}` and `Y` a DG module
over the path algebra. The right action of `σ` is a map `⊕_b Y e_{y b} → ⊕_a Y e_{x a}`; its cone
is the graded complex `matCone`. If `Y` is homotopically projective, the paths starting at each
vertex have bounded degrees and the cone is acyclic, then the cone is contractible, and a
contraction gives a homotopy inverse of `σ` with its two homotopies. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule MulOpposite TauCeti TauCeti.PathAlgebra
  IntegralARC.Lift

variable {R : Type} [CommRing R] {n : ℕ} [Quiver.{0} (Fin n)] {D : QuiverDGData R (n := n)}
  (Y : DifferentialGradedModule.{0, 0, 0} D.algebra)

local notation "P" => pathAlgebra R (Fin n)
local notation "e" => vertexIdempotent R

attribute [local instance] dgModuleP dgTowerP

/-- The right action of a closed degree-zero element commutes with the differential. -/
theorem d_smul_of_closed {s : P} (hs : s ∈ gradeBy R D.degree 0)
    (hds : liftDerivation R D.degree D.boundary s = 0) (y : Y.M) :
    Y.d (op s • y) = op s • Y.d y := by
  induction y using DirectSum.Decomposition.inductionOn Y.grading with
  | zero => simp
  | @homogeneous m y =>
    rw [Y.leibniz m 0 y.1 s y.2 hs]
    change _ + _ • (op (liftDerivation R D.degree D.boundary s) • _) = _
    rw [hds, op_zero, zero_smul, smul_zero, add_zero]
  | add y y' hy hy' => rw [smul_add, map_add, hy, hy', map_add, smul_add]

/-- The right action of a degree-zero element preserves degrees. -/
theorem smul_mem_of_deg_zero {s : P} (hs : s ∈ gradeBy R D.degree 0) {m : ℤ} {y : Y.M}
    (hy : y ∈ Y.grading m) : op s • y ∈ Y.grading m := by
  simpa using Y.smul_mem m 0 y s hy hs

theorem e_closed (v : Fin n) : liftDerivation R D.degree D.boundary (e v) = 0 :=
  liftDerivation_vertexIdempotent _ _ _ v

theorem e_deg (v : Fin n) : e v ∈ gradeBy R D.degree 0 :=
  vertexIdempotent_mem_gradeBy_zero _ v

theorem e_smul_e_smul (v : Fin n) (y : Y.M) : op (e v) • op (e v) • y = op (e v) • y := by
  rw [← mul_smul, ← op_mul, vertexIdempotent_mul_self]

section Parity

/-- The parity involution `y ↦ (-1)^m y` on elements of degree `m`. -/
def parity : Y.M →ₗ[R] Y.M :=
  DirectSum.toModule R ℤ Y.M (fun m ↦ (m.negOnePow : ℤ) • (Y.grading m).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv Y.grading).toLinearMap

theorem parity_of_mem {m : ℤ} {y : Y.M} (hy : y ∈ Y.grading m) :
    parity Y y = (m.negOnePow : ℤ) • y := by
  rw [parity, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem Y.grading hy]
  erw [DirectSum.toModule_lof]
  rfl

theorem parity_d (y : Y.M) : parity Y (Y.d y) = -Y.d (parity Y y) := by
  induction y using DirectSum.Decomposition.inductionOn Y.grading with
  | zero => simp
  | @homogeneous m y =>
    rw [parity_of_mem Y (Y.d_mem m y.1 y.2), parity_of_mem Y y.2, map_zsmul,
      Int.negOnePow_succ, Units.val_neg, neg_smul]
  | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, map_add, neg_add]

theorem parity_smul {s : P} (hs : s ∈ gradeBy R D.degree 0) (y : Y.M) :
    parity Y (op s • y) = op s • parity Y y := by
  induction y using DirectSum.Decomposition.inductionOn Y.grading with
  | zero => simp
  | @homogeneous m y =>
    rw [parity_of_mem Y (smul_mem_of_deg_zero Y hs y.2), parity_of_mem Y y.2, smul_comm]
  | add y y' hy hy' => rw [smul_add, map_add, hy, hy', map_add, smul_add]

theorem parity_mem {m : ℤ} {y : Y.M} (hy : y ∈ Y.grading m) : parity Y y ∈ Y.grading m := by
  rw [parity_of_mem Y hy]
  exact Submodule.smul_of_tower_mem _ _ hy

end Parity

/-- **Closed maps out of `Y e_v` into an acyclic complex are boundaries**, for homotopically
projective `Y` and a vertex whose paths have bounded degrees. -/
theorem exists_eq_d_add {Z : GradedComplex R}
    (hY : (acyclic' D.algebra).leftOrthogonal ((toHomotopyCategory D.algebra).obj Y))
    (hZ : Z.Acyclic) {v : Fin n} {top : ℤ}
    (hbound : ∀ x : Quiver.TotalPath (Fin n), x.1 = v → pathWt D x ≤ top)
    {u : Y.M →ₗ[R] Z.M} (hue : ∀ y, u (op (e v) • y) = u y) {k : ℤ}
    (hdeg : ∀ (q : ℤ) (y : Y.M), y ∈ Y.grading q → u y ∈ Z.grading (q + k))
    (hcl : ∀ y, Z.d (u y) = (k.negOnePow : ℤ) • u (Y.d y)) :
    ∃ H : Y.M →ₗ[R] Z.M, (∀ y, H (op (e v) • y) = H y) ∧
      (∀ (q : ℤ) (y : Y.M), y ∈ Y.grading q → H y ∈ Z.grading (q + (k - 1))) ∧
      ∀ y, u y = Z.d (H y) + (k.negOnePow : ℤ) • H (Y.d y) :=
  exists_eq_d_add_of_coind (he_mem v) (d_e v) hY (coind_acyclic D Z v top hbound hZ) hue hdeg hcl

/-- Maps from the underlying vertex complexes into acyclic complexes are
null-homotopic. This condition can be inherited by restriction of scalars,
even when the new paths have unbounded degrees. -/
def VertexProjective : Prop :=
  ∀ {Z : GradedComplex R}, Z.Acyclic → ∀ {v : Fin n}
    {u : Y.M →ₗ[R] Z.M}, (∀ y, u (op (e v) • y) = u y) → ∀ {k : ℤ},
    (∀ (q : ℤ) (y : Y.M), y ∈ Y.grading q → u y ∈ Z.grading (q + k)) →
    (∀ y, Z.d (u y) = (k.negOnePow : ℤ) • u (Y.d y)) →
    ∃ H : Y.M →ₗ[R] Z.M, (∀ y, H (op (e v) • y) = H y) ∧
      (∀ (q : ℤ) (y : Y.M), y ∈ Y.grading q → H y ∈ Z.grading (q + (k - 1))) ∧
      ∀ y, u y = Z.d (H y) + (k.negOnePow : ℤ) • H (Y.d y)

theorem vertexProjective_of_bound
    (hY : (acyclic' D.algebra).leftOrthogonal ((toHomotopyCategory D.algebra).obj Y))
    (hbound : ∀ v : Fin n, ∃ top : ℤ, ∀ x : Quiver.TotalPath (Fin n), x.1 = v → pathWt D x ≤ top) :
    VertexProjective Y := by
  intro Z hz v u hu k hd hc
  obtain ⟨_, h⟩ := hbound v
  exact exists_eq_d_add Y hY hz h hu hd hc

section Cone

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  (xs : A → Fin n) (ys : B → Fin n) (σ : B → A → pathAlgebra R (Fin n))

/-- The graded pieces of the cone: `Y e_x` in degree `m` and `Y e_y` in degree `m + 1`. -/
def coneGrading (m : ℤ) : Submodule R ((A → Y.M) × (B → Y.M)) where
  carrier := {z | (∀ a, z.1 a ∈ Y.grading m ∧ op (e (xs a)) • z.1 a = z.1 a) ∧
    ∀ b, z.2 b ∈ Y.grading (m + 1) ∧ op (e (ys b)) • z.2 b = z.2 b}
  add_mem' {z w} hz hw := ⟨fun a ↦ ⟨Submodule.add_mem _ (hz.1 a).1 (hw.1 a).1, by
      simp only [Prod.fst_add, Pi.add_apply, smul_add, (hz.1 a).2, (hw.1 a).2]⟩,
    fun b ↦ ⟨Submodule.add_mem _ (hz.2 b).1 (hw.2 b).1, by
      simp only [Prod.snd_add, Pi.add_apply, smul_add, (hz.2 b).2, (hw.2 b).2]⟩⟩
  zero_mem' := ⟨fun a ↦ ⟨Submodule.zero_mem _, smul_zero _⟩,
    fun b ↦ ⟨Submodule.zero_mem _, smul_zero _⟩⟩
  smul_mem' r z hz := ⟨fun a ↦ ⟨Submodule.smul_mem _ r (hz.1 a).1, by
      simp only [Prod.smul_fst, Pi.smul_apply, smul_comm _ r, (hz.1 a).2]⟩,
    fun b ↦ ⟨Submodule.smul_mem _ r (hz.2 b).1, by
      simp only [Prod.smul_snd, Pi.smul_apply, smul_comm _ r, (hz.2 b).2]⟩⟩

/-- The differential of the cone. -/
def coneD : ((A → Y.M) × (B → Y.M)) →ₗ[R] ((A → Y.M) × (B → Y.M)) where
  toFun z := (fun a ↦ Y.d (z.1 a) + ∑ b, op (σ b a) • z.2 b, fun b ↦ -Y.d (z.2 b))
  map_add' z w := by
    ext a <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, smul_add,
      Finset.sum_add_distrib, neg_add]
    abel
  map_smul' r z := by
    ext a <;> simp [map_smul, Finset.smul_sum, smul_comm _ r]

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
@[simp] theorem coneD_fst (z : (A → Y.M) × (B → Y.M)) (a : A) :
    (coneD Y σ z).1 a = Y.d (z.1 a) + ∑ b, op (σ b a) • z.2 b := rfl

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
@[simp] theorem coneD_snd (z : (A → Y.M) × (B → Y.M)) (b : B) :
    (coneD Y σ z).2 b = -Y.d (z.2 b) := rfl

theorem iSupIndep_grading : iSupIndep Y.grading :=
  (DirectSum.Decomposition.isInternal Y.grading).submodule_iSupIndep

/-- Homogeneous pieces summing to zero vanish. -/
theorem eq_zero_of_sum_eq_zero {s : Finset ℤ} {f : ℤ → Y.M} (hf : ∀ m ∈ s, f m ∈ Y.grading m)
    (hsum : ∑ m ∈ s, f m = 0) : ∀ m ∈ s, f m = 0 :=
  (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp (iSupIndep_grading Y) s f hf hsum

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem iSupIndep_coneGrading : iSupIndep (coneGrading Y xs ys) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s z hz hsum m hm
  ext a
  · have h1 : ∑ i ∈ s, (z i).1 a = 0 := by
      simpa [Prod.fst_sum, Finset.sum_apply] using congrArg (fun w : (A → Y.M) × (B → Y.M) ↦ w.1 a) hsum
    exact eq_zero_of_sum_eq_zero Y (fun i hi ↦ ((hz i hi).1 a).1) h1 m hm
  · have h2 : ∑ j ∈ s.image (· + 1), (z (j - 1)).2 a = 0 := by
      rw [Finset.sum_image (fun i _ j _ h ↦ by simpa using h)]
      simpa [Prod.snd_sum, Finset.sum_apply] using congrArg (fun w : (A → Y.M) × (B → Y.M) ↦ w.2 a) hsum
    have := eq_zero_of_sum_eq_zero Y (f := fun j ↦ (z (j - 1)).2 a) (fun j hj ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      simpa using ((hz i hi).2 a).1) h2 (m + 1) (Finset.mem_image_of_mem _ hm)
    simpa using this

/-- **The cone of the right action of `σ`.** -/
def matCone (hdeg : ∀ b a, σ b a ∈ gradeBy R D.degree 0)
    (hclosed : ∀ b a, liftDerivation R D.degree D.boundary (σ b a) = 0)
    (hr : ∀ b a, σ b a * e (xs a) = σ b a) : GradedComplex R where
  M := (A → Y.M) × (B → Y.M)
  grading := coneGrading Y xs ys
  indep := iSupIndep_coneGrading Y xs ys
  d := coneD Y σ
  d_d z := by
    ext a
    · simp only [coneD_fst, coneD_snd, Prod.fst_zero, Pi.zero_apply, map_add, map_sum,
        d_smul_of_closed Y (hdeg _ _) (hclosed _ _), smul_neg, Finset.sum_neg_distrib,
        show Y.d (Y.d (z.1 a)) = 0 from LinearMap.congr_fun Y.d_comp_d _, zero_add,
        add_neg_cancel]
    · simp only [coneD_snd, map_neg, neg_neg, Prod.snd_zero, Pi.zero_apply,
        show Y.d (Y.d (z.2 a)) = 0 from LinearMap.congr_fun Y.d_comp_d _]
  d_mem m z hz := ⟨fun a ↦ ⟨Submodule.add_mem _ (Y.d_mem _ _ (hz.1 a).1)
      (Submodule.sum_mem _ fun b _ ↦ smul_mem_of_deg_zero Y (hdeg b a) (hz.2 b).1), by
        rw [coneD_fst, smul_add, Finset.smul_sum]
        congr 1
        · rw [← d_smul_of_closed Y (e_deg _) (e_closed _), (hz.1 a).2]
        · refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← mul_smul, ← op_mul, hr]⟩,
    fun b ↦ ⟨Submodule.neg_mem _ (Y.d_mem _ _ (hz.2 b).1), by
      rw [coneD_snd, smul_neg, ← d_smul_of_closed Y (e_deg _) (e_closed _), (hz.2 b).2]⟩⟩

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem cone_fst_e {H : Y.M →ₗ[R] (A → Y.M) × (B → Y.M)} {k : ℤ}
    (hH : ∀ (q : ℤ) (y : Y.M), y ∈ Y.grading q → H y ∈ coneGrading Y xs ys (q + k))
    (y : Y.M) (a : A) : op (e (xs a)) • (H y).1 a = (H y).1 a := by
  induction y using DirectSum.Decomposition.inductionOn Y.grading with
  | zero => simp
  | @homogeneous q y => exact ((hH q y.1 y.2).1 a).2
  | add y y' hy hy' => simp only [map_add, Prod.fst_add, Pi.add_apply, smul_add, hy, hy']

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem cone_snd_e {H : Y.M →ₗ[R] (A → Y.M) × (B → Y.M)} {k : ℤ}
    (hH : ∀ (q : ℤ) (y : Y.M), y ∈ Y.grading q → H y ∈ coneGrading Y xs ys (q + k))
    (y : Y.M) (b : B) : op (e (ys b)) • (H y).2 b = (H y).2 b := by
  induction y using DirectSum.Decomposition.inductionOn Y.grading with
  | zero => simp
  | @homogeneous q y => exact ((hH q y.1 y.2).2 b).2
  | add y y' hy hy' => simp only [map_add, Prod.snd_add, Pi.add_apply, smul_add, hy, hy']

/-- The inclusion of the summand `Y e_{x a}` into the cone. -/
def coneIncl (a : A) : Y.M →ₗ[R] (A → Y.M) × (B → Y.M) :=
  LinearMap.inl R _ _ ∘ₗ LinearMap.single R (fun _ ↦ Y.M) a ∘ₗ actL Y (e (xs a))

omit [Fintype A] [Fintype B] [DecidableEq B] in
@[simp] theorem coneIncl_apply (a : A) (y : Y.M) :
    coneIncl Y xs a y =
      ((Pi.single a (op (vertexIdempotent R (xs a)) • y), 0) : (A → Y.M) × (B → Y.M)) := rfl

/-- The first coordinates of a map into the cone. -/
def fstAt (a : A) : ((A → Y.M) × (B → Y.M)) →ₗ[R] Y.M :=
  LinearMap.proj a ∘ₗ LinearMap.fst R _ _

/-- The second coordinates of a map into the cone. -/
def sndAt (b : B) : ((A → Y.M) × (B → Y.M)) →ₗ[R] Y.M :=
  LinearMap.proj b ∘ₗ LinearMap.snd R _ _

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
@[simp] theorem fstAt_apply (a : A) (z : (A → Y.M) × (B → Y.M)) : fstAt Y a z = z.1 a := rfl
omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
@[simp] theorem sndAt_apply (b : B) (z : (A → Y.M) × (B → Y.M)) : sndAt Y b z = z.2 b := rfl

/-- **An acyclic cone gives a homotopy inverse.** -/
theorem exists_isMatHomotopy_of_vertexProjective (hdeg : ∀ b a, σ b a ∈ gradeBy R D.degree 0)
    (hclosed : ∀ b a, liftDerivation R D.degree D.boundary (σ b a) = 0)
    (hr : ∀ b a, σ b a * vertexIdempotent R (xs a) = σ b a)
    (hl : ∀ b a, vertexIdempotent R (ys b) * σ b a = σ b a)
    (hp : VertexProjective Y)
    (hZ : (matCone Y xs ys σ hdeg hclosed hr).Acyclic) :
    ∃ (yp : A → B → Y.M →ₗ[R] Y.M) (h : A → A → Y.M →ₗ[R] Y.M) (κ : B → B → Y.M →ₗ[R] Y.M),
      IsMatHomotopy (ι := Unit) (fun _ ↦ xs) (fun _ ↦ ys) (fun _ ↦ σ) Y (fun _ ↦ yp)
        (fun _ ↦ h) (fun _ ↦ κ) := by
  -- the first homotopy, on the target summands
  have step1 : ∀ a : A, ∃ H : Y.M →ₗ[R] (A → Y.M) × (B → Y.M),
      (∀ y, H (op (e (xs a)) • y) = H y) ∧
      (∀ (q : ℤ) (y : Y.M), y ∈ Y.grading q → H y ∈ coneGrading Y xs ys (q + (0 - 1))) ∧
      ∀ y, coneIncl Y xs a y = coneD Y σ (H y) + ((0 : ℤ).negOnePow : ℤ) • H (Y.d y) := by
    intro a
    refine hp (Z := matCone Y xs ys σ hdeg hclosed hr) hZ (v := xs a) (u := coneIncl Y xs a) (fun y ↦ ?_)
      (fun q y hy ↦ ?_) (fun y ↦ ?_)
    · show coneIncl Y xs a (op (e (xs a)) • y) = coneIncl Y xs a y
      simp only [coneIncl_apply, e_smul_e_smul]
    · show coneIncl Y xs a y ∈ coneGrading Y xs ys (q + 0)
      refine ⟨fun a' ↦ ?_, fun b ↦ ⟨by simp, by simp⟩⟩
      by_cases ha : a' = a
      · subst ha
        simp only [coneIncl_apply, Pi.single_eq_same, e_smul_e_smul, and_true]
        simpa using smul_mem_of_deg_zero Y (e_deg _) hy
      · simp [ha]
    · show coneD Y σ (coneIncl Y xs a y) = ((0 : ℤ).negOnePow : ℤ) • coneIncl Y xs a (Y.d y)
      ext a' <;> simp only [coneD_fst, coneD_snd, coneIncl_apply, Int.negOnePow_zero,
        Units.val_one, one_smul, Pi.zero_apply, map_zero, smul_zero, Finset.sum_const_zero,
        add_zero, neg_zero]
      by_cases ha : a' = a
      · subst ha; simp [d_smul_of_closed Y (e_deg _) (e_closed _)]
      · simp [ha]
  choose H1 hH1e hH1deg hH1eq using step1
  have hZdH : ∀ a w, coneD Y σ (H1 a w) = coneIncl Y xs a w - H1 a (Y.d w) := fun a w ↦ by
    rw [hH1eq a w, Int.negOnePow_zero, Units.val_one, one_smul, add_sub_cancel_right]
  -- the closed map whose null-homotopy gives the second homotopy
  let phi : B → Y.M →ₗ[R] (A → Y.M) × (B → Y.M) := fun b ↦
    (∑ a, H1 a ∘ₗ actL Y (σ b a)) -
      LinearMap.inr R _ _ ∘ₗ LinearMap.single R (fun _ ↦ Y.M) b ∘ₗ actL Y (e (ys b))
  have hphi : ∀ b y, phi b y = (∑ a, H1 a (op (σ b a) • y)) -
      ((0 : A → Y.M), Pi.single b (op (e (ys b)) • y)) := fun b y ↦ by
    simp [phi]
  have step2 : ∀ b : B, ∃ G : Y.M →ₗ[R] (A → Y.M) × (B → Y.M),
      (∀ y, G (op (e (ys b)) • y) = G y) ∧
      (∀ (q : ℤ) (y : Y.M), y ∈ Y.grading q → G y ∈ coneGrading Y xs ys (q + (-1 - 1))) ∧
      ∀ y, phi b y = coneD Y σ (G y) + ((-1 : ℤ).negOnePow : ℤ) • G (Y.d y) := by
    intro b
    refine hp (Z := matCone Y xs ys σ hdeg hclosed hr) hZ (v := ys b) (u := phi b)
      (fun y ↦ ?_) (fun q y hy ↦ ?_) (fun y ↦ ?_)
    · change phi b _ = phi b y
      rw [hphi, hphi, e_smul_e_smul]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← mul_smul, ← op_mul, hl]
    · change phi b y ∈ coneGrading Y xs ys (q + -1)
      rw [hphi]
      refine Submodule.sub_mem _ (Submodule.sum_mem _ fun a _ ↦ ?_) ?_
      · have := hH1deg a q _ (smul_mem_of_deg_zero Y (hdeg b a) hy)
        rwa [show q + (0 - 1) = q + -1 by ring] at this
      · refine ⟨fun a ↦ ⟨Submodule.zero_mem _, smul_zero _⟩, fun b' ↦ ?_⟩
        by_cases hb : b' = b
        · subst hb
          simp only [Pi.single_eq_same, e_smul_e_smul, and_true]
          simpa using smul_mem_of_deg_zero Y (e_deg _) hy
        · simp [hb]
    · change coneD Y σ (phi b y) = (((-1 : ℤ).negOnePow : ℤ)) • phi b (Y.d y)
      rw [hphi, hphi, map_sub, map_sum]
      simp only [hZdH, Finset.sum_sub_distrib, d_smul_of_closed Y (hdeg _ _) (hclosed _ _)]
      ext a' <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, coneD_fst,
        coneD_snd, coneIncl_apply, Pi.zero_apply, map_zero, zero_add]
      · have h1 : ∀ c, op (e (xs c)) • op (σ b c) • y = op (σ b c) • y := fun c ↦ by
          rw [← mul_smul, ← op_mul, hr]
        have h2 : op (σ b a') • op (e (ys b)) • y = op (σ b a') • y := by
          rw [← mul_smul, ← op_mul, hl]
        simp only [h1, Pi.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, smul_ite, smul_zero, h2, Int.negOnePow_neg, Int.negOnePow_one,
          Units.val_neg, Units.val_one, neg_smul, one_smul, sub_zero]
        abel
      · by_cases hab : a' = b
        · subst hab
          simp only [Pi.single_eq_same, d_smul_of_closed Y (e_deg _) (e_closed _),
            Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul,
            one_smul, Finset.sum_const_zero]
          abel
        · simp only [Pi.single_eq_of_ne hab, map_zero, neg_zero, sub_zero, Finset.sum_const_zero,
            Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul,
            one_smul, zero_sub]
  choose G hGe hGdeg hGeq using step2
  have hH1mem : ∀ a q y, y ∈ Y.grading q → H1 a y ∈ coneGrading Y xs ys (q - 1) :=
    fun a q y hy ↦ by rw [show q - 1 = q + (0 - 1) by ring]; exact hH1deg a q y hy
  have hGmem : ∀ b q y, y ∈ Y.grading q → G b y ∈ coneGrading Y xs ys (q - 2) :=
    fun b q y hy ↦ by rw [show q - 2 = q + (-1 - 1) by ring]; exact hGdeg b q y hy
  refine ⟨fun a b ↦ sndAt Y b ∘ₗ H1 a, fun a a' ↦ -(fstAt Y a' ∘ₗ H1 a ∘ₗ parity Y),
    fun b b' ↦ -(sndAt Y b' ∘ₗ G b ∘ₗ parity Y), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro _ a b
    refine ⟨fun m y hy ↦ ?_, fun m y hy ↦ ?_, fun m y hy ↦ ?_⟩
    · show (H1 a y).2 b ∈ _
      rw [show m + 0 = m - 1 + 1 by ring]
      exact ((hH1mem a m y hy).2 b).1
    · exact Submodule.zero_mem _
    · have E := congrArg (fun z ↦ z.2 b) (hH1eq a y)
      simp only [coneIncl_apply, coneD_snd, Prod.snd_add, Pi.add_apply,
        Int.negOnePow_zero, Units.val_one, one_smul, Pi.zero_apply] at E
      show Y.d ((H1 a y).2 b) = (H1 a (Y.d y)).2 b + _ • (0 : Y.M)
      rw [smul_zero, add_zero]
      linear_combination (norm := module) E
  · intro _ a a'
    refine ⟨fun m y hy ↦ ?_, fun m y hy ↦ ?_, fun m y hy ↦ ?_⟩
    · show -((H1 a (parity Y y)).1 a') ∈ _
      rw [show m + -1 = m - 1 by ring]
      exact Submodule.neg_mem _ ((hH1mem a m _ (parity_mem Y hy)).1 a').1
    · rw [show m + -1 + 1 = m by ring]
      simp only [LinearMap.sub_apply, LinearMap.sum_apply,
        LinearMap.comp_apply, actL_apply, sndAt_apply]
      refine Submodule.sub_mem _ (Submodule.sum_mem _ fun b _ ↦ ?_) ?_
      · refine smul_mem_of_deg_zero Y (hdeg b a') ?_
        simpa using ((hH1mem a m y hy).2 b).1
      · split_ifs
        · exact smul_mem_of_deg_zero Y (e_deg _) hy
        · exact Submodule.zero_mem _
    · have E := congrArg (fun z ↦ z.1 a') (hH1eq a y)
      simp only [coneIncl_apply, coneD_fst, Prod.fst_add, Pi.add_apply,
        Int.negOnePow_zero, Units.val_one, one_smul] at E
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, fstAt_apply, LinearMap.sub_apply,
        LinearMap.sum_apply, actL_apply, sndAt_apply,
        parity_of_mem Y hy, parity_of_mem Y (Y.d_mem m y hy), map_zsmul, 
        Int.negOnePow_succ, Units.val_neg, map_neg, neg_smul,
        neg_neg]
      by_cases haa : a = a'
      · subst haa
        simp only [Pi.single_eq_same, ↓reduceIte, actL_apply] at E ⊢
        rw [E]
        simp only [smul_add, smul_sub]
        abel
      · simp only [Pi.single_eq_of_ne (Ne.symm haa), haa, ↓reduceIte, LinearMap.zero_apply]
          at E ⊢
        have E' : Y.d ((H1 a y).1 a') =
            -(∑ b, op (σ b a') • (H1 a y).2 b + (H1 a (Y.d y)).1 a') :=
          eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact E.symm)
        rw [sub_zero, E']
        simp only [smul_add, smul_neg, neg_neg]
        abel
  · intro _ b b'
    refine ⟨fun m y hy ↦ ?_, fun m y hy ↦ ?_, fun m y hy ↦ ?_⟩
    · show -((G b (parity Y y)).2 b') ∈ _
      rw [show m + -1 = m - 2 + 1 by ring]
      exact Submodule.neg_mem _ ((hGmem b m _ (parity_mem Y hy)).2 b').1
    · rw [show m + -1 + 1 = m by ring]
      simp only [LinearMap.sub_apply, LinearMap.sum_apply,
        LinearMap.comp_apply, actL_apply, sndAt_apply]
      refine Submodule.sub_mem _ (Submodule.sum_mem _ fun a _ ↦ ?_) ?_
      · simpa using ((hH1mem a m _ (smul_mem_of_deg_zero Y (hdeg b a) hy)).2 b').1
      · split_ifs
        · exact smul_mem_of_deg_zero Y (e_deg _) hy
        · exact Submodule.zero_mem _
    · have E := congrArg (fun z ↦ z.2 b') (hGeq b y)
      simp only [hphi, coneD_snd, Prod.snd_add, Prod.snd_sub, Prod.snd_sum,
        Finset.sum_apply, Pi.sub_apply, Pi.add_apply, Int.negOnePow_neg,
        Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul] at E
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, sndAt_apply, LinearMap.sub_apply,
        LinearMap.sum_apply, actL_apply,
        parity_of_mem Y hy, parity_of_mem Y (Y.d_mem m y hy), map_zsmul, 
        Int.negOnePow_succ, Units.val_neg, map_neg, neg_smul,
        neg_neg]
      by_cases hbb : b = b'
      · subst hbb
        simp only [Pi.single_eq_same, ↓reduceIte, actL_apply] at E ⊢
        rw [E]
        simp only [Prod.snd_neg, Pi.neg_apply, smul_add, smul_neg]
        abel
      · simp only [Pi.single_eq_of_ne (Ne.symm hbb), hbb, ↓reduceIte, LinearMap.zero_apply]
          at E ⊢
        rw [E]
        simp only [Prod.snd_neg, Pi.neg_apply, smul_add, smul_neg]
        abel
  · intro _ a b
    ext y
    simp only [LinearMap.comp_apply, sndAt_apply, actL_apply, hH1e]
  · intro _ a b
    ext y
    simp only [LinearMap.comp_apply, sndAt_apply, actL_apply]
    exact cone_snd_e Y xs ys (hH1deg a) y b
  · intro _ a a'
    ext y
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, fstAt_apply, actL_apply,
      parity_smul Y (e_deg _), hH1e]
  · intro _ a a'
    ext y
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, fstAt_apply, actL_apply, smul_neg]
    rw [cone_fst_e Y xs ys (hH1deg a)]
  · intro _ b b'
    ext y
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, sndAt_apply, actL_apply,
      parity_smul Y (e_deg _), hGe]
  · intro _ b b'
    ext y
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, sndAt_apply, actL_apply, smul_neg]
    rw [cone_snd_e Y xs ys (hGdeg b)]

theorem exists_isMatHomotopy (hdeg : ∀ b a, σ b a ∈ gradeBy R D.degree 0)
    (hclosed : ∀ b a, liftDerivation R D.degree D.boundary (σ b a) = 0)
    (hr : ∀ b a, σ b a * vertexIdempotent R (xs a) = σ b a)
    (hl : ∀ b a, vertexIdempotent R (ys b) * σ b a = σ b a)
    (hY : (acyclic' D.algebra).leftOrthogonal ((toHomotopyCategory D.algebra).obj Y))
    (hbound : ∀ v : Fin n, ∃ top : ℤ, ∀ x : Quiver.TotalPath (Fin n), x.1 = v → pathWt D x ≤ top)
    (hZ : (matCone Y xs ys σ hdeg hclosed hr).Acyclic) :
    ∃ (yp : A → B → Y.M →ₗ[R] Y.M) (h : A → A → Y.M →ₗ[R] Y.M) (κ : B → B → Y.M →ₗ[R] Y.M),
      IsMatHomotopy (ι := Unit) (fun _ ↦ xs) (fun _ ↦ ys) (fun _ ↦ σ) Y (fun _ ↦ yp)
        (fun _ ↦ h) (fun _ ↦ κ) :=
  exists_isMatHomotopy_of_vertexProjective Y xs ys σ hdeg hclosed hr hl
    (vertexProjective_of_bound Y hY hbound) hZ

/-- Families of homogeneous elements of degree `m` in the summands `Y e_{x a}`. -/
def sumGrading {C : Type} (zs : C → Fin n) (m : ℤ) : Submodule R (C → Y.M) where
  carrier := {z | ∀ c, z c ∈ Y.grading m ∧ op (e (zs c)) • z c = z c}
  add_mem' {z w} hz hw := fun c ↦ ⟨Submodule.add_mem _ (hz c).1 (hw c).1, by
    simp only [Pi.add_apply, smul_add, (hz c).2, (hw c).2]⟩
  zero_mem' := fun c ↦ ⟨Submodule.zero_mem _, smul_zero _⟩
  smul_mem' r z hz := fun c ↦ ⟨Submodule.smul_mem _ r (hz c).1, by
    simp only [Pi.smul_apply, smul_comm _ r, (hz c).2]⟩

/-- The right action of the matrix `σ` on families. -/
def sigmaSum (z : B → Y.M) (a : A) : Y.M := ∑ b, op (σ b a) • z b

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem sigmaSum_mem (hdeg : ∀ b a, σ b a ∈ gradeBy R D.degree 0)
    (hr : ∀ b a, σ b a * vertexIdempotent R (xs a) = σ b a) {m : ℤ} {z : B → Y.M}
    (hz : z ∈ sumGrading Y ys m) : sigmaSum Y σ z ∈ sumGrading Y xs m := fun a ↦
  ⟨Submodule.sum_mem _ fun b _ ↦ smul_mem_of_deg_zero Y (hdeg b a) (hz b).1, by
    simp only [sigmaSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← mul_smul, ← op_mul, hr]⟩

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
/-- **The cone is acyclic when `σ` is bijective on cohomology**, stated on cycles: a cycle of the
`y`-summands whose image is a boundary is a boundary, and every cycle of the `x`-summands is the
image of a cycle up to a boundary. -/
theorem matCone_acyclic (hdeg : ∀ b a, σ b a ∈ gradeBy R D.degree 0)
    (hclosed : ∀ b a, liftDerivation R D.degree D.boundary (σ b a) = 0)
    (hr : ∀ b a, σ b a * vertexIdempotent R (xs a) = σ b a)
    (hinj : ∀ (m : ℤ) (z : B → Y.M), z ∈ sumGrading Y ys (m + 1) → (∀ b, Y.d (z b) = 0) →
      ∀ w ∈ sumGrading Y xs m, (∀ a, Y.d (w a) = sigmaSum Y σ z a) →
      ∃ v ∈ sumGrading Y ys m, ∀ b, Y.d (v b) = z b)
    (hsurj : ∀ (m : ℤ) (z : A → Y.M), z ∈ sumGrading Y xs m → (∀ a, Y.d (z a) = 0) →
      ∃ c ∈ sumGrading Y ys m, (∀ b, Y.d (c b) = 0) ∧
        ∃ w ∈ sumGrading Y xs (m - 1), ∀ a, z a = sigmaSum Y σ c a + Y.d (w a)) :
    (matCone Y xs ys σ hdeg hclosed hr).Acyclic := by
  intro m z hz hdz
  obtain ⟨z1, z2⟩ := z
  have hz1 : z1 ∈ sumGrading Y xs (m + 1) := fun a ↦ hz.1 a
  have hz2 : z2 ∈ sumGrading Y ys (m + 1 + 1) := fun b ↦ hz.2 b
  have hd1 : ∀ a, Y.d (z1 a) + sigmaSum Y σ z2 a = 0 := fun a ↦
    congrArg (fun w : (A → Y.M) × (B → Y.M) ↦ w.1 a) hdz
  have hd2 : ∀ b, Y.d (z2 b) = 0 := fun b ↦ neg_eq_zero.mp
    (congrArg (fun w : (A → Y.M) × (B → Y.M) ↦ w.2 b) hdz)
  obtain ⟨v, hv, hdv⟩ := hinj (m + 1) z2 hz2 hd2 (-z1) (Submodule.neg_mem _ hz1)
    fun a ↦ by rw [Pi.neg_apply, map_neg, neg_eq_iff_add_eq_zero]; exact hd1 a
  have hcyc : ∀ a, Y.d ((z1 + sigmaSum Y σ v) a) = 0 := fun a ↦ by
    simp only [Pi.add_apply, sigmaSum, map_add, map_sum,
      d_smul_of_closed Y (hdeg _ _) (hclosed _ _), hdv]
    exact hd1 a
  obtain ⟨c, hc, hdc, w, hw, hzw⟩ := hsurj (m + 1) _
    (Submodule.add_mem _ hz1 (sigmaSum_mem Y xs ys σ hdeg hr hv)) hcyc
  refine ⟨(w, c - v), ⟨fun a ↦ ?_, fun b ↦ ?_⟩, ?_⟩
  · simpa using hw a
  · exact Submodule.sub_mem (sumGrading Y ys (m + 1)) hc hv b
  · change coneD Y σ (w, c - v) = (z1, z2)
    ext a
    · have := hzw a
      simp only [Pi.add_apply] at this
      simp only [coneD_fst, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
      change Y.d (w a) + (sigmaSum Y σ c a - sigmaSum Y σ v a) = z1 a
      rw [eq_sub_of_add_eq this.symm]
      abel
    · simp only [coneD_snd, Pi.sub_apply, map_sub, hdc, hdv, zero_sub, neg_neg]

end Cone

end IntegralARC.Kernel

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule MulOpposite TauCeti TauCeti.PathAlgebra
  IntegralARC.Lift

variable {R : Type} [CommRing R] {n : ℕ} [Quiver.{0} (Fin n)] {D : QuiverDGData R (n := n)}

/-- Acyclic matrix cones give an extension for vertexwise projective modules. -/
theorem exists_restrict_iso_of_vertexProjective {ι : Type} {A B : ι → Type}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
    (xs : ∀ k, A k → Fin n) (ys : ∀ k, B k → Fin n) (σ : ∀ k, B k → A k → pathAlgebra R (Fin n))
    (hl : ∀ k b a, vertexIdempotent R (ys k b) * σ k b a = σ k b a)
    (hr : ∀ k b a, σ k b a * vertexIdempotent R (xs k a) = σ k b a)
    (hdeg : ∀ k b a, σ k b a ∈ gradeBy R D.degree 0)
    (hclosed : ∀ k b a, liftDerivation R D.degree D.boundary (σ k b a) = 0)
    (Y : DifferentialGradedModule.{0, 0, 0} D.algebra)
    (hp : VertexProjective Y)
    (hZ : ∀ k, (matCone Y (xs k) (ys k) (σ k) (hdeg k) (hclosed k) (hr k)).Acyclic) :
    ∃ Z : DifferentialGradedModule.{0, 0, 0} (matAlgebra xs ys D σ hl hr hdeg hclosed),
      Nonempty (restrictScalars (matHom xs ys D σ hl hr hdeg hclosed) Z ≅ Y) := by
  choose yp h κ hH using fun k ↦ exists_isMatHomotopy_of_vertexProjective Y (xs k) (ys k) (σ k) (hdeg k)
    (hclosed k) (hr k) (hl k) hp (hZ k)
  exact exists_restrict_iso_of_homotopy (Y := Y) hl hr hdeg hclosed (yp := yp) (h := h) (κ := κ)
    ⟨fun k ↦ (hH k).yp_bd (), fun k ↦ (hH k).h_bd (), fun k ↦ (hH k).κ_bd (),
      fun k ↦ (hH k).yp_tgt (), fun k ↦ (hH k).yp_src (), fun k ↦ (hH k).h_tgt (),
      fun k ↦ (hH k).h_src (), fun k ↦ (hH k).κ_tgt (), fun k ↦ (hH k).κ_src ()⟩

/-- **Local modules are restrictions.** A homotopically projective module whose matrix cones are
acyclic is the restriction of a module over the algebra with the matrix inverse blocks, when the
paths from each vertex have bounded degrees. -/
theorem exists_restrict_iso_of_acyclic {ι : Type} {A B : ι → Type}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
    (xs : ∀ k, A k → Fin n) (ys : ∀ k, B k → Fin n) (σ : ∀ k, B k → A k → pathAlgebra R (Fin n))
    (hl : ∀ k b a, vertexIdempotent R (ys k b) * σ k b a = σ k b a)
    (hr : ∀ k b a, σ k b a * vertexIdempotent R (xs k a) = σ k b a)
    (hdeg : ∀ k b a, σ k b a ∈ gradeBy R D.degree 0)
    (hclosed : ∀ k b a, liftDerivation R D.degree D.boundary (σ k b a) = 0)
    (Y : DifferentialGradedModule.{0, 0, 0} D.algebra)
    (hY : (acyclic' D.algebra).leftOrthogonal ((toHomotopyCategory D.algebra).obj Y))
    (hbound : ∀ v : Fin n, ∃ top : ℤ, ∀ x : Quiver.TotalPath (Fin n), x.1 = v → pathWt D x ≤ top)
    (hZ : ∀ k, (matCone Y (xs k) (ys k) (σ k) (hdeg k) (hclosed k) (hr k)).Acyclic) :
    ∃ Z : DifferentialGradedModule.{0, 0, 0} (matAlgebra xs ys D σ hl hr hdeg hclosed),
      Nonempty (restrictScalars (matHom xs ys D σ hl hr hdeg hclosed) Z ≅ Y) :=
  exists_restrict_iso_of_vertexProjective xs ys σ hl hr hdeg hclosed Y
    (vertexProjective_of_bound Y hY hbound) hZ

end IntegralARC.Kernel
