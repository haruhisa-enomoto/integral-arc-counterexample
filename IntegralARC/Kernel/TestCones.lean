module

public import IntegralARC.Kernel.ConeMaps
public import IntegralARC.Lift.FiniteDirectedResolution
public import StacksFrontier.Algebra.DifferentialGraded.Module.CompactFiniteProjective

/-! # Test cones of matrices

For a matrix `σ` of closed degree-zero elements `σ b a ∈ e_{y b} A e_{x a}` the left
multiplication `⊕ₐ e_{x a} A → ⊕_b e_{y b} A` is a DG map (`sigmaHom`), and its cone is the test
module `testCone`. If every morphism from the test cone to a shift of `Y` vanishes in the
homotopy category, then the right action of `σ` is bijective on the cohomology of the summands
`Y e_v`, stated on cycles (`testCone_inj`, `testCone_surj`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule MulOpposite IntegralARC.Lift DirectSum

variable {R : Type} [CommRing R] {A : FiniteDirectedDGA R}

section Maps

variable (Y : DifferentialGradedModule.{0, 0, 0} A.toDGA)

/-- The Leibniz rule for a homogeneous element and any algebra element. -/
theorem d_op_smul_any {n : ℤ} {y : Y.M} (hy : y ∈ Y.grading n) (a : A.toDGA.A) :
    Y.d (op a • y) = op a • Y.d y + (n.negOnePow : ℤ) • (op (A.toDGA.d a) • y) := by
  induction a using DirectSum.Decomposition.inductionOn A.toDGA.grading with
  | zero => simp
  | @homogeneous m a => exact Y.leibniz n m y a.1 hy a.2
  | add a b ha hb =>
    rw [MulOpposite.op_add, add_smul, map_add, ha, hb, map_add, MulOpposite.op_add]
    simp only [add_smul, smul_add]
    abel

/-- The element of `A` underlying an element of `e_i A`. -/
abbrev vpv {i : Fin A.numVertices} (x : (A.vertexProj i).M) : A.toDGA.A :=
  (A.vertexProjSubmodule i).subtype x

/-- The map `x ↦ c x` on `e_i A`. -/
def vpMap (i : Fin A.numVertices) (c : Y.M) : (A.vertexProj i).M →ₗ[R] Y.M where
  toFun x := op (vpv x) • c
  map_add' x y := by
    change op (vpv x + vpv y) • c = _
    rw [MulOpposite.op_add, add_smul]
  map_smul' r x := by
    change op (r • vpv x) • c = r • (op (vpv x) • c)
    rw [op_smul, smul_assoc]

theorem vpMap_apply (i : Fin A.numVertices) (c : Y.M) (x : (A.vertexProj i).M) :
    vpMap Y i c x = op (vpv x) • c := rfl

theorem vpMap_mem (i : Fin A.numVertices) {n : ℤ} {c : Y.M} (hc : c ∈ Y.grading n) :
    vpMap Y i c ∈ HomogeneousMap A.toDGA (A.vertexProj i) Y n := by
  refine ⟨fun p x hx ↦ ?_, fun a x ↦ ?_⟩
  · rw [vpMap_apply, add_comm]
    exact Y.smul_mem n p c _ hc hx
  · change op (vpv x * a) • c = op a • op (vpv x) • c
    rw [op_mul, mul_smul]

theorem vpMap_d (i : Fin A.numVertices) {n : ℤ} {c : Y.M} (hc : c ∈ Y.grading n)
    (x : (A.vertexProj i).M) :
    Y.d (vpMap Y i c x) = vpMap Y i (Y.d c) x +
      (n.negOnePow : ℤ) • vpMap Y i c ((A.vertexProj i).d x) :=
  d_op_smul_any Y hc (vpv x)

/-- The generator `e_i` of `e_i A`. -/
def vpGen (i : Fin A.numVertices) : (A.vertexProj i).M := ⟨A.idem i, A.idem_self i⟩

theorem vpMap_gen (i : Fin A.numVertices) {c : Y.M} (hc : op (A.idem i) • c = c) :
    vpMap Y i c (vpGen i) = c := by
  rw [vpMap_apply]
  exact hc

theorem d_vpGen (i : Fin A.numVertices) : (A.vertexProj i).d (vpGen i) = 0 :=
  Subtype.ext (A.idem_d i)

theorem vpGen_mem (i : Fin A.numVertices) : vpGen i ∈ (A.vertexProj i).grading 0 :=
  A.idem_deg0 i

variable {ι : Type} [Fintype ι] [DecidableEq ι] (N : ι → DifferentialGradedModule.{0, 0, 0} A.toDGA)

/-- A family of linear maps out of the summands, on the direct sum. -/
def dsMap (h : ∀ i, (N i).M →ₗ[R] Y.M) : (directSumObj N).M →ₗ[R] Y.M :=
  DirectSum.toModule R ι Y.M h

omit [Fintype ι] in
theorem dsMap_lof (h : ∀ i, (N i).M →ₗ[R] Y.M) (i : ι) (x : (N i).M) :
    dsMap Y N h (DirectSum.lof R ι (fun i ↦ (N i).M) i x) = h i x := by
  show DirectSum.toModule R ι Y.M h (DirectSum.lof R ι (fun i ↦ (N i).M) i x) = h i x
  exact DirectSum.toModule_lof (R := R) (M := fun i ↦ (N i).M) i x

theorem dsMap_apply (h : ∀ i, (N i).M →ₗ[R] Y.M) (x : (directSumObj N).M) :
    dsMap Y N h x = ∑ i, h i ((show ⨁ i, (N i).M from x) i) := by
  conv_lhs => rw [← DirectSum.sum_univ_of (show ⨁ i, (N i).M from x)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ dsMap_lof Y N h i _

theorem dsMap_mem {n : ℤ} {h : ∀ i, (N i).M →ₗ[R] Y.M}
    (hh : ∀ i, h i ∈ HomogeneousMap A.toDGA (N i) Y n) :
    dsMap Y N h ∈ HomogeneousMap A.toDGA (directSumObj N) Y n := by
  refine ⟨fun p x hx ↦ ?_, fun a x ↦ ?_⟩
  · rw [dsMap_apply]
    exact Submodule.sum_mem _ fun i _ ↦ (hh i).1 p _ (hx i)
  · rw [dsMap_apply, dsMap_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (hh i).2]
    rfl

/-- A homogeneous map out of a sum of vertex projectives vanishing on the generators vanishes. -/
theorem ds_ext {Z : DifferentialGradedModule.{0, 0, 0} A.toDGA} (vs : ι → Fin A.numVertices)
    {n : ℤ} (ψ : HomogeneousMap A.toDGA (directSumObj fun i ↦ A.vertexProj (vs i)) Z n)
    (h : ∀ i, ψ.val (DirectSum.lof R ι (fun i ↦ (A.vertexProj (vs i)).M) i (vpGen (vs i))) = 0) :
    ψ.val = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.zero_apply]
  let x' : ⨁ i, (A.vertexProj (vs i)).M := x
  change ψ.val x' = 0
  rw [← DirectSum.sum_univ_of x', map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hx : DirectSum.of (fun i ↦ (A.vertexProj (vs i)).M) i (x' i) =
      op (vpv (x' i)) • DirectSum.of (fun i ↦ (A.vertexProj (vs i)).M) i (vpGen (vs i)) := by
    rw [op_smul_of]
    congr 1
    exact Subtype.ext (x' i).2.symm
  rw [hx]
  have := ψ.2.2 (vpv (x' i)) (DirectSum.of (fun i ↦ (A.vertexProj (vs i)).M) i (vpGen (vs i)))
  rw [this]
  have h0 := h i
  change ψ.val (DirectSum.of _ i (vpGen (vs i))) = 0 at h0
  rw [h0, smul_zero]

end Maps

section Sigma

variable {p q : ℕ} (xs : Fin p → Fin A.numVertices) (ys : Fin q → Fin A.numVertices)
  (σ : Fin q → Fin p → A.toDGA.A)

theorem mul_d_of_closed {s : A.toDGA.A} (hdeg : s ∈ A.toDGA.grading 0) (hd : A.toDGA.d s = 0)
    (y : A.toDGA.A) : s * A.toDGA.d y = A.toDGA.d (s * y) := by
  induction y using DirectSum.Decomposition.inductionOn A.toDGA.grading with
  | zero => simp
  | @homogeneous m y =>
    rw [A.toDGA.leibniz 0 m s y.1 hdeg y.2, hd, zero_mul, zero_add, Int.negOnePow_zero,
      Units.val_one, one_smul]
  | add y z hy hz => rw [map_add, mul_add, hy, hz, mul_add, map_add]

/-- Left multiplication by a closed degree-zero element `s ∈ e_j A`. -/
def lmulHom {i j : Fin A.numVertices} (s : A.toDGA.A) (hs : A.idem j * s = s)
    (hdeg : s ∈ A.toDGA.grading 0) (hd : A.toDGA.d s = 0) :
    A.vertexProj i ⟶ A.vertexProj j where
  toFun :=
    { toFun := fun x ↦ ⟨s * vpv x, by
        change A.idem j * (s * vpv x) = _
        rw [← mul_assoc, hs]⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add s _ _)
      map_smul' := fun r x ↦ Subtype.ext (mul_smul_comm r s _) }
  map_smul x a := Subtype.ext (mul_assoc s _ a).symm
  map_grading n x hx := by
    change s * vpv x ∈ A.toDGA.grading n
    have h := SetLike.mul_mem_graded hdeg hx
    rw [zero_add] at h
    exact h
  map_d := LinearMap.ext fun x ↦ Subtype.ext (mul_d_of_closed hdeg hd (vpv x))

theorem lmulHom_apply {i j : Fin A.numVertices} (s : A.toDGA.A) (hs : A.idem j * s = s)
    (hdeg : s ∈ A.toDGA.grading 0) (hd : A.toDGA.d s = 0) (x : (A.vertexProj i).M) :
    vpv ((lmulHom (i := i) s hs hdeg hd).toFun x) = s * vpv x := rfl

variable (hl : ∀ b a, A.idem (ys b) * σ b a = σ b a)
  (hdeg : ∀ b a, σ b a ∈ A.toDGA.grading 0) (hd : ∀ b a, A.toDGA.d (σ b a) = 0)

/-- The left multiplication by `σ` between sums of vertex projectives. -/
def sigmaHom : directSumObj (fun a ↦ A.vertexProj (xs a)) ⟶
    directSumObj (fun b ↦ A.vertexProj (ys b)) :=
  directSumDesc _ fun a ↦ ∑ b, lmulHom (σ b a) (hl b a) (hdeg b a) (hd b a) ≫
    directSumInj (fun b ↦ A.vertexProj (ys b)) b

/-- **The test cone of `σ`.** -/
abbrev testCone : DifferentialGradedModule.{0, 0, 0} A.toDGA :=
  coneModule (sigmaHom xs ys σ hl hdeg hd)

theorem sigmaHom_gen (hr : ∀ b a, σ b a * A.idem (xs a) = σ b a) (a : Fin p) :
    (sigmaHom xs ys σ hl hdeg hd).toFun
        (DirectSum.lof R (Fin p) (fun a ↦ (A.vertexProj (xs a)).M) a (vpGen (xs a))) =
      ∑ b, DirectSum.lof R (Fin q) (fun b ↦ (A.vertexProj (ys b)).M) b
        ⟨σ b a, by change A.idem (ys b) * σ b a = σ b a; exact hl b a⟩ := by
  change directSumDescLinear _ _ _ = _
  rw [directSumDescLinear_lof, sum_toFun_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  change DirectSum.lof R (Fin q) (fun b ↦ (A.vertexProj (ys b)).M) b _ = _
  congr 1
  exact Subtype.ext (by
    change σ b a * A.idem (xs a) = σ b a
    exact hr b a)

theorem sigmaHom_apply_gen_dsMap (hr : ∀ b a, σ b a * A.idem (xs a) = σ b a)
    (Y : DifferentialGradedModule.{0, 0, 0} A.toDGA) (c : Fin q → Y.M) (a : Fin p) :
    dsMap Y _ (fun b ↦ vpMap Y (ys b) (c b)) ((sigmaHom xs ys σ hl hdeg hd).toFun
        (DirectSum.lof R (Fin p) (fun a ↦ (A.vertexProj (xs a)).M) a (vpGen (xs a)))) =
      ∑ b, op (σ b a) • c b := by
  rw [sigmaHom_gen xs ys σ hl hdeg hd hr, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact (dsMap_lof Y _ _ b _).trans rfl

/-- A homogeneous map out of the test cone vanishing on the generators vanishes. -/
theorem testCone_ext {Z : DifferentialGradedModule.{0, 0, 0} A.toDGA} {n : ℤ}
    (ψ : HomogeneousMap A.toDGA (testCone xs ys σ hl hdeg hd) Z n)
    (h1 : ∀ b, ψ.val (DirectSum.lof R (Fin q) (fun b ↦ (A.vertexProj (ys b)).M) b
      (vpGen (ys b)), 0) = 0)
    (h2 : ∀ a, ψ.val (0, DirectSum.lof R (Fin p) (fun a ↦ (A.vertexProj (xs a)).M) a
      (vpGen (xs a))) = 0) :
    ψ.val = 0 := by
  have e1 := ds_ext ys (Z := Z) (n := n) ⟨ψ.val ∘ₗ LinearMap.inl R _ _, fun i l hl ↦
      ψ.2.1 i (l, 0) ((coneGrading_mem i (l, 0)).mpr ⟨hl, Submodule.zero_mem _⟩), fun a l ↦ by
      have h := ψ.2.2 a ((l, 0) : (testCone xs ys σ hl hdeg hd).M)
      have he : (op a • ((l, 0) : (testCone xs ys σ hl hdeg hd).M)) =
          ((op a • l, 0) : _ × _) := Prod.ext rfl (smul_zero _)
      exact (congrArg ψ.val he).symm.trans h⟩ h1
  have e2 := ds_ext xs (Z := Z) (n := n - 1) ⟨ψ.val ∘ₗ LinearMap.inr R _ _, fun i k hk ↦ by
      have := ψ.2.1 (i - 1) (0, k) ((coneGrading_mem (i - 1) (0, k)).mpr
        ⟨Submodule.zero_mem _, by rwa [sub_add_cancel]⟩)
      rwa [show i - 1 + n = i + (n - 1) by ring] at this, fun a k ↦ by
      have h := ψ.2.2 a ((0, k) : (testCone xs ys σ hl hdeg hd).M)
      have he : (op a • ((0, k) : (testCone xs ys σ hl hdeg hd).M)) =
          ((0, op a • k) : _ × _) := Prod.ext (smul_zero _) rfl
      exact (congrArg ψ.val he).symm.trans h⟩ h2
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨l, k⟩ : (directSumObj fun b ↦ A.vertexProj (ys b)).M ×
      (directSumObj fun a ↦ A.vertexProj (xs a)).M := x
  have hsum := map_add ψ.val ((l, 0) : (testCone xs ys σ hl hdeg hd).M)
    ((0, k) : (testCone xs ys σ hl hdeg hd).M)
  have hx : ((l, 0) : (testCone xs ys σ hl hdeg hd).M) +
      ((0, k) : (testCone xs ys σ hl hdeg hd).M) = ((l, k) : _ × _) :=
    Prod.ext (add_zero _) (zero_add _)
  rw [hx] at hsum
  have a1 : ψ.val ((l, 0) : (testCone xs ys σ hl hdeg hd).M) = 0 := LinearMap.congr_fun e1 l
  have a2 : ψ.val ((0, k) : (testCone xs ys σ hl hdeg hd).M) = 0 := LinearMap.congr_fun e2 k
  exact hsum.trans ((congrArg₂ (· + ·) a1 a2).trans (add_zero 0))

end Sigma

end IntegralARC.Kernel

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule MulOpposite IntegralARC.Lift DirectSum

variable {R : Type} [CommRing R] {A : FiniteDirectedDGA R}

section Local

variable {p q : ℕ} (xs : Fin p → Fin A.numVertices) (ys : Fin q → Fin A.numVertices)
  (σ : Fin q → Fin p → A.toDGA.A) (hl : ∀ b a, A.idem (ys b) * σ b a = σ b a)
  (hdeg : ∀ b a, σ b a ∈ A.toDGA.grading 0) (hd : ∀ b a, A.toDGA.d (σ b a) = 0)
  (Y : DifferentialGradedModule.{0, 0, 0} A.toDGA)

theorem dsObj_d_lof {ι : Type} [Fintype ι] [DecidableEq ι]
    (N : ι → DifferentialGradedModule.{0, 0, 0} A.toDGA) (i : ι) (x : (N i).M) :
    (directSumObj N).d (DirectSum.lof R ι (fun i ↦ (N i).M) i x) =
      DirectSum.lof R ι (fun i ↦ (N i).M) i ((N i).d x) :=
  (LinearMap.congr_fun (directSumInj N i).map_d x).symm

/-- **Closed maps out of the test cone** from cycles `z` of the `y`-summands and elements `w`
of the `x`-summands with `d w = ± σ z`. -/
theorem exists_testConeHom (hr : ∀ b a, σ b a * A.idem (xs a) = σ b a) {n : ℤ} (z : Fin q → Y.M) (w : Fin p → Y.M)
    (hz : ∀ b, z b ∈ Y.grading n) (hw : ∀ a, w a ∈ Y.grading (n - 1))
    (hze : ∀ b, op (A.idem (ys b)) • z b = z b) (hwe : ∀ a, op (A.idem (xs a)) • w a = w a)
    (hdz : ∀ b, Y.d (z b) = 0)
    (hdw : ∀ a, Y.d (w a) = (n.negOnePow : ℤ) • ∑ b, op (σ b a) • z b) :
    ∃ F : testCone xs ys σ hl hdeg hd ⟶ Y.shift n,
      F.toFun = coneMap _ (dsMap Y _ fun b ↦ vpMap Y (ys b) (z b))
        (dsMap Y _ fun a ↦ vpMap Y (xs a) (w a)) := by
  have hg := dsMap_mem Y (fun b ↦ A.vertexProj (ys b)) fun b ↦ vpMap_mem Y (ys b) (hz b)
  have hκ := dsMap_mem Y (fun a ↦ A.vertexProj (xs a)) fun a ↦ vpMap_mem Y (xs a) (hw a)
  refine (homogeneousMapDifferential_eq_zero_iff_exists_hom_shift A.toDGA _ Y n
    ⟨_, coneMap_mem (sigmaHom xs ys σ hl hdeg hd) hg hκ⟩).mp (Subtype.ext ?_)
  set gY := dsMap Y (fun b ↦ A.vertexProj (ys b)) (fun b ↦ vpMap Y (ys b) (z b)) with hgY
  set κX := dsMap Y (fun a ↦ A.vertexProj (xs a)) (fun a ↦ vpMap Y (xs a) (w a)) with hκX
  set f := sigmaHom xs ys σ hl hdeg hd
  refine testCone_ext xs ys σ hl hdeg hd _ (fun b ↦ ?_) (fun a ↦ ?_)
  · change Y.d (gY (DirectSum.lof R (Fin q) _ b (vpGen (ys b))) + κX 0) -
      DifferentialGraded.gradedSign R n • (gY ((directSumObj fun b ↦ A.vertexProj (ys b)).d
        (DirectSum.lof R (Fin q) _ b (vpGen (ys b))) + f.toFun 0) +
        κX (-(directSumObj fun a ↦ A.vertexProj (xs a)).d 0)) = 0
    rw [dsObj_d_lof, d_vpGen]
    simp only [map_zero, add_zero, neg_zero, smul_zero, sub_zero]
    rw [hgY, dsMap_lof, vpMap_gen Y _ (hze b), hdz]
  · change Y.d (gY 0 + κX (DirectSum.lof R (Fin p) _ a (vpGen (xs a)))) -
      DifferentialGraded.gradedSign R n • (gY ((directSumObj fun b ↦ A.vertexProj (ys b)).d 0 +
        f.toFun (DirectSum.lof R (Fin p) _ a (vpGen (xs a)))) +
        κX (-(directSumObj fun a ↦ A.vertexProj (xs a)).d
          (DirectSum.lof R (Fin p) _ a (vpGen (xs a))))) = 0
    rw [dsObj_d_lof, d_vpGen]
    simp only [map_zero, add_zero, zero_add, neg_zero]
    rw [hκX, dsMap_lof, vpMap_gen Y _ (hwe a), hgY,
      sigmaHom_apply_gen_dsMap xs ys σ hl hdeg hd hr, hdw, ← DifferentialGraded.intCast_negOnePow,
      Int.cast_smul_eq_zsmul, sub_self]

theorem sigmaHom_gen_map (hr : ∀ b a, σ b a * A.idem (xs a) = σ b a)
    {Z : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (G : (directSumObj fun b ↦ A.vertexProj (ys b)).M →ₗ[R] Z.M)
    (hG : ∀ (c : A.toDGA.A) x, G (op c • x) = op c • G x) (a : Fin p) :
    G ((sigmaHom xs ys σ hl hdeg hd).toFun
        (DirectSum.lof R (Fin p) (fun a ↦ (A.vertexProj (xs a)).M) a (vpGen (xs a)))) =
      ∑ b, op (σ b a) • G (DirectSum.lof R (Fin q) (fun b ↦ (A.vertexProj (ys b)).M) b
        (vpGen (ys b))) := by
  rw [sigmaHom_gen xs ys σ hl hdeg hd hr, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← hG]
  congr 1
  refine (congrArg (DirectSum.of (fun b ↦ (A.vertexProj (ys b)).M) b) ?_).trans
    (op_smul_of (fun b ↦ A.vertexProj (ys b)) b (vpGen (ys b)) (σ b a)).symm
  exact Subtype.ext (hl b a).symm

theorem lof_vpGen_mem {ι : Type} [DecidableEq ι] (vs : ι → Fin A.numVertices) (i : ι) :
    DirectSum.lof R ι (fun i ↦ (A.vertexProj (vs i)).M) i (vpGen (vs i)) ∈
      (directSumObj fun i ↦ A.vertexProj (vs i)).grading 0 :=
  lof_mem_directSumGrading _ i (vpGen_mem (vs i))

theorem e_smul_lof_vpGen {ι : Type} [DecidableEq ι] (vs : ι → Fin A.numVertices) (i : ι) :
    op (A.idem (vs i)) • (show (directSumObj fun i ↦ A.vertexProj (vs i)).M from
      DirectSum.lof R ι (fun i ↦ (A.vertexProj (vs i)).M) i (vpGen (vs i))) =
      DirectSum.lof R ι (fun i ↦ (A.vertexProj (vs i)).M) i (vpGen (vs i)) := by
  refine (op_smul_of (fun i ↦ A.vertexProj (vs i)) i (vpGen (vs i)) (A.idem (vs i))).trans
    (congrArg (DirectSum.of (fun i ↦ (A.vertexProj (vs i)).M) i) ?_)
  exact Subtype.ext (A.idem_self (vs i))

/-- **Locality gives injectivity on cohomology**: a cycle family of the `y`-summands whose image
under `σ` is a boundary is a boundary. -/
theorem testCone_inj (hr : ∀ b a, σ b a * A.idem (xs a) = σ b a)
    (hloc : ∀ (n : ℤ) (F : testCone xs ys σ hl hdeg hd ⟶ Y.shift n),
      (toHomotopyCategory A.toDGA).map F = 0)
    (m : ℤ) (z : Fin q → Y.M) (hz : ∀ b, z b ∈ Y.grading (m + 1))
    (hze : ∀ b, op (A.idem (ys b)) • z b = z b) (hdz : ∀ b, Y.d (z b) = 0)
    (w : Fin p → Y.M) (hw : ∀ a, w a ∈ Y.grading m) (hwe : ∀ a, op (A.idem (xs a)) • w a = w a)
    (hdw : ∀ a, Y.d (w a) = ∑ b, op (σ b a) • z b) :
    ∃ v : Fin q → Y.M, (∀ b, v b ∈ Y.grading m) ∧ (∀ b, op (A.idem (ys b)) • v b = v b) ∧
      ∀ b, Y.d (v b) = z b := by
  have hw' : ∀ a, ((m + 1).negOnePow : ℤ) • w a ∈ Y.grading (m + 1 - 1) := fun a ↦ by
    rw [add_sub_cancel_right]
    exact Submodule.smul_of_tower_mem _ _ (hw a)
  obtain ⟨F, hF⟩ := exists_testConeHom xs ys σ hl hdeg hd Y hr (n := m + 1) z
    (fun a ↦ ((m + 1).negOnePow : ℤ) • w a) hz hw' hze (fun a ↦ by rw [smul_comm, hwe]) hdz
    (fun a ↦ by rw [map_zsmul, hdw])
  obtain ⟨G, hG, T, hT, hGeq, -⟩ := exists_cone_primitive _
    (dsMap_mem Y (fun b ↦ A.vertexProj (ys b)) fun b ↦ vpMap_mem Y (ys b) (hz b))
    (dsMap_mem Y (fun a ↦ A.vertexProj (xs a)) fun a ↦ vpMap_mem Y (xs a) (hw' a)) hF (hloc _ F)
  refine ⟨fun b ↦ G (DirectSum.lof R (Fin q) _ b (vpGen (ys b))), fun b ↦ ?_, fun b ↦ ?_,
    fun b ↦ ?_⟩
  · have := hG.1 0 _ (lof_vpGen_mem ys b)
    rwa [show (0 : ℤ) + (m + 1 - 1) = m by ring] at this
  · rw [← hG.2, e_smul_lof_vpGen]
  · have := hGeq (DirectSum.lof R (Fin q) _ b (vpGen (ys b)))
    rw [dsObj_d_lof, d_vpGen, map_zero, map_zero, smul_zero, add_zero, dsMap_lof,
      vpMap_gen Y _ (hze b)] at this
    exact this.symm

/-- **Locality gives surjectivity on cohomology**: every cycle family of the `x`-summands is the
image under `σ` of a cycle family up to a boundary. -/
theorem testCone_surj (hr : ∀ b a, σ b a * A.idem (xs a) = σ b a)
    (hloc : ∀ (n : ℤ) (F : testCone xs ys σ hl hdeg hd ⟶ Y.shift n),
      (toHomotopyCategory A.toDGA).map F = 0)
    (m : ℤ) (z : Fin p → Y.M) (hz : ∀ a, z a ∈ Y.grading m)
    (hze : ∀ a, op (A.idem (xs a)) • z a = z a) (hdz : ∀ a, Y.d (z a) = 0) :
    ∃ c : Fin q → Y.M, (∀ b, c b ∈ Y.grading m) ∧ (∀ b, op (A.idem (ys b)) • c b = c b) ∧
      (∀ b, Y.d (c b) = 0) ∧ ∃ w : Fin p → Y.M, (∀ a, w a ∈ Y.grading (m - 1)) ∧
        (∀ a, op (A.idem (xs a)) • w a = w a) ∧
        ∀ a, z a = ∑ b, op (σ b a) • c b + Y.d (w a) := by
  set s : ℤ := ((m + 1).negOnePow : ℤ) with hs
  have hss : s • s = 1 := by
    rw [hs, smul_eq_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hz' : ∀ a, s • z a ∈ Y.grading (m + 1 - 1) := fun a ↦ by
    rw [add_sub_cancel_right]
    exact Submodule.smul_of_tower_mem _ _ (hz a)
  obtain ⟨F, hF⟩ := exists_testConeHom xs ys σ hl hdeg hd Y hr (n := m + 1) (fun _ ↦ 0)
    (fun a ↦ s • z a) (fun _ ↦ Submodule.zero_mem _) hz' (fun _ ↦ smul_zero _)
    (fun a ↦ by rw [smul_comm, hze]) (fun _ ↦ map_zero _)
    (fun a ↦ by simp only [map_zsmul, hdz, smul_zero, Finset.sum_const_zero])
  obtain ⟨G, hG, T, hT, hGeq, hTeq⟩ := exists_cone_primitive _
    (dsMap_mem Y (fun b ↦ A.vertexProj (ys b)) fun b ↦ vpMap_mem Y (ys b)
      (Submodule.zero_mem (Y.grading (m + 1))))
    (dsMap_mem Y (fun a ↦ A.vertexProj (xs a)) fun a ↦ vpMap_mem Y (xs a) (hz' a)) hF (hloc _ F)
  refine ⟨fun b ↦ G (DirectSum.lof R (Fin q) _ b (vpGen (ys b))), fun b ↦ ?_, fun b ↦ ?_,
    fun b ↦ ?_, fun a ↦ s • T (DirectSum.lof R (Fin p) _ a (vpGen (xs a))), fun a ↦ ?_,
    fun a ↦ ?_, fun a ↦ ?_⟩
  · have := hG.1 0 _ (lof_vpGen_mem ys b)
    rwa [show (0 : ℤ) + (m + 1 - 1) = m by ring] at this
  · rw [← hG.2, e_smul_lof_vpGen]
  · have := hGeq (DirectSum.lof R (Fin q) _ b (vpGen (ys b)))
    rw [dsObj_d_lof, d_vpGen, map_zero, map_zero, smul_zero, add_zero, dsMap_lof,
      vpMap_apply, smul_zero] at this
    exact this.symm
  · have := hT.1 0 _ (lof_vpGen_mem xs a)
    rw [show (0 : ℤ) + (m + 1 - 1 - 1) = m - 1 by ring] at this
    exact Submodule.smul_of_tower_mem _ _ this
  · rw [smul_comm, ← hT.2, e_smul_lof_vpGen]
  · have := hTeq (DirectSum.lof R (Fin p) _ a (vpGen (xs a)))
    rw [dsObj_d_lof, d_vpGen, map_zero, map_zero, sub_zero, dsMap_lof, vpMap_gen Y _ (by
      rw [smul_comm, hze]), sigmaHom_gen_map xs ys σ hl hdeg hd hr G hG.2] at this
    rw [← hs] at this
    have hss' : s * s = 1 := hss
    calc z a = s • (s • z a) := by rw [smul_smul, hss', one_smul]
      _ = _ := by
        rw [this, smul_add, smul_smul, hss', one_smul, add_comm]
        simp only [map_zsmul]

theorem comp_hom_mem {K L Z : DifferentialGradedModule.{0, 0, 0} A.toDGA} (f : K ⟶ L) {n : ℤ}
    {G : L.M →ₗ[R] Z.M} (hG : G ∈ HomogeneousMap A.toDGA L Z n) :
    G ∘ₗ f.toFun ∈ HomogeneousMap A.toDGA K Z n :=
  ⟨fun i x hx ↦ hG.1 i _ (f.map_grading i x hx), fun a x ↦ by
    change G (f.toFun (op a • x)) = op a • G (f.toFun x)
    rw [f.map_smul, hG.2]⟩

theorem hmd_mem {K Z : DifferentialGradedModule.{0, 0, 0} A.toDGA} {n : ℤ}
    (G : HomogeneousMap A.toDGA K Z (n - 1)) :
    (homogeneousMapDifferential A.toDGA G).val ∈ HomogeneousMap A.toDGA K Z n := by
  have h := (homogeneousMapDifferential A.toDGA G).2
  generalize (homogeneousMapDifferential A.toDGA G).val = x at h
  rwa [sub_add_cancel] at h

/-- **Primitives give null-homotopies**: a closed map out of the test cone whose generator values
have primitives vanishes in the homotopy category. -/
theorem testCone_null (hr : ∀ b a, σ b a * A.idem (xs a) = σ b a) (m : ℤ)
    (hprim : ∀ (c : Fin q → Y.M) (w : Fin p → Y.M), (∀ b, c b ∈ Y.grading m) →
      (∀ b, op (A.idem (ys b)) • c b = c b) → (∀ b, Y.d (c b) = 0) →
      (∀ a, w a ∈ Y.grading (m - 1)) → (∀ a, op (A.idem (xs a)) • w a = w a) →
      (∀ a, Y.d (w a) = (m.negOnePow : ℤ) • ∑ b, op (σ b a) • c b) →
      ∃ u : Fin q → Y.M, (∀ b, u b ∈ Y.grading (m - 1)) ∧
        (∀ b, op (A.idem (ys b)) • u b = u b) ∧ (∀ b, Y.d (u b) = c b) ∧
        ∃ t : Fin p → Y.M, (∀ a, t a ∈ Y.grading (m - 1 - 1)) ∧
          (∀ a, op (A.idem (xs a)) • t a = t a) ∧
          ∀ a, w a = Y.d (t a) + (m.negOnePow : ℤ) • ∑ b, op (σ b a) • u b)
    (F : testCone xs ys σ hl hdeg hd ⟶ Y.shift m) :
    (toHomotopyCategory A.toDGA).map F = 0 := by
  let Lq := directSumObj fun b ↦ A.vertexProj (ys b)
  let Kp := directSumObj fun a ↦ A.vertexProj (xs a)
  let f := sigmaHom xs ys σ hl hdeg hd
  let gy : Fin q → Lq.M := fun b ↦ DirectSum.lof R (Fin q) _ b (vpGen (ys b))
  let gx : Fin p → Kp.M := fun a ↦ DirectSum.lof R (Fin p) _ a (vpGen (xs a))
  have hFmem : F.toFun ∈ HomogeneousMap A.toDGA (testCone xs ys σ hl hdeg hd) Y m :=
    ⟨fun i x hx ↦ F.map_grading i x hx, fun a x ↦ F.map_smul x a⟩
  let f0 : HomogeneousMap A.toDGA (testCone xs ys σ hl hdeg hd) Y m := ⟨F.toFun, hFmem⟩
  have hFcl : homogeneousMapDifferential A.toDGA f0 = 0 :=
    (homogeneousMapDifferential_eq_zero_iff_exists_hom_shift _ _ Y m f0).mpr ⟨F, rfl⟩
  let F1 : Lq.M →ₗ[R] Y.M := F.toFun ∘ₗ LinearMap.inl R Lq.M Kp.M
  have hF1 : ∀ (a : A.toDGA.A) x, F1 (op a • x) = op a • F1 x := fun a x ↦ by
    have h := F.map_smul ((x, 0) : (testCone xs ys σ hl hdeg hd).M) a
    have he : (op a • ((x, 0) : (testCone xs ys σ hl hdeg hd).M)) =
        ((op a • x, 0) : Lq.M × Kp.M) := Prod.ext rfl (smul_zero _)
    exact (congrArg F.toFun he).symm.trans h
  let c : Fin q → Y.M := fun b ↦ F1 (gy b)
  let w : Fin p → Y.M := fun a ↦ f0.val ((0, gx a) : Lq.M × Kp.M)
  have hc : ∀ b, c b ∈ Y.grading m := fun b ↦ by
    have := F.map_grading 0 ((gy b, 0) : Lq.M × Kp.M) ((coneGrading_mem 0 _).mpr
      ⟨lof_vpGen_mem ys b, Submodule.zero_mem _⟩)
    change c b ∈ Y.grading (0 + m) at this
    rwa [zero_add] at this
  have hw : ∀ a, w a ∈ Y.grading (m - 1) := fun a ↦ by
    have := F.map_grading (-1) ((0, gx a) : Lq.M × Kp.M) ((coneGrading_mem (-1) _).mpr
      ⟨Submodule.zero_mem _, by rw [neg_add_cancel]; exact lof_vpGen_mem xs a⟩)
    change w a ∈ Y.grading (-1 + m) at this
    rwa [show -1 + m = m - 1 by ring] at this
  have hce : ∀ b, op (A.idem (ys b)) • c b = c b := fun b ↦ by
    rw [← hF1]
    exact congrArg F1 (e_smul_lof_vpGen ys b)
  have hwe : ∀ a, op (A.idem (xs a)) • w a = w a := fun a ↦ by
    have h := F.map_smul ((0, gx a) : (testCone xs ys σ hl hdeg hd).M) (A.idem (xs a))
    have he : (op (A.idem (xs a)) • ((0, gx a) : (testCone xs ys σ hl hdeg hd).M)) =
        ((0, gx a) : Lq.M × Kp.M) := Prod.ext (smul_zero _) (e_smul_lof_vpGen xs a)
    exact h.symm.trans (congrArg F.toFun he)
  have hdc : ∀ b, Y.d (c b) = 0 := fun b ↦ by
    have := LinearMap.congr_fun (congrArg Subtype.val hFcl) ((gy b, 0) : Lq.M × Kp.M)
    change Y.d (c b) - DifferentialGraded.gradedSign R m • f0.val
      ((Lq.d (gy b) + f.toFun 0, -Kp.d 0) : Lq.M × Kp.M) = 0 at this
    rw [dsObj_d_lof, d_vpGen, map_zero, map_zero, map_zero, add_zero, neg_zero] at this
    have h0 : ((0, 0) : Lq.M × Kp.M) = (0 : (testCone xs ys σ hl hdeg hd).M) := rfl
    rw [h0, map_zero, smul_zero, sub_zero] at this
    exact this
  have hdw : ∀ a, Y.d (w a) = (m.negOnePow : ℤ) • ∑ b, op (σ b a) • c b := fun a ↦ by
    have := LinearMap.congr_fun (congrArg Subtype.val hFcl) ((0, gx a) : Lq.M × Kp.M)
    change Y.d (w a) - DifferentialGraded.gradedSign R m • f0.val
      ((Lq.d 0 + f.toFun (gx a), -Kp.d (gx a)) : Lq.M × Kp.M) = 0 at this
    rw [dsObj_d_lof, d_vpGen, map_zero, map_zero, zero_add, neg_zero] at this
    have h1 : f0.val ((f.toFun (gx a), 0) : Lq.M × Kp.M) = ∑ b, op (σ b a) • c b :=
      sigmaHom_gen_map xs ys σ hl hdeg hd hr F1 hF1 a
    rw [h1, ← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul] at this
    exact sub_eq_zero.mp this
  obtain ⟨u, hu, hue, hdu, t, ht, hte, hwt⟩ := hprim c w hc hce hdc hw hwe hdw
  -- `F` is the cone map of its generator values
  let g := dsMap Y (fun b ↦ A.vertexProj (ys b)) fun b ↦ vpMap Y (ys b) (c b)
  let κ := dsMap Y (fun a ↦ A.vertexProj (xs a)) fun a ↦ vpMap Y (xs a) (w a)
  have hg := dsMap_mem Y (fun b ↦ A.vertexProj (ys b)) fun b ↦ vpMap_mem Y (ys b) (hc b)
  have hκ := dsMap_mem Y (fun a ↦ A.vertexProj (xs a)) fun a ↦ vpMap_mem Y (xs a) (hw a)
  have hF : F.toFun = coneMap f g κ := by
    have := testCone_ext xs ys σ hl hdeg hd ⟨_, Submodule.sub_mem _ hFmem (coneMap_mem f hg hκ)⟩
      (fun b ↦ ?_) (fun a ↦ ?_)
    · exact sub_eq_zero.mp this
    · change f0.val ((gy b, 0) : Lq.M × Kp.M) - (g (gy b) + κ 0) = 0
      rw [map_zero, add_zero, dsMap_lof, vpMap_gen Y _ (hce b)]
      exact sub_self _
    · change f0.val ((0, gx a) : Lq.M × Kp.M) - (g 0 + κ (gx a)) = 0
      rw [map_zero, zero_add, dsMap_lof, vpMap_gen Y _ (hwe a)]
      exact sub_self _
  -- the primitives
  let G := dsMap Y (fun b ↦ A.vertexProj (ys b)) fun b ↦ vpMap Y (ys b) (u b)
  let T := dsMap Y (fun a ↦ A.vertexProj (xs a)) fun a ↦ vpMap Y (xs a) (t a)
  have hG := dsMap_mem Y (fun b ↦ A.vertexProj (ys b)) fun b ↦ vpMap_mem Y (ys b) (hu b)
  have hT := dsMap_mem Y (fun a ↦ A.vertexProj (xs a)) fun a ↦ vpMap_mem Y (xs a) (ht a)
  have e1 : g = (homogeneousMapDifferential A.toDGA ⟨G, hG⟩).val := by
    have := ds_ext ys (Z := Y) (n := m) ⟨_, Submodule.sub_mem _ hg (hmd_mem ⟨G, hG⟩)⟩ fun b ↦ by
      change g (gy b) - (Y.d (G (gy b)) - DifferentialGraded.gradedSign R (m - 1) •
        G (Lq.d (gy b))) = 0
      rw [dsObj_d_lof, d_vpGen, map_zero, map_zero, smul_zero, sub_zero, dsMap_lof, dsMap_lof,
        vpMap_gen Y _ (hce b), vpMap_gen Y _ (hue b), hdu]
      exact sub_self _
    exact sub_eq_zero.mp this
  have e2 : κ = (homogeneousMapDifferential A.toDGA ⟨T, hT⟩).val +
      (m.negOnePow : ℤ) • (G ∘ₗ f.toFun) := by
    have hGf := comp_hom_mem f hG
    have hm : (homogeneousMapDifferential A.toDGA ⟨T, hT⟩).val +
        (m.negOnePow : ℤ) • (G ∘ₗ f.toFun) ∈ HomogeneousMap A.toDGA Kp Y (m - 1) :=
      Submodule.add_mem _ (hmd_mem ⟨T, hT⟩) (Submodule.smul_of_tower_mem _ _ hGf)
    have := ds_ext xs (Z := Y) (n := m - 1) ⟨_, Submodule.sub_mem _ hκ hm⟩ fun a ↦ by
      change κ (gx a) - ((Y.d (T (gx a)) - DifferentialGraded.gradedSign R (m - 1 - 1) •
        T (Kp.d (gx a))) + (m.negOnePow : ℤ) • G (f.toFun (gx a))) = 0
      rw [dsObj_d_lof, d_vpGen, map_zero, map_zero, smul_zero, sub_zero, dsMap_lof, dsMap_lof,
        vpMap_gen Y _ (hwe a), vpMap_gen Y _ (hte a),
        sigmaHom_gen_map xs ys σ hl hdeg hd hr G hG.2 a]
      simp only [G, dsMap_lof, vpMap_gen Y _ (hue _)]
      rw [hwt a]
      exact sub_self _
    exact sub_eq_zero.mp this
  refine cone_null_of_primitive f hF hG hT (fun l ↦ ?_) (fun k ↦ ?_)
  · rw [e1]
    change Y.d (G l) - DifferentialGraded.gradedSign R (m - 1) • G (Lq.d l) = _
    rw [← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul,
      Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one, Units.val_neg, neg_smul,
      sub_neg_eq_add]
  · rw [e2]
    change (Y.d (T k) - DifferentialGraded.gradedSign R (m - 1 - 1) • T (Kp.d k)) +
      (m.negOnePow : ℤ) • G (f.toFun k) = _
    rw [← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul,
      show m - 1 - 1 = m + (-2) by ring, Int.negOnePow_add, Int.negOnePow_neg,
      show (2 : ℤ) = 1 + 1 by norm_num, Int.negOnePow_add, Int.negOnePow_one, neg_mul_neg,
      one_mul, mul_one, smul_sub]
    abel

end Local

end IntegralARC.Kernel
