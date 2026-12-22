module

public import IntegralARC.Kernel.OppositeQuiver

/-! # The opposite of a quiver DG presentation

For a quiver DG presentation `D` on `Fin n`, the graded opposite of `D.algebra` is presented on
the reversed quiver `RevFin n`: `oppEquiv` (path reversal with the Koszul sign) is multiplicative,
graded, and carries the differential `oppD` to the opposite differential. The arrow values of
`oppD` give the presentation `QuiverDGData.opp`, ordered when `D` is (`OrderedQuiverDGData.opp`),
and `oppHom` is the resulting DG algebra map. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift MulOpposite

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]
variable (D : QuiverDGData R (n := n))

theorem koszulRescale_mem {m : ℤ} {f : pathAlgebra R (Fin n)} (hf : f ∈ gradeBy R D.degree m) :
    koszulRescale D f ∈ gradeBy R D.degree m := by
  have h : gradeBy R D.degree m ≤ (gradeBy R D.degree m).comap (koszulRescale D) := by
    conv_lhs => rw [gradeBy_eq_span_image_basis]
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [coe_pathAlgebraBasis, SetLike.mem_coe, Submodule.mem_comap, koszulRescale_ofPath]
    exact Submodule.smul_mem _ _ (ofPath_mem_gradeBy_of_addWeight hx)
  exact h hf

theorem koszulRescale_mem_iff (m : ℤ) (f : pathAlgebra R (Fin n)) :
    koszulRescale D f ∈ gradeBy R D.degree m ↔ f ∈ gradeBy R D.degree m :=
  ⟨fun h ↦ koszulRescale_koszulRescale D f ▸ koszulRescale_mem D h, koszulRescale_mem D⟩

/-- The Koszul rescaling as a linear equivalence. -/
def koszulEquiv : pathAlgebra R (Fin n) ≃ₗ[R] pathAlgebra R (Fin n) :=
  LinearEquiv.ofInvolutive (koszulRescale D) (koszulRescale_koszulRescale D)

/-- The arrow degrees of the reversed quiver. -/
abbrev oppDegree {i j : RevFin n} (a : i ⟶ j) : ℤ := D.degree (revArrow a)

/-- Path reversal with the Koszul sign, into the graded opposite. -/
def oppEquiv : pathAlgebra R (RevFin n) ≃ₗ[R] (pathOp D).toDifferentialGradedAlgebra.A :=
  (revLinear R).trans ((koszulEquiv D).trans (pathOp D).equiv.symm)

theorem oppEquiv_apply (f : pathAlgebra R (RevFin n)) :
    oppEquiv D f = koszulOp D (op (revLinear R f)) := rfl

theorem equiv_oppEquiv (f : pathAlgebra R (RevFin n)) :
    (pathOp D).equiv (oppEquiv D f) = koszulRescale D (revLinear R f) := by
  simp [oppEquiv, koszulEquiv]
  rfl

theorem oppEquiv_mul (f g : pathAlgebra R (RevFin n)) :
    oppEquiv D (f * g) = oppEquiv D f * oppEquiv D g := by
  rw [oppEquiv_apply, oppEquiv_apply, oppEquiv_apply, revLinear_mul, op_mul, koszulOp_mul]

theorem oppEquiv_symm_mul (a b : (pathOp D).toDifferentialGradedAlgebra.A) :
    (oppEquiv D).symm (a * b) = (oppEquiv D).symm a * (oppEquiv D).symm b := by
  apply (oppEquiv D).injective
  rw [oppEquiv_mul]
  simp

theorem oppEquiv_vertexIdempotent (v : RevFin n) :
    oppEquiv D (vertexIdempotent R v) = (pathOp D).equiv.symm (vertexIdempotent R (rv v)) := by
  apply (pathOp D).equiv.injective
  rw [equiv_oppEquiv, revLinear_vertexIdempotent, vertexIdempotent_eq_ofPath, koszulRescale_ofPath]
  simp [koszulSign]

theorem oppEquiv_one : oppEquiv D 1 = 1 := by
  apply (pathOp D).equiv.injective
  rw [(pathOp D).map_one, one_def, map_sum, map_sum]
  simp only [oppEquiv_vertexIdempotent, LinearEquiv.apply_symm_apply]
  rw [one_def]
  exact Fintype.sum_bijective (rv (n := n)) Fin.rev_bijective _ _ fun _ ↦ rfl

theorem oppEquiv_mem (m : ℤ) (f : pathAlgebra R (RevFin n)) :
    oppEquiv D f ∈ (pathOp D).toDifferentialGradedAlgebra.grading m ↔
      f ∈ gradeBy R (oppDegree D) m := by
  rw [DifferentialGradedAlgebra.Opposite.mem_grading_iff, equiv_oppEquiv]
  exact (koszulRescale_mem_iff D m _).trans (revLinear_mem_gradeBy D.degree m f)

/-- The opposite differential transported to the reversed path algebra. -/
def oppD : pathAlgebra R (RevFin n) →ₗ[R] pathAlgebra R (RevFin n) :=
  (oppEquiv D).symm.toLinearMap ∘ₗ (pathOp D).toDifferentialGradedAlgebra.d ∘ₗ
    (oppEquiv D).toLinearMap

theorem oppEquiv_oppD (f : pathAlgebra R (RevFin n)) :
    oppEquiv D (oppD D f) = (pathOp D).toDifferentialGradedAlgebra.d (oppEquiv D f) := by
  simp [oppD]

theorem oppD_oppD (f : pathAlgebra R (RevFin n)) : oppD D (oppD D f) = 0 := by
  apply (oppEquiv D).injective
  rw [oppEquiv_oppD, oppEquiv_oppD, map_zero]
  exact LinearMap.congr_fun (pathOp D).toDifferentialGradedAlgebra.d_comp_d _

theorem oppD_vertexIdempotent (v : RevFin n) : oppD D (vertexIdempotent R v) = 0 := by
  apply (oppEquiv D).injective
  rw [oppEquiv_oppD, map_zero, oppEquiv_vertexIdempotent]
  apply (pathOp D).equiv.injective
  rw [(pathOp D).map_d, LinearEquiv.apply_symm_apply, map_zero]
  exact liftDerivation_vertexIdempotent R D.degree D.boundary _

theorem oppD_mem {m : ℤ} {f : pathAlgebra R (RevFin n)} (hf : f ∈ gradeBy R (oppDegree D) m) :
    oppD D f ∈ gradeBy R (oppDegree D) (m + 1) := by
  rw [← oppEquiv_mem, oppEquiv_oppD]
  exact (pathOp D).toDifferentialGradedAlgebra.d_mem _ _ ((oppEquiv_mem D m f).mpr hf)

theorem oppD_mul_of_mem {m m' : ℤ} {x y : pathAlgebra R (RevFin n)}
    (hx : x ∈ gradeBy R (oppDegree D) m) (hy : y ∈ gradeBy R (oppDegree D) m') :
    oppD D (x * y) = oppD D x * y + m.negOnePow • (x * oppD D y) := by
  apply (oppEquiv D).injective
  rw [oppEquiv_oppD, oppEquiv_mul, (pathOp D).toDifferentialGradedAlgebra.leibniz m m' _ _
    ((oppEquiv_mem D m x).mpr hx) ((oppEquiv_mem D m' y).mpr hy), map_add, oppEquiv_mul,
    oppEquiv_oppD, Units.smul_def, map_zsmul, oppEquiv_mul, oppEquiv_oppD]

theorem oppD_mul {m : ℤ} {x : pathAlgebra R (RevFin n)} (hx : x ∈ gradeBy R (oppDegree D) m)
    (y : pathAlgebra R (RevFin n)) :
    oppD D (x * y) = oppD D x * y + m.negOnePow • (x * oppD D y) := by
  induction y using induction_linear with
  | zero => simp
  | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add, mul_add, smul_add]; abel
  | single z c =>
    exact oppD_mul_of_mem D hx (single_eq_smul_ofPath z c ▸
      Submodule.smul_mem _ c (ofPath_mem_gradeBy (oppDegree D) z))

/-- The arrow values of the transported differential. -/
abbrev oppBoundary {i j : RevFin n} (a : i ⟶ j) : pathAlgebra R (RevFin n) := oppD D (ofArrow a)

theorem oppD_eq_liftDerivation : oppD D = liftDerivation R (oppDegree D) (oppBoundary D) :=
  liftDerivation_unique R (oppDegree D) (oppBoundary D) (oppD D) (oppD_vertexIdempotent D)
    (fun hx y ↦ oppD_mul D hx y) fun _ ↦ rfl

theorem oppBoundary_left {i j : RevFin n} (a : i ⟶ j) :
    vertexIdempotent R j * oppBoundary D a = oppBoundary D a := by
  have h := oppD_mul D (vertexIdempotent_mem_gradeBy_zero (oppDegree D) j) (ofArrow a)
  rw [vertexIdempotent_mul_ofArrow_self, oppD_vertexIdempotent, zero_mul, zero_add,
    Int.negOnePow_zero, one_smul] at h
  exact h.symm

theorem oppBoundary_right {i j : RevFin n} (a : i ⟶ j) :
    oppBoundary D a * vertexIdempotent R i = oppBoundary D a := by
  have h := oppD_mul D (ofArrow_mem_gradeBy (oppDegree D) a) (vertexIdempotent R i)
  rw [ofArrow_mul_vertexIdempotent_self, oppD_vertexIdempotent, mul_zero, smul_zero,
    add_zero] at h
  exact h.symm

/-- The reversed quiver as a quiver on `Fin n`. -/
abbrev revQuiverFin : Quiver.{0} (Fin n) := revQuiver

/-- The opposite quiver DG presentation, on the reversed quiver. -/
def QuiverDGData.opp : @QuiverDGData R _ n revQuiverFin :=
  @QuiverDGData.mk R _ n revQuiverFin (oppDegree D) (oppBoundary D) (oppBoundary_left D)
    (oppBoundary_right D) (fun a ↦ oppD_mem D (ofArrow_mem_gradeBy (oppDegree D) a))
    (fun a ↦ by
      change liftDerivation R (oppDegree D) (oppBoundary D) (oppD D (ofArrow a)) = 0
      rw [← oppD_eq_liftDerivation]
      exact oppD_oppD D _)

/-- Path reversal with the Koszul sign as an algebra isomorphism onto the graded opposite. -/
def oppAlgEquiv : pathAlgebra R (RevFin n) ≃ₐ[R] (pathOp D).toDifferentialGradedAlgebra.A :=
  AlgEquiv.ofLinearEquiv (oppEquiv D) (oppEquiv_mul D)

theorem oppAlgEquiv_apply (f : pathAlgebra R (RevFin n)) : oppAlgEquiv D f = oppEquiv D f := rfl

/-- The DG algebra map from the opposite presentation to the graded opposite. -/
def oppHom : (@QuiverDGData.algebra R _ n revQuiverFin (QuiverDGData.opp D)).Hom
    (pathOp D).toDifferentialGradedAlgebra where
  toAlgebraHom := (oppAlgEquiv D).toAlgHom
  map_grading m a ha := (oppEquiv_mem D m a).mpr ha
  map_d a := (congrArg (oppEquiv D) (LinearMap.congr_fun (oppD_eq_liftDerivation D) a).symm).trans
    (oppEquiv_oppD D a)

/-- The inverse DG algebra map. -/
def oppHomInv : (pathOp D).toDifferentialGradedAlgebra.Hom
    (@QuiverDGData.algebra R _ n revQuiverFin (QuiverDGData.opp D)) where
  toAlgebraHom := (oppAlgEquiv D).symm.toAlgHom
  map_grading m a ha := by
    have : (oppEquiv D).symm a ∈ gradeBy R (oppDegree D) m := by
      rw [← oppEquiv_mem, LinearEquiv.apply_symm_apply]
      exact ha
    exact this
  map_d a := by
    have : (oppEquiv D).symm ((pathOp D).toDifferentialGradedAlgebra.d a) =
        oppD D ((oppEquiv D).symm a) := by
      apply (oppEquiv D).injective
      rw [oppEquiv_oppD, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact this.trans (LinearMap.congr_fun (oppD_eq_liftDerivation D) _)

end IntegralARC.Kernel

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]

/-- The opposite of an ordered presentation, ordered by reversed vertices. -/
def OrderedQuiverDGData.opp (D : OrderedQuiverDGData R (n := n)) :
    @OrderedQuiverDGData R _ n revQuiverFin :=
  @OrderedQuiverDGData.mk R _ n revQuiverFin (QuiverDGData.opp D.toQuiverDGData)
    (fun {i j} a ↦ Fin.rev_lt_rev.mp (D.decreases (revArrow (i := i) (j := j) a)))

end IntegralARC.Kernel
