module

public import IntegralARC.Kernel.MatrixBlocks
public import IntegralARC.Kernel.ModuleExtension
public import IntegralARC.Kernel.BlockHomotopy
public import IntegralARC.Lift.QuiverRepresentation

/-! # Modules over matrix inverse blocks from actions of the block entries

Let `Y` be a DG module over the old algebra and let `R`-linear maps `F k l` on `Y` be given for the
block entries, supported on the right vertices, of the right degrees and satisfying the Leibniz
rule against the boundaries of the block entries (written with the right action of `σ` on `Y`).
Then `Y` is the restriction of a DG module over the algebra with the matrix inverse blocks
(`matExtendIso`).
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift DifferentialGradedModule MulOpposite

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]

local notation "P" => pathAlgebra R (Fin n)
local notation "e" => vertexIdempotent R

attribute [local instance] dgModuleP dgTowerP

section Old

variable {D : QuiverDGData R (n := n)} (Y : DifferentialGradedModule.{0, 0, 0} D.algebra)

theorem actL_one_apply (y : Y.M) : actL Y (1 : P) y = y := by
  rw [actL_apply, op_one, one_smul]

theorem actL_mul_apply (a b : P) (y : Y.M) : actL Y (a * b) y = actL Y b (actL Y a y) := by
  simp only [actL_apply, op_mul, mul_smul]

theorem actL_algebraMap_apply (r : R) (y : Y.M) : actL Y (algebraMap R P r) y = r • y := by
  rw [actL_apply, Algebra.algebraMap_eq_smul_one, op_smul, op_one, smul_assoc, one_smul]

/-- The right action of the old path algebra on `Y`, into the opposite endomorphisms. -/
def oldAct : P →ₐ[R] (Module.End R Y.M)ᵐᵒᵖ where
  toFun a := op (actL Y a)
  map_one' := by
    apply unop_injective
    ext y
    exact actL_one_apply Y y
  map_mul' a b := by
    apply unop_injective
    ext y
    exact actL_mul_apply Y a b y
  map_zero' := by
    apply unop_injective
    ext y
    simp only [actL_apply, op_zero, zero_smul, unop_op, unop_zero, LinearMap.zero_apply]
  map_add' a b := by
    apply unop_injective
    ext y
    simp only [actL_apply, op_add, add_smul, unop_op, unop_add, LinearMap.add_apply]
  commutes' r := by
    apply unop_injective
    ext y
    rw [unop_op, actL_algebraMap_apply]
    rfl

@[simp] theorem act_oldAct (a : P) (y : Y.M) : act (oldAct Y) a y = op a • y := rfl

end Old

variable {ι : Type} {A B : ι → Type}
  [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  (xs : ∀ k, A k → Fin n) (ys : ∀ k, B k → Fin n)
  (D : QuiverDGData R (n := n)) (σ : ∀ k, B k → A k → pathAlgebra R (Fin n))
  (hl : ∀ k b a, vertexIdempotent R (ys k b) * σ k b a = σ k b a)
  (hr : ∀ k b a, σ k b a * vertexIdempotent R (xs k a) = σ k b a)
  (hdeg : ∀ k b a, σ k b a ∈ gradeBy R D.degree 0)
  (hclosed : ∀ k b a, liftDerivation R D.degree D.boundary (σ k b a) = 0)
  {Y : DifferentialGradedModule.{0, 0, 0} D.algebra}

/-- Actions of the block entries on `Y`, with the conditions that make `Y` a module over the
algebra with the matrix inverse blocks. -/
structure IsMatAction (F : ∀ k, MatLetter (A k) (B k) → Y.M →ₗ[R] Y.M) : Prop where
  tgt : ∀ k l (y : Y.M), F k l (op (e (matTgt xs ys k l)) • y) = F k l y
  src : ∀ k l (y : Y.M), op (e (matSrc xs ys k l)) • F k l y = F k l y
  mem : ∀ k l (m : ℤ) (y : Y.M), y ∈ Y.grading m → F k l y ∈ Y.grading (m + matDegree l)
  d_inv : ∀ k a b (y : Y.M), Y.d (F k (.inv a b) y) = F k (.inv a b) (Y.d y)
  d_left : ∀ k a a' (m : ℤ) (y : Y.M), y ∈ Y.grading m →
    Y.d (F k (.left a a') y) = F k (.left a a') (Y.d y) + (m.negOnePow : ℤ) •
      ((∑ b, op (σ k b a') • F k (.inv a b) y) - if a = a' then op (e (xs k a)) • y else 0)
  d_right : ∀ k b b' (m : ℤ) (y : Y.M), y ∈ Y.grading m →
    Y.d (F k (.right b b') y) = F k (.right b b') (Y.d y) + (m.negOnePow : ℤ) •
      ((∑ a, F k (.inv a b') (op (σ k b a) • y)) - if b = b' then op (e (ys k b)) • y else 0)
  d_top : ∀ k b a (m : ℤ) (y : Y.M), y ∈ Y.grading m →
    Y.d (F k (.top b a) y) = F k (.top b a) (Y.d y) + (m.negOnePow : ℤ) •
      ((∑ a', F k (.left a' a) (op (σ k b a') • y)) -
        ∑ b', op (σ k b' a) • F k (.right b b') y)

variable {xs ys} {F : ∀ k, MatLetter (A k) (B k) → Y.M →ₗ[R] Y.M}

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
/-- The action of an arrow of the enlarged quiver. -/
def matArrowAct (F : ∀ k, MatLetter (A k) (B k) → Y.M →ₗ[R] Y.M) {i j : Fin n} :
    @Quiver.Hom (Fin n) (matQuiver xs ys) i j → (Module.End R Y.M)ᵐᵒᵖ
  | Sum.inl a => oldAct Y (@ofArrow R (Fin n) _ Q _ _ a)
  | Sum.inr β => op (F β.k β.l)

/-- The evaluation of the enlarged quiver in the opposite endomorphisms of `Y`. -/
def matEval (hF : IsMatAction xs ys D σ F) :
    @QuiverEvaluation R _ n (matQuiver xs ys) (Module.End R Y.M)ᵐᵒᵖ _ _ :=
  @QuiverEvaluation.mk R _ n (matQuiver xs ys) (Module.End R Y.M)ᵐᵒᵖ _ _
    (fun v ↦ oldAct Y (e v))
    (CompleteOrthogonalIdempotents.map (f := (oldAct Y).toRingHom)
      (completeOrthogonalIdempotents_vertexIdempotent R (Fin n)))
    (fun g ↦ matArrowAct D F g)
    (fun {_ _} g ↦ by
      rcases g with a | ⟨k, l, rfl, rfl⟩
      · exact ((map_mul (oldAct Y) _ _).symm).trans
          (congrArg _ (@vertexIdempotent_mul_ofArrow_self R (Fin n) _ Q _ _ a))
      · apply unop_injective
        ext y
        exact hF.tgt k l y)
    (fun {_ _} g ↦ by
      rcases g with a | ⟨k, l, rfl, rfl⟩
      · exact ((map_mul (oldAct Y) _ _).symm).trans
          (congrArg _ (@ofArrow_mul_vertexIdempotent_self R (Fin n) _ Q _ _ a))
      · apply unop_injective
        ext y
        exact hF.src k l y)

/-- The action of the enlarged path algebra on `Y`. -/
abbrev matAct (hF : IsMatAction xs ys D σ F) :
    @pathAlgebra R (Fin n) _ (matQuiver xs ys) →ₐ[R] (Module.End R Y.M)ᵐᵒᵖ :=
  @QuiverEvaluation.algHom R _ n (matQuiver xs ys) _ _ _ (matEval D σ hF)

theorem matAct_incl (hF : IsMatAction xs ys D σ F) :
    (matAct D σ hF).comp (matInclAlg R xs ys) = oldAct Y := by
  refine algHom_ext_vertexIdempotent_ofArrow R (fun v ↦ ?_) (fun {i j} a ↦ ?_)
  · rw [AlgHom.comp_apply, matInclAlg_vertexIdempotent]
    rw [@QuiverEvaluation.algHom_idem R _ n (matQuiver xs ys) _ _ _ (matEval D σ hF) v]
    rfl
  · rw [AlgHom.comp_apply, matInclAlg_ofArrow]
    rw [@QuiverEvaluation.algHom_arrow R _ n (matQuiver xs ys) _ _ _ (matEval D σ hF) i j
      (Sum.inl a)]
    rfl

theorem act_matAct_incl (hF : IsMatAction xs ys D σ F) (x : P) (y : Y.M) :
    act (matAct D σ hF) (matInclAlg R xs ys x) y = op x • y := by
  rw [← act_oldAct Y x y, ← matAct_incl D σ hF]
  rfl

theorem act_matAct_gen (hF : IsMatAction xs ys D σ F) (k : ι) (l : MatLetter (A k) (B k))
    (y : Y.M) : act (matAct D σ hF) (matGen xs ys k l) y = F k l y := by
  unfold matGen act
  rw [@QuiverEvaluation.algHom_arrow R _ n (matQuiver xs ys) _ _ _ (matEval D σ hF) _ _
    (matArrow xs ys k l)]
  rfl

theorem act_matAct_entry (hF : IsMatAction xs ys D σ F) (k : ι) (b : B k) (a : A k) (y : Y.M) :
    act (matAct D σ hF) (matEntry xs ys σ k b a) y = op (σ k b a) • y :=
  act_matAct_incl D σ hF _ y

theorem act_matAct_vertex (hF : IsMatAction xs ys D σ F) (v : Fin n) (y : Y.M) :
    act (matAct D σ hF) (@vertexIdempotent R (Fin n) _ (matQuiver xs ys) v) y = op (e v) • y := by
  rw [← matInclAlg_vertexIdempotent xs ys v, act_matAct_incl]

theorem act_matAct_ite (hF : IsMatAction xs ys D σ F) {p : Prop} [Decidable p] (v : Fin n)
    (y : Y.M) :
    act (matAct D σ hF) (if p then @vertexIdempotent R (Fin n) _ (matQuiver xs ys) v else 0) y =
      if p then op (e v) • y else 0 := by
  split_ifs
  · exact act_matAct_vertex D σ hF v y
  · exact act_zero _ y

theorem act_matAct_old (hF : IsMatAction xs ys D σ F) {i j : Fin n} (a : i ⟶ j) (y : Y.M) :
    act (matAct D σ hF) (@ofArrow R (Fin n) _ (matQuiver xs ys) _ _ (Sum.inl a)) y =
      op (ofArrow a : P) • y := by
  unfold act
  rw [@QuiverEvaluation.algHom_arrow R _ n (matQuiver xs ys) _ _ _ (matEval D σ hF) _ _
    (Sum.inl a)]
  rfl

/-- **The matrix block actions make `Y` an arrow action of the enlarged presentation.** -/
theorem isArrowAction_matAct (hF : IsMatAction xs ys D σ F) :
    @IsArrowAction R _ n (matQuiver xs ys) _ Y (matData xs ys D σ hl hr hdeg hclosed)
      (matAct D σ hF) := by
  refine @IsArrowAction.mk R _ n (matQuiver xs ys) _ Y _ _ ?_ ?_ ?_ ?_
  · intro v m y hy
    rw [act_matAct_vertex]
    simpa using Y.smul_mem m 0 y (e v) hy (vertexIdempotent_mem_gradeBy_zero _ v)
  · intro v y
    rw [act_matAct_vertex, act_matAct_vertex]
    induction y using DirectSum.Decomposition.inductionOn Y.grading with
    | zero => simp only [smul_zero, map_zero]
    | homogeneous z =>
      have := Y.leibniz _ 0 z.1 (e v) z.2 (vertexIdempotent_mem_gradeBy_zero _ v)
      rwa [show D.algebra.d (e v) = 0 from liftDerivation_vertexIdempotent _ _ _ v, op_zero,
        zero_smul, smul_zero, add_zero] at this
    | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
  · intro i j g m y hy
    rcases g with a | ⟨k, l, rfl, rfl⟩
    · rw [act_matAct_old]
      exact Y.smul_mem m _ y _ hy (ofArrow_mem_gradeBy _ a)
    · change act (matAct D σ hF) (matGen xs ys k l) y ∈ _
      rw [act_matAct_gen]
      exact hF.mem k l m y hy
  · intro i j g m y hy
    rcases g with a | ⟨k, l, rfl, rfl⟩
    · change _ = _ + (m.negOnePow : ℤ) • act (matAct D σ hF) (matInclAlg R xs ys (D.boundary a)) y
      rw [act_matAct_old, act_matAct_old, act_matAct_incl]
      have := Y.leibniz m _ y (ofArrow a) hy (ofArrow_mem_gradeBy _ a)
      rwa [show D.algebra.d (ofArrow a) = D.boundary a from
        liftDerivation_ofArrow _ _ _ D.boundary_right a] at this
    · change Y.d (act (matAct D σ hF) (matGen xs ys k l) y) =
        act (matAct D σ hF) (matGen xs ys k l) (Y.d y) +
          (m.negOnePow : ℤ) • act (matAct D σ hF) (matBoundary xs ys σ k l) y
      rw [act_matAct_gen, act_matAct_gen]
      cases l with
      | inv a b => rw [matBoundary, act_zero, smul_zero, add_zero]; exact hF.d_inv k a b y
      | left a a' =>
        rw [hF.d_left k a a' m y hy, matBoundary, act_sub, act_sum, act_matAct_ite]
        simp only [act_mul, act_matAct_gen, act_matAct_entry]
      | right b b' =>
        rw [hF.d_right k b b' m y hy, matBoundary, act_sub, act_sum, act_matAct_ite]
        simp only [act_mul, act_matAct_gen, act_matAct_entry]
      | top b a =>
        rw [hF.d_top k b a m y hy, matBoundary, act_sub, act_sum, act_sum]
        simp only [act_mul, act_matAct_gen, act_matAct_entry]

/-- The module over the algebra with the matrix inverse blocks given by the block actions. -/
def matExtend (hF : IsMatAction xs ys D σ F) :
    DifferentialGradedModule.{0, 0, 0} (matAlgebra xs ys D σ hl hr hdeg hclosed) :=
  @extendModule R _ n (matQuiver xs ys) _ Y _ _ (isArrowAction_matAct D σ hl hr hdeg hclosed hF)

/-- **A module with matrix block actions is the restriction of a module over the algebra with the
matrix inverse blocks.** -/
def matExtendIso (hF : IsMatAction xs ys D σ F) :
    restrictScalars (matHom xs ys D σ hl hr hdeg hclosed)
      (matExtend D σ hl hr hdeg hclosed hF) ≅ Y :=
  @restrictExtendIso R _ n (matQuiver xs ys) _ Y _ _ (isArrowAction_matAct D σ hl hr hdeg hclosed hF)
    (matHom xs ys D σ hl hr hdeg hclosed) (fun a y ↦ act_matAct_incl D σ hF a y)

end IntegralARC.Kernel
