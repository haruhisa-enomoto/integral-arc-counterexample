module

public import IntegralARC.Lift.QuiverDiagonalGraded

/-! # Closed maps out of the small cone from values on the generators

Let `f` (vertex values, degree `0`) and `q b` (arrow values, degree `|b| - 1`) be linear maps from
the coefficients `X` into a right DG module `Y`, compatible with the vertex idempotents. Write
`Q(x, u)` for the value of the extension at the input of a path `u` (`arrowExt`); it satisfies
`Q(x, u v) = Q(x u, v) + Q(x, u) v` (`arrowExt_mul`) and `Q(x, b) = q_b x` on arrows. The
extension of `f, q` to the small cone `X ⊗ Δ` is closed (`coneClosed_of_values`) as soon as

* `d (f x) = f (d x)`, and
* `d (q_b x) = f (x b) - f(x) b - q_b (d x) - (-1)^m Q(x, d b)` for `x ∈ X^m` with
  `x e_j = x`, where `j` is the target of `b`.

`coneHom` packages the result as a morphism of DG modules.
-/

@[expose] public noncomputable section

namespace IntegralARC.Lift.QuiverDGData

open TauCeti TauCeti.PathAlgebra CategoryTheory MulOpposite DifferentialGradedModule
open DGBimoduleCat BalancedTensorProduct QuiverDiagonalTerms
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {n : ℕ} [Quiver (Fin n)] [∀ i j : Fin n, DecidableEq (i ⟶ j)]
  (D : QuiverDGData R (n := n))

local notation "A" => pathAlgebra R (Fin n)
local notation "B" => (Σ i j : Fin n, i ⟶ j)

variable {S : Type} [Ring S] [Algebra R S] {g : ℤ → Submodule R S} [GradedAlgebra g]
  {d : S →ₗ[R] S} {hS : IsDGAlgebra g d}
  (X : DGBimoduleCat.{0,0,0,0} hS D.pathIsDG)
  (Y : DifferentialGradedModule.{0,0,0} D.algebra)

local instance : Module Aᵐᵒᵖ Y.M := Y.rmodule
local instance : IsScalarTower R Aᵐᵒᵖ Y.M := Y.isScalarTower

local notation "Res" => D.tensorDiagonalResolution X

/-- The vertex generator commutes with the vertex idempotents. -/
theorem vertexGenerator_idem (i : Fin n) (x : X) :
    D.tensorVertexGenerator X (op (vertexIdempotent R i : A) • x) =
      D.tensorRightAction X D.diagonalVertex (op (vertexIdempotent R i : A))
        (D.tensorVertexGenerator X x) := by
  have h := D.tensorDiagonalBoundary_generator X x (vertexIdempotent R i)
  have hz := (D.diagonalTensorRightMap (D.tensorDiagonalBoundary X)).toFun.map_zero
  change D.tensorDiagonalBoundary X 0 = 0 at hz
  rw [D.arrowGenerator_vertex, hz] at h
  exact (sub_eq_zero.mp h.symm)

/-- The arrow generator only sees the target corner of the coefficient. -/
theorem arrowGenerator_target {i j : Fin n} (a : i ⟶ j) (x : X) :
    D.tensorArrowGenerator X x (ofArrow a) =
      D.tensorArrowGenerator X (op (vertexIdempotent R j : A) • x) (ofArrow a) := by
  have h := D.tensorArrowGenerator_mul X x (vertexIdempotent R j) (ofArrow a)
  rw [vertexIdempotent_mul_ofArrow_self, D.arrowGenerator_vertex] at h
  rw [h]
  have h0 : D.tensorRightAction X D.diagonalArrow (op (ofArrow a : A)) 0 = 0 := by
    let := (tensorObj X D.diagonalArrow).moduleOp
    exact smul_zero _
  rw [h0, add_zero]

/-- The arrow generator is fixed by the source idempotent on the right. -/
theorem arrowGenerator_source {i j : Fin n} (a : i ⟶ j) (x : X) :
    D.tensorArrowGenerator X x (ofArrow a) =
      D.tensorRightAction X D.diagonalArrow (op (vertexIdempotent R i : A))
        (D.tensorArrowGenerator X x (ofArrow a)) := by
  have h := D.tensorArrowGenerator_mul X x (ofArrow a) (vertexIdempotent R i)
  rw [ofArrow_mul_vertexIdempotent_self, D.arrowGenerator_vertex, zero_add] at h
  exact h

/-- The value of the extension of the arrow values at the input of a path. -/
def arrowExt (q : B → X →ₗ[R] Y.M) (x : X) (u : A) : Y.M :=
  D.extendTensorArrow X q (D.tensorArrowGenerator X x u)

theorem arrowExt_mul (q : B → X →ₗ[R] Y.M) (x : X) (u v : A) :
    D.arrowExt X Y q x (u * v) = D.arrowExt X Y q (op u • x) v + op v • D.arrowExt X Y q x u := by
  unfold arrowExt
  rw [D.tensorArrowGenerator_mul, map_add, D.extendTensorArrow_right]

theorem arrowExt_add (q : B → X →ₗ[R] Y.M) (x : X) (u v : A) :
    D.arrowExt X Y q x (u + v) = D.arrowExt X Y q x u + D.arrowExt X Y q x v := by
  unfold arrowExt tensorArrowGenerator
  rw [map_add, tmul_add, map_add]

theorem arrowExt_add_left (q : B → X →ₗ[R] Y.M) (x x' : X) (u : A) :
    D.arrowExt X Y q (x + x') u = D.arrowExt X Y q x u + D.arrowExt X Y q x' u := by
  unfold arrowExt tensorArrowGenerator
  rw [add_tmul, map_add]

theorem arrowExt_smul (q : B → X →ₗ[R] Y.M) (x : X) (c : R) (u : A) :
    D.arrowExt X Y q x (c • u) = c • D.arrowExt X Y q x u := by
  unfold arrowExt tensorArrowGenerator
  rw [map_smul, tmul_smul, map_smul]

theorem arrowExt_zero (q : B → X →ₗ[R] Y.M) (x : X) : D.arrowExt X Y q x 0 = 0 := by
  unfold arrowExt tensorArrowGenerator
  rw [map_zero, tmul_zero, map_zero]

theorem arrowExt_vertex (q : B → X →ₗ[R] Y.M) (x : X) (i : Fin n) :
    D.arrowExt X Y q x (vertexIdempotent R i) = 0 := by
  unfold arrowExt
  rw [D.arrowGenerator_vertex, map_zero]

theorem arrowExt_arrow (q : B → X →ₗ[R] Y.M)
    (hqi : ∀ (b : B) x, op (vertexIdempotent R b.1) • q b (op (vertexIdempotent R b.2.1) • x) =
      q b x) {i j : Fin n} (a : i ⟶ j) (x : X) :
    D.arrowExt X Y q x (ofArrow a) = q ⟨i, j, a⟩ x := by
  unfold arrowExt
  rw [D.extendTensorArrow_generator]
  exact hqi ⟨i, j, a⟩ x

theorem arrowExt_one (q : B → X →ₗ[R] Y.M) (x : X) : D.arrowExt X Y q x 1 = 0 := by
  rw [one_def]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => rw [Finset.sum_empty, arrowExt_zero]
  | insert v s hv ih => rw [Finset.sum_insert hv, arrowExt_add, ih, arrowExt_vertex, add_zero]

variable (R) in
omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] in
/-- The product of the arrows of a word, the first letter on the left. -/
def wordProd (w : List B) : A := (w.map fun b ↦ (ofArrow b.2.2 : A)).prod

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] in
theorem wordProd_nil : wordProd R ([] : List B) = 1 := rfl

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] in
theorem wordProd_cons (b : B) (w : List B) :
    wordProd R (b :: w) = (ofArrow b.2.2 : A) * wordProd R w := rfl

/-- **The value at a word**: `Q(x, c₁ ⋯ cₙ) = ∑ᵢ q_{cᵢ}(x c₁ ⋯ cᵢ₋₁) cᵢ₊₁ ⋯ cₙ`. -/
theorem arrowExt_word (q : B → X →ₗ[R] Y.M)
    (hqi : ∀ (b : B) x, op (vertexIdempotent R b.1) • q b (op (vertexIdempotent R b.2.1) • x) =
      q b x) (w : List B) (x : X) :
    D.arrowExt X Y q x (wordProd R w) = ∑ i : Fin w.length,
      op (wordProd R (w.drop (i + 1))) • q (w.get i) (op (wordProd R (w.take i)) • x) := by
  induction w generalizing x with
  | nil => rw [wordProd_nil, arrowExt_one]; rfl
  | cons b w ih =>
    rw [wordProd_cons, arrowExt_mul, ih]
    erw [Fin.sum_univ_succ]
    rw [add_comm]
    congr 1
    · simp only [List.length_cons, Fin.val_zero, zero_add, List.drop_one, List.tail_cons,
        List.get_eq_getElem, List.getElem_cons_zero, List.take_zero, wordProd_nil, op_one, one_smul]
      rw [D.arrowExt_arrow X Y q hqi]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ, List.get_eq_getElem, List.getElem_cons_succ,
        List.drop_succ_cons, List.take_succ_cons, wordProd_cons, op_mul, mul_smul]

variable (f : X →ₗ[R] Y.M) (q : (Σ i j : Fin n, i ⟶ j) → X →ₗ[R] Y.M) (hf : D.HasDeg X Y 0 f)
  (hq : ∀ b : (Σ i j : Fin n, i ⟶ j), D.HasDeg X Y (D.degree b.2.2 + (0 - 1)) (q b))

theorem coneMap_split_val {s : ℤ} (F : D.ConeMap X Y s) (v : tensorObj X D.diagonalVertex)
    (t : tensorObj X D.diagonalArrow) :
    F.val (v, t) = F.val (v, 0) + F.val (0, t) := by
  rw [← map_add]
  congr 1
  exact Prod.ext (add_zero v).symm (zero_add t).symm

/-- **Closed maps out of the small cone from values on the generators.** -/
theorem coneClosed_of_values
    (hfi : ∀ (i : Fin n) x, op (vertexIdempotent R i) • f x = f (op (vertexIdempotent R i) • x))
    (hqi : ∀ (b : B) x, op (vertexIdempotent R b.1) • q b (op (vertexIdempotent R b.2.1) • x) =
      q b x)
    (hV : ∀ x, Y.d (f x) = f (X.differential x))
    (hA : ∀ (b : B) (m : ℤ) (x : X), x ∈ X.grading m →
      op (vertexIdempotent R b.2.1 : A) • x = x →
      Y.d (q b x) = f (op (ofArrow b.2.2 : A) • x) - op (ofArrow b.2.2 : A) • f x -
        q b (X.differential x) -
          (m.negOnePow : ℤ) • D.arrowExt X Y q x (D.algebra.d (ofArrow b.2.2))) :
    D.ConeClosed X Y (D.extendTensorDiagonal' X Y 0 f q hf hq) := by
  set F := D.extendTensorDiagonal' X Y 0 f q hf hq with hFdef
  have hFv : ∀ x, F.val (D.coneVertexInput X x) = f x := fun x ↦ by
    rw [D.coneVertexInput_apply, hFdef, D.extendTensorDiagonal'_vertex]
    exact D.extendTensorVertex_generator_of_intertwines X f hfi x
  have hFt : ∀ t, F.val (0, t) = D.extendTensorArrow X q t := fun t ↦ by
    rw [hFdef, D.extendTensorDiagonal'_arrow]
  have hG : homogeneousMapDifferential D.algebra F = 0 := by
    apply D.tensorDiagonal_homogeneousMap_eq_zero X Y
    · intro x
      rw [homogeneousMapDifferential_val]
      change Y.d (F.val (D.coneVertexInput X x)) -
        DifferentialGraded.gradedSign R 0 • F.val ((Res).d (D.coneVertexInput X x)) = 0
      rw [D.d_coneVertexInput, hFv, hFv, hV, ← DifferentialGraded.intCast_negOnePow,
        Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul, sub_self]
    · intro i j a x
      rw [homogeneousMapDifferential_val]
      change Y.d (F.val (D.coneArrowInput X (ofArrow a) x)) -
        DifferentialGraded.gradedSign R 0 • F.val ((Res).d (D.coneArrowInput X (ofArrow a) x)) = 0
      rw [← DifferentialGraded.intCast_negOnePow, Int.negOnePow_zero, Units.val_one, Int.cast_one,
        one_smul, sub_eq_zero]
      induction x using DirectSum.Decomposition.inductionOn X.grading with
      | zero =>
        have h0 : D.coneArrowInput X (ofArrow a) (0 : X) = 0 := map_zero _
        rw [h0, map_zero, map_zero, map_zero]
        exact (map_zero _).symm
      | add x y hx hy =>
        have h0 := (D.coneArrowInput X (ofArrow a)).map_add x y
        rw [h0, map_add, map_add, hx, hy, map_add, map_add]
      | @homogeneous m x₀ =>
        have hy : op (vertexIdempotent R j : A) • x₀.1 ∈ X.grading (m + 0) :=
          op_smul_mem_of_mem_graded (vertexIdempotent_mem_gradeBy_zero (k := R) D.degree j) x₀.2
        rw [add_zero] at hy
        have hyy : op (vertexIdempotent R j : A) • (op (vertexIdempotent R j : A) • x₀.1) =
            op (vertexIdempotent R j : A) • x₀.1 := by
          rw [← mul_smul, ← op_mul, vertexIdempotent_mul_self]
        have hgen : D.coneArrowInput X (ofArrow a) x₀.1 =
            D.coneArrowInput X (ofArrow a) (op (vertexIdempotent R j : A) • x₀.1) := by
          rw [D.coneArrowInput_apply, D.coneArrowInput_apply, D.arrowGenerator_target]
        rw [hgen]
        set x : X.grading m := ⟨_, hy⟩
        change Y.d (F.val (D.coneArrowInput X (ofArrow a) x.1)) =
          F.val ((Res).d (D.coneArrowInput X (ofArrow a) x.1))
        rw [D.d_coneArrowInput_of_mem X x.2, D.coneMap_split_val X Y, hFt]
        rw [D.coneArrowInput_apply, hFt]
        change Y.d (D.arrowExt X Y q x.1 (ofArrow a)) = _
        rw [D.arrowExt_arrow X Y q hqi, D.tensorDiagonalBoundary_generator]
        rw [hFdef, D.extendTensorDiagonal'_vertex, map_sub, D.extendTensorVertex_right,
          D.extendTensorVertex_generator_of_intertwines X f hfi,
          D.extendTensorVertex_generator_of_intertwines X f hfi, map_sub, map_neg, Units.smul_def,
          map_zsmul]
        change _ = _ + (-(D.arrowExt X Y q (X.differential x) (ofArrow a)) -
          _ • D.arrowExt X Y q x (D.algebra.d (ofArrow a)))
        rw [D.arrowExt_arrow X Y q hqi, hA ⟨i, j, a⟩ m x x.2 hyy]
        abel
  intro z
  have := congrArg (fun G : HomogeneousMap D.algebra (Res) Y (0 + 1) ↦ G.val z) hG
  simp only [homogeneousMapDifferential_val] at this
  change Y.d (F.val z) - DifferentialGraded.gradedSign R 0 • F.val ((Res).d z) = 0 at this
  rwa [← DifferentialGraded.intCast_negOnePow, Int.negOnePow_zero, Units.val_one, Int.cast_one,
    one_smul, sub_eq_zero] at this

/-- A closed degree-zero map out of the small cone as a morphism of DG modules. -/
def coneHom (F : D.ConeMap X Y 0) (hF : D.ConeClosed X Y F) : Res ⟶ Y where
  toFun := F.val
  map_smul x a := F.2.2 a x
  map_grading m x hx := by simpa using F.2.1 m x hx
  map_d := LinearMap.ext fun z ↦ (hF z).symm

theorem coneHom_apply (F : D.ConeMap X Y 0) (hF : D.ConeClosed X Y F) (z : (Res).M) :
    (D.coneHom X Y F hF).toFun z = F.val z := rfl

end IntegralARC.Lift.QuiverDGData
