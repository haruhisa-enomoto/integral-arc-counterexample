module

public import IntegralARC.Lift.QuiverDiagonalEvaluation
import TauCeti.RingTheory.GradedAlgebra.TensorProduct

/-! # Degrees of the generator extensions -/

@[expose] public noncomputable section

namespace IntegralARC.Lift.QuiverDGData

open TauCeti TauCeti.PathAlgebra MulOpposite DifferentialGradedModule
open DGBimoduleCat BalancedTensorProduct QuiverDiagonalTerms
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {n : ℕ} [Quiver (Fin n)]
  (D : QuiverDGData R (n := n))

local notation "A" => pathAlgebra R (Fin n)
local notation "E" => A ⊗[R] Aᵐᵒᵖ
local notation "G" => InternalGrading.mk (gradeBy R D.degree) (isInternal_gradeBy R D.degree)

variable {S : Type} [Ring S] [Algebra R S] {g : ℤ → Submodule R S} [GradedAlgebra g]
  {d : S →ₗ[R] S} {hS : IsDGAlgebra g d}
  (X : DGBimoduleCat.{0,0,0,0} hS D.pathIsDG)
  (Y : DifferentialGradedModule.{0,0,0} D.algebra)

local instance : Module Aᵐᵒᵖ Y.M := Y.rmodule
local instance : IsScalarTower R Aᵐᵒᵖ Y.M := Y.isScalarTower

variable (hXzero : ∀ x : X, x ∈ X.grading 0)
  (hXoff : ∀ p : ℤ, p ≠ 0 → X.grading p = ⊥)

include hXzero hXoff in
theorem envelopeEval_mem_grade {p s : ℤ} (f : X →ₗ[R] Y.M)
    (hf : ∀ x : X, f x ∈ Y.grading s)
    {u : E} (hu : u ∈ ((G).tensorProduct (G).opposite).piece p) (x : X) :
    envelopeEval f u x ∈ Y.grading (p + s) := by
  let out : E →ₗ[R] Y.M := (LinearMap.applyₗ' R x).comp (envelopeEval f)
  apply (G).tensorProduct_piece_le_of_add_eq (G).opposite
    (C := (Y.grading (p + s)).comap out) _ hu
  intro i j hij a ha b hb
  change envelopeEval f (a ⊗ₜ[R] b) x ∈ Y.grading (p + s)
  rw [envelopeEval_tmul]
  rw [InternalGrading.mem_opposite_piece_iff] at hb
  by_cases hi : i = 0
  · have he : p + s = s + j := by omega
    rw [he, ← op_unop b]
    exact Y.smul_mem s j _ b.unop (hf _) hb
  · have ha' : a ∈ gradeBy R D.degree i := by
      simpa only [InternalGrading.ofDecomposition_piece] using ha
    have hz := op_smul_mem_of_mem_graded ha' (hXzero x)
    rw [zero_add, hXoff i hi] at hz
    rw [(Submodule.mem_bot R).mp hz, map_zero, smul_zero]
    exact Submodule.zero_mem _

include hXzero hXoff in
theorem extendTensorVertex_mem_grade (s : ℤ) (f : X →ₗ[R] Y.M)
    (hf : ∀ x : X, f x ∈ Y.grading s) {p : ℤ} {z : tensorObj X D.diagonalVertex}
    (hz : z ∈ (tensorObj X D.diagonalVertex).grading p) :
    D.extendTensorVertex X f z ∈ Y.grading (p + s) := by
  let : SetLike.GradedSMul (InternalGrading.ofDecomposition (gradeBy R D.degree)).opposite.piece
      (InternalGrading.ofDecomposition X.grading).piece := by
    simpa only [InternalGrading.ofDecomposition_piece] using X.gradedSMul
  let : SetLike.GradedSMul (gradeBy R D.degree)
      (InternalGrading.ofDecomposition D.diagonalVertex.grading).piece := by
    simpa only [InternalGrading.ofDecomposition_piece] using D.diagonalVertex.gradedLeft
  apply BalancedTensorProduct.map_mem_of_tmul
    (𝒜 := gradeBy R D.degree)
    (InternalGrading.ofDecomposition X.grading) (InternalGrading.ofDecomposition D.diagonalVertex.grading)
    Y.grading (D.extendTensorVertex X f) s _ hz
  intro i j x v hx hv
  rw [InternalGrading.ofDecomposition_piece] at hx hv
  by_cases hi : i = 0
  · subst i
    rw [zero_add, extendTensorVertex_tmul]
    exact D.envelopeEval_mem_grade X Y hXzero hXoff f hf
      ((mem_vertexTensorGrading_piece_iff R (Fin n) D.degree).mp
        ((mem_vertexTensorDGBimodule_grading_iff _ _).mp hv)) x
  · rw [hXoff i hi] at hx
    rw [(Submodule.mem_bot R).mp hx, zero_tmul, map_zero]
    exact Submodule.zero_mem _

variable [∀ i j : Fin n, DecidableEq (i ⟶ j)]

local notation "B" => (Σ i j : Fin n, i ⟶ j)
local notation "Γ" => InternalGrading.tensorProduct (G) (InternalGrading.opposite (G))
local notation "T" => (arrowTensorGrading R (Fin n) D.degree)

include hXzero hXoff in
private theorem extendTensorArrow_on_piece (s : ℤ) (f : B → X →ₗ[R] Y.M)
    (hf : ∀ (b : B) (x : X), f b x ∈ Y.grading (D.degree b.2.2 + s))
    (x : X) (p : ℤ) (z : arrowTensorBimodule R (Fin n))
    (hz : z ∈ (T).piece p) :
    D.extendTensorArrow X f (tmul R A x (show D.diagonalArrow from z)) ∈ Y.grading (p + s) := by
  let F : D.diagonalArrow →ₗ[R] Y.M :=
    (D.extendTensorArrow X f).comp ((BalancedTensorProduct.mk R A) x)
  rw [← BalancedTensorProduct.mk_apply]
  change F z ∈ Y.grading (p + s)
  rw [← DirectSum.decompose_of_mem_same (T).piece hz]
  clear hz
  induction z using DirectSum.induction_on with
  | zero => simp
  | add u v hu hv =>
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add]
    exact (Y.grading (p + s)).add_mem hu hv
  | of b u =>
    let w : ℤ := D.degree b.2.2
    let e : E := arrowTensorIdempotent R (Fin n) b
    let a : arrowTensorBimodule R (Fin n) := arrowTensorDerivation R (Fin n) (ofArrow b.2.2)
    let l : E →ₗ[R] arrowTensorBimodule R (Fin n) :=
      (LinearMap.toSpanSingleton E _ a).restrictScalars R
    have ha : a ∈ (T).piece w := arrowTensorDerivation_ofArrow_mem R (Fin n) D.degree b.2.2
    have hl (q : ℤ) (r : E) (hr : r ∈ (Γ).piece q) : l r ∈ (T).piece (q + w) :=
      smul_mem_arrowTensorGrading R (Fin n) D.degree hr ha
    have heq := DirectSum.map_decompose_shift (Γ).piece (T).piece l.toAddMonoidHom
      (fun q ↦ q + w) (add_left_injective w) hl (p - w) u.val
    rw [sub_add_cancel] at heq
    let r := DirectSum.decompose (Γ).piece u.val (p - w)
    have h₁ : (DirectSum.of (fun j ↦ ↥(Ideal.span {arrowTensorIdempotent R (Fin n) j} : Ideal E))
        b u : arrowTensorBimodule R (Fin n)) = l u.val :=
      of_eq_smul_arrowTensorDerivation b u
    change l r.val = ((DirectSum.decompose (T).piece (l u.val) p : (T).piece p) :
      arrowTensorBimodule R (Fin n)) at heq
    rw [h₁, ← heq]
    change D.extendTensorArrow X f ((BalancedTensorProduct.mk R A) x (show D.diagonalArrow from r.val • a)) ∈ _
    rw [BalancedTensorProduct.mk_apply]
    rcases b with ⟨i, j, b⟩
    change D.extendTensorArrow X f (tmul R A x
      (show D.diagonalArrow from r.val • arrowTensorDerivation R (Fin n) (ofArrow b))) ∈ _
    rw [smul_arrowTensorDerivation_ofArrow_eq_of, D.extendTensorArrow_tmul_of]
    have he : e ∈ (Γ).piece 0 := by
      change arrowTensorIdempotent R (Fin n) ⟨i, j, b⟩ ∈ (Γ).piece 0
      rw [arrowTensorIdempotent_def]
      have hj := vertexIdempotent_mem_gradeBy_zero (k := R) D.degree j
      have hi := vertexIdempotent_mem_gradeBy_zero (k := R) D.degree i
      simpa only [add_zero] using (G).tmul_mem_tensorProduct (G).opposite hj
        (((G).op_mem_opposite_piece_iff _ _).mpr hi)
    have hgrade : r.val * e ∈ (Γ).piece (p - w) := by
      simpa only [add_zero] using SetLike.mul_mem_graded r.property he
    have hmap := D.envelopeEval_mem_grade X Y hXzero hXoff (f ⟨i, j, b⟩)
      (hf ⟨i, j, b⟩) hgrade x
    have heq : p - w + (w + s) = p + s := by omega
    rw [heq] at hmap
    rw [Submodule.coe_smul, coe_spanSingletonGenerator]
    exact hmap

include hXzero hXoff in
theorem extendTensorArrow_mem_grade (s : ℤ) (f : B → X →ₗ[R] Y.M)
    (hf : ∀ (b : B) (x : X), f b x ∈ Y.grading (D.degree b.2.2 + s))
    {p : ℤ} {z : tensorObj X D.diagonalArrow} (hz : z ∈ (tensorObj X D.diagonalArrow).grading p) :
    D.extendTensorArrow X f z ∈ Y.grading (p + s) := by
  let : SetLike.GradedSMul (InternalGrading.ofDecomposition (gradeBy R D.degree)).opposite.piece
      (InternalGrading.ofDecomposition X.grading).piece := by
    simpa only [InternalGrading.ofDecomposition_piece] using X.gradedSMul
  let : SetLike.GradedSMul (gradeBy R D.degree)
      (InternalGrading.ofDecomposition D.diagonalArrow.grading).piece := by
    simpa only [InternalGrading.ofDecomposition_piece] using D.diagonalArrow.gradedLeft
  apply BalancedTensorProduct.map_mem_of_tmul
    (𝒜 := gradeBy R D.degree)
    (InternalGrading.ofDecomposition X.grading) (InternalGrading.ofDecomposition D.diagonalArrow.grading)
    Y.grading (D.extendTensorArrow X f) s _ hz
  intro i j x v hx hv
  rw [InternalGrading.ofDecomposition_piece] at hx hv
  by_cases hi : i = 0
  · subst i
    rw [zero_add]
    exact D.extendTensorArrow_on_piece X Y hXzero hXoff s f hf x j v
      ((mem_arrowTensorDGBimodule_grading_iff _ _).mp hv)
  · rw [hXoff i hi] at hx
    rw [(Submodule.mem_bot R).mp hx, zero_tmul, map_zero]
    exact Submodule.zero_mem _

include hXzero hXoff in
/-- Extend specified homogeneous vertex and arrow values to a graded map out
of the cone. Suspension gives the arrow values the additional shift by one. -/
@[no_expose] def extendTensorDiagonal (s : ℤ) (f : X →ₗ[R] Y.M) (q : B → X →ₗ[R] Y.M)
    (hf : ∀ x : X, f x ∈ Y.grading s)
    (hq : ∀ (b : B) (x : X), q b x ∈ Y.grading (D.degree b.2.2 + (s - 1))) :
    HomogeneousMap D.algebra (D.tensorDiagonalResolution X) Y s := by
  let V := tensorObj X D.diagonalVertex
  let U := tensorObj X D.diagonalArrow
  let fV := D.extendTensorVertex X f
  let fU := D.extendTensorArrow X q
  let F : (D.tensorDiagonalResolution X).M →ₗ[R] Y.M :=
    fV.comp (LinearMap.fst R V U) + fU.comp (LinearMap.snd R V U)
  refine ⟨F, ?_, ?_⟩
  · intro p z hz
    have h := (coneGrading_mem p z).mp hz
    have hv := D.extendTensorVertex_mem_grade X Y hXzero hXoff s f hf h.1
    have hu := D.extendTensorArrow_mem_grade X Y hXzero hXoff (s - 1) q hq h.2
    have he : p + 1 + (s - 1) = p + s := by omega
    rw [he] at hu
    exact Submodule.add_mem _ hv hu
  · intro a z
    change fV (D.tensorRightAction X D.diagonalVertex (op a) z.1) +
      fU (D.tensorRightAction X D.diagonalArrow (op a) z.2) =
      op a • (fV z.1 + fU z.2)
    rw [D.extendTensorVertex_right, D.extendTensorArrow_right, smul_add]

theorem extendTensorDiagonal_vertex (s : ℤ) (f : X →ₗ[R] Y.M) (q : B → X →ₗ[R] Y.M)
    (hf : ∀ x : X, f x ∈ Y.grading s)
    (hq : ∀ (b : B) (x : X), q b x ∈ Y.grading (D.degree b.2.2 + (s - 1)))
    (v : tensorObj X D.diagonalVertex) :
    (D.extendTensorDiagonal X Y hXzero hXoff s f q hf hq).val (v, 0) =
      D.extendTensorVertex X f v := by
  unfold extendTensorDiagonal
  change D.extendTensorVertex X f v + D.extendTensorArrow X q 0 = _
  rw [map_zero, add_zero]

theorem extendTensorDiagonal_arrow (s : ℤ) (f : X →ₗ[R] Y.M) (q : B → X →ₗ[R] Y.M)
    (hf : ∀ x : X, f x ∈ Y.grading s)
    (hq : ∀ (b : B) (x : X), q b x ∈ Y.grading (D.degree b.2.2 + (s - 1)))
    (u : tensorObj X D.diagonalArrow) :
    (D.extendTensorDiagonal X Y hXzero hXoff s f q hf hq).val (0, u) =
      D.extendTensorArrow X q u := by
  unfold extendTensorDiagonal
  change D.extendTensorVertex X f 0 + D.extendTensorArrow X q u = _
  rw [map_zero, zero_add]

end IntegralARC.Lift.QuiverDGData
