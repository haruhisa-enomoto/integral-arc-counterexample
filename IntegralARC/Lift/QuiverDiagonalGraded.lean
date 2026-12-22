module

public import IntegralARC.Lift.QuiverDiagonalProjective
public import IntegralARC.Kernel.MatrixCone
import TauCeti.RingTheory.GradedAlgebra.TensorProduct

/-! # The small quiver cone of a graded source

`tensorDiagonal_leftOrthogonal_of_adjoin` asks the source `X` to be projective and concentrated in
degree zero. Here `X` may have any grading and differential. What is used is that closed maps out
of `X` into acyclic modules are null-homotopic (`NullHom`), for both sign conventions: the vertex
generators need this for chain maps and the arrow generators for anti-chain maps. Under this
hypothesis and a rank function on the arrows, the small cone `X ⊗ Δ` is homotopically projective
(`tensorDiagonal_leftOrthogonal_of_nullHom`).
-/

@[expose] public noncomputable section

namespace IntegralARC.Lift.QuiverDGData

open TauCeti TauCeti.PathAlgebra CategoryTheory MulOpposite DifferentialGradedModule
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

/-- A linear map `X → Y` raising degrees by `s`. -/
def HasDeg (s : ℤ) (f : X →ₗ[R] Y.M) : Prop :=
  ∀ (m : ℤ) (x : X), x ∈ X.grading m → f x ∈ Y.grading (m + s)

theorem hasDeg_zero (s : ℤ) : D.HasDeg X Y s 0 := fun _ _ _ ↦ Submodule.zero_mem _

theorem envelopeEval_mem_grade' {p s m : ℤ} (f : X →ₗ[R] Y.M) (hf : D.HasDeg X Y s f)
    {u : E} (hu : u ∈ ((G).tensorProduct (G).opposite).piece p) {x : X}
    (hx : x ∈ X.grading m) :
    envelopeEval f u x ∈ Y.grading (m + p + s) := by
  let out : E →ₗ[R] Y.M := (LinearMap.applyₗ' R x).comp (envelopeEval f)
  apply (G).tensorProduct_piece_le_of_add_eq (G).opposite
    (C := (Y.grading (m + p + s)).comap out) _ hu
  intro i j hij a ha b hb
  change envelopeEval f (a ⊗ₜ[R] b) x ∈ Y.grading (m + p + s)
  rw [envelopeEval_tmul]
  rw [InternalGrading.mem_opposite_piece_iff] at hb
  have ha' : a ∈ gradeBy R D.degree i := by
    simpa only [InternalGrading.ofDecomposition_piece] using ha
  have hz := op_smul_mem_of_mem_graded ha' hx
  have h1 := hf _ _ hz
  have he : m + p + s = m + i + s + j := by omega
  rw [he, ← op_unop b]
  exact Y.smul_mem _ j _ b.unop h1 hb

theorem extendTensorVertex_mem_grade' (s : ℤ) (f : X →ₗ[R] Y.M) (hf : D.HasDeg X Y s f) {p : ℤ}
    {z : tensorObj X D.diagonalVertex} (hz : z ∈ (tensorObj X D.diagonalVertex).grading p) :
    D.extendTensorVertex X f z ∈ Y.grading (p + s) := by
  let : SetLike.GradedSMul (InternalGrading.ofDecomposition (gradeBy R D.degree)).opposite.piece
      (InternalGrading.ofDecomposition X.grading).piece := by
    simpa only [InternalGrading.ofDecomposition_piece] using X.gradedSMul
  let : SetLike.GradedSMul (gradeBy R D.degree)
      (InternalGrading.ofDecomposition D.diagonalVertex.grading).piece := by
    simpa only [InternalGrading.ofDecomposition_piece] using D.diagonalVertex.gradedLeft
  apply BalancedTensorProduct.map_mem_of_tmul
    (𝒜 := gradeBy R D.degree)
    (InternalGrading.ofDecomposition X.grading)
    (InternalGrading.ofDecomposition D.diagonalVertex.grading)
    Y.grading (D.extendTensorVertex X f) s _ hz
  intro i j x v hx hv
  rw [InternalGrading.ofDecomposition_piece] at hx hv
  rw [extendTensorVertex_tmul]
  exact D.envelopeEval_mem_grade' X Y f hf
    ((mem_vertexTensorGrading_piece_iff R (Fin n) D.degree).mp
      ((mem_vertexTensorDGBimodule_grading_iff _ _).mp hv)) hx

variable [∀ i j : Fin n, DecidableEq (i ⟶ j)]

local notation "B" => (Σ i j : Fin n, i ⟶ j)
local notation "Γ" => InternalGrading.tensorProduct (G) (InternalGrading.opposite (G))
local notation "T" => (arrowTensorGrading R (Fin n) D.degree)

private theorem extendTensorArrow_on_piece' (s : ℤ) (f : B → X →ₗ[R] Y.M)
    (hf : ∀ b : B, D.HasDeg X Y (D.degree b.2.2 + s) (f b))
    {m : ℤ} {x : X} (hx : x ∈ X.grading m) (p : ℤ) (z : arrowTensorBimodule R (Fin n))
    (hz : z ∈ (T).piece p) :
    D.extendTensorArrow X f (tmul R A x (show D.diagonalArrow from z)) ∈
      Y.grading (m + p + s) := by
  let F : D.diagonalArrow →ₗ[R] Y.M :=
    (D.extendTensorArrow X f).comp ((BalancedTensorProduct.mk R A) x)
  rw [← BalancedTensorProduct.mk_apply]
  change F z ∈ Y.grading (m + p + s)
  rw [← DirectSum.decompose_of_mem_same (T).piece hz]
  clear hz
  induction z using DirectSum.induction_on with
  | zero => simp
  | add u v hu hv =>
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add]
    exact (Y.grading (m + p + s)).add_mem hu hv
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
    change D.extendTensorArrow X f ((BalancedTensorProduct.mk R A) x
      (show D.diagonalArrow from r.val • a)) ∈ _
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
    have hmap := D.envelopeEval_mem_grade' X Y (f ⟨i, j, b⟩) (hf ⟨i, j, b⟩) hgrade hx
    have heq : m + (p - w) + (w + s) = m + p + s := by omega
    rw [heq] at hmap
    rw [Submodule.coe_smul, coe_spanSingletonGenerator]
    exact hmap

theorem extendTensorArrow_mem_grade' (s : ℤ) (f : B → X →ₗ[R] Y.M)
    (hf : ∀ b : B, D.HasDeg X Y (D.degree b.2.2 + s) (f b))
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
    (InternalGrading.ofDecomposition X.grading)
    (InternalGrading.ofDecomposition D.diagonalArrow.grading)
    Y.grading (D.extendTensorArrow X f) s _ hz
  intro i j x v hx hv
  rw [InternalGrading.ofDecomposition_piece] at hx hv
  exact D.extendTensorArrow_on_piece' X Y s f hf hx j v
    ((mem_arrowTensorDGBimodule_grading_iff _ _).mp hv)

/-- The map of `extendTensorDiagonal'` with its formula. -/
opaque extendTensorDiagonalAux (s : ℤ) (f : X →ₗ[R] Y.M) (q : B → X →ₗ[R] Y.M)
    (hf : D.HasDeg X Y s f) (hq : ∀ b : B, D.HasDeg X Y (D.degree b.2.2 + (s - 1)) (q b)) :
    {F : HomogeneousMap D.algebra (D.tensorDiagonalResolution X) Y s //
      ∀ z, F.val z = D.extendTensorVertex X f z.1 + D.extendTensorArrow X q z.2} := by
  let V := tensorObj X D.diagonalVertex
  let U := tensorObj X D.diagonalArrow
  let fV := D.extendTensorVertex X f
  let fU := D.extendTensorArrow X q
  let F : (D.tensorDiagonalResolution X).M →ₗ[R] Y.M :=
    fV.comp (LinearMap.fst R V U) + fU.comp (LinearMap.snd R V U)
  refine ⟨⟨F, ?_, ?_⟩, fun _ ↦ rfl⟩
  · intro p z hz
    have h := (coneGrading_mem p z).mp hz
    have hv := D.extendTensorVertex_mem_grade' X Y s f hf h.1
    have hu := D.extendTensorArrow_mem_grade' X Y (s - 1) q hq h.2
    have he : p + 1 + (s - 1) = p + s := by omega
    rw [he] at hu
    exact Submodule.add_mem _ hv hu
  · intro a z
    change fV (D.tensorRightAction X D.diagonalVertex (op a) z.1) +
      fU (D.tensorRightAction X D.diagonalArrow (op a) z.2) =
      op a • (fV z.1 + fU z.2)
    rw [D.extendTensorVertex_right, D.extendTensorArrow_right, smul_add]

/-- Extend vertex and arrow values of any degrees to a graded map out of the cone. Its body is sealed:
a checker that sees all bodies would unfold it in comparisons of graded maps, at a high cost. -/
def extendTensorDiagonal' (s : ℤ) (f : X →ₗ[R] Y.M) (q : B → X →ₗ[R] Y.M)
    (hf : D.HasDeg X Y s f) (hq : ∀ b : B, D.HasDeg X Y (D.degree b.2.2 + (s - 1)) (q b)) :
    HomogeneousMap D.algebra (D.tensorDiagonalResolution X) Y s :=
  (D.extendTensorDiagonalAux X Y s f q hf hq).1

theorem extendTensorDiagonal'_vertex (s : ℤ) (f : X →ₗ[R] Y.M) (q : B → X →ₗ[R] Y.M)
    (hf : D.HasDeg X Y s f) (hq : ∀ b : B, D.HasDeg X Y (D.degree b.2.2 + (s - 1)) (q b))
    (v : tensorObj X D.diagonalVertex) :
    (D.extendTensorDiagonal' X Y s f q hf hq).val (v, 0) = D.extendTensorVertex X f v := by
  refine ((D.extendTensorDiagonalAux X Y s f q hf hq).2 _).trans ?_
  change D.extendTensorVertex X f v + D.extendTensorArrow X q 0 = _
  rw [map_zero, add_zero]

theorem extendTensorDiagonal'_arrow (s : ℤ) (f : X →ₗ[R] Y.M) (q : B → X →ₗ[R] Y.M)
    (hf : D.HasDeg X Y s f) (hq : ∀ b : B, D.HasDeg X Y (D.degree b.2.2 + (s - 1)) (q b))
    (u : tensorObj X D.diagonalArrow) :
    (D.extendTensorDiagonal' X Y s f q hf hq).val (0, u) = D.extendTensorArrow X q u := by
  refine ((D.extendTensorDiagonalAux X Y s f q hf hq).2 _).trans ?_
  change D.extendTensorVertex X f 0 + D.extendTensorArrow X q u = _
  rw [map_zero, zero_add]

local notation "Res" => D.tensorDiagonalResolution X

/-- Closed maps out of `X` into `Y`, for either sign convention, are null-homotopic. -/
def NullHom : Prop :=
  ∀ (k : ℤ) (ε : ℤˣ) (u : X →ₗ[R] Y.M), D.HasDeg X Y k u →
    (∀ x, Y.d (u x) = ε • u (X.differential x)) →
    ∃ H : X →ₗ[R] Y.M, D.HasDeg X Y (k - 1) H ∧ ∀ x, u x = Y.d (H x) + ε • H (X.differential x)

theorem coneVertexInput_mem' {m : ℤ} {x : X} (hx : x ∈ X.grading m) :
    D.coneVertexInput X x ∈ (Res).grading m := by
  rw [D.coneVertexInput_apply]
  apply (coneGrading_mem (K := D.diagonalTensorRight (tensorObj X D.diagonalArrow))
    (L := D.diagonalTensorRight (tensorObj X D.diagonalVertex)) m _).mpr
  refine ⟨?_, Submodule.zero_mem _⟩
  let v : D.diagonalVertex := spanSingletonGenerator (vertexTensorIdempotent R (Fin n))
  have hv : v ∈ D.diagonalVertex.grading 0 :=
    (mem_vertexTensorDGBimodule_grading_iff _ _).mpr
      (spanSingletonGenerator_mem_vertexTensorGrading_zero R (Fin n) D.degree)
  simpa only [add_zero] using tmul_mem_tensorObj_grading (M := X) (N := D.diagonalVertex) hx hv

theorem coneArrowInput_mem' {m : ℤ} {x : X} (hx : x ∈ X.grading m) {i j : Fin n} (a : i ⟶ j) :
    D.coneArrowInput X (ofArrow a) x ∈ (Res).grading (m + (D.degree a - 1)) := by
  rw [D.coneArrowInput_apply]
  apply (coneGrading_mem (K := D.diagonalTensorRight (tensorObj X D.diagonalArrow))
    (L := D.diagonalTensorRight (tensorObj X D.diagonalVertex)) _ _).mpr
  refine ⟨Submodule.zero_mem _, ?_⟩
  let v : D.diagonalArrow := arrowTensorDerivation R (Fin n) (ofArrow a)
  have hv : v ∈ D.diagonalArrow.grading (D.degree a) :=
    (mem_arrowTensorDGBimodule_grading_iff _ _).mpr
      (arrowTensorDerivation_ofArrow_mem R (Fin n) D.degree a)
  rw [show m + (D.degree a - 1) + 1 = m + D.degree a by ring]
  exact tmul_mem_tensorObj_grading (M := X) (N := D.diagonalArrow) hx hv

theorem d_coneVertexInput_of_mem {m : ℤ} {x : X} (hx : x ∈ X.grading m) :
    (Res).d (D.coneVertexInput X x) = D.coneVertexInput X (X.differential x) := by
  change coneD (D.tensorDiagonalSequence X).f (D.tensorVertexGenerator X x, 0) = _
  rw [coneD_apply, map_zero, add_zero, map_zero, neg_zero]
  change ((tensorObj X D.diagonalVertex).differential (D.tensorVertexGenerator X x), 0) = _
  unfold tensorVertexGenerator
  rw [tensorObj_differential_tmul hx, vertexTensorDGBimodule_differential_apply,
    vertexTensorBimoduleDifferential_spanSingletonGenerator D.pathVertex_closed, tmul_zero,
    smul_zero, add_zero]
  rfl

theorem d_coneArrowInput_of_mem {m : ℤ} {x : X} (hx : x ∈ X.grading m) (a : A) :
    (Res).d (D.coneArrowInput X a x) =
      (D.tensorDiagonalBoundary X (D.tensorArrowGenerator X x a),
        -D.tensorArrowGenerator X (X.differential x) a -
          m.negOnePow • D.tensorArrowGenerator X x (D.algebra.d a)) := by
  change coneD (D.tensorDiagonalSequence X).f (0, D.tensorArrowGenerator X x a) = _
  rw [coneD_apply, map_zero, zero_add]
  apply Prod.ext
  · rfl
  · change -(tensorObj X D.diagonalArrow).differential (D.tensorArrowGenerator X x a) = _
    unfold tensorArrowGenerator
    rw [tensorObj_differential_tmul hx, arrowTensorDGBimodule_differential_apply,
      arrowTensorBimoduleDifferential_arrowTensorDerivation D.pathIsDG D.pathVertex_closed,
      neg_add, sub_eq_add_neg]

theorem d_coneVertexInput (x : X) :
    (Res).d (D.coneVertexInput X x) = D.coneVertexInput X (X.differential x) := by
  induction x using DirectSum.Decomposition.inductionOn X.grading with
  | zero => simp only [map_zero]
  | homogeneous x => exact D.d_coneVertexInput_of_mem X x.2
  | add x y hx hy => simp only [map_add, hx, hy]

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] in
theorem differential_e_smul (i : Fin n) (x : X) :
    X.differential (op (vertexIdempotent R i) • x) =
      op (vertexIdempotent R i) • X.differential x :=
  IntegralARC.Kernel.d_smul_of_closed (D.diagonalTensorRight X)
    (IntegralARC.Kernel.e_deg (D := D) i) (IntegralARC.Kernel.e_closed (D := D) i) x

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] in
theorem Y_d_e_smul (i : Fin n) (y : Y.M) :
    Y.d (op (vertexIdempotent R i) • y) = op (vertexIdempotent R i) • Y.d y :=
  IntegralARC.Kernel.d_smul_of_closed Y
    (IntegralARC.Kernel.e_deg (D := D) i) (IntegralARC.Kernel.e_closed (D := D) i) y

/-- A map vanishing on the vertex terms and on the arrows of a set containing the letters of
`d b` takes the boundary of an arrow input to minus the input of the boundary. -/
theorem coneMap_d_arrow {s : ℤ} (f : D.ConeMap X Y s) (hv : ∀ v, f.val (v, 0) = 0)
    (P : B → Prop) (hP : ∀ c : B, P c → ∀ x, f.val (D.coneArrowInput X (ofArrow c.2.2) x) = 0)
    (b : B) (hb : D.algebra.d (ofArrow b.2.2) ∈ rankSpan R P)
    (x : X) :
    f.val ((Res).d (D.coneArrowInput X (ofArrow b.2.2) x)) =
      -f.val (D.coneArrowInput X (ofArrow b.2.2) (X.differential x)) := by
  induction x using DirectSum.Decomposition.inductionOn X.grading with
  | zero => simp only [map_zero, neg_zero]
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]
  | @homogeneous m x =>
    rw [D.d_coneArrowInput_of_mem X x.2]
    have hz := D.coneMap_zero_at_rankSpan X Y f P hP _ hb x.1
    rw [D.coneArrowInput_apply] at hz
    let Vt := tensorObj X D.diagonalVertex
    let Tt := tensorObj X D.diagonalArrow
    let fT : Tt →ₗ[R] Y.M := f.val.comp (LinearMap.inr R Vt Tt)
    have hsplit (v : Vt) (t : Tt) : f.val ((v, t) : (Res).M) = f.val (v, 0) + fT t := by
      change f.val (v, t) = f.val (v, 0) + f.val (0, t)
      rw [← map_add]
      congr 1
      exact Prod.ext (add_zero v).symm (zero_add t).symm
    rw [hsplit, hv, zero_add, map_sub, map_neg, Units.smul_def, map_zsmul]
    change -f.val (0, D.tensorArrowGenerator X (X.differential x.1) (ofArrow b.2.2)) -
      _ • f.val (0, D.tensorArrowGenerator X x.1 (D.algebra.d (ofArrow b.2.2))) = _
    rw [hz, smul_zero, sub_zero]
    rfl

variable {X Y} in
/-- The residual of a closed map vanishes on the vertex inputs after a vertex correction. -/
theorem exists_kill_vertices' (hX : D.NullHom X Y) (f : D.ConeMap X Y 0)
    (hf : D.ConeClosed X Y f) :
    ∃ h : D.ConeMap X Y (-1),
      ∀ x : X, (D.coneResidual X Y f h).val (D.coneVertexInput X x) = 0 := by
  let F := f.val.comp (D.coneVertexInput X)
  have hF : D.HasDeg X Y 0 F := fun m x hx ↦ f.2.1 m _ (D.coneVertexInput_mem' X hx)
  have hc : ∀ x, Y.d (F x) = (1 : ℤˣ) • F (X.differential x) := by
    intro x
    rw [one_smul]
    change Y.d (f.val _) = f.val (D.coneVertexInput X _)
    rw [hf, D.d_coneVertexInput]
  obtain ⟨H, hH, hHd⟩ := hX 0 1 F hF hc
  have hH' : D.HasDeg X Y (-1) H := by simpa using hH
  let h := D.extendTensorDiagonal' X Y (-1) H 0 hH' (fun _ ↦ D.hasDeg_zero X Y _)
  refine ⟨h, fun x ↦ ?_⟩
  rw [coneResidual_apply, D.d_coneVertexInput, D.coneVertexInput_apply, D.coneVertexInput_apply]
  change F x - (Y.d ((D.extendTensorDiagonal' X Y (-1) H 0 hH' (fun _ ↦ D.hasDeg_zero X Y _)).val
      (D.tensorVertexGenerator X x, 0)) +
    (D.extendTensorDiagonal' X Y (-1) H 0 hH' (fun _ ↦ D.hasDeg_zero X Y _)).val
      (D.tensorVertexGenerator X (X.differential x), 0)) = 0
  rw [D.extendTensorDiagonal'_vertex, D.extendTensorDiagonal'_vertex, tensorVertexGenerator,
    tensorVertexGenerator, D.extendTensorVertex_generator, D.extendTensorVertex_generator,
    map_sum, ← Finset.sum_add_distrib]
  let a := vertexIdempotent R (Q := Fin n)
  have hv (i : Fin n) : F (op (a i) • x) = op (a i) • F x := by
    change f.val (D.coneVertexInput X (op (a i) • x)) = _
    rw [D.coneVertexInput_idem]
    exact f.2.2 (a i) _
  have hFx : F x = ∑ i : Fin n, op (a i) • F (op (a i) • x) := by
    have ha (i : Fin n) : a i * a i = a i := vertexIdempotent_mul_self i
    simp only [hv, smul_smul, ← op_mul, ha, ← Finset.sum_smul]
    have hone : (∑ i : Fin n, op (a i)) = (1 : Aᵐᵒᵖ) := calc
      _ = op (∑ i : Fin n, a i) :=
          (map_sum (opLinearEquiv R : A ≃ₗ[R] Aᵐᵒᵖ) a Finset.univ).symm
      _ = 1 := by
        change op (∑ i : Fin n, vertexIdempotent R i) = _
        rw [← one_def, op_one]
    rw [hone, one_smul]
  rw [hFx, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [D.Y_d_e_smul Y i, ← smul_add, ← D.differential_e_smul X i, ← smul_sub, hHd, one_smul,
    sub_self, smul_zero]

variable {X Y} in
/-- Primitives on the arrow inputs with a given tag. -/
theorem exists_arrow_primitives' (hX : D.NullHom X Y) (tag : B → Prop) (g : D.ConeMap X Y 0)
    (hc : ∀ b : B, tag b → ∀ x : X, Y.d (g.val (D.coneArrowInput X (ofArrow b.2.2) x)) =
      -g.val (D.coneArrowInput X (ofArrow b.2.2) (X.differential x))) :
    ∃ h : D.ConeMap X Y (-1),
      (∀ v : tensorObj X D.diagonalVertex, h.val (v, 0) = 0) ∧
      (∀ b : B, tag b → ∀ x : X, Y.d (h.val (D.coneArrowInput X (ofArrow b.2.2) x)) -
        h.val (D.coneArrowInput X (ofArrow b.2.2) (X.differential x)) =
          g.val (D.coneArrowInput X (ofArrow b.2.2) x)) ∧
      (∀ b : B, ¬ tag b → ∀ x : X, h.val (D.coneArrowInput X (ofArrow b.2.2) x) = 0) := by
  classical
  let Gb : B → X →ₗ[R] Y.M := fun b ↦ g.val.comp (D.coneArrowInput X (ofArrow b.2.2))
  have hG (b : B) : D.HasDeg X Y (D.degree b.2.2 - 1) (Gb b) :=
    fun m x hx ↦ by
      have := g.2.1 _ _ (D.coneArrowInput_mem' X hx b.2.2)
      rwa [add_zero] at this
  have hh (b : B) : ∃ q : X →ₗ[R] Y.M, D.HasDeg X Y (D.degree b.2.2 + (-1 - 1)) q ∧
      (tag b → ∀ x, Gb b x = Y.d (q x) - q (X.differential x)) ∧ (¬ tag b → q = 0) := by
    by_cases hb : tag b
    · obtain ⟨q, hq, hqd⟩ := hX _ (-1) (Gb b) (hG b) (fun x ↦ by
        change Y.d (g.val _) = _
        rw [hc b hb x, Units.neg_smul, one_smul]
        rfl)
      refine ⟨q, fun m x hx ↦ ?_, fun _ x ↦ ?_, fun h ↦ (h hb).elim⟩
      · have := hq m x hx
        rwa [show m + (D.degree b.2.2 - 1 - 1) = m + (D.degree b.2.2 + (-1 - 1)) by ring] at this
      · rw [hqd x, Units.neg_smul, one_smul, sub_eq_add_neg]
    · exact ⟨0, D.hasDeg_zero X Y _, fun h ↦ (hb h).elim, fun _ ↦ rfl⟩
  choose q hq hqd hq0 using hh
  let h := D.extendTensorDiagonal' X Y (-1) 0 q (D.hasDeg_zero X Y _) hq
  have hvert : ∀ v : tensorObj X D.diagonalVertex, h.val (v, 0) = 0 := by
    intro v
    change (D.extendTensorDiagonal' X Y (-1) 0 q (D.hasDeg_zero X Y _) hq).val (v, 0) = 0
    rw [D.extendTensorDiagonal'_vertex]
    have hv : D.extendTensorVertex X (0 : X →ₗ[R] Y.M) = 0 := by
      apply D.tensoredVertex_hom_eq_zero X
      · exact D.extendTensorVertex_right X 0
      · intro x
        rw [D.extendTensorVertex_generator]
        simp
    rw [hv, LinearMap.zero_apply]
  have harr (b : B) (x : X) : h.val (D.coneArrowInput X (ofArrow b.2.2) x) =
      op (vertexIdempotent R b.1) • q b (op (vertexIdempotent R b.2.1) • x) := by
    rcases b with ⟨i, j, a⟩
    rw [D.coneArrowInput_apply]
    change (D.extendTensorDiagonal' X Y (-1) 0 q (D.hasDeg_zero X Y _) hq).val
      (0, D.tensorArrowGenerator X x (ofArrow a)) = _
    rw [D.extendTensorDiagonal'_arrow, tensorArrowGenerator, D.extendTensorArrow_generator]
  refine ⟨h, hvert, fun b hb x ↦ ?_, fun b hb x ↦ ?_⟩
  · rw [harr, harr, D.Y_d_e_smul Y, ← D.differential_e_smul X, ← smul_sub, ← hqd b hb]
    rcases b with ⟨i, j, a⟩
    change op (vertexIdempotent R i) • g.val (D.coneArrowInput X (ofArrow a)
      (op (vertexIdempotent R j) • x)) = _
    rw [D.coneArrowInput_target, ← g.2.2]
    change g.val ((Res).rmodule.smul (op (vertexIdempotent R i))
      (D.coneArrowInput X (ofArrow a) x)) = _
    rw [D.coneArrowInput_source]
  · rw [harr, hq0 b hb, LinearMap.zero_apply, smul_zero]

section Induction

variable {X Y} (μ : (Σ i j : Fin n, i ⟶ j) → ℕ)
  (hμ : ∀ b : (Σ i j : Fin n, i ⟶ j), D.algebra.d (ofArrow b.2.2) ∈
    rankSpan R (fun c ↦ μ c < μ b))

include hμ in
theorem exists_cone_homotopy_upto' (hX : D.NullHom X Y) (f : D.ConeMap X Y 0)
    (hf : D.ConeClosed X Y f) :
    ∀ N : ℕ, ∃ h : D.ConeMap X Y (-1),
      (∀ x : X, (D.coneResidual X Y f h).val (D.coneVertexInput X x) = 0) ∧
      (∀ b : B, μ b < N → ∀ x : X,
        (D.coneResidual X Y f h).val (D.coneArrowInput X (ofArrow b.2.2) x) = 0) := by
  intro N
  induction N with
  | zero =>
    obtain ⟨h, hh⟩ := D.exists_kill_vertices' hX f hf
    exact ⟨h, hh, fun b hb ↦ absurd hb (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨h, hvert, harr⟩ := ih
    let g := D.coneResidual X Y f h
    have hg := D.coneResidual_closed X Y f hf h
    have hgv (v : tensorObj X D.diagonalVertex) : g.val (v, 0) = 0 :=
      D.coneMap_zero_at_vertexTerm X Y g hvert v
    have hcyc (b : B) (hb : μ b = N) (x : X) :
        Y.d (g.val (D.coneArrowInput X (ofArrow b.2.2) x)) =
          -g.val (D.coneArrowInput X (ofArrow b.2.2) (X.differential x)) := by
      rw [show D.ConeClosed X Y g from hg]
      exact D.coneMap_d_arrow X Y g hgv (fun c ↦ μ c < μ b) (fun c hc ↦ harr c (hb ▸ hc)) b
        (hμ b) x
    obtain ⟨hA, hAv, hAd, hAoff⟩ := D.exists_arrow_primitives' hX (fun b ↦ μ b = N) g hcyc
    have hAsmall (b : B) (hb : μ b < N) (x : X) :
        hA.val (D.coneArrowInput X (ofArrow b.2.2) x) = 0 :=
      hAoff b (Nat.ne_of_lt hb) x
    refine ⟨h + hA, fun x ↦ ?_, fun b hb x ↦ ?_⟩
    · rw [coneResidual_add_apply, coneResidual_apply, hvert, D.d_coneVertexInput,
        D.coneVertexInput_apply, D.coneVertexInput_apply, hAv, hAv, map_zero, add_zero, sub_zero]
    · rw [coneResidual_add_apply, coneResidual_apply]
      have hsmall : D.algebra.d (ofArrow b.2.2) ∈ rankSpan R (fun c ↦ μ c < N) :=
        rankSpan_mono (fun c hc ↦ by omega) (hμ b)
      rw [D.coneMap_d_arrow X Y hA hAv (fun c ↦ μ c < N) hAsmall b hsmall x]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | heq
      · rw [harr b hlt x, hAsmall b hlt x, hAsmall b hlt, map_zero, neg_zero, add_zero,
          sub_zero]
      · rw [← hAd b heq x]
        abel

include hμ in
theorem exists_cone_homotopy_general' (hX : D.NullHom X Y) (N : ℕ) (hN : ∀ b : B, μ b < N)
    (f : D.ConeMap X Y 0) (hf : D.ConeClosed X Y f) :
    ∃ h : D.ConeMap X Y (-1), ∀ z : (Res).M, f.val z = Y.d (h.val z) + h.val ((Res).d z) := by
  obtain ⟨h, hv, ha⟩ := D.exists_cone_homotopy_upto' μ hμ hX f hf N
  have hr : D.coneResidual X Y f h = 0 := by
    apply D.tensorDiagonal_homogeneousMap_eq_zero X Y
    · intro x
      have hh := hv x
      rwa [D.coneVertexInput_apply] at hh
    · intro i j a x
      have hh := ha ⟨i, j, a⟩ (hN _) x
      rwa [D.coneArrowInput_apply] at hh
  refine ⟨h, fun z ↦ ?_⟩
  have hz := congrArg (fun g : D.ConeMap X Y 0 ↦ g.val z) hr
  change (D.coneResidual X Y f h).val z = 0 at hz
  rw [coneResidual_apply] at hz
  exact sub_eq_zero.mp hz

end Induction

/-- **The small cone of a graded source is homotopically projective** when closed maps out of
the source into acyclic modules are null-homotopic and the arrows have a rank lowering their
boundaries. -/
theorem tensorDiagonal_leftOrthogonal_of_nullHom
    (hX : ∀ Y : DifferentialGradedModule.{0,0,0} D.algebra, Y.toCochainComplex.Acyclic →
      D.NullHom X Y)
    (μ : B → ℕ) (hμ : ∀ b : B, D.algebra.d (ofArrow b.2.2) ∈ rankSpan R (fun c ↦ μ c < μ b))
    (N : ℕ) (hN : ∀ b : B, μ b < N) :
    (acyclic' D.algebra).leftOrthogonal ((toHomotopyCategory D.algebra).obj Res) := by
  refine (General.leftOrthogonal_acyclic_iff Res).2 ?_
  intro Y' hY' f
  let F : D.ConeMap X Y' 0 := ⟨f.toFun,
    fun p x hx ↦ by simpa only [add_zero] using f.map_grading p x hx,
    fun a x ↦ f.map_smul x a⟩
  have hf : D.ConeClosed X Y' F := fun z ↦ (LinearMap.congr_fun f.map_d z).symm
  obtain ⟨h, hh⟩ := D.exists_cone_homotopy_general' μ hμ (hX Y' hY') N hN F hf
  apply (General.isNullHomotopic_iff_homotopic_zero f).mp
  let l : (Res).M →ₗ[D.algebra.Aᵐᵒᵖ] Y'.M :=
    { toFun := h.val
      map_add' := map_add _
      map_smul' a x := by
        have he := h.2.2 a.unop x
        rw [op_unop] at he
        exact he }
  refine ⟨l, ?_, hh⟩
  intro p x hx
  change h.val x ∈ Y'.grading (p - 1)
  simpa only [sub_eq_add_neg] using h.2.1 p x hx

end IntegralARC.Lift.QuiverDGData
