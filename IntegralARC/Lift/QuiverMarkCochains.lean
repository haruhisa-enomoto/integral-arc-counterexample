module

public import IntegralARC.Lift.QuiverDiagonalProjective
public import IntegralARC.Lift.QuiverDiagonalTensor
public import IntegralARC.Lift.CoordinateDual
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Explicit cochains for maps from the small cone to a degree-zero mark

Let `ρS` and `ρT` be degree-zero representations of an ordered quiver DG algebra on
finite free modules `S` and `T`. The dual coordinate modules are right DG modules.
Maps from the small cone of the first to the second are determined by their values on
the vertex generator and on the suspended arrow generators. In transposed coordinates
these are rectangular maps `T → S` in the vertex and arrow corners. This generalizes the
coordinates of the six-vertex leaf to every ordered quiver.
-/

@[expose] public noncomputable section

namespace IntegralARC.Lift

open TauCeti TauCeti.PathAlgebra MulOpposite DifferentialGradedModule DGBimoduleCat

section Duality

variable {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0,0} R}
variable {V : Type} [AddCommGroup V] [Module R V]

/-- The dual coordinates of a degree-zero representation, as a right DG module. -/
def rightMarkOf (ρ : A.Hom (DifferentialGradedAlgebra.degreeZero R (Module.End R V))) :
    DifferentialGradedModule.{0,0,0} A :=
  DifferentialGradedModule.restrictScalars ρ (coordinateDual R V)

variable (ρ : A.Hom (DifferentialGradedAlgebra.degreeZero R (Module.End R V)))

/-- The identification of the right mark with the coordinate dual. -/
def markCoord : (rightMarkOf ρ).M ≃ₗ[R] Module.Dual R V := LinearEquiv.refl R _

theorem rightMarkOf_smul (b : A.A) (f : (rightMarkOf ρ).M) (x : V) :
    markCoord ρ (MulOpposite.op b • f) x = markCoord ρ f (ρ.toAlgebraHom b x) := rfl

theorem rightMarkOf_grading (p : ℤ) :
    (rightMarkOf ρ).grading p = if p = 0 then ⊤ else ⊥ := rfl

theorem rightMarkOf_d : (rightMarkOf ρ).d = 0 := rfl

end Duality

section Transpose

variable {R : Type} [CommRing R]
variable {S T : Type} [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T]
  [Module.Free R S] [Module.Finite R S] [Module.Free R T] [Module.Finite R T]

def transposeFrom (f : Module.Dual R S →ₗ[R] Module.Dual R T) : T →ₗ[R] S :=
  (Module.evalEquiv R S).symm.toLinearMap.comp (f.dualMap.comp (Module.evalEquiv R T).toLinearMap)

theorem transposeFrom_pair (f : Module.Dual R S →ₗ[R] Module.Dual R T)
    (x : Module.Dual R S) (y : T) : x (transposeFrom f y) = f x y := by
  unfold transposeFrom
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Module.apply_evalEquiv_symm_apply, LinearMap.dualMap_apply]
  rfl

variable (R S T) in
/-- Rectangular maps `T → S` are dual to maps between the coordinate duals. -/
def coordTranspose : (T →ₗ[R] S) ≃ₗ[R] (Module.Dual R S →ₗ[R] Module.Dual R T) where
  __ := Module.Dual.transpose (R := R) (M := T) (M' := S)
  invFun := transposeFrom
  left_inv f := by
    apply LinearMap.ext
    intro y
    apply (Module.evalEquiv R S).injective
    apply LinearMap.ext
    intro u
    change u (transposeFrom (Module.Dual.transpose (R := R) f) y) = u (f y)
    rw [transposeFrom_pair]
    rfl
  right_inv f := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change x (transposeFrom f y) = f x y
    exact transposeFrom_pair f x y

theorem coordTranspose_pair (f : T →ₗ[R] S) (x : Module.Dual R S) (y : T) :
    coordTranspose R S T f x y = x (f y) := by
  rfl

theorem coordTranspose_symm_pair (f : Module.Dual R S →ₗ[R] Module.Dual R T)
    (x : Module.Dual R S) (y : T) : x ((coordTranspose R S T).symm f y) = f x y :=
  transposeFrom_pair f x y

end Transpose

namespace QuiverDGData

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {n : ℕ} [Quiver (Fin n)] [∀ i j : Fin n, DecidableEq (i ⟶ j)]
variable (D : QuiverDGData R (n := n))
variable {S T : Type} [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T]
  [Module.Free R S] [Module.Finite R S] [Module.Free R T] [Module.Finite R T]
variable (ρS : D.algebra.Hom (DifferentialGradedAlgebra.degreeZero R (Module.End R S)))
  (ρT : D.algebra.Hom (DifferentialGradedAlgebra.degreeZero R (Module.End R T)))

local notation "A" => pathAlgebra R (Fin n)
local notation "B" => (Σ i j : Fin n, i ⟶ j)
local notation "MS" => rightMarkOf ρS
local notation "MT" => rightMarkOf ρT
local notation "XS" => QuiverDGData.diagonalBimoduleOfRight D (rightMarkOf ρS)

local instance : Module Aᵐᵒᵖ (rightMarkOf ρT).M := (rightMarkOf ρT).rmodule
local instance : IsScalarTower R Aᵐᵒᵖ (rightMarkOf ρT).M := (rightMarkOf ρT).isScalarTower
local instance : Module Aᵐᵒᵖ (rightMarkOf ρS).M := (rightMarkOf ρS).rmodule
local instance : IsScalarTower R Aᵐᵒᵖ (rightMarkOf ρS).M := (rightMarkOf ρS).isScalarTower

/-- Maps of degree `s` from the small cone of the source mark to the target mark. -/
abbrev MarkMap (s : ℤ) :=
  HomogeneousMap D.algebra (D.rightDiagonalResolution (rightMarkOf ρS)) (rightMarkOf ρT) s

/-- The source action of a path-algebra element. -/
abbrev actS (a : A) : Module.End R S := ρS.toAlgebraHom a

/-- The target action of a path-algebra element. -/
abbrev actT (a : A) : Module.End R T := ρT.toAlgebraHom a

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] [Module.Free R S] [Module.Finite R S] in
theorem source_zero (x : XS) : x ∈ (XS).grading 0 := by
  change x ∈ (rightMarkOf ρS).grading 0
  rw [rightMarkOf_grading, ite_eq_left rfl]
  trivial

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] [Module.Free R S] [Module.Finite R S] in
theorem source_off_zero (i : ℤ) (hi : i ≠ 0) : (XS).grading i = ⊥ := by
  change (rightMarkOf ρS).grading i = ⊥
  rw [rightMarkOf_grading, ite_eq_right hi]

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] [Module.Free R S] [Module.Finite R S] in
theorem source_d_zero (u : XS) : (XS).differential u = 0 := by
  change (rightMarkOf ρS).d u = 0
  rw [rightMarkOf_d, LinearMap.zero_apply]

/-- The vertex corner of rectangular maps between two vertices. -/
def corner (i j : Fin n) : Submodule R (T →ₗ[R] S) where
  carrier := { f | (actS D ρS (vertexIdempotent R j)).comp f = f ∧
    f.comp (actT D ρT (vertexIdempotent R i)) = f }
  zero_mem' := by simp
  add_mem' := fun hf hg ↦ ⟨by rw [LinearMap.comp_add, hf.1, hg.1],
    by rw [LinearMap.add_comp, hf.2, hg.2]⟩
  smul_mem' := fun r _ hf ↦ ⟨by rw [LinearMap.comp_smul, hf.1],
    by rw [LinearMap.smul_comp, hf.2]⟩

/-- Evaluation at the vertex generator, transposed. -/
def vertexValue {s : ℤ} (f : D.MarkMap ρS ρT s) : T →ₗ[R] S :=
  (coordTranspose R S T).symm (f.val.comp (D.coneVertexInput XS))

/-- Evaluation at the suspended derivative of a path-algebra element, transposed. -/
def arrowValue {s : ℤ} (f : D.MarkMap ρS ρT s) (a : A) : T →ₗ[R] S :=
  (coordTranspose R S T).symm (f.val.comp (D.coneArrowInput XS a))

theorem vertexValue_pair {s : ℤ} (f : D.MarkMap ρS ρT s) (x : (rightMarkOf ρS).M) (y : T) :
    markCoord ρS x (D.vertexValue ρS ρT f y) = markCoord ρT (f.val (D.coneVertexInput XS x)) y :=
  coordTranspose_symm_pair _ x y

theorem arrowValue_pair {s : ℤ} (f : D.MarkMap ρS ρT s) (a : A) (x : (rightMarkOf ρS).M) (y : T) :
    markCoord ρS x (D.arrowValue ρS ρT f a y) =
      markCoord ρT (f.val (D.coneArrowInput XS a x)) y :=
  coordTranspose_symm_pair _ x y

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] [Module.Free R T] [Module.Finite R T] in
private theorem dual_ext {f g : T →ₗ[R] S}
    (h : ∀ (x : (rightMarkOf ρS).M) (y : T), markCoord ρS x (f y) = markCoord ρS x (g y)) :
    f = g := by
  apply LinearMap.ext
  intro y
  apply (Module.evalEquiv R S).injective
  apply LinearMap.ext
  intro x
  exact h x y

theorem vertexValue_eq_zero {s : ℤ} (f : D.MarkMap ρS ρT s) (hs : s ≠ 0) :
    D.vertexValue ρS ρT f = 0 := by
  have h : f.val.comp (D.coneVertexInput XS) = 0 := by
    apply LinearMap.ext
    intro x
    have hx := D.coneVertexInput_mem XS (D.source_zero ρS) x
    have hf := f.2.1 0 _ hx
    rw [zero_add, rightMarkOf_grading, ite_eq_right hs] at hf
    exact (Submodule.mem_bot R).mp hf
  unfold vertexValue
  rw [h, map_zero]

theorem arrowValue_eq_zero {s : ℤ} (f : D.MarkMap ρS ρT s) {i j : Fin n} (a : i ⟶ j)
    (hs : D.degree a - 1 + s ≠ 0) : D.arrowValue ρS ρT f (ofArrow a) = 0 := by
  have h : f.val.comp (D.coneArrowInput XS (ofArrow a)) = 0 := by
    apply LinearMap.ext
    intro x
    have hx := D.coneArrowInput_mem XS (D.source_zero ρS) a x
    have hf := f.2.1 (D.degree a - 1) _ hx
    rw [rightMarkOf_grading, ite_eq_right hs] at hf
    exact (Submodule.mem_bot R).mp hf
  unfold arrowValue
  rw [h, map_zero]

theorem arrowValue_mul {s : ℤ} (f : D.MarkMap ρS ρT s) (a b : A) :
    D.arrowValue ρS ρT f (a * b) =
      (D.actS ρS a).comp (D.arrowValue ρS ρT f b) +
        (D.arrowValue ρS ρT f a).comp (D.actT ρT b) := by
  apply D.dual_ext ρS
  intro x y
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_add,
    arrowValue_pair, D.coneArrowInput_mul, map_add, map_add, LinearMap.add_apply]
  congr 1
  · rw [← rightMarkOf_smul, arrowValue_pair]
  · have h := f.2.2 b (D.coneArrowInput XS a x)
    change f.val ((D.tensorDiagonalResolution XS).rmodule.smul (op b)
      (D.coneArrowInput XS a x)) = _ at h
    rw [h, rightMarkOf_smul, arrowValue_pair]

private def arrowInputPath (x : XS) : A →ₗ[R] (D.tensorDiagonalResolution XS).M where
  toFun a := D.coneArrowInput XS a x
  map_add' a b := by
    rw [D.coneArrowInput_apply, D.coneArrowInput_apply, D.coneArrowInput_apply]
    apply Prod.ext
    · exact (zero_add _).symm
    · unfold QuiverDGData.tensorArrowGenerator
      rw [map_add, BalancedTensorProduct.tmul_add]
      rfl
  map_smul' c a := by
    rw [D.coneArrowInput_apply, D.coneArrowInput_apply]
    apply Prod.ext
    · exact (smul_zero c).symm
    · unfold QuiverDGData.tensorArrowGenerator
      rw [map_smul, BalancedTensorProduct.tmul_smul]
      rfl

omit [Module.Free R S] [Module.Finite R S] in
private theorem arrowInputPath_apply (x : XS) (a : A) :
    D.arrowInputPath ρS x a = D.coneArrowInput XS a x := rfl

/-- Evaluation on the universal derivative is linear in the path input. -/
@[no_expose] def arrowValueLinear {s : ℤ} (f : D.MarkMap ρS ρT s) : A →ₗ[R] (T →ₗ[R] S) where
  toFun a := D.arrowValue ρS ρT f a
  map_add' a b := by
    unfold arrowValue
    rw [← map_add]
    congr 1
    apply LinearMap.ext
    intro x
    change f.val (D.coneArrowInput XS (a + b) x) =
      f.val (D.coneArrowInput XS a x) + f.val (D.coneArrowInput XS b x)
    rw [← D.arrowInputPath_apply ρS x, map_add, map_add, arrowInputPath_apply,
      arrowInputPath_apply]
  map_smul' c a := by
    unfold arrowValue
    rw [← map_smul]
    congr 1
    apply LinearMap.ext
    intro x
    change f.val (D.coneArrowInput XS (c • a) x) = c • f.val (D.coneArrowInput XS a x)
    rw [← D.arrowInputPath_apply ρS x, map_smul, map_smul, arrowInputPath_apply]

@[simp] theorem arrowValueLinear_apply {s : ℤ} (f : D.MarkMap ρS ρT s) (a : A) :
    D.arrowValueLinear ρS ρT f a = D.arrowValue ρS ρT f a := by
  unfold arrowValueLinear; rfl

theorem resolutionMap_ext {s : ℤ} {f g : D.MarkMap ρS ρT s}
    (hV : D.vertexValue ρS ρT f = D.vertexValue ρS ρT g)
    (hA : ∀ (i j : Fin n) (a : i ⟶ j),
      D.arrowValue ρS ρT f (ofArrow a) = D.arrowValue ρS ρT g (ofArrow a)) :
    f = g := by
  apply sub_eq_zero.mp
  apply D.tensorDiagonal_homogeneousMap_eq_zero XS (rightMarkOf ρT)
  · intro x
    have h := (coordTranspose R S T).symm.injective hV
    have hx := LinearMap.congr_fun h x
    change (f.val - g.val) (D.coneVertexInput XS x) = 0
    rw [LinearMap.sub_apply]
    exact sub_eq_zero.mpr hx
  · intro i j a x
    have h := (coordTranspose R S T).symm.injective (hA i j a)
    have hx := LinearMap.congr_fun h x
    change (f.val - g.val) (D.coneArrowInput XS (ofArrow a) x) = 0
    rw [LinearMap.sub_apply]
    exact sub_eq_zero.mpr hx

/-- The differential on arrow values. With `ε` the graded sign of `s`,
`arrowValue (δ f) a = ε (V ∘ a_T − a_S ∘ V + arrowValue f (d a))`. -/
theorem arrowValue_d {s : ℤ} (f : D.MarkMap ρS ρT s) (a : A) :
    D.arrowValue ρS ρT (homogeneousMapDifferential D.algebra f) a =
      DifferentialGraded.gradedSign R s •
        ((D.vertexValue ρS ρT f).comp (D.actT ρT a) - (D.actS ρS a).comp (D.vertexValue ρS ρT f) +
          D.arrowValue ρS ρT f (D.algebra.d a)) := by
  apply D.dual_ext ρS
  intro x y
  rw [arrowValue_pair, homogeneousMapDifferential_val]
  change markCoord ρT ((rightMarkOf ρT).d (f.val (D.coneArrowInput XS a x)) -
      DifferentialGraded.gradedSign R s • f.val
        ((D.tensorDiagonalResolution XS).d (D.coneArrowInput XS a x))) y = _
  rw [rightMarkOf_d, LinearMap.zero_apply, zero_sub,
    D.coneArrowInput_d XS (D.source_zero ρS) (D.source_d_zero ρS), map_sub, map_sub]
  have h := f.2.2 a (D.coneVertexInput XS x)
  change f.val ((D.tensorDiagonalResolution XS).rmodule.smul (op a)
    (D.coneVertexInput XS x)) = _ at h
  rw [h]
  have h1 : markCoord ρT (f.val (D.coneVertexInput XS (op a • x))) y =
      markCoord ρS x (D.actS ρS a (D.vertexValue ρS ρT f y)) := by
    rw [← vertexValue_pair]
    rfl
  have h2 : markCoord ρT (op a • f.val (D.coneVertexInput XS x)) y =
      markCoord ρS x (D.vertexValue ρS ρT f (D.actT ρT a y)) := by
    rw [rightMarkOf_smul, ← vertexValue_pair]
  have h3 : markCoord ρT (f.val (D.coneArrowInput XS (D.algebra.d a) x)) y =
      markCoord ρS x (D.arrowValue ρS ρT f (D.algebra.d a) y) :=
    (arrowValue_pair D ρS ρT f _ x y).symm
  simp only [map_neg, map_smul, map_sub, map_add, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, h1, h2, h3, smul_eq_mul]
  ring


/-! ## Slot coordinates -/

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] [Module.Free R S] [Module.Finite R S] in
theorem actS_mul (a b : A) : D.actS ρS (a * b) = (D.actS ρS a).comp (D.actS ρS b) :=
  map_mul ρS.toAlgebraHom a b

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] [Module.Free R T] [Module.Finite R T] in
theorem actT_mul (a b : A) : D.actT ρT (a * b) = (D.actT ρT a).comp (D.actT ρT b) :=
  map_mul ρT.toAlgebraHom a b

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] [Module.Free R S] [Module.Finite R S] in
theorem actS_one : D.actS ρS 1 = LinearMap.id := map_one ρS.toAlgebraHom

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] [Module.Free R T] [Module.Finite R T] in
theorem actT_one : D.actT ρT 1 = LinearMap.id := map_one ρT.toAlgebraHom

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] [Module.Free R S] [Module.Finite R S] in
theorem actS_idem (i : Fin n) :
    (D.actS ρS (vertexIdempotent R i)).comp (D.actS ρS (vertexIdempotent R i)) =
      D.actS ρS (vertexIdempotent R i) := by
  rw [← actS_mul, vertexIdempotent_mul_self]

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] [Module.Free R T] [Module.Finite R T] in
theorem actT_idem (i : Fin n) :
    (D.actT ρT (vertexIdempotent R i)).comp (D.actT ρT (vertexIdempotent R i)) =
      D.actT ρT (vertexIdempotent R i) := by
  rw [← actT_mul, vertexIdempotent_mul_self]

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] [Module.Free R S] [Module.Finite R S] in
theorem actS_ortho {i j : Fin n} (h : i ≠ j) :
    (D.actS ρS (vertexIdempotent R i)).comp (D.actS ρS (vertexIdempotent R j)) = 0 := by
  rw [← actS_mul, vertexIdempotent_mul_vertexIdempotent_of_ne h]
  exact map_zero ρS.toAlgebraHom

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] [Module.Free R T] [Module.Finite R T] in
theorem actT_ortho {i j : Fin n} (h : i ≠ j) :
    (D.actT ρT (vertexIdempotent R i)).comp (D.actT ρT (vertexIdempotent R j)) = 0 := by
  rw [← actT_mul, vertexIdempotent_mul_vertexIdempotent_of_ne h]
  exact map_zero ρT.toAlgebraHom

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] [Module.Free R S] [Module.Finite R S] in
theorem actS_sum : ∑ i : Fin n, D.actS ρS (vertexIdempotent R i) = LinearMap.id := by
  rw [← D.actS_one ρS, one_def (k := R) (Q := Fin n)]
  exact (map_sum ρS.toAlgebraHom _ _).symm

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] [Module.Free R T] [Module.Finite R T] in
theorem actT_sum : ∑ i : Fin n, D.actT ρT (vertexIdempotent R i) = LinearMap.id := by
  rw [← D.actT_one ρT, one_def (k := R) (Q := Fin n)]
  exact (map_sum ρT.toAlgebraHom _ _).symm

theorem vertexValue_commutes {s : ℤ} (f : D.MarkMap ρS ρT s) (i : Fin n) :
    (D.vertexValue ρS ρT f).comp (D.actT ρT (vertexIdempotent R i)) =
      (D.actS ρS (vertexIdempotent R i)).comp (D.vertexValue ρS ρT f) := by
  apply D.dual_ext ρS
  intro x y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, vertexValue_pair,
    show markCoord ρS x (D.actS ρS (vertexIdempotent R i) (D.vertexValue ρS ρT f y)) =
      markCoord ρS (op (vertexIdempotent R i) • x) (D.vertexValue ρS ρT f y) from rfl,
    vertexValue_pair, ← rightMarkOf_smul]
  have h := f.2.2 (vertexIdempotent R i) (D.coneVertexInput XS x)
  change f.val ((D.tensorDiagonalResolution XS).rmodule.smul (op (vertexIdempotent R i))
    (D.coneVertexInput XS x)) = _ at h
  rw [← h, ← D.coneVertexInput_idem XS x i]

theorem arrowValue_corner {s : ℤ} (f : D.MarkMap ρS ρT s) {i j : Fin n} (a : i ⟶ j) :
    D.arrowValue ρS ρT f (ofArrow a) ∈ D.corner ρS ρT i j := by
  constructor
  · apply D.dual_ext ρS
    intro x y
    rw [LinearMap.comp_apply,
      show markCoord ρS x (D.actS ρS (vertexIdempotent R j) (D.arrowValue ρS ρT f (ofArrow a) y)) =
        markCoord ρS (op (vertexIdempotent R j) • x) (D.arrowValue ρS ρT f (ofArrow a) y) from rfl,
      arrowValue_pair, arrowValue_pair]
    exact congrArg (fun u ↦ markCoord ρT (f.val u) y) (D.coneArrowInput_target XS a x)
  · apply D.dual_ext ρS
    intro x y
    rw [LinearMap.comp_apply, arrowValue_pair, arrowValue_pair, ← rightMarkOf_smul]
    have h := f.2.2 (vertexIdempotent R i) (D.coneArrowInput XS (ofArrow a) x)
    change f.val ((D.tensorDiagonalResolution XS).rmodule.smul (op (vertexIdempotent R i))
      (D.coneArrowInput XS (ofArrow a) x)) = _ at h
    rw [← h, D.coneArrowInput_source XS a x]

theorem arrowValue_vertex {s : ℤ} (f : D.MarkMap ρS ρT s) (i : Fin n) :
    D.arrowValue ρS ρT f (vertexIdempotent R i) = 0 := by
  have h : f.val.comp (D.coneArrowInput XS (vertexIdempotent R i)) = 0 := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, D.coneArrowInput_vertex, map_zero, LinearMap.zero_apply]
  unfold arrowValue
  rw [h, map_zero]

/-- Arrow slot cochains of weight `w`: a corner map for each arrow of degree `w`. -/
abbrev ArrowSlots (w : ℤ) :=
  (b : {b : B // D.degree b.2.2 = w}) → D.corner ρS ρT b.val.1 b.val.2.1

/-- Vertex slot cochains: a diagonal corner map for each vertex. -/
abbrev VertexSlots := (i : Fin n) → D.corner ρS ρT i i

private def arrowSlotMap (s : ℤ) : D.MarkMap ρS ρT s →ₗ[R] D.ArrowSlots ρS ρT (1 - s) where
  toFun f b := ⟨D.arrowValue ρS ρT f (ofArrow b.val.2.2), D.arrowValue_corner ρS ρT f b.val.2.2⟩
  map_add' f g := by
    funext b
    apply Subtype.ext
    change (coordTranspose R S T).symm ((f.val + g.val).comp (D.coneArrowInput XS _)) = _
    rw [LinearMap.add_comp, map_add]
    rfl
  map_smul' c f := by
    funext b
    apply Subtype.ext
    change (coordTranspose R S T).symm ((c • f.val).comp (D.coneArrowInput XS _)) = _
    rw [LinearMap.smul_comp, map_smul]
    rfl

private theorem arrowSlotMap_injective (s : ℤ) (hs : s ≠ 0) :
    Function.Injective (D.arrowSlotMap ρS ρT s) := by
  intro f g h
  apply D.resolutionMap_ext ρS ρT
  · rw [D.vertexValue_eq_zero ρS ρT f hs, D.vertexValue_eq_zero ρS ρT g hs]
  · intro i j a
    by_cases ha : D.degree a = 1 - s
    · exact congrArg (fun u ↦ (u ⟨⟨i, j, a⟩, ha⟩).val) h
    · have hn : D.degree a - 1 + s ≠ 0 := by omega
      rw [D.arrowValue_eq_zero ρS ρT f a hn, D.arrowValue_eq_zero ρS ρT g a hn]

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] in
private theorem coordTranspose_corner (F : T →ₗ[R] S) {i j : Fin n} (hF : F ∈ D.corner ρS ρT i j)
    (u : (rightMarkOf ρS).M) :
    op (vertexIdempotent R i) • (show (rightMarkOf ρT).M from
      coordTranspose R S T F (op (vertexIdempotent R j) • u)) =
      (show (rightMarkOf ρT).M from coordTranspose R S T F u) := by
  apply (markCoord ρT).injective
  apply LinearMap.ext
  intro y
  rw [rightMarkOf_smul]
  change markCoord ρS (op (vertexIdempotent R j) • u) (F (D.actT ρT (vertexIdempotent R i) y)) =
    markCoord ρS u (F y)
  rw [rightMarkOf_smul]
  change markCoord ρS u (((D.actS ρS (vertexIdempotent R j)).comp F).comp
    (D.actT ρT (vertexIdempotent R i)) y) = _
  rw [hF.1, hF.2]

private theorem arrowSlotMap_surjective (s : ℤ) :
    Function.Surjective (D.arrowSlotMap ρS ρT s) := by
  intro x
  let F (b : B) : XS →ₗ[R] (rightMarkOf ρT).M :=
    if hb : D.degree b.2.2 = 1 - s then coordTranspose R S T (x ⟨b, hb⟩).val else 0
  have hF (b : B) (u : XS) : F b u ∈ (rightMarkOf ρT).grading (D.degree b.2.2 + (s - 1)) := by
    by_cases hb : D.degree b.2.2 = 1 - s
    · rw [hb, show 1 - s + (s - 1) = 0 by omega, rightMarkOf_grading, ite_eq_left rfl]
      trivial
    · have h : F b = 0 := dite_eq_right hb
      rw [h, LinearMap.zero_apply]
      exact Submodule.zero_mem _
  let g := D.extendTensorDiagonal XS (rightMarkOf ρT) (D.source_zero ρS) (D.source_off_zero ρS)
    s 0 F (fun _ ↦ Submodule.zero_mem _) hF
  refine ⟨g, ?_⟩
  funext b
  apply Subtype.ext
  apply (coordTranspose R S T).injective
  change (coordTranspose R S T) ((coordTranspose R S T).symm
    (g.val.comp (D.coneArrowInput XS (ofArrow b.val.2.2)))) = _
  rw [LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro u
  change g.val (D.coneArrowInput XS (ofArrow b.val.2.2) u) = _
  rw [D.coneArrowInput_apply]
  have hh := D.extendTensorDiagonal_arrow XS (rightMarkOf ρT)
    (D.source_zero ρS) (D.source_off_zero ρS) s 0 F (fun _ ↦ Submodule.zero_mem _) hF
    (D.tensorArrowGenerator XS u (ofArrow b.val.2.2))
  change g.val _ = _ at hh
  rw [hh]
  unfold QuiverDGData.tensorArrowGenerator
  rw [D.extendTensorArrow_generator]
  have hslot : F ⟨b.val.1, b.val.2.1, b.val.2.2⟩ = coordTranspose R S T (x b).val :=
    dite_eq_left b.property
  rw [hslot]
  exact D.coordTranspose_corner ρS ρT (x b).val (x b).property u

/-- In nonzero degree a map from the cone is its family of arrow values. -/
@[no_expose] def arrowSlotEquiv (s : ℤ) (hs : s ≠ 0) :
    D.MarkMap ρS ρT s ≃ₗ[R] D.ArrowSlots ρS ρT (1 - s) :=
  LinearEquiv.ofBijective (D.arrowSlotMap ρS ρT s)
    ⟨D.arrowSlotMap_injective ρS ρT s hs, D.arrowSlotMap_surjective ρS ρT s⟩

theorem arrowSlotEquiv_apply (s : ℤ) (hs : s ≠ 0) (f : D.MarkMap ρS ρT s)
    (b : {b : B // D.degree b.2.2 = 1 - s}) :
    ((D.arrowSlotEquiv ρS ρT s hs f) b).val = D.arrowValue ρS ρT f (ofArrow b.val.2.2) := by
  unfold arrowSlotEquiv arrowSlotMap
  rfl

private def vertexSlot (f : D.MarkMap ρS ρT 0) (i : Fin n) : D.corner ρS ρT i i :=
  ⟨(D.actS ρS (vertexIdempotent R i)).comp (D.vertexValue ρS ρT f), by
    constructor
    · rw [← LinearMap.comp_assoc, D.actS_idem]
    · rw [LinearMap.comp_assoc, vertexValue_commutes, ← LinearMap.comp_assoc, D.actS_idem]⟩

private def vertexSlotMap : D.MarkMap ρS ρT 0 →ₗ[R] D.VertexSlots ρS ρT where
  toFun := D.vertexSlot ρS ρT
  map_add' f g := by
    funext i
    apply Subtype.ext
    change (D.actS ρS (vertexIdempotent R i)).comp ((coordTranspose R S T).symm
      ((f.val + g.val).comp (D.coneVertexInput XS))) = _
    rw [LinearMap.add_comp, map_add, LinearMap.comp_add]
    rfl
  map_smul' c f := by
    funext i
    apply Subtype.ext
    change (D.actS ρS (vertexIdempotent R i)).comp ((coordTranspose R S T).symm
      ((c • f.val).comp (D.coneVertexInput XS))) = _
    rw [LinearMap.smul_comp, map_smul, LinearMap.comp_smul]
    rfl

private theorem vertexSlotMap_sum (f : D.MarkMap ρS ρT 0) :
    (∑ i : Fin n, (D.vertexSlotMap ρS ρT f i).val) = D.vertexValue ρS ρT f := by
  change (∑ i : Fin n, (D.actS ρS (vertexIdempotent R i)).comp (D.vertexValue ρS ρT f)) = _
  have h : (∑ i : Fin n, (D.actS ρS (vertexIdempotent R i)).comp (D.vertexValue ρS ρT f)) =
      (∑ i : Fin n, D.actS ρS (vertexIdempotent R i)).comp (D.vertexValue ρS ρT f) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  rw [h, D.actS_sum, LinearMap.id_comp]

private theorem vertexSlotMap_injective (hdeg : ∀ b : B, D.degree b.2.2 ≤ 0) :
    Function.Injective (D.vertexSlotMap ρS ρT) := by
  intro f g h
  apply D.resolutionMap_ext ρS ρT
  · rw [← D.vertexSlotMap_sum, ← D.vertexSlotMap_sum, h]
  · intro i j a
    have hle := hdeg ⟨i, j, a⟩
    have hne : D.degree a - 1 + 0 ≠ 0 := by
      change D.degree a ≤ 0 at hle
      omega
    rw [D.arrowValue_eq_zero ρS ρT f a hne, D.arrowValue_eq_zero ρS ρT g a hne]

private theorem vertexSlotMap_surjective : Function.Surjective (D.vertexSlotMap ρS ρT) := by
  intro x
  let F : T →ₗ[R] S := ∑ i, (x i).val
  have hleft (i : Fin n) : (D.actS ρS (vertexIdempotent R i)).comp F = (x i).val := by
    have h : (D.actS ρS (vertexIdempotent R i)).comp F =
        ∑ j : Fin n, (D.actS ρS (vertexIdempotent R i)).comp (x j).val := by
      apply LinearMap.ext
      intro u
      simp only [F, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    rw [h, Finset.sum_eq_single i]
    · exact (x i).2.1
    · intro j _ hji
      rw [← (x j).2.1, ← LinearMap.comp_assoc, D.actS_ortho ρS hji.symm, LinearMap.zero_comp]
    · simp
  have hright (i : Fin n) : F.comp (D.actT ρT (vertexIdempotent R i)) = (x i).val := by
    have h : F.comp (D.actT ρT (vertexIdempotent R i)) =
        ∑ j : Fin n, (x j).val.comp (D.actT ρT (vertexIdempotent R i)) := by
      apply LinearMap.ext
      intro u
      simp only [F, LinearMap.comp_apply, LinearMap.sum_apply]
    rw [h, Finset.sum_eq_single i]
    · exact (x i).2.2
    · intro j _ hji
      nth_rw 1 [← (x j).2.2]
      rw [LinearMap.comp_assoc, D.actT_ortho ρT hji, LinearMap.comp_zero]
    · simp
  let G : XS →ₗ[R] (rightMarkOf ρT).M := coordTranspose R S T F
  have hG (u : XS) : G u ∈ (rightMarkOf ρT).grading 0 := by
    rw [rightMarkOf_grading, ite_eq_left rfl]
    trivial
  let f := D.extendTensorDiagonal XS (rightMarkOf ρT) (D.source_zero ρS) (D.source_off_zero ρS)
    0 G (fun _ ↦ 0) hG (fun _ _ ↦ Submodule.zero_mem _)
  have hGact (i : Fin n) (u : XS) :
      op (vertexIdempotent R i) • G u = G (op (vertexIdempotent R i) • u) := by
    apply (markCoord ρT).injective
    apply LinearMap.ext
    intro y
    rw [rightMarkOf_smul]
    change markCoord ρS u (F (D.actT ρT (vertexIdempotent R i) y)) =
      markCoord ρS (op (vertexIdempotent R i) • u) (F y)
    rw [rightMarkOf_smul]
    change markCoord ρS u ((F.comp (D.actT ρT (vertexIdempotent R i))) y) =
      markCoord ρS u (((D.actS ρS (vertexIdempotent R i)).comp F) y)
    rw [hleft, hright]
  have hf : D.vertexValue ρS ρT f = F := by
    apply (coordTranspose R S T).injective
    rw [vertexValue, LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro u
    change f.val (D.coneVertexInput XS u) = G u
    rw [D.coneVertexInput_apply]
    have hh := D.extendTensorDiagonal_vertex XS (rightMarkOf ρT) (D.source_zero ρS)
      (D.source_off_zero ρS) 0 G (fun _ ↦ 0) hG (fun _ _ ↦ Submodule.zero_mem _)
      (D.tensorVertexGenerator XS u)
    change f.val _ = _ at hh
    rw [hh]
    unfold QuiverDGData.tensorVertexGenerator
    exact D.extendTensorVertex_generator_of_intertwines XS G hGact u
  refine ⟨f, ?_⟩
  funext i
  apply Subtype.ext
  change (D.actS ρS (vertexIdempotent R i)).comp (D.vertexValue ρS ρT f) = (x i).val
  rw [hf, hleft]

/-- When every arrow has nonpositive degree, degree-zero maps from the cone are
the diagonal vertex corners. -/
@[no_expose] def vertexSlotEquiv (hdeg : ∀ b : B, D.degree b.2.2 ≤ 0) :
    D.MarkMap ρS ρT 0 ≃ₗ[R] D.VertexSlots ρS ρT :=
  LinearEquiv.ofBijective (D.vertexSlotMap ρS ρT)
    ⟨D.vertexSlotMap_injective ρS ρT hdeg, D.vertexSlotMap_surjective ρS ρT⟩

theorem vertexSlotEquiv_apply (hdeg : ∀ b : B, D.degree b.2.2 ≤ 0) (f : D.MarkMap ρS ρT 0)
    (i : Fin n) :
    ((D.vertexSlotEquiv ρS ρT hdeg f) i).val =
      (D.actS ρS (vertexIdempotent R i)).comp (D.vertexValue ρS ρT f) := by
  unfold vertexSlotEquiv vertexSlotMap vertexSlot
  rfl

/-- The arrow value at a fixed path-algebra element, linear in the cochain. -/
def arrowValueAt (s : ℤ) (a : A) : D.MarkMap ρS ρT s →ₗ[R] (T →ₗ[R] S) where
  toFun f := D.arrowValue ρS ρT f a
  map_add' f g := by
    unfold arrowValue
    rw [← map_add]
    rfl
  map_smul' c f := by
    unfold arrowValue
    rw [← map_smul]
    rfl

@[simp] theorem arrowValueAt_apply (s : ℤ) (a : A) (f : D.MarkMap ρS ρT s) :
    D.arrowValueAt ρS ρT s a f = D.arrowValue ρS ρT f a := rfl

theorem vertexValue_comp_arrow {s : ℤ} (f : D.MarkMap ρS ρT s) {i j : Fin n} (a : i ⟶ j) :
    (D.vertexValue ρS ρT f).comp (D.actT ρT (ofArrow a)) =
      ((D.actS ρS (vertexIdempotent R j)).comp (D.vertexValue ρS ρT f)).comp
        (D.actT ρT (ofArrow a)) := by
  rw [← D.vertexValue_commutes, LinearMap.comp_assoc, ← D.actT_mul,
    vertexIdempotent_mul_ofArrow_self]

theorem arrow_comp_vertexValue {s : ℤ} (f : D.MarkMap ρS ρT s) {i j : Fin n} (a : i ⟶ j) :
    (D.actS ρS (ofArrow a)).comp (D.vertexValue ρS ρT f) =
      (D.actS ρS (ofArrow a)).comp
        ((D.actS ρS (vertexIdempotent R i)).comp (D.vertexValue ρS ρT f)) := by
  rw [← LinearMap.comp_assoc, ← D.actS_mul, ofArrow_mul_vertexIdempotent_self]

/-- The vertex value of a differential vanishes. -/
theorem vertexValue_d {s : ℤ} (f : D.MarkMap ρS ρT s) :
    D.vertexValue ρS ρT (homogeneousMapDifferential D.algebra f) = 0 := by
  have h : (homogeneousMapDifferential D.algebra f).val.comp (D.coneVertexInput XS) = 0 := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, homogeneousMapDifferential_val]
    change (rightMarkOf ρT).d (f.val (D.coneVertexInput XS x)) -
      DifferentialGraded.gradedSign R s • f.val
        ((D.tensorDiagonalResolution XS).d (D.coneVertexInput XS x)) = 0
    rw [rightMarkOf_d, LinearMap.zero_apply, zero_sub, D.coneVertexInput_apply,
      D.tensorDiagonalResolution_d_vertex XS x (D.source_zero ρS x) (D.source_d_zero ρS x),
      map_zero, smul_zero, neg_zero]
  unfold vertexValue
  rw [h, map_zero]

/-- A map from the cone with prescribed vertex value and arrow values. The vertex value
must commute with the vertex idempotents and vanish off degree zero; each arrow value
lies in its corner and vanishes unless the arrow has degree `1 - s`. -/
@[no_expose] def ofValues (s : ℤ) (V : T →ₗ[R] S) (hV0 : s ≠ 0 → V = 0)
    (hVc : ∀ i : Fin n, (D.actS ρS (vertexIdempotent R i)).comp V =
      V.comp (D.actT ρT (vertexIdempotent R i)))
    (F : B → (T →ₗ[R] S)) (hF : ∀ b : B, F b ∈ D.corner ρS ρT b.1 b.2.1)
    (hF0 : ∀ b : B, D.degree b.2.2 ≠ 1 - s → F b = 0) : D.MarkMap ρS ρT s :=
  D.extendTensorDiagonal XS (rightMarkOf ρT) (D.source_zero ρS) (D.source_off_zero ρS)
    s (coordTranspose R S T V) (fun b ↦ coordTranspose R S T (F b))
    (fun u ↦ by
      by_cases hs : s = 0
      · rw [hs, rightMarkOf_grading, ite_eq_left rfl]
        trivial
      · rw [hV0 hs, map_zero]
        exact Submodule.zero_mem _)
    (fun b u ↦ by
      by_cases hb : D.degree b.2.2 = 1 - s
      · rw [hb, show 1 - s + (s - 1) = 0 by omega, rightMarkOf_grading, ite_eq_left rfl]
        trivial
      · rw [hF0 b hb, map_zero]
        exact Submodule.zero_mem _)

theorem vertexValue_ofValues (s : ℤ) (V : T →ₗ[R] S) (hV0 : s ≠ 0 → V = 0)
    (hVc : ∀ i : Fin n, (D.actS ρS (vertexIdempotent R i)).comp V =
      V.comp (D.actT ρT (vertexIdempotent R i)))
    (F : B → (T →ₗ[R] S)) (hF : ∀ b : B, F b ∈ D.corner ρS ρT b.1 b.2.1)
    (hF0 : ∀ b : B, D.degree b.2.2 ≠ 1 - s → F b = 0) :
    D.vertexValue ρS ρT (D.ofValues ρS ρT s V hV0 hVc F hF hF0) = V := by
  have hGact (i : Fin n) (u : XS) :
      op (vertexIdempotent R i) • (show (rightMarkOf ρT).M from coordTranspose R S T V u) =
        coordTranspose R S T V (op (vertexIdempotent R i) • u) := by
    apply (markCoord ρT).injective
    apply LinearMap.ext
    intro y
    rw [rightMarkOf_smul]
    change markCoord ρS u (V (D.actT ρT (vertexIdempotent R i) y)) =
      markCoord ρS (op (vertexIdempotent R i) • u) (V y)
    rw [rightMarkOf_smul]
    change markCoord ρS u ((V.comp (D.actT ρT (vertexIdempotent R i))) y) =
      markCoord ρS u (((D.actS ρS (vertexIdempotent R i)).comp V) y)
    rw [hVc]
  apply (coordTranspose R S T).injective
  rw [vertexValue, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro u
  change (D.ofValues ρS ρT s V hV0 hVc F hF hF0).val (D.coneVertexInput XS u) = _
  rw [D.coneVertexInput_apply]
  unfold ofValues
  rw [D.extendTensorDiagonal_vertex]
  unfold QuiverDGData.tensorVertexGenerator
  exact D.extendTensorVertex_generator_of_intertwines XS _ hGact u

theorem arrowValue_ofValues (s : ℤ) (V : T →ₗ[R] S) (hV0 : s ≠ 0 → V = 0)
    (hVc : ∀ i : Fin n, (D.actS ρS (vertexIdempotent R i)).comp V =
      V.comp (D.actT ρT (vertexIdempotent R i)))
    (F : B → (T →ₗ[R] S)) (hF : ∀ b : B, F b ∈ D.corner ρS ρT b.1 b.2.1)
    (hF0 : ∀ b : B, D.degree b.2.2 ≠ 1 - s → F b = 0) {i j : Fin n} (a : i ⟶ j) :
    D.arrowValue ρS ρT (D.ofValues ρS ρT s V hV0 hVc F hF hF0) (ofArrow a) = F ⟨i, j, a⟩ := by
  apply (coordTranspose R S T).injective
  rw [arrowValue, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro u
  change (D.ofValues ρS ρT s V hV0 hVc F hF hF0).val (D.coneArrowInput XS (ofArrow a) u) = _
  rw [D.coneArrowInput_apply]
  unfold ofValues
  rw [D.extendTensorDiagonal_arrow]
  unfold QuiverDGData.tensorArrowGenerator
  rw [D.extendTensorArrow_generator]
  exact D.coordTranspose_corner ρS ρT (F ⟨i, j, a⟩) (hF ⟨i, j, a⟩) u

end QuiverDGData

end IntegralARC.Lift
