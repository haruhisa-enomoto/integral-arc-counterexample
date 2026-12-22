module

public import IntegralARC.Lift.ExteriorProduct
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorPureSpan
public import StacksFrontier.Algebra.DifferentialGraded.Module.CohomologyEndomorphism

/-! # Graded maps out of a relative tensor product

The universal property of `M ⊗_A N` produces maps of DG modules from balanced bilinear maps that
satisfy the Leibniz rule. This file produces graded `B`-linear maps, not necessarily compatible
with the differentials, from balanced bilinear maps without the Leibniz rule. A graded map into
`P` is the first component of a map of DG modules into the cone of the identity of `P`; the
second component records the failure of the Leibniz rule. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory MulOpposite IntegralARC.Lift
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule DifferentialGraded.Bimodule
open scoped TensorProduct DirectSum

variable {R : Type} [CommRing R]

section LeftActD

variable {A B : DifferentialGradedAlgebra.{0, 0} R} (N : Bimodule A B)

/-- The left action of a homogeneous element on a homogeneous element. -/
abbrev leftActV {n q : ℤ} (a : A.grading n) (y : N.rightModule.grading q) : N.rightModule.M :=
  ((show N.rightModule.grading (q + n) from
    (N.leftAction.val.action n a).v q (q + n) (by omega) y) : N.rightModule.M)

theorem leftActV_mem {n q : ℤ} (a : A.grading n) (y : N.rightModule.grading q) :
    leftActV N a y ∈ N.rightModule.grading (q + n) :=
  ((N.leftAction.val.action n a).v q (q + n) (by omega) y).2

/-- **The left action is compatible with the differentials.** -/
theorem leftActV_d {n q : ℤ} (a : A.grading n) (y : N.rightModule.grading q) :
    N.rightModule.d (leftActV N a y) =
      leftActV N (⟨A.d a, A.d_mem n a a.property⟩ : A.grading (n + 1)) y +
        (n.negOnePow : ℤ) • leftActV N a
          (⟨N.rightModule.d y, N.rightModule.d_mem q y y.2⟩ : N.rightModule.grading (q + 1)) := by
  have h := congrArg (fun f ↦ f.val (y : N.rightModule.M))
    (homogeneousMapDifferential_leftMultiplication N n a)
  change N.rightModule.d ((N.leftMultiplication n a).val y) -
    gradedSign R n • (N.leftMultiplication n a).val (N.rightModule.d y) = _ at h
  rw [leftMultiplication_apply N n q a y, leftMultiplication_apply N (n + 1) q _ y] at h
  have h2 := leftMultiplication_apply N n (q + 1) a
    ⟨N.rightModule.d y, N.rightModule.d_mem q y y.2⟩
  change (N.leftMultiplication n a).val (N.rightModule.d y) = _ at h2
  rw [h2] at h
  rw [← intCast_negOnePow, Int.cast_smul_eq_zsmul] at h
  exact eq_add_of_sub_eq h

end LeftActD

section GradedLift

variable {A B : DifferentialGradedAlgebra.{0, 0} R} (N : Bimodule A B)
  (M : DifferentialGradedModule.{0, 0, 0} A) (P : DifferentialGradedModule.{0, 0, 0} B)

/-- A balanced bilinear map that adds degrees, without the Leibniz rule. -/
structure GradedBalancedMap where
  /-- The underlying bilinear map. -/
  toLinearMap : M.M →ₗ[R] N.rightModule.M →ₗ[R] P.M
  map_grading (p q : ℤ) (x : M.grading p) (y : N.rightModule.grading q) :
    toLinearMap x y ∈ P.grading (p + q)
  balance (p q n : ℤ) (x : M.grading p) (y : N.rightModule.grading q) (a : A.grading n) :
    toLinearMap (MulOpposite.op (a : A.A) • (x : M.M)) y = toLinearMap x (leftActV N a y)
  map_right (x : M.M) (y : N.rightModule.M) (b : B.A) :
    toLinearMap x (MulOpposite.op b • y) = MulOpposite.op b • toLinearMap x y

variable {N M P} (t : GradedBalancedMap N M P)

namespace GradedBalancedMap

theorem mem {p q n : ℤ} (h : p + q = n) {x : M.M} {y : N.rightModule.M} (hx : x ∈ M.grading p)
    (hy : y ∈ N.rightModule.grading q) : t.toLinearMap x y ∈ P.grading n := by
  subst h; exact t.map_grading p q ⟨x, hx⟩ ⟨y, hy⟩

/-- The failure of the Leibniz rule: `t(dx, y) + (-1)^{|x|} t(x, dy) - d t(x, y)`. -/
def fail : M.M →ₗ[R] N.rightModule.M →ₗ[R] P.M :=
  t.toLinearMap ∘ₗ M.d + (t.toLinearMap ∘ₗ koszulPower M 1).compl₂ N.rightModule.d -
    t.toLinearMap.compr₂ P.d

theorem fail_apply (x : M.M) (y : N.rightModule.M) :
    t.fail x y = t.toLinearMap (M.d x) y + t.toLinearMap (koszulPower M 1 x) (N.rightModule.d y) -
      P.d (t.toLinearMap x y) := rfl

theorem fail_apply_of_mem {p : ℤ} {x : M.M} (hx : x ∈ M.grading p) (y : N.rightModule.M) :
    t.fail x y = t.toLinearMap (M.d x) y + (p.negOnePow : ℤ) • t.toLinearMap x (N.rightModule.d y) -
      P.d (t.toLinearMap x y) := by
  rw [fail_apply, koszulPower_apply_coe M 1 p ⟨x, hx⟩, one_mul, map_zsmul, LinearMap.smul_apply]

theorem fail_mem {p q : ℤ} {x : M.M} {y : N.rightModule.M} (hx : x ∈ M.grading p)
    (hy : y ∈ N.rightModule.grading q) : t.fail x y ∈ P.grading (p + q + 1) := by
  rw [fail_apply_of_mem t hx]
  refine Submodule.sub_mem _ (Submodule.add_mem _ (t.mem (by omega) (M.d_mem p x hx) hy)
    (Submodule.smul_of_tower_mem _ _ (t.mem (by omega) hx (N.rightModule.d_mem q y hy))))
    (P.d_mem _ _ (t.mem rfl hx hy))

/-- The DG map into the cone of the identity whose components are `t` and its failure. -/
def coneBalanced : BalancedBilinearMap M N (coneModule (𝟙 P)) where
  toLinearMap := (LinearMap.mk₂ R (fun x y ↦ ((t.toLinearMap x y, t.fail x y) : P.M × P.M))
    (fun x x' y ↦ Prod.ext (by simp) (by simp)) (fun r x y ↦ Prod.ext (by simp) (by simp))
    (fun x y y' ↦ Prod.ext (by simp) (by simp)) (fun r x y ↦ Prod.ext (by simp) (by simp)) :
      M.M →ₗ[R] N.rightModule.M →ₗ[R] P.M × P.M)
  map_grading p q x y := by
    refine (coneGrading_mem (p + q) _).mpr ⟨t.map_grading p q x y, ?_⟩
    exact t.fail_mem x.2 y.2
  map_d p x y := by
    change coneD (𝟙 P) ((t.toLinearMap x y, t.fail x y) : P.M × P.M) =
      ((t.toLinearMap (M.d x) y, t.fail (M.d x) y) : P.M × P.M) +
        (p.negOnePow : ℤ) • ((t.toLinearMap x (N.rightModule.d y),
          t.fail x (N.rightModule.d y)) : P.M × P.M)
    rw [coneD_apply]
    have hdd : M.d (M.d (x : M.M)) = 0 := LinearMap.congr_fun M.d_comp_d _
    have hdy : N.rightModule.d (N.rightModule.d y) = 0 := LinearMap.congr_fun N.rightModule.d_comp_d _
    have hPdd : ∀ z, P.d (P.d z) = 0 := fun z ↦ LinearMap.congr_fun P.d_comp_d z
    have hdx : M.d (x : M.M) ∈ M.grading (p + 1) := M.d_mem p x x.2
    have hs : ((p + 1).negOnePow : ℤ) = -(p.negOnePow : ℤ) := by
      rw [Int.negOnePow_succ, Units.val_neg]
    apply Prod.ext
    · change P.d (t.toLinearMap x y) + t.fail x y =
        t.toLinearMap (M.d x) y + (p.negOnePow : ℤ) • t.toLinearMap x (N.rightModule.d y)
      rw [fail_apply_of_mem t x.2]
      abel
    · change -P.d (t.fail x y) =
        t.fail (M.d x) y + (p.negOnePow : ℤ) • t.fail x (N.rightModule.d y)
      rw [fail_apply_of_mem t x.2, fail_apply_of_mem t hdx, fail_apply_of_mem t x.2, hdd, hdy,
        hs, map_zero, LinearMap.zero_apply, map_zero, smul_zero]
      rw [map_sub, map_add, map_zsmul, hPdd]
      simp only [neg_smul, smul_add, smul_sub, smul_zero]
      abel
  balance p q n x y a := by
    change ((t.toLinearMap (op (a : A.A) • (x : M.M)) y,
        t.fail (op (a : A.A) • (x : M.M)) y) : P.M × P.M) =
      (t.toLinearMap x (leftActV N a y), t.fail x (leftActV N a y))
    have hxa : op (a : A.A) • (x : M.M) ∈ M.grading (p + n) := M.smul_mem p n x a x.2 a.2
    apply Prod.ext
    · exact t.balance p q n x y a
    · change t.fail (op (a : A.A) • (x : M.M)) y = t.fail x (leftActV N a y)
      rw [fail_apply_of_mem t hxa, fail_apply_of_mem t x.2, M.leibniz p n x a x.2 a.2,
        leftActV_d, map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply,
        t.balance (p + 1) q n ⟨M.d x, M.d_mem p x x.2⟩ y a,
        t.balance p q (n + 1) x y ⟨A.d a, A.d_mem n a a.2⟩,
        t.balance p (q + 1) n x ⟨N.rightModule.d y, N.rightModule.d_mem q y y.2⟩ a,
        t.balance p q n x y a, map_add, map_zsmul, Int.negOnePow_add, Units.val_mul, mul_smul]
      simp only [smul_add]
      abel
  map_right x y b := by
    change ((t.toLinearMap x (op b • y), t.fail x (op b • y)) : P.M × P.M) =
      ((op b • t.toLinearMap x y, op b • t.fail x y) : P.M × P.M)
    refine Prod.ext (t.map_right x y b) ?_
    change t.fail x (op b • y) = op b • t.fail x y
    induction x using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', smul_add]
    | @homogeneous p x =>
      induction y using DirectSum.Decomposition.inductionOn N.rightModule.grading with
      | zero => simp
      | add y y' hy hy' => simp only [smul_add, map_add, hy, hy']
      | @homogeneous q y =>
        induction b using DirectSum.Decomposition.inductionOn B.grading with
        | zero => simp
        | add b b' hb hb' => rw [MulOpposite.op_add, add_smul, add_smul, map_add, hb, hb']
        | @homogeneous m b =>
          have hty : t.toLinearMap x y ∈ P.grading (p + q) := t.map_grading p q x y
          rw [fail_apply_of_mem t x.2, fail_apply_of_mem t x.2, N.rightModule.leibniz q m y b y.2 b.2,
            t.map_right, t.map_right, map_add, map_zsmul, t.map_right, t.map_right,
            P.leibniz (p + q) m _ b hty b.2, Int.negOnePow_add, Units.val_mul, mul_smul]
          simp only [smul_add, smul_sub, smul_comm (op (b : B.A)) (_ : ℤ)]
          abel

/-- The DG map into the cone of the identity. -/
def liftHom : tensorObj N M ⟶ coneModule (𝟙 P) :=
  ((tensorDGFunctor N).universal M _ t.coneBalanced).choose

/-- **The graded lift** of a graded balanced map. -/
def lift : (tensorObj N M).M →ₗ[R] P.M :=
  LinearMap.fst R P.M P.M ∘ₗ (t.liftHom.toFun : (tensorObj N M).M →ₗ[R] P.M × P.M)

theorem lift_pure (x : M.M) (y : N.rightModule.M) :
    t.lift ((tensorPure N M).toLinearMap x y) = t.toLinearMap x y := by
  have h := ((tensorDGFunctor N).universal M _ t.coneBalanced).choose_spec.1 x y
  change (t.liftHom.toFun ((tensorPure N M).toLinearMap x y)).1 = _
  rw [show t.liftHom.toFun ((tensorPure N M).toLinearMap x y) =
    ((t.toLinearMap x y, t.fail x y) : P.M × P.M) from h]

theorem lift_mem {n : ℤ} {z : (tensorObj N M).M} (hz : z ∈ (tensorObj N M).grading n) :
    t.lift z ∈ P.grading n :=
  ((coneGrading_mem n _).mp (t.liftHom.map_grading n z hz)).1

theorem lift_smul (z : (tensorObj N M).M) (b : B.A) :
    t.lift (op b • z) = op b • t.lift z := by
  change (t.liftHom.toFun (op b • z)).1 = op b • (t.liftHom.toFun z).1
  rw [t.liftHom.map_smul]
  rfl

/-- A linear map that agrees with `t` on pure tensors is the graded lift. -/
theorem lift_unique (g : (tensorObj N M).M →ₗ[R] P.M)
    (hg : ∀ x y, g ((tensorPure N M).toLinearMap x y) = t.toLinearMap x y) : g = t.lift :=
  tensorObj_linearMap_ext N M g t.lift fun x y ↦ by rw [hg, lift_pure]

end GradedBalancedMap

end GradedLift

end IntegralARC.Kernel
