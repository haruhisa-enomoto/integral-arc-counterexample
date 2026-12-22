module

public import IntegralARC.Line.LineExtComparison
public import StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleTotalization
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorPureSpan
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestriction
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorPlainIso
public import StacksFrontier.Algebra.DifferentialGraded.Module.LeftOrthogonalAcyclic

/-!
# Square-Zero Extensions of Differential Graded Algebras and Degree-Gap Ext Vanishing

For a differential graded `R`-algebra `B` and a differential graded `(B, B)`-bimodule `J`:
1. `squareZeroExt B J` constructs the square-zero extension `T = B ⋉ J`, together with
   `incl : B.Hom T`, `proj : T.Hom B`, and `inflate M := restrictScalars proj M`.
2. `squareZeroTensor B J M` constructs the explicit right DG `T`-module `M × (M ⊗_B J)`
   isomorphic to `M ⊗_B T`, yielding the canonical short exact sequence
   `0 → inflate (M ⊗_B J) → squareZeroTensor B J M → inflate M → 0`
   in `DifferentialGradedModule T` and its distinguished triangle in `derivedCategory' T`.
3. Under the degree-gap condition `supJ + supP < -d`, if `P` is graded-split projective and
   left orthogonal to acyclic DG `B`-modules, then `Ext¹_Γ(ofDG (inflate P), Z) = 0` for every
   finite-dimensional acyclic `Γ`-module `Z`, where `Γ := LineAlg (squareZeroExt B J) d`.
-/

@[expose] public section

namespace IntegralARC.Line

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Triangulated CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded.Bimodule
open scoped DirectSum

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

universe u

section SquareZeroExtDef

variable {R : Type u} [CommRing R]

/-- Carrier of the square-zero extension `B ⋉ J`, wrapped as a dedicated structure to avoid
`Ring` / `Module` typeclass diamonds with `Prod`. -/
@[ext]
structure SquareZeroExtCarrier (B : DifferentialGradedAlgebra.{u, u} R)
    (J : DifferentialGraded.Bimodule B B) : Type u where
  fst : B.A
  snd : J.rightModule.M

namespace SquareZeroExtCarrier

variable {B : DifferentialGradedAlgebra.{u, u} R} {J : DifferentialGraded.Bimodule B B}

/-- The left `B`-action on `J` assembled from `J.leftAction`. -/
noncomputable def leftAct (b : B.A) (j : J.rightModule.M) : J.rightModule.M :=
  DifferentialGraded.leftActionAlgHom B B J.rightModule J.leftAction.val b j

lemma leftAct_zero_left (j : J.rightModule.M) : leftAct (J := J) 0 j = 0 := by
  simp [leftAct]

lemma leftAct_zero_right (b : B.A) : leftAct (J := J) b 0 = 0 := by
  simp [leftAct]

lemma leftAct_add_left (b₁ b₂ : B.A) (j : J.rightModule.M) :
    leftAct (J := J) (b₁ + b₂) j = leftAct b₁ j + leftAct b₂ j := by
  simp [leftAct]

lemma leftAct_add_right (b : B.A) (j₁ j₂ : J.rightModule.M) :
    leftAct (J := J) b (j₁ + j₂) = leftAct b j₁ + leftAct b j₂ := by
  simp [leftAct]

lemma leftAct_one (j : J.rightModule.M) : leftAct (J := J) 1 j = j := by
  simp [leftAct]

lemma leftAct_mul (b₁ b₂ : B.A) (j : J.rightModule.M) :
    leftAct (J := J) (b₁ * b₂) j = leftAct b₁ (leftAct b₂ j) := by
  simp [leftAct, map_mul]

lemma leftAct_smul_left (r : R) (b : B.A) (j : J.rightModule.M) :
    leftAct (J := J) (r • b) j = r • leftAct b j := by
  simp [leftAct]

lemma leftAct_smul_right (r : R) (b : B.A) (j : J.rightModule.M) :
    leftAct (J := J) b (r • j) = r • leftAct b j := by
  simp [leftAct]

lemma leftAct_algebraMap (r : R) (j : J.rightModule.M) :
    leftAct (J := J) (algebraMap R B.A r) j = r • j := by
  rw [Algebra.algebraMap_eq_smul_one, leftAct_smul_left, leftAct_one]

lemma leftAct_commutes_right (b₁ b₂ : B.A) (j : J.rightModule.M) :
    leftAct (J := J) b₁ (MulOpposite.op b₂ • j) = MulOpposite.op b₂ • leftAct b₁ j := by
  induction b₁ using DirectSum.Decomposition.inductionOn B.grading with
  | zero => simp [leftAct_zero_left]
  | add x y hx hy => simp [leftAct_add_left, smul_add, hx, hy]
  | @homogeneous n a =>
    induction b₂ using DirectSum.Decomposition.inductionOn B.grading with
    | zero => simp [leftAct_zero_right]
    | add x y hx hy => simp [MulOpposite.op_add, add_smul, leftAct_add_right, hx, hy]
    | @homogeneous q b =>
      exact DifferentialGraded.leftActionTotal_commutes B B J.rightModule
        J.leftAction.val J.leftAction.property a b j

lemma leftAct_mem_grading {n p : ℤ} {a : B.A} {j : J.rightModule.M}
    (ha : a ∈ B.grading n) (hj : j ∈ J.rightModule.grading p) :
    leftAct (J := J) a j ∈ J.rightModule.grading (n + p) := by
  rw [add_comm n p]
  exact DifferentialGraded.leftActionTotal_apply_mem B B J.rightModule J.leftAction.val
    ⟨a, ha⟩ ⟨j, hj⟩

lemma leftAct_leibniz {n : ℤ} {a : B.A} (ha : a ∈ B.grading n) (j : J.rightModule.M) :
    J.rightModule.d (leftAct (J := J) a j) =
      leftAct (B.d a) j + (n.negOnePow : ℤ) • leftAct a (J.rightModule.d j) :=
  DifferentialGraded.leftActionTotal_leibniz B B J.rightModule J.leftAction.val ⟨a, ha⟩ j

lemma leftAct_homogeneous_eq {n p : ℤ} (a : B.grading n) (j : J.rightModule.grading p) :
    leftAct (J := J) (a : B.A) (j : J.rightModule.M) =
      ((show J.rightModule.grading (p + n) from
        (J.leftAction.val.action n a).v p (p + n) (by omega) j) : J.rightModule.M) := by
  change DifferentialGraded.leftActionTotal B B J.rightModule J.leftAction.val (a : B.A) j = _
  rw [DifferentialGraded.leftActionTotal_apply B B J.rightModule J.leftAction.val n a,
    DifferentialGradedModule.totalizeCochain_apply B J.rightModule n p (J.leftAction.val.action n a) j]
  rfl

noncomputable instance instAddCommGroup : AddCommGroup (SquareZeroExtCarrier B J) :=
  Equiv.addCommGroup
    { toFun := fun x ↦ (x.fst, x.snd)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp] lemma zero_fst : (0 : SquareZeroExtCarrier B J).fst = 0 := rfl
@[simp] lemma zero_snd : (0 : SquareZeroExtCarrier B J).snd = 0 := rfl
@[simp] lemma add_fst (x y : SquareZeroExtCarrier B J) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma add_snd (x y : SquareZeroExtCarrier B J) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma neg_fst (x : SquareZeroExtCarrier B J) : (-x).fst = -x.fst := rfl
@[simp] lemma neg_snd (x : SquareZeroExtCarrier B J) : (-x).snd = -x.snd := rfl
@[simp] lemma sub_fst (x y : SquareZeroExtCarrier B J) : (x - y).fst = x.fst - y.fst := by
  simp [sub_eq_add_neg]
@[simp] lemma sub_snd (x y : SquareZeroExtCarrier B J) : (x - y).snd = x.snd - y.snd := by
  simp [sub_eq_add_neg]
@[simp] lemma zsmul_fst (n : ℤ) (x : SquareZeroExtCarrier B J) : (n • x).fst = n • x.fst := rfl
@[simp] lemma zsmul_snd (n : ℤ) (x : SquareZeroExtCarrier B J) : (n • x).snd = n • x.snd := rfl

noncomputable instance instModule : Module R (SquareZeroExtCarrier B J) where
  smul r x := ⟨r • x.fst, r • x.snd⟩
  one_smul x := by ext <;> exact one_smul R _
  mul_smul r s x := by ext <;> exact mul_smul r s _
  smul_zero r := by ext <;> exact smul_zero r
  smul_add r x y := by ext <;> exact smul_add r _ _
  add_smul r s x := by ext <;> exact add_smul r s _
  zero_smul x := by ext <;> exact zero_smul R _

@[simp] lemma smul_fst (r : R) (x : SquareZeroExtCarrier B J) : (r • x).fst = r • x.fst := rfl
@[simp] lemma smul_snd (r : R) (x : SquareZeroExtCarrier B J) : (r • x).snd = r • x.snd := rfl

noncomputable instance instRing : Ring (SquareZeroExtCarrier B J) where
  mul x y := ⟨x.fst * y.fst, leftAct x.fst y.snd + MulOpposite.op y.fst • x.snd⟩
  one := ⟨1, 0⟩
  left_distrib x y z := by
    ext
    · exact mul_add _ _ _
    · change leftAct x.fst (y.snd + z.snd) + MulOpposite.op (y.fst + z.fst) • x.snd =
        (leftAct x.fst y.snd + MulOpposite.op y.fst • x.snd) +
          (leftAct x.fst z.snd + MulOpposite.op z.fst • x.snd)
      rw [leftAct_add_right, MulOpposite.op_add, add_smul]
      abel
  right_distrib x y z := by
    ext
    · exact add_mul _ _ _
    · change leftAct (x.fst + y.fst) z.snd + MulOpposite.op z.fst • (x.snd + y.snd) =
        (leftAct x.fst z.snd + MulOpposite.op z.fst • x.snd) +
          (leftAct y.fst z.snd + MulOpposite.op z.fst • y.snd)
      rw [leftAct_add_left, smul_add]
      abel
  zero_mul x := by
    ext
    · exact zero_mul _
    · change leftAct 0 x.snd + MulOpposite.op x.fst • (0 : J.rightModule.M) = 0
      rw [leftAct_zero_left, smul_zero, add_zero]
  mul_zero x := by
    ext
    · exact mul_zero _
    · change leftAct x.fst 0 + MulOpposite.op (0 : B.A) • x.snd = 0
      rw [leftAct_zero_right, MulOpposite.op_zero, zero_smul, add_zero]
  mul_assoc x y z := by
    ext
    · exact mul_assoc _ _ _
    · change leftAct (x.fst * y.fst) z.snd +
          MulOpposite.op z.fst • (leftAct x.fst y.snd + MulOpposite.op y.fst • x.snd) =
        leftAct x.fst (leftAct y.fst z.snd + MulOpposite.op z.fst • y.snd) +
          MulOpposite.op (y.fst * z.fst) • x.snd
      rw [leftAct_mul, leftAct_add_right, smul_add, leftAct_commutes_right,
        MulOpposite.op_mul, mul_smul]
      abel
  one_mul x := by
    ext
    · exact one_mul _
    · change leftAct 1 x.snd + MulOpposite.op x.fst • (0 : J.rightModule.M) = x.snd
      rw [leftAct_one, smul_zero, add_zero]
  mul_one x := by
    ext
    · exact mul_one _
    · change leftAct x.fst 0 + MulOpposite.op (1 : B.A) • x.snd = x.snd
      rw [leftAct_zero_right, MulOpposite.op_one, one_smul, zero_add]

@[simp] lemma one_fst : (1 : SquareZeroExtCarrier B J).fst = 1 := rfl
@[simp] lemma one_snd : (1 : SquareZeroExtCarrier B J).snd = 0 := rfl
@[simp] lemma mul_fst (x y : SquareZeroExtCarrier B J) : (x * y).fst = x.fst * y.fst := rfl
@[simp] lemma mul_snd (x y : SquareZeroExtCarrier B J) :
    (x * y).snd = leftAct x.fst y.snd + MulOpposite.op y.fst • x.snd := rfl

noncomputable instance instAlgebra : Algebra R (SquareZeroExtCarrier B J) :=
  Algebra.ofModule
    (fun r x y ↦ by
      ext
      · exact smul_mul_assoc r x.fst y.fst
      · change leftAct (r • x.fst) y.snd + MulOpposite.op y.fst • (r • x.snd) =
          r • (leftAct x.fst y.snd + MulOpposite.op y.fst • x.snd)
        rw [leftAct_smul_left, smul_comm (MulOpposite.op y.fst) r, smul_add])
    (fun r x y ↦ by
      ext
      · exact mul_smul_comm r x.fst y.fst
      · change leftAct x.fst (r • y.snd) + MulOpposite.op (r • y.fst) • x.snd =
          r • (leftAct x.fst y.snd + MulOpposite.op y.fst • x.snd)
        rw [leftAct_smul_right, MulOpposite.op_smul, smul_assoc, smul_add])

@[simp] lemma algebraMap_fst (r : R) :
    (algebraMap R (SquareZeroExtCarrier B J) r).fst = algebraMap R B.A r := by
  rw [Algebra.algebraMap_eq_smul_one, smul_fst, one_fst, Algebra.algebraMap_eq_smul_one]

@[simp] lemma algebraMap_snd (r : R) :
    (algebraMap R (SquareZeroExtCarrier B J) r).snd = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, smul_snd, one_snd, smul_zero]

/-- Degree-`n` submodule of `SquareZeroExtCarrier B J`. -/
def grading (B : DifferentialGradedAlgebra.{u, u} R) (J : DifferentialGraded.Bimodule B B)
    (n : ℤ) : Submodule R (SquareZeroExtCarrier B J) where
  carrier := { x | x.fst ∈ B.grading n ∧ x.snd ∈ J.rightModule.grading n }
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  smul_mem' r _ hx := ⟨Submodule.smul_mem _ r hx.1, Submodule.smul_mem _ r hx.2⟩

/-- Direct-sum decomposition of `SquareZeroExtCarrier B J` by `grading B J`. -/
noncomputable def decomposition (B : DifferentialGradedAlgebra.{u, u} R)
    (J : DifferentialGraded.Bimodule B B) : DirectSum.Decomposition (grading B J) where
  decompose' x :=
    DirectSum.map (fun n ↦
      { toFun := fun b ↦ ⟨⟨b.1, 0⟩, b.2, zero_mem _⟩
        map_zero' := by ext <;> rfl
        map_add' := fun _ _ ↦ by ext <;> simp }) (DirectSum.decompose B.grading x.fst) +
    DirectSum.map (fun n ↦
      { toFun := fun j ↦ ⟨⟨0, j.1⟩, zero_mem _, j.2⟩
        map_zero' := by ext <;> rfl
        map_add' := fun _ _ ↦ by ext <;> simp }) (DirectSum.decompose J.rightModule.grading x.snd)
  left_inv x := by
    have h1 : ∀ d : ⨁ n : ℤ, B.grading n,
        DirectSum.coeAddMonoidHom (grading B J)
          (DirectSum.map (fun n ↦
            { toFun := fun b ↦ ⟨⟨b.1, 0⟩, b.2, zero_mem _⟩
              map_zero' := by ext <;> rfl
              map_add' := fun _ _ ↦ by ext <;> simp }) d) =
          ⟨DirectSum.coeAddMonoidHom B.grading d, 0⟩ := by
      intro d
      induction d using DirectSum.induction_on with
      | zero => ext <;> simp
      | of n b => ext <;> simp
      | add d₁ d₂ h₁ h₂ =>
        rw [map_add, map_add, h₁, h₂, map_add]
        ext <;> simp
    have h2 : ∀ d : ⨁ n : ℤ, J.rightModule.grading n,
        DirectSum.coeAddMonoidHom (grading B J)
          (DirectSum.map (fun n ↦
            { toFun := fun j ↦ ⟨⟨0, j.1⟩, zero_mem _, j.2⟩
              map_zero' := by ext <;> rfl
              map_add' := fun _ _ ↦ by ext <;> simp }) d) =
          ⟨0, DirectSum.coeAddMonoidHom J.rightModule.grading d⟩ := by
      intro d
      induction d using DirectSum.induction_on with
      | zero => ext <;> simp
      | of n j => ext <;> simp
      | add d₁ d₂ h₁ h₂ =>
        rw [map_add, map_add, h₁, h₂, map_add]
        ext <;> simp
    rw [map_add, h1, h2]
    have hL1 : DirectSum.coeAddMonoidHom B.grading (DirectSum.decompose B.grading x.fst) = x.fst :=
      DirectSum.Decomposition.left_inv x.fst
    have hL2 : DirectSum.coeAddMonoidHom J.rightModule.grading
        (DirectSum.decompose J.rightModule.grading x.snd) = x.snd :=
      DirectSum.Decomposition.left_inv x.snd
    rw [hL1, hL2]
    ext <;> simp
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero => simp
    | of n x =>
      apply DirectSum.ext; intro m
      simp only [DirectSum.coeAddMonoidHom_of, DirectSum.add_apply, DirectSum.map_apply]
      by_cases h : m = n
      · subst h
        have hb : DirectSum.decompose B.grading x.1.fst m = ⟨x.1.fst, x.2.1⟩ :=
          Subtype.ext (by simpa using DirectSum.decompose_of_mem_same B.grading x.2.1)
        have hj : DirectSum.decompose J.rightModule.grading x.1.snd m = ⟨x.1.snd, x.2.2⟩ :=
          Subtype.ext (by simpa using DirectSum.decompose_of_mem_same J.rightModule.grading x.2.2)
        rw [hb, hj, DirectSum.of_eq_same]
        apply Subtype.ext; ext <;> simp
      · have hb : DirectSum.decompose B.grading x.1.fst m = 0 :=
          Subtype.ext (by simpa using DirectSum.decompose_of_mem_ne B.grading x.2.1 (Ne.symm h))
        have hj : DirectSum.decompose J.rightModule.grading x.1.snd m = 0 :=
          Subtype.ext (by simpa using DirectSum.decompose_of_mem_ne J.rightModule.grading x.2.2 (Ne.symm h))
        rw [hb, hj, DirectSum.of_eq_of_ne n m _ h]
        apply Subtype.ext; ext <;> simp
    | add d₁ d₂ h₁ h₂ =>
      simp only [map_add, add_fst, add_snd, DirectSum.decompose_add] at h₁ h₂ ⊢
      calc _ = (DirectSum.map _ (DirectSum.decompose B.grading (DirectSum.coeAddMonoidHom (grading B J) d₁).fst) +
                DirectSum.map _ (DirectSum.decompose J.rightModule.grading (DirectSum.coeAddMonoidHom (grading B J) d₁).snd)) +
               (DirectSum.map _ (DirectSum.decompose B.grading (DirectSum.coeAddMonoidHom (grading B J) d₂).fst) +
                DirectSum.map _ (DirectSum.decompose J.rightModule.grading (DirectSum.coeAddMonoidHom (grading B J) d₂).snd)) := by
            abel
        _ = d₁ + d₂ := by rw [h₁, h₂]

noncomputable instance instGradedMonoid : SetLike.GradedMonoid (grading B J) where
  one_mem := ⟨SetLike.one_mem_graded B.grading, zero_mem _⟩
  mul_mem i j x y hx hy := by
    refine ⟨SetLike.mul_mem_graded hx.1 hy.1, ?_⟩
    exact add_mem (leftAct_mem_grading hx.1 hy.2) (J.rightModule.smul_mem i j x.snd y.fst hx.2 hy.1)

noncomputable instance instGradedAlgebra (B : DifferentialGradedAlgebra.{u, u} R)
    (J : DifferentialGraded.Bimodule B B) : GradedAlgebra (grading B J) :=
  { (instGradedMonoid : SetLike.GradedMonoid (grading B J)),
    (decomposition B J : DirectSum.Decomposition (grading B J)) with }

/-- Differential on `SquareZeroExtCarrier B J`, acting componentwise. -/
noncomputable def diff : SquareZeroExtCarrier B J →ₗ[R] SquareZeroExtCarrier B J where
  toFun x := ⟨B.d x.fst, J.rightModule.d x.snd⟩
  map_add' x y := by ext <;> exact map_add _ _ _
  map_smul' r x := by ext <;> exact map_smul _ r _

end SquareZeroExtCarrier

/-- The square-zero extension differential graded `R`-algebra `B ⋉ J`. -/
noncomputable abbrev squareZeroExt (B : DifferentialGradedAlgebra.{u, u} R)
    (J : DifferentialGraded.Bimodule B B) : DifferentialGradedAlgebra.{u, u} R where
  A := SquareZeroExtCarrier B J
  grading := SquareZeroExtCarrier.grading B J
  d := SquareZeroExtCarrier.diff
  d_comp_d := LinearMap.ext fun x ↦ by
    ext
    · exact LinearMap.congr_fun B.d_comp_d x.fst
    · exact LinearMap.congr_fun J.rightModule.d_comp_d x.snd
  d_mem n x hx := ⟨B.d_mem n x.fst hx.1, J.rightModule.d_mem n x.snd hx.2⟩
  leibniz n m x y hx hy := by
    ext
    · exact B.leibniz n m x.fst y.fst hx.1 hy.1
    · change J.rightModule.d (SquareZeroExtCarrier.leftAct x.fst y.snd + MulOpposite.op y.fst • x.snd) =
        (SquareZeroExtCarrier.leftAct (B.d x.fst) y.snd + MulOpposite.op y.fst • J.rightModule.d x.snd) +
          (n.negOnePow : ℤ) • (SquareZeroExtCarrier.leftAct x.fst (J.rightModule.d y.snd) +
            MulOpposite.op (B.d y.fst) • x.snd)
      rw [map_add, SquareZeroExtCarrier.leftAct_leibniz hx.1 y.snd,
        J.rightModule.leibniz n m x.snd y.fst hx.2 hy.1, smul_add]
      abel

namespace SquareZeroExt

variable (B : DifferentialGradedAlgebra.{u, u} R) (J : DifferentialGraded.Bimodule B B)

/-- The canonical inclusion `B → B ⋉ J`, `b ↦ (b, 0)`. -/
noncomputable def incl : B.Hom (squareZeroExt B J) where
  toAlgebraHom :=
    { toFun := fun b ↦ ⟨b, 0⟩
      map_one' := rfl
      map_mul' := fun b₁ b₂ ↦ by
        ext
        · rfl
        · change (0 : J.rightModule.M) = SquareZeroExtCarrier.leftAct b₁ 0 + MulOpposite.op b₂ • (0 : J.rightModule.M)
          rw [SquareZeroExtCarrier.leftAct_zero_right, smul_zero, add_zero]
      map_zero' := rfl
      map_add' := fun _ _ ↦ by ext <;> simp
      commutes' := fun r ↦ by
        ext
        · exact (SquareZeroExtCarrier.algebraMap_fst r).symm
        · exact (SquareZeroExtCarrier.algebraMap_snd r).symm }
  map_grading _ _ hb := ⟨hb, zero_mem _⟩
  map_d a := by ext <;> simp [squareZeroExt, SquareZeroExtCarrier.diff]

/-- The canonical projection `B ⋉ J → B`, `(b, j) ↦ b`. -/
noncomputable def proj : (squareZeroExt B J).Hom B where
  toAlgebraHom :=
    { toFun := fun x ↦ x.fst
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun r ↦ SquareZeroExtCarrier.algebraMap_fst r }
  map_grading _ _ hx := hx.1
  map_d _ := rfl

@[simp] lemma proj_incl (b : B.A) :
    (proj B J).toAlgebraHom ((incl B J).toAlgebraHom b) = b := rfl

/-- Inflation of a right DG `B`-module along `proj : B ⋉ J → B`. -/
noncomputable abbrev inflate (M : DifferentialGradedModule.{u, u, u} B) :
    DifferentialGradedModule.{u, u, u} (squareZeroExt B J) :=
  restrictScalars (proj B J) M

/-- Inflation as a functor `DifferentialGradedModule B ⥤ DifferentialGradedModule (B ⋉ J)`. -/
noncomputable abbrev inflateFunctor :
    DifferentialGradedModule.{u, u, u} B ⥤ DifferentialGradedModule.{u, u, u} (squareZeroExt B J) :=
  restrictScalarsFunctor (proj B J)

/-- Restricting an inflated module back along `incl : B → B ⋉ J` recovers `M` identically. -/
noncomputable def restrictInflateIso (M : DifferentialGradedModule.{u, u, u} B) :
    restrictScalars (incl B J) (inflate B J M) ≅ M where
  hom :=
    { toFun := LinearMap.id
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ hx ↦ hx
      map_d := rfl }
  inv :=
    { toFun := LinearMap.id
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ hx ↦ hx
      map_d := rfl }
  hom_inv_id := by apply DifferentialGradedModule.Hom.ext; ext; rfl
  inv_hom_id := by apply DifferentialGradedModule.Hom.ext; ext; rfl

/-- Inclusion of the square-zero ideal `inflate J → regularModule (B ⋉ J)`, `j ↦ (0, j)`. -/
noncomputable def idealIncl :
    inflate B J J.rightModule ⟶ regularModule (squareZeroExt B J) where
  toFun :=
    { toFun := fun j ↦ (⟨0, j⟩ : SquareZeroExtCarrier B J)
      map_add' := fun _ _ ↦ by
        change (⟨0, _⟩ : SquareZeroExtCarrier B J) = ⟨0, _⟩ + ⟨0, _⟩; ext <;> simp
      map_smul' := fun _ _ ↦ by
        change (⟨0, _⟩ : SquareZeroExtCarrier B J) = _ • ⟨0, _⟩; ext <;> simp }
  map_smul x t := by
    let x' : J.rightModule.M := x
    change (⟨0, MulOpposite.op t.fst • x'⟩ : SquareZeroExtCarrier B J) =
      (⟨0, x'⟩ : SquareZeroExtCarrier B J) * t
    ext
    · change (0 : B.A) = 0 * t.fst; simp
    · change MulOpposite.op t.fst • x' =
        SquareZeroExtCarrier.leftAct (0 : B.A) t.snd + MulOpposite.op t.fst • x'
      rw [SquareZeroExtCarrier.leftAct_zero_left, zero_add]
  map_grading _ _ hj := ⟨zero_mem _, hj⟩
  map_d := LinearMap.ext fun _ ↦ by
    change (⟨0, J.rightModule.d _⟩ : SquareZeroExtCarrier B J) =
      SquareZeroExtCarrier.diff ⟨0, _⟩
    ext <;> simp [SquareZeroExtCarrier.diff]

/-- Support inheritance: if `B` and `J` are supported in `[-d, 0]`, then so is `B ⋉ J`. -/
lemma isSupportedIn {d : ℕ} [IsSupportedIn B d]
    (hJ : ∀ n : ℤ, n < -(d : ℤ) ∨ 0 < n → J.rightModule.grading n = ⊥) :
    IsSupportedIn (squareZeroExt B J) d where
  grading_eq_bot n hn := by
    ext x
    simp only [Submodule.mem_bot]
    constructor
    · intro hx
      have h1 : x.fst = 0 := by
        rcases hn with hlt | hpos
        · exact IsSupportedIn.eq_zero_of_lt (d := d) hlt hx.1
        · exact IsSupportedIn.eq_zero_of_pos (d := d) hpos hx.1
      have h2 : x.snd = 0 := by
        have hbot := hJ n hn
        have hmem := hx.2; rw [hbot] at hmem; exact hmem
      exact SquareZeroExtCarrier.ext h1 h2
    · rintro rfl; exact zero_mem _

end SquareZeroExt

end SquareZeroExtDef

/-! ### Explicit Model `M × (M ⊗_B J)` for `M ⊗_B (B ⋉ J)` -/

section SquareZeroTensor

variable {R : Type u} [CommRing R]
  {B : DifferentialGradedAlgebra.{u, u} R} {J : DifferentialGraded.Bimodule B B}

/-- Carrier of the explicit right DG `(B ⋉ J)`-module `M × (M ⊗_B J)`. -/
@[ext]
structure SquareZeroTensorCarrier (B : DifferentialGradedAlgebra.{u, u} R)
    (J : DifferentialGraded.Bimodule B B) (M : DifferentialGradedModule.{u, u, u} B) : Type u where
  fst : M.M
  snd : (tensorObj J M).M

namespace SquareZeroTensorCarrier

variable {M : DifferentialGradedModule.{u, u, u} B}

noncomputable instance instAddCommGroup : AddCommGroup (SquareZeroTensorCarrier B J M) :=
  Equiv.addCommGroup
    { toFun := fun x ↦ (x.fst, x.snd)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp] lemma zero_fst : (0 : SquareZeroTensorCarrier B J M).fst = 0 := rfl
@[simp] lemma zero_snd : (0 : SquareZeroTensorCarrier B J M).snd = 0 := rfl
@[simp] lemma add_fst (x y : SquareZeroTensorCarrier B J M) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma add_snd (x y : SquareZeroTensorCarrier B J M) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma zsmul_fst (n : ℤ) (x : SquareZeroTensorCarrier B J M) :
    (n • x).fst = n • x.fst := rfl
@[simp] lemma zsmul_snd (n : ℤ) (x : SquareZeroTensorCarrier B J M) :
    (n • x).snd = n • x.snd := rfl

noncomputable instance instModuleR : Module R (SquareZeroTensorCarrier B J M) where
  smul r x := ⟨r • x.fst, r • x.snd⟩
  one_smul x := by ext <;> exact one_smul R _
  mul_smul r s x := by ext <;> exact mul_smul r s _
  smul_zero r := by ext <;> exact smul_zero r
  smul_add r x y := by ext <;> exact smul_add r _ _
  add_smul r s x := by ext <;> exact add_smul r s _
  zero_smul x := by ext <;> exact zero_smul R _

@[simp] lemma smul_fst (r : R) (x : SquareZeroTensorCarrier B J M) :
    (r • x).fst = r • x.fst := rfl
@[simp] lemma smul_snd (r : R) (x : SquareZeroTensorCarrier B J M) :
    (r • x).snd = r • x.snd := rfl

lemma tensorPure_balance_general (x : M.M) (b : B.A) (j : J.rightModule.M) :
    (tensorPure J M).toLinearMap (MulOpposite.op b • x) j =
      (tensorPure J M).toLinearMap x (SquareZeroExtCarrier.leftAct b j) := by
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [smul_add, h₁, h₂]
  | @homogeneous p x =>
    induction b using DirectSum.Decomposition.inductionOn B.grading with
    | zero => simp [SquareZeroExtCarrier.leftAct_zero_left]
    | add b₁ b₂ h₁ h₂ =>
      simp [MulOpposite.op_add, add_smul, SquareZeroExtCarrier.leftAct_add_left, h₁, h₂]
    | @homogeneous n a =>
      induction j using DirectSum.Decomposition.inductionOn J.rightModule.grading with
      | zero => simp [SquareZeroExtCarrier.leftAct_zero_right]
      | add j₁ j₂ h₁ h₂ => simp [SquareZeroExtCarrier.leftAct_add_right, h₁, h₂]
      | @homogeneous q y =>
        rw [SquareZeroExtCarrier.leftAct_homogeneous_eq a y]
        exact (tensorPure J M).balance p q n x y a

noncomputable instance instModuleOp :
    Module (MulOpposite (squareZeroExt B J).A) (SquareZeroTensorCarrier B J M) where
  smul t x :=
    ⟨MulOpposite.op (MulOpposite.unop t).fst • x.fst,
     (tensorPure J M).toLinearMap x.fst (MulOpposite.unop t).snd +
       MulOpposite.op (MulOpposite.unop t).fst • x.snd⟩
  one_smul x := by
    ext
    · change MulOpposite.op (1 : B.A) • x.fst = x.fst; simp
    · change (tensorPure J M).toLinearMap x.fst 0 + MulOpposite.op (1 : B.A) • x.snd = x.snd
      simp
  mul_smul t₁ t₂ x := by
    rcases t₁ with ⟨t₁⟩; rcases t₂ with ⟨t₂⟩
    ext
    · change MulOpposite.op (t₂.fst * t₁.fst) • x.fst =
        MulOpposite.op t₁.fst • (MulOpposite.op t₂.fst • x.fst)
      rw [MulOpposite.op_mul, mul_smul]
    · change (tensorPure J M).toLinearMap x.fst
          (SquareZeroExtCarrier.leftAct t₂.fst t₁.snd + MulOpposite.op t₁.fst • t₂.snd) +
          MulOpposite.op (t₂.fst * t₁.fst) • x.snd =
        (tensorPure J M).toLinearMap (MulOpposite.op t₂.fst • x.fst) t₁.snd +
          MulOpposite.op t₁.fst •
            ((tensorPure J M).toLinearMap x.fst t₂.snd + MulOpposite.op t₂.fst • x.snd)
      rw [map_add, (tensorPure J M).map_right, tensorPure_balance_general, smul_add,
        MulOpposite.op_mul, mul_smul]
      abel
  smul_zero t := by
    ext
    · exact smul_zero _
    · change (tensorPure J M).toLinearMap 0 (MulOpposite.unop t).snd +
        MulOpposite.op (MulOpposite.unop t).fst • (0 : (tensorObj J M).M) = 0
      simp
  smul_add t x y := by
    ext
    · exact smul_add _ _ _
    · change (tensorPure J M).toLinearMap (x.fst + y.fst) (MulOpposite.unop t).snd +
          MulOpposite.op (MulOpposite.unop t).fst • (x.snd + y.snd) =
        ((tensorPure J M).toLinearMap x.fst (MulOpposite.unop t).snd +
          MulOpposite.op (MulOpposite.unop t).fst • x.snd) +
        ((tensorPure J M).toLinearMap y.fst (MulOpposite.unop t).snd +
          MulOpposite.op (MulOpposite.unop t).fst • y.snd)
      simp only [map_add, LinearMap.add_apply, smul_add]
      abel
  add_smul t₁ t₂ x := by
    ext
    · change MulOpposite.op ((MulOpposite.unop t₁).fst + (MulOpposite.unop t₂).fst) • x.fst =
        MulOpposite.op (MulOpposite.unop t₁).fst • x.fst +
          MulOpposite.op (MulOpposite.unop t₂).fst • x.fst
      rw [MulOpposite.op_add, add_smul]
    · change (tensorPure J M).toLinearMap x.fst
          ((MulOpposite.unop t₁).snd + (MulOpposite.unop t₂).snd) +
          MulOpposite.op ((MulOpposite.unop t₁).fst + (MulOpposite.unop t₂).fst) • x.snd =
        ((tensorPure J M).toLinearMap x.fst (MulOpposite.unop t₁).snd +
          MulOpposite.op (MulOpposite.unop t₁).fst • x.snd) +
        ((tensorPure J M).toLinearMap x.fst (MulOpposite.unop t₂).snd +
          MulOpposite.op (MulOpposite.unop t₂).fst • x.snd)
      rw [map_add, MulOpposite.op_add, add_smul]
      abel
  zero_smul x := by
    ext
    · change MulOpposite.op (0 : B.A) • x.fst = 0; simp
    · change (tensorPure J M).toLinearMap x.fst 0 + MulOpposite.op (0 : B.A) • x.snd = 0; simp

noncomputable instance instIsScalarTower :
    IsScalarTower R (MulOpposite (squareZeroExt B J).A) (SquareZeroTensorCarrier B J M) where
  smul_assoc r t x := by
    rcases t with ⟨t⟩
    ext
    · change MulOpposite.op (r • t.fst) • x.fst = r • (MulOpposite.op t.fst • x.fst)
      rw [MulOpposite.op_smul, smul_assoc]
    · change (tensorPure J M).toLinearMap x.fst (r • t.snd) + MulOpposite.op (r • t.fst) • x.snd =
        r • ((tensorPure J M).toLinearMap x.fst t.snd + MulOpposite.op t.fst • x.snd)
      rw [map_smul, MulOpposite.op_smul, smul_assoc, smul_add]

def grading (B : DifferentialGradedAlgebra.{u, u} R) (J : DifferentialGraded.Bimodule B B)
    (M : DifferentialGradedModule.{u, u, u} B) (n : ℤ) :
    Submodule R (SquareZeroTensorCarrier B J M) where
  carrier := { x | x.fst ∈ M.grading n ∧ x.snd ∈ (tensorObj J M).grading n }
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  smul_mem' r _ hx := ⟨Submodule.smul_mem _ r hx.1, Submodule.smul_mem _ r hx.2⟩

noncomputable def decomposition (B : DifferentialGradedAlgebra.{u, u} R)
    (J : DifferentialGraded.Bimodule B B) (M : DifferentialGradedModule.{u, u, u} B) :
    DirectSum.Decomposition (grading B J M) where
  decompose' x :=
    DirectSum.map (fun n ↦
      { toFun := fun m ↦ ⟨⟨m.1, 0⟩, m.2, zero_mem _⟩
        map_zero' := by ext <;> rfl
        map_add' := fun _ _ ↦ by ext <;> simp }) (DirectSum.decompose M.grading x.fst) +
    DirectSum.map (fun n ↦
      { toFun := fun y ↦ ⟨⟨0, y.1⟩, zero_mem _, y.2⟩
        map_zero' := by ext <;> rfl
        map_add' := fun _ _ ↦ by ext <;> simp }) (DirectSum.decompose (tensorObj J M).grading x.snd)
  left_inv x := by
    have h1 : ∀ d : ⨁ n : ℤ, M.grading n,
        DirectSum.coeAddMonoidHom (grading B J M)
          (DirectSum.map (fun n ↦
            { toFun := fun m ↦ ⟨⟨m.1, 0⟩, m.2, zero_mem _⟩
              map_zero' := by ext <;> rfl
              map_add' := fun _ _ ↦ by ext <;> simp }) d) =
          ⟨DirectSum.coeAddMonoidHom M.grading d, 0⟩ := by
      intro d
      induction d using DirectSum.induction_on with
      | zero => ext <;> simp
      | of n m => ext <;> simp
      | add d₁ d₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]; ext <;> simp
    have h2 : ∀ d : ⨁ n : ℤ, (tensorObj J M).grading n,
        DirectSum.coeAddMonoidHom (grading B J M)
          (DirectSum.map (fun n ↦
            { toFun := fun y ↦ ⟨⟨0, y.1⟩, zero_mem _, y.2⟩
              map_zero' := by ext <;> rfl
              map_add' := fun _ _ ↦ by ext <;> simp }) d) =
          ⟨0, DirectSum.coeAddMonoidHom (tensorObj J M).grading d⟩ := by
      intro d
      induction d using DirectSum.induction_on with
      | zero => ext <;> simp
      | of n y => ext <;> simp
      | add d₁ d₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]; ext <;> simp
    rw [map_add, h1, h2]
    have hL1 : DirectSum.coeAddMonoidHom M.grading (DirectSum.decompose M.grading x.fst) = x.fst :=
      DirectSum.Decomposition.left_inv x.fst
    have hL2 : DirectSum.coeAddMonoidHom (tensorObj J M).grading
        (DirectSum.decompose (tensorObj J M).grading x.snd) = x.snd :=
      DirectSum.Decomposition.left_inv x.snd
    rw [hL1, hL2]
    ext <;> simp
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero => simp
    | of n x =>
      apply DirectSum.ext; intro m
      simp only [DirectSum.coeAddMonoidHom_of, DirectSum.add_apply, DirectSum.map_apply]
      by_cases h : m = n
      · subst h
        have hm : DirectSum.decompose M.grading x.1.fst m = ⟨x.1.fst, x.2.1⟩ :=
          Subtype.ext (by simpa using DirectSum.decompose_of_mem_same M.grading x.2.1)
        have hy : DirectSum.decompose (tensorObj J M).grading x.1.snd m = ⟨x.1.snd, x.2.2⟩ :=
          Subtype.ext (by simpa using DirectSum.decompose_of_mem_same (tensorObj J M).grading x.2.2)
        rw [hm, hy, DirectSum.of_eq_same]
        apply Subtype.ext; ext <;> simp
      · have hm : DirectSum.decompose M.grading x.1.fst m = 0 :=
          Subtype.ext (by simpa using DirectSum.decompose_of_mem_ne M.grading x.2.1 (Ne.symm h))
        have hy : DirectSum.decompose (tensorObj J M).grading x.1.snd m = 0 :=
          Subtype.ext (by simpa using DirectSum.decompose_of_mem_ne (tensorObj J M).grading x.2.2 (Ne.symm h))
        rw [hm, hy, DirectSum.of_eq_of_ne n m _ h]
        apply Subtype.ext; ext <;> simp
    | add d₁ d₂ h₁ h₂ =>
      simp only [map_add, add_fst, add_snd, DirectSum.decompose_add] at h₁ h₂ ⊢
      calc _ = (DirectSum.map _ (DirectSum.decompose M.grading (DirectSum.coeAddMonoidHom (grading B J M) d₁).fst) +
                DirectSum.map _ (DirectSum.decompose (tensorObj J M).grading (DirectSum.coeAddMonoidHom (grading B J M) d₁).snd)) +
               (DirectSum.map _ (DirectSum.decompose M.grading (DirectSum.coeAddMonoidHom (grading B J M) d₂).fst) +
                DirectSum.map _ (DirectSum.decompose (tensorObj J M).grading (DirectSum.coeAddMonoidHom (grading B J M) d₂).snd)) := by
            abel
        _ = d₁ + d₂ := by rw [h₁, h₂]

noncomputable instance instDecomposition (B : DifferentialGradedAlgebra.{u, u} R)
    (J : DifferentialGraded.Bimodule B B) (M : DifferentialGradedModule.{u, u, u} B) :
    DirectSum.Decomposition (grading B J M) :=
  decomposition B J M

noncomputable def diff :
    SquareZeroTensorCarrier B J M →ₗ[R] SquareZeroTensorCarrier B J M where
  toFun x := ⟨M.d x.fst, (tensorObj J M).d x.snd⟩
  map_add' _ _ := by ext <;> exact map_add _ _ _
  map_smul' _ _ := by ext <;> exact map_smul _ _ _

end SquareZeroTensorCarrier

/-- Explicit right DG `(B ⋉ J)`-module `M × (M ⊗_B J)` representing `M ⊗_B (B ⋉ J)`. -/
noncomputable abbrev squareZeroTensor (B : DifferentialGradedAlgebra.{u, u} R)
    (J : DifferentialGraded.Bimodule B B) (M : DifferentialGradedModule.{u, u, u} B) :
    DifferentialGradedModule.{u, u, u} (squareZeroExt B J) where
  M := SquareZeroTensorCarrier B J M
  grading := SquareZeroTensorCarrier.grading B J M
  d := SquareZeroTensorCarrier.diff
  d_comp_d := LinearMap.ext fun x ↦ by
    ext
    · exact LinearMap.congr_fun M.d_comp_d x.fst
    · exact LinearMap.congr_fun (tensorObj J M).d_comp_d x.snd
  d_mem n x hx := ⟨M.d_mem n x.fst hx.1, (tensorObj J M).d_mem n x.snd hx.2⟩
  smul_mem n m x t hx ht :=
    ⟨M.smul_mem n m x.fst t.fst hx.1 ht.1,
     add_mem ((tensorPure J M).map_grading n m ⟨x.fst, hx.1⟩ ⟨t.snd, ht.2⟩)
       ((tensorObj J M).smul_mem n m x.snd t.fst hx.2 ht.1)⟩
  leibniz n m x t hx ht := by
    ext
    · exact M.leibniz n m x.fst t.fst hx.1 ht.1
    · change (tensorObj J M).d ((tensorPure J M).toLinearMap x.fst t.snd +
          MulOpposite.op t.fst • x.snd) =
        ((tensorPure J M).toLinearMap (M.d x.fst) t.snd +
          MulOpposite.op t.fst • (tensorObj J M).d x.snd) +
        (n.negOnePow : ℤ) • ((tensorPure J M).toLinearMap x.fst (J.rightModule.d t.snd) +
          MulOpposite.op (B.d t.fst) • x.snd)
      rw [map_add, (tensorPure J M).map_d n ⟨x.fst, hx.1⟩ t.snd,
        (tensorObj J M).leibniz n m x.snd t.fst hx.2 ht.1, smul_add]
      abel

namespace SquareZeroTensor

variable (B : DifferentialGradedAlgebra.{u, u} R) (J : DifferentialGraded.Bimodule B B)
  (M : DifferentialGradedModule.{u, u, u} B)

/-- The canonical injection `inflate (M ⊗_B J) ⟶ squareZeroTensor B J M`, `y ↦ (0, y)`. -/
noncomputable def idealIncl :
    SquareZeroExt.inflate B J (tensorObj J M) ⟶ squareZeroTensor B J M where
  toFun :=
    { toFun := fun y ↦ ⟨0, y⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  map_smul y t := by
    let y' : (tensorObj J M).M := y
    change (⟨0, MulOpposite.op t.fst • y'⟩ : SquareZeroTensorCarrier B J M) =
      ⟨MulOpposite.op t.fst • (0 : M.M),
       (tensorPure J M).toLinearMap 0 t.snd + MulOpposite.op t.fst • y'⟩
    ext <;> simp
  map_grading _ _ hy := ⟨zero_mem _, hy⟩
  map_d := LinearMap.ext fun y ↦ by
    change (⟨0, (tensorObj J M).d y⟩ : SquareZeroTensorCarrier B J M) =
      ⟨M.d 0, (tensorObj J M).d y⟩
    ext <;> simp

/-- The canonical projection `squareZeroTensor B J M ⟶ inflate M`, `(x, y) ↦ x`. -/
noncomputable def proj :
    squareZeroTensor B J M ⟶ SquareZeroExt.inflate B J M where
  toFun :=
    { toFun := fun z ↦ z.fst
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_smul _ _ := rfl
  map_grading _ _ hz := hz.1
  map_d := rfl

/-- The canonical short exact complex `inflate (M ⊗_B J) ⟶ squareZeroTensor B J M ⟶ inflate M`. -/
noncomputable abbrev shortComplex :
    ShortComplex (DifferentialGradedModule.{u, u, u} (squareZeroExt B J)) :=
  ShortComplex.mk (idealIncl B J M) (proj B J M) (by apply DifferentialGradedModule.Hom.ext; ext; rfl)

lemma shortExact : (shortComplex B J M).ShortExact := by
  have hmono : Mono (idealIncl B J M) := by
    constructor
    intro Z u v huv
    apply DifferentialGradedModule.Hom.ext; ext z
    exact congrArg (fun φ : Z ⟶ squareZeroTensor B J M ↦ (φ.toFun z).snd) huv
  have hepi : Epi (proj B J M) := by
    constructor
    intro Z u v huv
    apply DifferentialGradedModule.Hom.ext; ext z
    exact congrArg (fun φ : squareZeroTensor B J M ⟶ Z ↦ φ.toFun ⟨z, 0⟩) huv
  have hcolim : IsColimit (CokernelCofork.ofπ (proj B J M) (shortComplex B J M).zero) := by
    refine CokernelCofork.IsColimit.ofπ _ _ (fun {W} ψ hψ ↦ ?_) (fun {W} ψ hψ ↦ ?_)
      (fun {W} ψ hψ u hu ↦ ?_)
    · have hkill : ∀ y : (tensorObj J M).M, ψ.toFun ⟨0, y⟩ = 0 := fun y ↦
        congrArg (fun φ : SquareZeroExt.inflate B J (tensorObj J M) ⟶ W ↦ φ.toFun y) hψ
      exact
        { toFun :=
            { toFun := fun x ↦ ψ.toFun ⟨x, 0⟩
              map_add' := fun x₁ x₂ ↦ by
                have : (⟨x₁ + x₂, 0⟩ : SquareZeroTensorCarrier B J M) = ⟨x₁, 0⟩ + ⟨x₂, 0⟩ := by
                  ext <;> simp
                rw [this, map_add]
              map_smul' := fun r x ↦ by
                have : (⟨r • x, 0⟩ : SquareZeroTensorCarrier B J M) = r • ⟨x, 0⟩ := by
                  ext <;> simp
                rw [this, map_smul]; rfl }
          map_smul := fun x t ↦ by
            let x' : M.M := x
            have hdecomp : (MulOpposite.op (t : (squareZeroExt B J).A) •
                (⟨x', 0⟩ : (squareZeroTensor B J M).M)) =
                ⟨MulOpposite.op t.fst • x', 0⟩ + ⟨0, (tensorPure J M).toLinearMap x' t.snd⟩ := by
              change (⟨MulOpposite.op t.fst • x', (tensorPure J M).toLinearMap x' t.snd +
                MulOpposite.op t.fst • (0 : (tensorObj J M).M)⟩ : SquareZeroTensorCarrier B J M) = _
              ext <;> simp
            have h1 := ψ.map_smul ⟨x', 0⟩ t
            rw [hdecomp, map_add, hkill, add_zero] at h1
            exact h1
          map_grading := fun n x hx ↦ ψ.map_grading n ⟨x, 0⟩ ⟨hx, zero_mem _⟩
          map_d := LinearMap.ext fun x ↦ by
            have h := LinearMap.congr_fun ψ.map_d ⟨x, 0⟩
            change ψ.toFun ⟨M.d x, (tensorObj J M).d 0⟩ = W.d (ψ.toFun ⟨x, 0⟩) at h
            rw [map_zero] at h
            exact h }
    · apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro z
      have hkill : ∀ y : (tensorObj J M).M, ψ.toFun ⟨0, y⟩ = 0 := fun y ↦
        congrArg (fun φ : SquareZeroExt.inflate B J (tensorObj J M) ⟶ W ↦ φ.toFun y) hψ
      have hdecomp : z = ⟨z.fst, 0⟩ + ⟨0, z.snd⟩ := by ext <;> simp
      conv_rhs => rw [hdecomp]
      rw [map_add, hkill, add_zero]
      rfl
    · apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
      exact congrArg (fun φ : squareZeroTensor B J M ⟶ W ↦ φ.toFun ⟨x, 0⟩) hu
  exact ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel (shortComplex B J M) hcolim) hmono hepi

/-- Balanced bilinear map `(x, (b, j)) ↦ (x • b, x ⊗ j)` from `M × (B ⋉ J)` to
`squareZeroTensor B J M`. -/
noncomputable def toSquareZeroBalanced :
    BalancedBilinearMap M (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J))
      (squareZeroTensor B J M) where
  toLinearMap :=
    { toFun := fun x ↦
        { toFun := fun t ↦ ⟨MulOpposite.op t.fst • x, (tensorPure J M).toLinearMap x t.snd⟩
          map_add' := fun t₁ t₂ ↦ by
            ext
            · change MulOpposite.op (t₁.fst + t₂.fst) • x =
                MulOpposite.op t₁.fst • x + MulOpposite.op t₂.fst • x
              rw [MulOpposite.op_add, add_smul]
            · exact map_add _ _ _
          map_smul' := fun r t ↦ by
            ext
            · change MulOpposite.op (r • t.fst) • x = r • (MulOpposite.op t.fst • x)
              rw [MulOpposite.op_smul, smul_assoc]
            · exact map_smul _ r _ }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun t ↦ by
        ext
        · exact smul_add _ _ _
        · exact LinearMap.congr_fun (map_add (tensorPure J M).toLinearMap x₁ x₂) t.snd
      map_smul' := fun r x ↦ LinearMap.ext fun t ↦ by
        ext
        · exact smul_comm (MulOpposite.op t.fst) r x
        · exact LinearMap.congr_fun (map_smul (tensorPure J M).toLinearMap r x) t.snd }
  map_grading p q x t :=
    ⟨M.smul_mem p q x.1 t.1.fst x.2 t.2.1,
     (tensorPure J M).map_grading p q x ⟨t.1.snd, t.2.2⟩⟩
  map_d p x t := by
    induction t using DirectSum.Decomposition.inductionOn (squareZeroExt B J).grading with
    | zero =>
      ext
      · change M.d (MulOpposite.op (0 : B.A) • x.1) =
          MulOpposite.op (0 : B.A) • M.d x.1 + (p.negOnePow : ℤ) • (MulOpposite.op (B.d 0) • x.1)
        simp
      · change (tensorObj J M).d ((tensorPure J M).toLinearMap x.1 0) =
          (tensorPure J M).toLinearMap (M.d x.1) 0 +
            (p.negOnePow : ℤ) • (tensorPure J M).toLinearMap x.1 (J.rightModule.d 0)
        simp
    | add t₁ t₂ h₁ h₂ =>
      change (squareZeroTensor B J M).d ⟨MulOpposite.op t₁.fst • x.1,
          (tensorPure J M).toLinearMap x.1 t₁.snd⟩ =
        ⟨MulOpposite.op t₁.fst • M.d x.1, (tensorPure J M).toLinearMap (M.d x.1) t₁.snd⟩ +
        (p.negOnePow : ℤ) • ⟨MulOpposite.op ((squareZeroExt B J).d t₁).fst • x.1,
          (tensorPure J M).toLinearMap x.1 ((squareZeroExt B J).d t₁).snd⟩ at h₁
      change (squareZeroTensor B J M).d ⟨MulOpposite.op t₂.fst • x.1,
          (tensorPure J M).toLinearMap x.1 t₂.snd⟩ =
        ⟨MulOpposite.op t₂.fst • M.d x.1, (tensorPure J M).toLinearMap (M.d x.1) t₂.snd⟩ +
        (p.negOnePow : ℤ) • ⟨MulOpposite.op ((squareZeroExt B J).d t₂).fst • x.1,
          (tensorPure J M).toLinearMap x.1 ((squareZeroExt B J).d t₂).snd⟩ at h₂
      have h₁_fst : M.d (MulOpposite.op t₁.fst • x.1) =
          MulOpposite.op t₁.fst • M.d x.1 + (p.negOnePow : ℤ) • (MulOpposite.op (B.d t₁.fst) • x.1) :=
        congrArg SquareZeroTensorCarrier.fst h₁
      have h₁_snd : (tensorObj J M).d ((tensorPure J M).toLinearMap x.1 t₁.snd) =
          (tensorPure J M).toLinearMap (M.d x.1) t₁.snd +
          (p.negOnePow : ℤ) • (tensorPure J M).toLinearMap x.1 (J.rightModule.d t₁.snd) :=
        congrArg SquareZeroTensorCarrier.snd h₁
      have h₂_fst : M.d (MulOpposite.op t₂.fst • x.1) =
          MulOpposite.op t₂.fst • M.d x.1 + (p.negOnePow : ℤ) • (MulOpposite.op (B.d t₂.fst) • x.1) :=
        congrArg SquareZeroTensorCarrier.fst h₂
      have h₂_snd : (tensorObj J M).d ((tensorPure J M).toLinearMap x.1 t₂.snd) =
          (tensorPure J M).toLinearMap (M.d x.1) t₂.snd +
          (p.negOnePow : ℤ) • (tensorPure J M).toLinearMap x.1 (J.rightModule.d t₂.snd) :=
        congrArg SquareZeroTensorCarrier.snd h₂
      ext
      · change M.d (MulOpposite.op (t₁.fst + t₂.fst) • x.1) =
          MulOpposite.op (t₁.fst + t₂.fst) • M.d x.1 +
          (p.negOnePow : ℤ) • (MulOpposite.op (B.d (t₁.fst + t₂.fst)) • x.1)
        simp only [MulOpposite.op_add, add_smul, map_add, smul_add]
        rw [h₁_fst, h₂_fst]; abel
      · change (tensorObj J M).d ((tensorPure J M).toLinearMap x.1 (t₁.snd + t₂.snd)) =
          (tensorPure J M).toLinearMap (M.d x.1) (t₁.snd + t₂.snd) +
          (p.negOnePow : ℤ) • (tensorPure J M).toLinearMap x.1 (J.rightModule.d (t₁.snd + t₂.snd))
        simp only [map_add, smul_add]
        rw [h₁_snd, h₂_snd]; abel
    | @homogeneous q t =>
      ext
      · exact M.leibniz p q x.1 t.1.fst x.2 t.2.1
      · exact (tensorPure J M).map_d p x t.1.snd
  balance p q n x t a := by
      have hfst : (MulOpposite.op (a : B.A) • (x : M.M)) ∈ M.grading (p + n) := M.smul_mem p n x.1 a.1 x.2 a.2
      have hact := DifferentialGradedModule.regularBimoduleStructure_action
        (SquareZeroExt.incl B J) n q a t
      let t' : SquareZeroExtCarrier B J := t.1
      have hfst_eq : ((show (regularModule (squareZeroExt B J)).grading (q + n) from
          ((DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)).leftAction.val.action n a).v
            q (q + n) (by omega) t) : (squareZeroExt B J).A).fst = (a : B.A) * t'.fst :=
        congrArg SquareZeroExtCarrier.fst hact
      have hsnd_eq : ((show (regularModule (squareZeroExt B J)).grading (q + n) from
          ((DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)).leftAction.val.action n a).v
            q (q + n) (by omega) t) : (squareZeroExt B J).A).snd =
          SquareZeroExtCarrier.leftAct (a : B.A) t'.snd := by
        have h := congrArg SquareZeroExtCarrier.snd hact
        change _ = SquareZeroExtCarrier.leftAct (a : B.A) t'.snd +
          MulOpposite.op t'.fst • (0 : J.rightModule.M) at h
        rw [smul_zero, add_zero] at h
        exact h
      ext
      · change MulOpposite.op t'.fst • (MulOpposite.op (a : B.A) • (x : M.M)) =
          MulOpposite.op ((show (regularModule (squareZeroExt B J)).grading (q + n) from
            ((DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)).leftAction.val.action n a).v
              q (q + n) (by omega) t) : (squareZeroExt B J).A).fst • (x : M.M)
        rw [hfst_eq, MulOpposite.op_mul, mul_smul]
      · change (tensorPure J M).toLinearMap (MulOpposite.op (a : B.A) • (x : M.M)) t'.snd =
          (tensorPure J M).toLinearMap (x : M.M)
            ((show (regularModule (squareZeroExt B J)).grading (q + n) from
              ((DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)).leftAction.val.action n a).v
                q (q + n) (by omega) t) : (squareZeroExt B J).A).snd
        rw [hsnd_eq, SquareZeroTensorCarrier.tensorPure_balance_general]
  map_right x t₁ t₂ := by
    ext
    · change MulOpposite.op (t₁.fst * t₂.fst) • x =
        MulOpposite.op t₂.fst • (MulOpposite.op t₁.fst • x)
      rw [MulOpposite.op_mul, mul_smul]
    · change (tensorPure J M).toLinearMap x
          (SquareZeroExtCarrier.leftAct t₁.fst t₂.snd + MulOpposite.op t₂.fst • t₁.snd) =
        (tensorPure J M).toLinearMap (MulOpposite.op t₁.fst • x) t₂.snd +
          MulOpposite.op t₂.fst • (tensorPure J M).toLinearMap x t₁.snd
      rw [map_add, (tensorPure J M).map_right, SquareZeroTensorCarrier.tensorPure_balance_general]

/-- The canonical morphism `M ⊗_B (B ⋉ J) ⟶ squareZeroTensor B J M`. -/
noncomputable def fromTensor :
    tensorObj (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M ⟶
      squareZeroTensor B J M :=
  ((tensorDGFunctor (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J))).universal
    M (squareZeroTensor B J M) (toSquareZeroBalanced B J M)).choose

lemma fromTensor_pure (x : M.M) (t : (squareZeroExt B J).A) :
    (fromTensor B J M).toFun
      ((tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap x t) =
      ⟨MulOpposite.op t.fst • x, (tensorPure J M).toLinearMap x t.snd⟩ :=
  ((tensorDGFunctor (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J))).universal
    M (squareZeroTensor B J M) (toSquareZeroBalanced B J M)).choose_spec.1 x t

/-- Helper: `(0, j)` viewed in `(Bimodule.regular (incl B J)).rightModule.M`. -/
noncomputable abbrev regOfJ (j : J.rightModule.M) :
    (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)).rightModule.M :=
  (⟨0, j⟩ : SquareZeroExtCarrier B J)

/-- Balanced bilinear map `(x, j) ↦ x ⊗ (0, j)` used to build `tensorIdealInclB`. -/
noncomputable def tensorIdealInclBalanced :
    BalancedBilinearMap M J
      (restrictScalars (SquareZeroExt.incl B J)
        (tensorObj (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M)) where
  toLinearMap :=
    { toFun := fun x ↦
        { toFun := fun j ↦
            (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap
              x (regOfJ B J j)
          map_add' := fun j₁ j₂ ↦ by
            have hadd : regOfJ B J (j₁ + j₂) = regOfJ B J j₁ + regOfJ B J j₂ := by
              change (⟨0, j₁ + j₂⟩ : SquareZeroExtCarrier B J) = ⟨0, j₁⟩ + ⟨0, j₂⟩; ext <;> simp
            rw [hadd, map_add]
          map_smul' := fun r j ↦ by
            have hsm : regOfJ B J (r • j) = r • regOfJ B J j := by
              change (⟨0, r • j⟩ : SquareZeroExtCarrier B J) = r • ⟨0, j⟩; ext <;> simp
            rw [hsm, map_smul]; rfl }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun j ↦
        LinearMap.congr_fun
          (map_add (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap x₁ x₂)
          (regOfJ B J j)
      map_smul' := fun r x ↦ LinearMap.ext fun j ↦
        LinearMap.congr_fun
          (map_smul (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap r x)
          (regOfJ B J j) }
  map_grading := fun p q x j ↦
    (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).map_grading
      p q x ⟨regOfJ B J j.1, zero_mem _, j.2⟩
  map_d := fun p x j ↦ by
    have h := (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).map_d
      p x (regOfJ B J j)
    have hd0 : (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)).rightModule.d
        (regOfJ B J j) = regOfJ B J (J.rightModule.d j) := by
      change SquareZeroExtCarrier.diff ⟨0, j⟩ = ⟨0, J.rightModule.d j⟩
      ext <;> simp [SquareZeroExtCarrier.diff]
    rw [hd0] at h
    exact h
  balance := fun p q n x j a ↦ by
    have h := (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).balance
      p q n x ⟨regOfJ B J j.1, zero_mem _, j.2⟩ a
    have hact := DifferentialGradedModule.regularBimoduleStructure_action
      (SquareZeroExt.incl B J) n q a ⟨regOfJ B J j.1, zero_mem _, j.2⟩
    have hEq : ((show (regularModule (squareZeroExt B J)).grading (q + n) from
        ((DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)).leftAction.val.action n a).v
          q (q + n) (by omega) ⟨regOfJ B J j.1, zero_mem _, j.2⟩) :
          (squareZeroExt B J).A) =
        regOfJ B J ((show J.rightModule.grading (q + n) from
          (J.leftAction.val.action n a).v q (q + n) (by omega) j) : J.rightModule.M) := by
      apply SquareZeroExtCarrier.ext
      · have h1 := congrArg SquareZeroExtCarrier.fst hact
        change _ = (a : B.A) * 0 at h1
        rw [mul_zero] at h1; exact h1
      · have h2 := congrArg SquareZeroExtCarrier.snd hact
        change _ = SquareZeroExtCarrier.leftAct (a : B.A) j.1 + MulOpposite.op (0 : B.A) • 0 at h2
        rw [MulOpposite.op_zero, zero_smul, add_zero, SquareZeroExtCarrier.leftAct_homogeneous_eq] at h2
        exact h2
    change (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap
        (MulOpposite.op (a : B.A) • (x : M.M)) (regOfJ B J j.1) = _
    rw [h, hEq]
    rfl
  map_right := fun x j b ↦ by
    have h := (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).map_right
      x (regOfJ B J j) (⟨b, 0⟩ : SquareZeroExtCarrier B J)
    have hm : (MulOpposite.op (⟨b, 0⟩ : (squareZeroExt B J).A) •
        (⟨0, j⟩ : (regularModule (squareZeroExt B J)).M)) =
        (⟨0, MulOpposite.op b • j⟩ : SquareZeroExtCarrier B J) := by
      change (⟨0, j⟩ : SquareZeroExtCarrier B J) * ⟨b, 0⟩ = ⟨0, MulOpposite.op b • j⟩
      ext
      · change (0 : B.A) * b = 0; simp
      · change SquareZeroExtCarrier.leftAct (0 : B.A) 0 + MulOpposite.op b • j = _
        rw [SquareZeroExtCarrier.leftAct_zero_left, zero_add]
    change (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap
      x (⟨0, MulOpposite.op b • j⟩ : SquareZeroExtCarrier B J) = _
    rw [← hm]
    exact h

/-- The ideal inclusion `inflate (M ⊗_B J) ⟶ M ⊗_B (B ⋉ J)` sending `x ⊗ j ↦ x ⊗ (0, j)`. -/
noncomputable def tensorIdealInclB :
    tensorObj J M ⟶
      restrictScalars (SquareZeroExt.incl B J)
        (tensorObj (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M) :=
  ((tensorDGFunctor J).universal M _ (tensorIdealInclBalanced B J M)).choose

/-- Shorthand for `M ⊗_B (B ⋉ J)` typed directly as a `DifferentialGradedModule (squareZeroExt B J)`. -/
noncomputable abbrev tensorRegMod :
    DifferentialGradedModule.{u, u, u} (squareZeroExt B J) :=
  tensorObj (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M

/-- Underlying `R`-linear map of `tensorIdealInclB`, typed directly in `(tensorRegMod B J M).M`. -/
noncomputable def tensorIdealInclVal :
    (tensorObj J M).M →ₗ[R] (tensorRegMod B J M).M :=
  (tensorIdealInclB B J M).toFun

lemma tensorIdealInclB_pure (x : M.M) (j : J.rightModule.M) :
    tensorIdealInclVal B J M ((tensorPure J M).toLinearMap x j) =
      (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap
        x (regOfJ B J j) :=
  ((tensorDGFunctor J).universal M _ (tensorIdealInclBalanced B J M)).choose_spec.1 x j

lemma tensorIdealInclB_map_smul_T (y : (tensorObj J M).M) (t : (squareZeroExt B J).A) :
    letI : Module (MulOpposite (squareZeroExt B J).A) (tensorRegMod B J M).M :=
      (tensorRegMod B J M).rmodule
    tensorIdealInclVal B J M (MulOpposite.op t.fst • y) =
      MulOpposite.op t • tensorIdealInclVal B J M y := by
  letI : Module (MulOpposite (squareZeroExt B J).A) (tensorRegMod B J M).M :=
    (tensorRegMod B J M).rmodule
  letI : IsScalarTower R (MulOpposite (squareZeroExt B J).A) (tensorRegMod B J M).M :=
    (tensorRegMod B J M).isScalarTower
  let f₁ : (tensorObj J M).M →ₗ[R] (tensorRegMod B J M).M :=
    (tensorIdealInclVal B J M).comp (DistribSMul.toLinearMap R (tensorObj J M).M (MulOpposite.op t.fst))
  let f₂ : (tensorObj J M).M →ₗ[R] (tensorRegMod B J M).M :=
    { toFun := fun z ↦ MulOpposite.op t • tensorIdealInclVal B J M z
      map_add' := fun z₁ z₂ ↦ by rw [map_add, smul_add]
      map_smul' := fun r z ↦ by
        rw [map_smul]; change MulOpposite.op t • (r • _) = r • (MulOpposite.op t • _)
        exact (smul_comm r (MulOpposite.op t) _).symm }
  have heq : f₁ = f₂ := tensorObj_linearMap_ext J M f₁ f₂ fun x j ↦ by
    change tensorIdealInclVal B J M (MulOpposite.op t.fst • (tensorPure J M).toLinearMap x j) =
      MulOpposite.op t • tensorIdealInclVal B J M ((tensorPure J M).toLinearMap x j)
    rw [← (tensorPure J M).map_right, tensorIdealInclB_pure, tensorIdealInclB_pure,
      ← (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).map_right]
    congr 1
    change (⟨0, MulOpposite.op t.fst • j⟩ : SquareZeroExtCarrier B J) =
      (⟨0, j⟩ : SquareZeroExtCarrier B J) * t
    ext
    · change (0 : B.A) = 0 * t.fst; simp
    · change MulOpposite.op t.fst • j = SquareZeroExtCarrier.leftAct (0 : B.A) t.snd +
        MulOpposite.op t.fst • j
      rw [SquareZeroExtCarrier.leftAct_zero_left, zero_add]
  exact LinearMap.congr_fun heq y

/-- Helper: the unit `(1, 0)` viewed in `(Bimodule.regular (incl B J)).rightModule.M`. -/
noncomputable abbrev regOne :
    (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)).rightModule.M :=
  (1 : SquareZeroExtCarrier B J)

lemma regOne_mem_zero :
    regOne B J ∈ (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)).rightModule.grading 0 :=
  SetLike.one_mem_graded (squareZeroExt B J).grading

/-- Helper: `(b, 0)` viewed in `(Bimodule.regular (incl B J)).rightModule.M`. -/
noncomputable abbrev regOfB (b : B.A) :
    (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)).rightModule.M :=
  (⟨b, 0⟩ : SquareZeroExtCarrier B J)

lemma tensorPure_smul_regOne (x : M.M) (b : B.A) :
    (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap
        (MulOpposite.op b • x) (regOne B J) =
      (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap
        x (regOfB B J b) := by
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => rw [smul_zero, map_zero]; rfl
  | add x₁ x₂ hx₁ hx₂ =>
    rw [smul_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hx₁, hx₂]
  | @homogeneous p x =>
    induction b using DirectSum.Decomposition.inductionOn B.grading with
    | zero =>
      have h0 : regOfB B J 0 = 0 := rfl
      rw [MulOpposite.op_zero, zero_smul, map_zero, LinearMap.zero_apply, h0, map_zero]
    | add b₁ b₂ hb₁ hb₂ =>
      have hpair : regOfB B J (b₁ + b₂) = regOfB B J b₁ + regOfB B J b₂ := by
        change (⟨b₁ + b₂, 0⟩ : SquareZeroExtCarrier B J) = ⟨b₁, 0⟩ + ⟨b₂, 0⟩; ext <;> simp
      rw [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply, hpair, map_add, hb₁, hb₂]
    | @homogeneous n a =>
      have hbal := (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).balance
        p 0 n x ⟨regOne B J, regOne_mem_zero B J⟩ a
      have hact := DifferentialGradedModule.regularBimoduleStructure_action
        (SquareZeroExt.incl B J) n 0 a ⟨regOne B J, regOne_mem_zero B J⟩
      have hmul : ((show (regularModule (squareZeroExt B J)).grading (0 + n) from
          ((DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)).leftAction.val.action n a).v
            0 (0 + n) (by omega) ⟨regOne B J, regOne_mem_zero B J⟩) :
            (squareZeroExt B J).A) = regOfB B J (a : B.A) := by
        exact hact.trans (mul_one _)
      exact hbal.trans (congrArg _ hmul)

/-- The inverse morphism `squareZeroTensor B J M ⟶ M ⊗_B (B ⋉ J)`,
`(x, y) ↦ x ⊗ (1, 0) + tensorIdealInclVal(y)`. -/
noncomputable def toTensor :
    squareZeroTensor B J M ⟶ tensorRegMod B J M where
  toFun :=
    { toFun := fun z ↦
        (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap
          z.fst (regOne B J) + tensorIdealInclVal B J M z.snd
      map_add' := fun z₁ z₂ ↦ by
        simp only [SquareZeroTensorCarrier.add_fst, SquareZeroTensorCarrier.add_snd, map_add,
          LinearMap.add_apply]
        abel
      map_smul' := fun r z ↦ by
        simp only [SquareZeroTensorCarrier.smul_fst, SquareZeroTensorCarrier.smul_snd, map_smul,
          LinearMap.smul_apply, smul_add]; rfl }
  map_smul z t := by
    letI : Module (MulOpposite (squareZeroExt B J).A) (tensorRegMod B J M).M :=
      (tensorRegMod B J M).rmodule
    letI : Module (MulOpposite (squareZeroExt B J).A)
        (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)).rightModule.M :=
      (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)).rightModule.rmodule
    change (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap
          (MulOpposite.op t.fst • z.fst) (regOne B J) +
        tensorIdealInclVal B J M ((tensorPure J M).toLinearMap z.fst t.snd +
          MulOpposite.op t.fst • z.snd) =
      MulOpposite.op t •
        ((tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap
          z.fst (regOne B J) + tensorIdealInclVal B J M z.snd)
    rw [tensorPure_smul_regOne, map_add, tensorIdealInclB_pure, tensorIdealInclB_map_smul_T, smul_add,
      ← (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).map_right]
    have hsum : regOfB B J t.fst + regOfJ B J t.snd =
        (t : (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)).rightModule.M) := by
      change (⟨t.fst, 0⟩ : SquareZeroExtCarrier B J) + ⟨0, t.snd⟩ = t; ext <;> simp
    have h1t : (MulOpposite.op t • regOne B J) =
        (t : (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)).rightModule.M) := by
      change (1 : SquareZeroExtCarrier B J) * t = t; exact one_mul t
    rw [h1t, ← add_assoc, ← map_add, hsum]
  map_grading n z hz := by
    refine add_mem ?_ ((tensorIdealInclB B J M).map_grading n z.snd hz.2)
    have h := (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).map_grading
      n 0 ⟨z.fst, hz.1⟩ ⟨regOne B J, regOne_mem_zero B J⟩
    simpa using h
  map_d := LinearMap.ext fun z ↦ by
    change (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap
          (M.d z.fst) (regOne B J) + tensorIdealInclVal B J M ((tensorObj J M).d z.snd) =
      (tensorRegMod B J M).d
        ((tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap
          z.fst (regOne B J) + tensorIdealInclVal B J M z.snd)
    have hId : tensorIdealInclVal B J M ((tensorObj J M).d z.snd) =
        (tensorRegMod B J M).d (tensorIdealInclVal B J M z.snd) :=
      LinearMap.congr_fun (tensorIdealInclB B J M).map_d z.snd
    rw [map_add, hId]
    congr 1
    induction z.fst using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
    | @homogeneous p x =>
      have h := (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).map_d
        p x (regOne B J)
      have hd1 : (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)).rightModule.d
          (regOne B J) = 0 :=
        DifferentialGradedAlgebra.d_one (squareZeroExt B J)
      rw [hd1, map_zero, smul_zero, add_zero] at h
      exact h.symm

/-- Canonical isomorphism `M ⊗_B (B ⋉ J) ≅ squareZeroTensor B J M` of right DG `(B ⋉ J)`-modules. -/
noncomputable def isoTensor :
    tensorObj (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M ≅
      squareZeroTensor B J M where
  hom := fromTensor B J M
  inv := toTensor B J M
  hom_inv_id := by
    apply tensorObj_hom_ext
    intro x t
    let t' : SquareZeroExtCarrier B J := t
    change (toTensor B J M).toFun ((fromTensor B J M).toFun
      ((tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap x t)) =
      (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap x t
    have hfp := fromTensor_pure B J M x t'
    change (fromTensor B J M).toFun
      ((tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap x t) =
      ⟨MulOpposite.op t'.fst • x, (tensorPure J M).toLinearMap x t'.snd⟩ at hfp
    rw [hfp]
    change (tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap
          (MulOpposite.op t'.fst • x) (regOne B J) +
        tensorIdealInclVal B J M ((tensorPure J M).toLinearMap x t'.snd) = _
    rw [tensorPure_smul_regOne, tensorIdealInclB_pure]
    have hsum : regOfB B J t'.fst + regOfJ B J t'.snd = t := by
      change (⟨t'.fst, 0⟩ : SquareZeroExtCarrier B J) + ⟨0, t'.snd⟩ = t'; ext <;> simp
    rw [← map_add, hsum]
  inv_hom_id := by
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro z
    change (fromTensor B J M).toFun ((toTensor B J M).toFun z) = z
    change (fromTensor B J M).toFun
      ((tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap
          z.fst (regOne B J) + tensorIdealInclVal B J M z.snd) = z
    have hfp1 : (fromTensor B J M).toFun
        ((tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap
          z.fst (regOne B J)) = ⟨z.fst, 0⟩ := by
      have h := fromTensor_pure B J M z.fst (1 : SquareZeroExtCarrier B J)
      change (fromTensor B J M).toFun
        ((tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap
          z.fst (regOne B J)) = ⟨MulOpposite.op (1 : B.A) • z.fst, (tensorPure J M).toLinearMap z.fst 0⟩ at h
      rw [h]; ext <;> simp
    rw [map_add, hfp1]
    have h2 : (fromTensor B J M).toFun (tensorIdealInclVal B J M z.snd) = ⟨0, z.snd⟩ := by
      let f₁ : (tensorObj J M).M →ₗ[R] SquareZeroTensorCarrier B J M :=
        (fromTensor B J M).toFun.comp (tensorIdealInclVal B J M)
      let f₂ : (tensorObj J M).M →ₗ[R] SquareZeroTensorCarrier B J M :=
        (idealIncl B J M).toFun
      have heq : f₁ = f₂ := tensorObj_linearMap_ext J M f₁ f₂ fun x j ↦ by
        change (fromTensor B J M).toFun (tensorIdealInclVal B J M
          ((tensorPure J M).toLinearMap x j)) = ⟨0, (tensorPure J M).toLinearMap x j⟩
        rw [tensorIdealInclB_pure]
        have h := fromTensor_pure B J M x (⟨0, j⟩ : SquareZeroExtCarrier B J)
        change (fromTensor B J M).toFun
          ((tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap
            x (regOfJ B J j)) = ⟨MulOpposite.op (0 : B.A) • x, (tensorPure J M).toLinearMap x j⟩ at h
        rw [h]; ext <;> simp
      exact LinearMap.congr_fun heq z.snd
    rw [h2]
    ext <;> simp

/-- The distinguished triangle `inflate (M ⊗_B J) ⟶ squareZeroTensor B J M ⟶ inflate M ⟶ +1`
in `derivedCategory' (squareZeroExt B J)`. -/
lemma isDistinguished :
    Triangle.mk
      ((toDerivedCategory' (squareZeroExt B J)).map (idealIncl B J M))
      ((toDerivedCategory' (squareZeroExt B J)).map (proj B J M))
      (shortExactδ' (shortExact B J M)) ∈
      distTriang (derivedCategory' (squareZeroExt B J)) := by
  obtain ⟨δStr, hδ⟩ := exists_deltaFunctorStructure_δ_eq_neg (A := squareZeroExt B J)
  have h1 := δStr.distinguished (shortExact B J M)
  obtain ⟨_, _, _, _, hEq⟩ := hδ (shortExact B J M)
  have hEq' : δStr.δ (shortExact B J M) = shortExactδ' (shortExact B J M) := by
    rw [hEq]; rfl
  simpa [hEq'] using h1

end SquareZeroTensor

end SquareZeroTensor

/-! ### Degree-Gap Vanishing `Ext¹_Γ(ofDG (inflate P), Z) = 0` -/

section DegreeGap

variable {k : Type u} [Field k] {B : DifferentialGradedAlgebra.{u, u} k}
  {J : DifferentialGraded.Bimodule B B} {d : ℕ}

/-- A right DG `B`-module `P` is graded-split projective if every surjective morphism of DG
`B`-modules onto `P` admits a degree-preserving right `B`-linear section (not necessarily a
chain map). -/
def GradedSplitProjective (P : DifferentialGradedModule.{u, u, u} B) : Prop :=
  ∀ (E : DifferentialGradedModule.{u, u, u} B) (π : E ⟶ P),
    Function.Surjective π.toFun →
    ∃ σ : P.M →ₗ[MulOpposite B.A] E.M,
      (∀ n : ℤ, ∀ x ∈ P.grading n, σ x ∈ E.grading n) ∧
      (∀ x : P.M, π.toFun (σ x) = x)

/-- Every element of `Ext¹(M, Z)` in `ModuleCat R` is the `extClass` of a short exact sequence
`0 → Z → E → M → 0` (constructed as the pushout of the canonical free presentation `syzSES M`). -/
private lemma exists_shortExact_extClass_eq {Γ : Type u} [Ring Γ]
    (M Z : ModuleCat.{u} Γ) (α : Ext.{u} M Z 1) :
    ∃ (E : ModuleCat.{u} Γ) (f : Z ⟶ E) (g : E ⟶ M) (hfg : f ≫ g = 0)
      (hS : (ShortComplex.mk f g hfg).ShortExact), hS.extClass = α := by
  let P := ModuleCat.of Γ (M →₀ Γ)
  let π : P ⟶ M := ModuleCat.ofHom (Finsupp.linearCombination Γ (id : M → M))
  have hπ_surj : Function.Surjective π := fun m ↦
    ⟨Finsupp.single m 1, by
      change (Finsupp.linearCombination Γ (id : M → M)) (Finsupp.single m 1) = m
      simp⟩
  have hP_proj : Projective P := ModuleCat.projective_of_free (Finsupp.basisSingleOne)
  let K := ModuleCat.of Γ (LinearMap.ker π.hom)
  let ι : K ⟶ P := ModuleCat.ofHom (LinearMap.ker π.hom).subtype
  have hS0 : (ShortComplex.mk ι π (by ext ⟨x, hx⟩; exact hx)).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_
      ((ModuleCat.mono_iff_injective ι).mpr Subtype.val_injective)
      ((ModuleCat.epi_iff_surjective π).mpr hπ_surj)
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx; exact ⟨⟨x, hx⟩, rfl⟩
  have hαP : (Ext.mk₀ π).comp α (zero_add 1) = 0 := Ext.eq_zero_of_projective _
  obtain ⟨γ, hγ⟩ := Ext.contravariant_sequence_exact₃ hS0 Z α hαP (add_comm 1 0)
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective K Z).2 γ
  -- Pushout of `K ⟶ P` along `φ : K ⟶ Z`: `E = (Z × P) / { (-φ k, ι k) | k ∈ K }`.
  let relMap : K →ₗ[Γ] (Z × P) :=
    { toFun := fun k ↦ (-(φ.hom k), ι.hom k)
      map_add' := fun x y ↦ Prod.ext (by
        change -(φ.hom (x + y)) = -(φ.hom x) + -(φ.hom y)
        rw [map_add, neg_add_rev]; abel) (map_add ι.hom x y)
      map_smul' := fun r x ↦ Prod.ext (by
        change -(φ.hom (r • x)) = r • (-(φ.hom x))
        rw [map_smul, smul_neg]) (map_smul ι.hom r x) }
  let Rsub : Submodule Γ (Z × P) := LinearMap.range relMap
  let E := ModuleCat.of Γ ((Z × P) ⧸ Rsub)
  let f : Z ⟶ E := ModuleCat.ofHom (Rsub.mkQ.comp (LinearMap.inl Γ Z P))
  let g_raw : (Z × P) →ₗ[Γ] M := π.hom.comp (LinearMap.snd Γ Z P)
  have hg_ker : Rsub ≤ LinearMap.ker g_raw := by
    rintro _ ⟨k, rfl⟩
    change π (ι k) = 0
    exact k.property
  let g : E ⟶ M := ModuleCat.ofHom (Rsub.liftQ g_raw hg_ker)
  have hfg : f ≫ g = 0 := by ext z; rfl
  let S := ShortComplex.mk f g hfg
  have hS : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.moduleCat_exact_iff]
      intro e he
      obtain ⟨⟨z, p⟩, rfl⟩ := Submodule.Quotient.mk_surjective Rsub e
      have hp0 : π p = 0 := he
      let k : K := ⟨p, hp0⟩
      refine ⟨z + φ k, ?_⟩
      change Submodule.Quotient.mk (z + φ k, (0 : P)) = Submodule.Quotient.mk (z, p)
      rw [Submodule.Quotient.eq]
      refine ⟨-k, Prod.ext ?_ ?_⟩
      · change -(φ.hom (-k)) = (z + φ k) - z; simp
      · change ι.hom (-k) = (0 : P) - p; rw [map_neg, zero_sub]; rfl
    · rw [ModuleCat.mono_iff_injective]
      intro z₁ z₂ hz
      change Submodule.Quotient.mk (z₁, (0 : P)) = Submodule.Quotient.mk (z₂, (0 : P)) at hz
      rw [Submodule.Quotient.eq] at hz
      rcases hz with ⟨k, hk⟩
      have hk2 : ι.hom k = 0 := by
        have := congrArg Prod.snd hk
        simpa [relMap] using this
      have hk0 : k = 0 := Subtype.ext hk2
      have hk1 := congrArg Prod.fst hk
      simp [relMap, hk0] at hk1
      exact sub_eq_zero.mp hk1.symm
    · rw [ModuleCat.epi_iff_surjective]
      intro m
      obtain ⟨p, hp⟩ := hπ_surj m
      exact ⟨Submodule.Quotient.mk (0, p), hp⟩
  let τ₂ : P ⟶ E := ModuleCat.ofHom (Rsub.mkQ.comp (LinearMap.inr Γ Z P))
  let ψ : ShortComplex.mk ι π (by ext ⟨x, hx⟩; exact hx) ⟶ S :=
    { τ₁ := φ
      τ₂ := τ₂
      τ₃ := 𝟙 M
      comm₁₂ := by
        ext k
        change Submodule.Quotient.mk (φ k, (0 : P)) = Submodule.Quotient.mk ((0 : Z), ι k)
        rw [Submodule.Quotient.eq]
        refine ⟨-k, Prod.ext ?_ ?_⟩
        · change -(φ.hom (-k)) = φ k - (0 : Z); simp
        · change ι.hom (-k) = (0 : P) - ι k; simp
      comm₂₃ := by ext p; rfl }
  have hnat := ShortComplex.ShortExact.extClass_naturality hS0 hS ψ
  refine ⟨E, f, g, hfg, hS, ?_⟩
  rw [← hγ]
  simpa [ψ, Ext.mk₀_id_comp] using hnat.symm

/-- **Claim 115 §2 (Degree-Gap Vanishing).**
Let `T := B ⋉ J` be supported in `[-d, 0]`, with `J` supported in `≤ supJ` and `P` supported in
`[-d, supP]` where `supJ + supP < -d`. If `P` is graded-split projective and left orthogonal to
acyclic DG `B`-modules, then `Ext¹_Γ(ofDG (inflate P), Z) = 0` for every acyclic `Γ`-module `Z`,
where `Γ := LineAlg T d`. -/
theorem ext_one_acyclic_of_degreeGap
    [IsSupportedIn B d]
    [IsSupportedIn (squareZeroExt B J) d]
    (supJ supP : ℤ)
    (hgap : supJ + supP < -(d : ℤ))
    (hJ_top : ∀ n : ℤ, supJ < n → J.rightModule.grading n = ⊥)
    (P : DifferentialGradedModule.{u, u, u} B)
    [LineAlg.IsSupportedInMod (SquareZeroExt.inflate B J P) d]
    (hP_top : ∀ n : ℤ, supP < n → P.grading n = ⊥)
    (hP_gsp : GradedSplitProjective P)
    (hP_orth : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj P))
    (Z : ModuleCat.{u} (LineAlg (squareZeroExt B J) d))
    (hZac : LineAlg.IsAcyclicMod (T := squareZeroExt B J) (d := d) Z) :
    Subsingleton (Ext.{u}
      (LineAlg.ofDG (T := squareZeroExt B J) (d := d) (SquareZeroExt.inflate B J P))
      Z 1) := by
  set T := squareZeroExt B J
  set M := LineAlg.ofDG (T := T) (d := d) (SquareZeroExt.inflate B J P)
  -- Reduce `Subsingleton (Ext M Z 1)` to showing every short exact sequence `0 → Z → E → M → 0` splits.
  have hzero : ∀ α : Ext.{u} M Z 1, α = 0 := by
    intro α
    obtain ⟨E, f, g, hfg, hS, hSα⟩ := exists_shortExact_extClass_eq M Z α
    let S := ShortComplex.mk f g hfg
    rw [← hSα]
    -- Show `S` splits by constructing a section `M ⟶ S.X₂` of `S.g`.
    have hsplit : ∃ s : M ⟶ S.X₂, s ≫ S.g = 𝟙 M := by
      -- Apply `toDGFunctor` to `S`, and identify `toDG M ≅ inflate P`.
      let eM : LineAlg.toDG (T := T) (d := d) M ≅ SquareZeroExt.inflate B J P :=
        LineAlg.toDGOfDGIso (T := T) (d := d) (SquareZeroExt.inflate B J P)
      let ι_T : LineAlg.toDG (T := T) (d := d) Z ⟶ LineAlg.toDG (T := T) (d := d) S.X₂ :=
        (LineAlg.toDGFunctor (T := T) (d := d)).map S.f
      let π_T : LineAlg.toDG (T := T) (d := d) S.X₂ ⟶ SquareZeroExt.inflate B J P :=
        (LineAlg.toDGFunctor (T := T) (d := d)).map S.g ≫ eM.hom
      have hι_inj : Function.Injective ι_T.toFun := fun x y hxy ↦
        LineAlg.ToDG.ext ((ModuleCat.mono_iff_injective S.f).mp hS.mono_f
          (congrArg LineAlg.ToDG.val hxy))
      have hπ_surj : Function.Surjective π_T.toFun := by
        intro p
        obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g (eM.inv.toFun p).val
        refine ⟨⟨y⟩, ?_⟩
        change eM.hom.toFun ⟨S.g y⟩ = p
        rw [hy]
        exact congrArg (fun φ : SquareZeroExt.inflate B J P ⟶ SquareZeroExt.inflate B J P ↦
          φ.toFun p) eM.inv_hom_id
      have hex_T : ∀ y : (LineAlg.toDG (T := T) (d := d) S.X₂).M,
          π_T.toFun y = 0 → ∃ z : (LineAlg.toDG (T := T) (d := d) Z).M, ι_T.toFun z = y := by
        intro y hy
        have hgy : S.g y.val = 0 := by
          have h1 : eM.inv.toFun (eM.hom.toFun ⟨S.g y.val⟩) = 0 := by
            change eM.inv.toFun (π_T.toFun y) = 0; rw [hy, map_zero]
          have h2 : (⟨S.g y.val⟩ : (LineAlg.toDG (T := T) (d := d) M).M) = 0 := by
            have := congrArg (fun φ : LineAlg.toDG (T := T) (d := d) M ⟶ _ ↦
              φ.toFun ⟨S.g y.val⟩) eM.hom_inv_id
            exact this.symm.trans h1
          exact congrArg LineAlg.ToDG.val h2
        obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff S).mp hS.exact y.val hgy
        exact ⟨⟨z⟩, LineAlg.ToDG.ext hz⟩
      -- Restrict along `incl : B → T`.
      let E_B : DifferentialGradedModule.{u, u, u} B :=
        restrictScalars (SquareZeroExt.incl B J) (LineAlg.toDG (T := T) (d := d) S.X₂)
      let Z_B : DifferentialGradedModule.{u, u, u} B :=
        restrictScalars (SquareZeroExt.incl B J) (LineAlg.toDG (T := T) (d := d) Z)
      let ι_B : Z_B ⟶ E_B := (restrictScalarsFunctor (SquareZeroExt.incl B J)).map ι_T
      let π_B : E_B ⟶ P :=
        (restrictScalarsFunctor (SquareZeroExt.incl B J)).map π_T ≫
          (SquareZeroExt.restrictInflateIso B J P).hom
      -- Choose a degree-0 graded right `B`-linear section `σ` of `π_B`.
      obtain ⟨σ, hσ_grad, hσ_sec⟩ := hP_gsp E_B π_B hπ_surj
      -- Its differential error `d_E(σ x) - σ(d_P x)` lands in `ker π_B = im ι_B`.
      have herr_ker : ∀ x : P.M, π_T.toFun (E_B.d (σ x) - σ (P.d x)) = 0 := by
        intro x
        change π_B.toFun (E_B.d (σ x) - σ (P.d x)) = 0
        have hπd : π_B.toFun (E_B.d (σ x)) = P.d (π_B.toFun (σ x)) :=
          LinearMap.congr_fun π_B.map_d (σ x)
        rw [map_sub, hπd, hσ_sec, hσ_sec, sub_self]
      -- Define `η : P ⟶ shift Z_B 1` such that `ι_T (η x) = d_E (σ x) - σ (d_P x)`.
      choose η_fun hη_eq using fun x : P.M ↦ hex_T _ (herr_ker x)
      let η_Z : P.M → Z_B.M := fun x ↦ η_fun x
      have hη_add : ∀ x y : P.M, η_Z (x + y) = η_Z x + η_Z y := fun x y ↦
        hι_inj (by
          change ι_T.toFun (η_fun (x + y)) = ι_T.toFun (η_fun x + η_fun y)
          rw [map_add, hη_eq, hη_eq, hη_eq, map_add, map_add, map_add, map_add]; abel)
      have hη_smulR : ∀ (r : k) (x : P.M), η_Z (r • x) = r • η_Z x := fun r x ↦
        hι_inj (by
          change ι_T.toFun (η_fun (r • x)) = ι_T.toFun (r • η_fun x)
          have hσr : ∀ y : P.M, σ (r • y) = r • σ y := fun y ↦ (σ.restrictScalars k).map_smul r y
          rw [map_smul, hη_eq, hη_eq, hσr, map_smul, map_smul, hσr, smul_sub])
      have hη_smulB : ∀ (x : P.M) (b : B.A),
          η_Z (MulOpposite.op b • x) = MulOpposite.op b • η_Z x := by
        intro x b
        have hη0 : η_Z 0 = 0 := hι_inj (by
          change ι_T.toFun (η_fun 0) = ι_T.toFun 0
          rw [hη_eq, map_zero, map_zero, map_zero, map_zero, sub_self, map_zero])
        induction x using DirectSum.Decomposition.inductionOn P.grading with
        | zero => rw [smul_zero, hη0, smul_zero]
        | add x₁ x₂ h₁ h₂ => rw [smul_add, hη_add, h₁, h₂, hη_add, smul_add]
        | @homogeneous p x =>
          induction b using DirectSum.Decomposition.inductionOn B.grading with
          | zero => rw [MulOpposite.op_zero, zero_smul, zero_smul, hη0]
          | add b₁ b₂ h₁ h₂ => rw [MulOpposite.op_add, add_smul, hη_add, h₁, h₂, add_smul]
          | @homogeneous q b =>
            apply hι_inj
            have hιb : ι_B.toFun (MulOpposite.op b.1 • η_Z x.1) =
                MulOpposite.op b.1 • ι_B.toFun (η_Z x.1) :=
              ι_B.map_smul (η_Z x.1) b.1
            have hηx : ι_B.toFun (η_Z x.1) = E_B.d (σ x.1) - σ (P.d x.1) := hη_eq x.1
            have hηbx : ι_B.toFun (η_Z (MulOpposite.op b.1 • x.1)) =
                E_B.d (σ (MulOpposite.op b.1 • x.1)) - σ (P.d (MulOpposite.op b.1 • x.1)) :=
              hη_eq (MulOpposite.op b.1 • x.1)
            change ι_B.toFun (η_Z (MulOpposite.op b.1 • x.1)) =
              ι_B.toFun (MulOpposite.op b.1 • η_Z x.1)
            rw [hιb, hηbx, hηx]
            have hσb : σ (MulOpposite.op b.1 • x.1) = MulOpposite.op b.1 • σ x.1 :=
              σ.map_smul (MulOpposite.op b.1) x.1
            have hσdx : σ (P.d (MulOpposite.op b.1 • x.1)) =
                MulOpposite.op b.1 • σ (P.d x.1) +
                  (p.negOnePow : ℤ) • (MulOpposite.op (B.d b.1) • σ x.1) := by
              rw [P.leibniz p q x.1 b.1 x.2 b.2, map_add, map_zsmul,
                σ.map_smul (MulOpposite.op b.1), σ.map_smul (MulOpposite.op (B.d b.1))]
            have hdσx : E_B.d (MulOpposite.op b.1 • σ x.1) =
                MulOpposite.op b.1 • E_B.d (σ x.1) +
                  (p.negOnePow : ℤ) • (MulOpposite.op (B.d b.1) • σ x.1) :=
              E_B.leibniz p q (σ x.1) b.1 (hσ_grad p x.1 x.2) b.2
            rw [hσb, hdσx, hσdx, smul_sub]
            abel
      have hη_grad : ∀ (n : ℤ) (x : P.M), x ∈ P.grading n → η_Z x ∈ (shift Z_B 1).grading n := by
        intro n x hx
        change η_fun x ∈ (LineAlg.toDG (T := T) (d := d) Z).grading (n + 1)
        have hmemE : ι_T.toFun (η_fun x) ∈ (LineAlg.toDG (T := T) (d := d) S.X₂).grading (n + 1) := by
          rw [hη_eq]
          exact sub_mem (E_B.d_mem n (σ x) (hσ_grad n x hx)) (hσ_grad (n + 1) (P.d x) (P.d_mem n x hx))
        change η_fun x ∈ LineAlg.ToDG.grading (T := T) (d := d) (M := Z) (n + 1)
        change ι_T.toFun (η_fun x) ∈ LineAlg.ToDG.grading (T := T) (d := d) (M := S.X₂) (n + 1) at hmemE
        dsimp only [LineAlg.ToDG.grading] at hmemE ⊢
        split_ifs with hcond
        · rw [dif_pos hcond] at hmemE
          have hmemE' : LineAlg.idem (T := T) (d := d) ⟨(-(n + 1)).toNat, by omega⟩ •
              (ι_T.toFun (η_fun x)).val = (ι_T.toFun (η_fun x)).val :=
            congrArg LineAlg.ToDG.val hmemE
          apply hι_inj
          change (⟨S.f (LineAlg.idem ⟨(-(n + 1)).toNat, _⟩ • (η_fun x).val)⟩ :
            LineAlg.ToDG T d S.X₂) = ⟨S.f (η_fun x).val⟩
          rw [map_smul]
          exact LineAlg.ToDG.ext hmemE'
        · rw [dif_neg hcond] at hmemE
          rw [Submodule.mem_bot] at hmemE
          apply hι_inj
          rw [map_zero]
          exact hmemE
      let η : P ⟶ shift Z_B 1 :=
        { toFun :=
            { toFun := η_Z
              map_add' := hη_add
              map_smul' := hη_smulR }
          map_smul := fun x b ↦ hη_smulB x b
          map_grading := hη_grad
          map_d := LinearMap.ext fun x ↦ by
            apply hι_inj
            change ι_T.toFun (η_fun (P.d x)) = ι_T.toFun (((1 : ℤ).negOnePow : ℤ) • Z_B.d (η_fun x))
            have hneg : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
            have hιd : ι_T.toFun (Z_B.d (η_fun x)) = E_B.d (ι_T.toFun (η_fun x)) :=
              LinearMap.congr_fun ι_T.map_d (η_fun x)
            have hEd : E_B.d (E_B.d (σ x)) = 0 := LinearMap.congr_fun E_B.d_comp_d (σ x)
            have hPd : P.d (P.d x) = 0 := LinearMap.congr_fun P.d_comp_d x
            rw [hneg, neg_one_zsmul, map_neg, hιd, hη_eq, hη_eq, map_sub, hEd, hPd,
              map_zero, sub_zero, zero_sub, neg_neg] }
      -- `shift Z_B 1` is acyclic in `K(B)`, so `η` is null-homotopic by `hP_orth`!
      have hZ_acyc : acyclic' B ((toHomotopyCategory B).obj (shift Z_B 1)) := by
        intro n
        change (shift Z_B 1).toCochainComplex.ExactAt n
        rw [(shift Z_B 1).toCochainComplex.exactAt_iff' (n - 1) n (n + 1) (by simp) (by simp),
          ShortComplex.moduleCat_exact_iff]
        rintro ⟨z, hz⟩ hdz
        have hdz0 : (LineAlg.toDG (T := T) (d := d) Z).d z = 0 := by
          have hval := congrArg Subtype.val hdz
          change (((shift Z_B 1).toCochainComplex.d n (n + 1)) ⟨z, hz⟩).val = 0 at hval
          rw [DifferentialGradedModule.toCochainComplex_d (shift Z_B 1) n] at hval
          have hneg : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
          change (((1 : ℤ).negOnePow : ℤ) • Z_B.d z) = 0 at hval
          rw [hneg, neg_one_zsmul, neg_eq_zero] at hval
          exact hval
        obtain ⟨w, hw, hdw⟩ := hZac (n + 1) z hz hdz0
        have hw' : (-w : (shift Z_B 1).M) ∈ (shift Z_B 1).grading (n - 1) := by
          change -w ∈ (LineAlg.toDG (T := T) (d := d) Z).grading (n - 1 + 1)
          have heq : n - 1 + 1 = n + 1 - 1 := by omega
          rw [heq]; exact neg_mem hw
        refine ⟨⟨-w, hw'⟩, ?_⟩
        apply Subtype.ext
        change (((shift Z_B 1).toCochainComplex.d (n - 1) n) ⟨-w, hw'⟩).val = z
        have hd_eq : (((shift Z_B 1).toCochainComplex.d (n - 1) n) ⟨-w, hw'⟩).val =
            (shift Z_B 1).d (-w) := by
          have hprev : n - 1 + 1 = n := by omega
          have hgen : ∀ (m : ℤ) (y : (shift Z_B 1).grading m),
              (((shift Z_B 1).toCochainComplex.d m (m + 1)) y).val = (shift Z_B 1).d y.1 := by
            intro m y
            rw [DifferentialGradedModule.toCochainComplex_d (shift Z_B 1) m]
            rfl
          revert hw'
          generalize n - 1 = m at hprev ⊢
          subst hprev
          intro hw'
          exact hgen m ⟨-w, hw'⟩
        rw [hd_eq]
        have hneg : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
        change (((1 : ℤ).negOnePow : ℤ) • Z_B.d (-w)) = z
        rw [hneg, neg_one_zsmul, map_neg, neg_neg]
        exact hdw
      have hη_zeroK : (toHomotopyCategory B).map η = 0 := hP_orth ((toHomotopyCategory B).map η) hZ_acyc
      -- Extract the homotopy `h : Homotopy η 0`.
      have hhom : Homotopic η (0 : P ⟶ shift Z_B 1) :=
        (CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel B) η 0).1
          (by simpa only [Functor.map_zero] using hη_zeroK)
      obtain ⟨h⟩ := hhom
      -- Define the corrected section `σ' x := σ x + ι_T (h.toLinearMap x)` in `(toDG S.X₂).M`.
      let σ_E : P.M →ₗ[k] (LineAlg.toDG (T := T) (d := d) S.X₂).M :=
        { toFun := fun x ↦ (σ x : (LineAlg.toDG (T := T) (d := d) S.X₂).M)
          map_add' := fun x y ↦ map_add σ x y
          map_smul' := fun r x ↦ (σ.restrictScalars k).map_smul r x }
      let h_Z : P.M →ₗ[k] (LineAlg.toDG (T := T) (d := d) Z).M :=
        { toFun := fun x ↦ (h.toLinearMap x : (LineAlg.toDG (T := T) (d := d) Z).M)
          map_add' := fun x y ↦ map_add h.toLinearMap x y
          map_smul' := fun r x ↦ (h.toLinearMap.restrictScalars k).map_smul r x }
      let σ'_fun : P.M →ₗ[k] (LineAlg.toDG (T := T) (d := d) S.X₂).M :=
        σ_E + ι_T.toFun.comp h_Z
      have hσ'_sec : ∀ x : P.M, π_T.toFun (σ'_fun x) = x := by
        intro x
        change π_T.toFun (σ_E x + ι_T.toFun (h_Z x)) = x
        have hcomp : π_T.toFun (ι_T.toFun (h_Z x)) = 0 := by
          have : ι_T ≫ π_T = 0 := by
            dsimp only [ι_T, π_T]
            rw [← Category.assoc, ← (LineAlg.toDGFunctor (T := T) (d := d)).map_comp,
              S.zero, (LineAlg.toDGFunctor (T := T) (d := d)).map_zero, Limits.zero_comp]
          exact congrArg (fun φ : LineAlg.toDG (T := T) (d := d) Z ⟶ _ ↦ φ.toFun (h_Z x)) this
        rw [map_add, hcomp, add_zero]
        exact hσ_sec x
      have hσ'_grad : ∀ (n : ℤ) (x : P.M), x ∈ P.grading n →
          σ'_fun x ∈ (LineAlg.toDG (T := T) (d := d) S.X₂).grading n := by
        intro n x hx
        have h1 : σ_E x ∈ (LineAlg.toDG (T := T) (d := d) S.X₂).grading n := hσ_grad n x hx
        have h2 : ι_T.toFun (h_Z x) ∈ (LineAlg.toDG (T := T) (d := d) S.X₂).grading n := by
          have hh := h.map_grading n x hx
          change h_Z x ∈ (LineAlg.toDG (T := T) (d := d) Z).grading (n - 1 + 1) at hh
          rw [sub_add_cancel] at hh
          exact ι_T.map_grading n _ hh
        exact add_mem h1 h2
      have hσ'_d : ∀ x : P.M,
          (LineAlg.toDG (T := T) (d := d) S.X₂).d (σ'_fun x) = σ'_fun (P.d x) := by
        intro x
        have heq := h.homotopy_eq x
        have hneg : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
        change η_fun x - 0 = ((1 : ℤ).negOnePow : ℤ) • (LineAlg.toDG (T := T) (d := d) Z).d (h_Z x) +
          h_Z (P.d x) at heq
        rw [sub_zero, hneg, neg_one_zsmul] at heq
        have hZdh : (LineAlg.toDG (T := T) (d := d) Z).d (h_Z x) = h_Z (P.d x) - η_fun x := by
          have h1 : -(LineAlg.toDG (T := T) (d := d) Z).d (h_Z x) = η_fun x - h_Z (P.d x) := by
            rw [heq]; abel
          calc (LineAlg.toDG (T := T) (d := d) Z).d (h_Z x)
              = -(-(LineAlg.toDG (T := T) (d := d) Z).d (h_Z x)) := (neg_neg _).symm
            _ = -(η_fun x - h_Z (P.d x)) := by rw [h1]
            _ = h_Z (P.d x) - η_fun x := by abel
        change (LineAlg.toDG (T := T) (d := d) S.X₂).d (σ_E x + ι_T.toFun (h_Z x)) =
          σ_E (P.d x) + ι_T.toFun (h_Z (P.d x))
        have hιd : ι_T.toFun ((LineAlg.toDG (T := T) (d := d) Z).d (h_Z x)) =
            (LineAlg.toDG (T := T) (d := d) S.X₂).d (ι_T.toFun (h_Z x)) :=
          LinearMap.congr_fun ι_T.map_d (h_Z x)
        have hηT : ι_T.toFun (η_fun x) =
            (LineAlg.toDG (T := T) (d := d) S.X₂).d (σ_E x) - σ_E (P.d x) := hη_eq x
        rw [map_add, ← hιd, hZdh, map_sub, hηT]
        abel
      -- Check right `T`-linearity of `σ'_fun` using the degree gap `supJ + supP < -d`!
      letI : Module (MulOpposite (squareZeroExt B J).A) (LineAlg.toDG (T := T) (d := d) S.X₂).M :=
        (LineAlg.toDG (T := T) (d := d) S.X₂).rmodule
      letI : Module (MulOpposite (squareZeroExt B J).A) (LineAlg.toDG (T := T) (d := d) Z).M :=
        (LineAlg.toDG (T := T) (d := d) Z).rmodule
      have hσ'_smulT : ∀ (x : P.M) (t : (squareZeroExt B J).A),
          σ'_fun (MulOpposite.op t.fst • x) = MulOpposite.op t • σ'_fun x := by
        intro x t
        -- First note `σ'_fun` is right `B`-linear (i.e. for `t = ⟨b, 0⟩`):
        have hB : ∀ (b : B.A),
            σ'_fun (MulOpposite.op b • x) =
              MulOpposite.op (⟨b, 0⟩ : (squareZeroExt B J).A) • σ'_fun x := by
          intro b
          change σ_E (MulOpposite.op b • x) + ι_T.toFun (h_Z (MulOpposite.op b • x)) =
            MulOpposite.op (⟨b, 0⟩ : (squareZeroExt B J).A) • (σ_E x + ι_T.toFun (h_Z x))
          have h1 : σ_E (MulOpposite.op b • x) =
              MulOpposite.op (⟨b, 0⟩ : (squareZeroExt B J).A) • σ_E x :=
            σ.map_smul (MulOpposite.op b) x
          have h2 : h_Z (MulOpposite.op b • x) =
              MulOpposite.op (⟨b, 0⟩ : (squareZeroExt B J).A) • h_Z x :=
            h.toLinearMap.map_smul (MulOpposite.op b) x
          rw [h1, h2, ι_T.map_smul (h_Z x) (⟨b, 0⟩ : (squareZeroExt B J).A), smul_add]
        -- Second, show `MulOpposite.op ⟨0, j⟩ • σ'_fun y = 0` by the degree gap!
        have hJ_kill : ∀ (y : P.M) (j : J.rightModule.M),
            MulOpposite.op (⟨0, j⟩ : (squareZeroExt B J).A) • σ'_fun y = 0 := by
          intro y j
          induction y using DirectSum.Decomposition.inductionOn P.grading with
          | zero => rw [map_zero, smul_zero]
          | add x₁ x₂ h₁ h₂ => rw [map_add, smul_add, h₁, h₂, add_zero]
          | @homogeneous m xm =>
            induction j using DirectSum.Decomposition.inductionOn J.rightModule.grading with
            | zero =>
              have h0 : (⟨0, 0⟩ : (squareZeroExt B J).A) = 0 := rfl
              rw [h0, MulOpposite.op_zero, zero_smul]
            | add j₁ j₂ h₁ h₂ =>
              have ha : (⟨0, j₁ + j₂⟩ : (squareZeroExt B J).A) = ⟨0, j₁⟩ + ⟨0, j₂⟩ := by
                ext <;> simp
              rw [ha, MulOpposite.op_add, add_smul, h₁, h₂, add_zero]
            | @homogeneous n jn =>
              by_cases hm : supP < m
              · have hx0 : xm.1 = 0 :=
                  (Submodule.mem_bot k).mp ((hP_top m hm) ▸ xm.2)
                rw [hx0, map_zero, smul_zero]
              · by_cases hn : supJ < n
                · have hj0 : jn.1 = 0 :=
                    (Submodule.mem_bot k).mp ((hJ_top n hn) ▸ jn.2)
                  rw [hj0]
                  have h0 : (⟨0, 0⟩ : (squareZeroExt B J).A) = 0 := rfl
                  rw [h0, MulOpposite.op_zero, zero_smul]
                · have hdeg : m + n < -(d : ℤ) := by omega
                  have hmem : MulOpposite.op (⟨0, jn.1⟩ : (squareZeroExt B J).A) •
                      σ'_fun xm.1 ∈ (LineAlg.toDG (T := T) (d := d) S.X₂).grading (m + n) :=
                    (LineAlg.toDG (T := T) (d := d) S.X₂).smul_mem m n (σ'_fun xm.1)
                      (⟨0, jn.1⟩ : (squareZeroExt B J).A) (hσ'_grad m xm.1 xm.2) ⟨zero_mem _, jn.2⟩
                  change _ ∈ LineAlg.ToDG.grading (T := T) (d := d) (M := S.X₂) (m + n) at hmem
                  dsimp only [LineAlg.ToDG.grading] at hmem
                  have hnot : ¬ (-(d : ℤ) ≤ m + n ∧ m + n ≤ 0) := by omega
                  rw [dif_neg hnot] at hmem
                  exact hmem
        have ht : (t : SquareZeroExtCarrier B J) = ⟨t.fst, 0⟩ + ⟨0, t.snd⟩ := by ext <;> simp
        conv_rhs => rw [ht]
        rw [MulOpposite.op_add, add_smul, hJ_kill x t.snd, add_zero]
        exact hB t.fst
      -- Assemble `σ'_T : SquareZeroExt.inflate B J P ⟶ toDG S.X₂` and pull back to `M ⟶ S.X₂`.
      let σ'_T : SquareZeroExt.inflate B J P ⟶ LineAlg.toDG (T := T) (d := d) S.X₂ :=
        { toFun := σ'_fun
          map_smul := fun x t ↦ hσ'_smulT x t
          map_grading := hσ'_grad
          map_d := LinearMap.ext fun x ↦ (hσ'_d x).symm }
      -- Convert `eM.hom ≫ σ'_T : toDG M ⟶ toDG S.X₂` to a `Γ`-module map `s : M ⟶ S.X₂`.
      let f_T : LineAlg.toDG (T := T) (d := d) M ⟶ LineAlg.toDG (T := T) (d := d) S.X₂ :=
        eM.hom ≫ σ'_T
      have h_fT_smul : ∀ (a : LineAlg T d) (m : M),
          (f_T.toFun ⟨a • m⟩).val = a • (f_T.toFun ⟨m⟩).val := by
        intro a m
        let idm : Fin (d + 1) → LineAlg T d := LineAlg.idem (T := T) (d := d)
        have h_idem : ∀ (j : Fin (d + 1)) (x : M),
            (f_T.toFun ⟨idm j • x⟩).val = idm j • (f_T.toFun ⟨x⟩).val := by
          intro j x
          have hmem : (⟨idm j • x⟩ : LineAlg.ToDG T d M) ∈
              (LineAlg.toDG (T := T) (d := d) M).grading (-(j.val : ℤ)) := by
            change _ ∈ LineAlg.ToDG.grading (T := T) (d := d) (M := M) (-(j.val : ℤ))
            have hcond : -(d : ℤ) ≤ -(j.val : ℤ) ∧ -(j.val : ℤ) ≤ 0 := by omega
            rw [LineAlg.ToDG.grading, dif_pos hcond]
            change idm ⟨(- -(j.val : ℤ)).toNat, by omega⟩ • (⟨idm j • x⟩ : LineAlg.ToDG T d M) = ⟨idm j • x⟩
            apply LineAlg.ToDG.ext
            change idm ⟨(- -(j.val : ℤ)).toNat, by omega⟩ • (idm j • x) = idm j • x
            have hjeq : (⟨(- -(j.val : ℤ)).toNat, by omega⟩ : Fin (d + 1)) = j := by
              ext; simp
            rw [hjeq, ← mul_smul]
            simp only [idm, LineAlg.idem_mul_idem, ↓reduceIte]
          have him : f_T.toFun ⟨idm j • x⟩ ∈
              (LineAlg.toDG (T := T) (d := d) S.X₂).grading (-(j.val : ℤ)) :=
            f_T.map_grading _ _ hmem
          have hidem_img : idm j • (f_T.toFun ⟨idm j • x⟩).val =
              (f_T.toFun ⟨idm j • x⟩).val := by
            have hcond : -(d : ℤ) ≤ -(j.val : ℤ) ∧ -(j.val : ℤ) ≤ 0 := by omega
            change _ ∈ LineAlg.ToDG.grading (T := T) (d := d) (M := S.X₂) (-(j.val : ℤ)) at him
            rw [LineAlg.ToDG.grading, dif_pos hcond] at him
            have him' : idm ⟨(-( -(j.val : ℤ))).toNat, by omega⟩ • (f_T.toFun ⟨idm j • x⟩).val =
                (f_T.toFun ⟨idm j • x⟩).val := congrArg LineAlg.ToDG.val him
            have hjeq : (⟨(-( -(j.val : ℤ))).toNat, by omega⟩ : Fin (d + 1)) = j := by
              ext; simp
            rwa [hjeq] at him'
          have hsum : x = ∑ l : Fin (d + 1), idm l • x := by
            rw [← Finset.sum_smul]; simp only [idm, LineAlg.sum_idem, one_smul]
          conv_rhs => rw [hsum]
          have hmapsum : (f_T.toFun ⟨∑ l : Fin (d + 1), idm l • x⟩).val =
              ∑ l : Fin (d + 1), (f_T.toFun ⟨idm l • x⟩).val := by
            have h1 : (⟨∑ l : Fin (d + 1), idm l • x⟩ : LineAlg.ToDG T d M) =
                ∑ l : Fin (d + 1), ⟨idm l • x⟩ := by
              apply LineAlg.ToDG.ext
              change _ = (∑ l : Fin (d + 1), (⟨idm l • x⟩ : LineAlg.ToDG T d M)).val
              induction (Finset.univ : Finset (Fin (d + 1))) using Finset.cons_induction with
              | empty => rfl
              | cons a s ha ih =>
                rw [Finset.sum_cons, Finset.sum_cons]
                exact congrArg (idm a • x + ·) ih
            rw [h1, map_sum]
            induction (Finset.univ : Finset (Fin (d + 1))) using Finset.cons_induction with
            | empty => rfl
            | cons a s ha ih =>
              rw [Finset.sum_cons, Finset.sum_cons]
              exact congrArg ((f_T.toFun ⟨idm a • x⟩).val + ·) ih
          rw [hmapsum, Finset.smul_sum, Finset.sum_eq_single j]
          · exact hidem_img.symm
          · intro l _ hlj
            have hmeml : f_T.toFun ⟨idm l • x⟩ ∈
                (LineAlg.toDG (T := T) (d := d) S.X₂).grading (-(l.val : ℤ)) := by
              refine f_T.map_grading _ _ ?_
              have hcond : -(d : ℤ) ≤ -(l.val : ℤ) ∧ -(l.val : ℤ) ≤ 0 := by omega
              change _ ∈ LineAlg.ToDG.grading (T := T) (d := d) (M := M) (-(l.val : ℤ))
              rw [LineAlg.ToDG.grading, dif_pos hcond]
              change idm ⟨(- -(l.val : ℤ)).toNat, by omega⟩ • (⟨idm l • x⟩ : LineAlg.ToDG T d M) = ⟨idm l • x⟩
              apply LineAlg.ToDG.ext
              change idm ⟨(- -(l.val : ℤ)).toNat, by omega⟩ • (idm l • x) = idm l • x
              have hleq : (⟨(- -(l.val : ℤ)).toNat, by omega⟩ : Fin (d + 1)) = l := by
                ext; simp
              rw [hleq, ← mul_smul]
              simp only [idm, LineAlg.idem_mul_idem, ↓reduceIte]
            have hidl : idm l • (f_T.toFun ⟨idm l • x⟩).val =
                (f_T.toFun ⟨idm l • x⟩).val := by
              have hcond : -(d : ℤ) ≤ -(l.val : ℤ) ∧ -(l.val : ℤ) ≤ 0 := by omega
              change _ ∈ LineAlg.ToDG.grading (T := T) (d := d) (M := S.X₂) (-(l.val : ℤ)) at hmeml
              rw [LineAlg.ToDG.grading, dif_pos hcond] at hmeml
              have hmeml' : idm ⟨(-( -(l.val : ℤ))).toNat, by omega⟩ • (f_T.toFun ⟨idm l • x⟩).val =
                  (f_T.toFun ⟨idm l • x⟩).val := congrArg LineAlg.ToDG.val hmeml
              have hleq : (⟨(-( -(l.val : ℤ))).toNat, by omega⟩ : Fin (d + 1)) = l := by
                ext; simp
              rwa [hleq] at hmeml'
            rw [← hidl, ← mul_smul]
            simp only [idm, LineAlg.idem_mul_idem, Ne.symm hlj, ↓reduceIte, zero_smul]
          · intro h; exact absurd (Finset.mem_univ j) h
        have h_pure : ∀ (b : T.A) (x : M),
            (f_T.toFun ⟨LineAlg.pureHom (T := T) (d := d) (MulOpposite.op b) • x⟩).val =
              LineAlg.pureHom (T := T) (d := d) (MulOpposite.op b) • (f_T.toFun ⟨x⟩).val :=
          fun b x ↦ congrArg LineAlg.ToDG.val (f_T.map_smul ⟨x⟩ b)
        have h_delta : ∀ (x : M),
            (f_T.toFun ⟨LineAlg.deltaTotal (T := T) (d := d) • x⟩).val =
              LineAlg.deltaTotal (T := T) (d := d) • (f_T.toFun ⟨x⟩).val :=
          fun x ↦ congrArg LineAlg.ToDG.val (LinearMap.congr_fun f_T.map_d ⟨x⟩)
        have h_pureElem : ∀ (i l : Fin (d + 1)) (c : T.grading ((l.val : ℤ) - (i.val : ℤ))) (x : M),
            (f_T.toFun ⟨LineAlg.pureElem (T := T) (d := d) i l c • x⟩).val =
              LineAlg.pureElem (T := T) (d := d) i l c • (f_T.toFun ⟨x⟩).val := by
          intro i l c x
          have hfac : LineAlg.pureElem (T := T) (d := d) i l c =
              LineAlg.idem i * LineAlg.pureHom (MulOpposite.op c.1) * LineAlg.idem l := by
            apply LineAlg.ext_val
            · intro p q
              rw [(LineAlg.mul_idem _ _).1, (LineAlg.idem_mul _ _).1, LineAlg.pureHom_pVal,
                LineAlg.pureElem_pVal]
              by_cases hp : p = i
              · subst hp
                by_cases hq : q = l
                · subst hq; simp [LineAlg.comp_of_mem c.2]
                · simp [hq]
              · simp [hp]
            · intro p q
              rw [(LineAlg.mul_idem _ _).2, (LineAlg.idem_mul _ _).2, LineAlg.pureHom_qVal,
                LineAlg.pureElem_qVal]
              simp
          rw [hfac, mul_smul, mul_smul, h_idem, h_pure, h_idem, ← mul_smul, ← mul_smul]
        have h_diffElem : ∀ (i l : Fin d) (c : T.grading ((l.val : ℤ) - (i.val : ℤ))) (x : M),
            (f_T.toFun ⟨LineAlg.diffElem (T := T) (d := d) i l c • x⟩).val =
              LineAlg.diffElem (T := T) (d := d) i l c • (f_T.toFun ⟨x⟩).val := by
          intro i l c x
          have hfac : LineAlg.diffElem (T := T) (d := d) i l c =
              LineAlg.idem i.castSucc * LineAlg.deltaTotal *
                LineAlg.pureHom (MulOpposite.op c.1) * LineAlg.idem l.succ := by
            apply LineAlg.ext_val
            · intro p q
              rw [(LineAlg.mul_idem _ _).1]
              change (LineAlg.diffElem i l c).pVal p q =
                if q = l.succ then
                  (LineAlg.mul (LineAlg.idem i.castSucc * LineAlg.deltaTotal)
                    (LineAlg.pureHom (MulOpposite.op c.1))).pVal p l.succ
                else 0
              rw [LineAlg.mul_pVal]
              simp only [(LineAlg.idem_mul _ _).1, LineAlg.deltaTotal_pVal, LineAlg.pureHom_pVal,
                LineAlg.pureHom_qVal, LineAlg.diffElem_pVal, Fin.val_succ, Nat.succ_ne_zero,
                false_and, ↓reduceDIte, zero_mul, mul_zero, smul_zero, dite_eq_ite, ite_self,
                Finset.sum_const_zero, add_zero, sub_zero]
            · intro p q
              rw [(LineAlg.mul_idem _ _).2]
              have h1 : (LineAlg.idem (T := T) (d := d) i.castSucc * LineAlg.deltaTotal *
                  LineAlg.pureHom (MulOpposite.op c.1)).qVal p q =
                  if p = i then (LineAlg.comp c.1 ((q.val : ℤ) - (i.val : ℤ)) : T.A) else 0 := by
                change (LineAlg.mul (LineAlg.idem i.castSucc * LineAlg.deltaTotal)
                  (LineAlg.pureHom (MulOpposite.op c.1))).qVal p q = _
                rw [LineAlg.mul_qVal]
                simp only [(LineAlg.idem_mul _ _).1, LineAlg.deltaTotal_pVal, LineAlg.pureHom_pVal,
                  LineAlg.pureHom_qVal, (LineAlg.idem_mul _ _).2, LineAlg.deltaTotal_qVal,
                  zero_mul, mul_zero, smul_zero, dite_eq_ite, ite_self,
                  Finset.sum_const_zero, add_zero, sub_zero]
                by_cases hp : p = i
                · subst hp
                  rw [Finset.sum_eq_single p]
                  · simp only [↓reduceIte, mul_one, Fin.val_succ]
                    have : ((q.val + 1 : ℕ) : ℤ) - ((p.val + 1 : ℕ) : ℤ) = (q.val : ℤ) - (p.val : ℤ) := by
                      push_cast; ring
                    rw [this]
                  · intro r _ hrp
                    have hrp' : p ≠ r := Ne.symm hrp
                    simp [hrp']
                  · intro h; exact absurd (Finset.mem_univ p) h
                · simp only [hp, ↓reduceIte]
                  apply Finset.sum_eq_zero; intro r _
                  have : p.castSucc ≠ i.castSucc := fun h ↦ hp (Fin.castSucc_inj.mp h)
                  simp [this]
              rw [h1, LineAlg.diffElem_qVal]
              by_cases hq : q = l
              · subst hq
                by_cases hp : p = i
                · subst hp; simp [LineAlg.comp_of_mem c.2]
                · simp [hp]
              · have hqs : q.succ ≠ l.succ := fun h ↦ hq (Fin.succ_inj.mp h)
                simp [hq, hqs]
          rw [hfac, mul_smul, mul_smul, mul_smul, h_idem, h_delta, h_pure, h_idem,
            ← mul_smul, ← mul_smul, ← mul_smul]
        rw [LineAlg.decompose a]
        simp only [add_smul, Finset.sum_smul]
        have hadd : ∀ x y : M, (f_T.toFun ⟨x + y⟩).val =
            (f_T.toFun ⟨x⟩).val + (f_T.toFun ⟨y⟩).val := fun x y ↦
          congrArg LineAlg.ToDG.val (map_add f_T.toFun ⟨x⟩ ⟨y⟩)
        have hsumM : ∀ {ι : Type} (s : Finset ι) (g : ι → M),
            (f_T.toFun ⟨∑ i ∈ s, g i⟩).val = ∑ i ∈ s, (f_T.toFun ⟨g i⟩).val := by
          intro ι s g
          induction s using Finset.cons_induction with
          | empty => exact congrArg LineAlg.ToDG.val (map_zero f_T.toFun)
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hadd, ih]
        rw [hadd, hsumM, hsumM]
        congr 1
        · apply Finset.sum_congr rfl; intro i _
          rw [hsumM]
          apply Finset.sum_congr rfl; intro l _
          exact h_pureElem i l (a.pure i l) m
        · apply Finset.sum_congr rfl; intro i _
          rw [hsumM]
          apply Finset.sum_congr rfl; intro l _
          exact h_diffElem i l (a.diff i l) m
      let s_lin : M →ₗ[LineAlg T d] S.X₂ :=
        { toFun := fun m ↦ (f_T.toFun ⟨m⟩).val
          map_add' := fun m₁ m₂ ↦ congrArg LineAlg.ToDG.val (map_add f_T.toFun ⟨m₁⟩ ⟨m₂⟩)
          map_smul' := fun a m ↦ h_fT_smul a m }
      refine ⟨ModuleCat.ofHom s_lin, ?_⟩
      ext m
      change S.g (f_T.toFun ⟨m⟩).val = m
      have h1 : π_T.toFun (f_T.toFun ⟨m⟩) = eM.hom.toFun ⟨m⟩ := hσ'_sec (eM.hom.toFun ⟨m⟩)
      have h2 : eM.hom.toFun ⟨S.g (f_T.toFun ⟨m⟩).val⟩ = eM.hom.toFun ⟨m⟩ := h1
      have h3 : (⟨S.g (f_T.toFun ⟨m⟩).val⟩ : LineAlg.ToDG T d M) = ⟨m⟩ := by
        have := congrArg eM.inv.toFun h2
        have hl1 := congrArg (fun φ : LineAlg.toDG (T := T) (d := d) M ⟶ _ ↦
          φ.toFun ⟨S.g (f_T.toFun ⟨m⟩).val⟩) eM.hom_inv_id
        have hl2 := congrArg (fun φ : LineAlg.toDG (T := T) (d := d) M ⟶ _ ↦
          φ.toFun ⟨m⟩) eM.hom_inv_id
        exact hl1.symm.trans (this.trans hl2)
      exact congrArg LineAlg.ToDG.val h3
    obtain ⟨s, hs⟩ := hsplit
    calc hS.extClass = (Ext.mk₀ (𝟙 M)).comp hS.extClass (zero_add 1) := (Ext.mk₀_id_comp _).symm
      _ = (Ext.mk₀ (s ≫ S.g)).comp hS.extClass (zero_add 1) := by rw [hs]
      _ = ((Ext.mk₀ s).comp (Ext.mk₀ S.g) (zero_add 0)).comp hS.extClass (zero_add 1) := by
          rw [Ext.mk₀_comp_mk₀]
      _ = (Ext.mk₀ s).comp ((Ext.mk₀ S.g).comp hS.extClass (zero_add 1)) (zero_add 1) :=
          Ext.comp_assoc (Ext.mk₀ s) (Ext.mk₀ S.g) hS.extClass (zero_add 0) (zero_add 1) (zero_add 1)
      _ = 0 := by rw [hS.comp_extClass, Ext.comp_zero]
  exact ⟨fun a b ↦ (hzero a).trans (hzero b).symm⟩

end DegreeGap

end IntegralARC.Line
