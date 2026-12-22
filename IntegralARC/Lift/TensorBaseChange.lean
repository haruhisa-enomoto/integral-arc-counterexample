module

public import IntegralARC.Lift.HomDualBaseChange

/-! # Scalar extension commutes with the relative tensor product

For a DG `ℤ`-algebra `B`, a right DG `B`-module `M` and a DG `(B, B)`-bimodule `J`, the scalar
extension of `M ⊗_B J` to `k ⊗ B` is the tensor product of the scalar extensions of `M` and `J`.
The map from the integral tensor product is made by regarding a module over `k ⊗ B` as a module
over `B`; the inverse is the universal map out of the tensor product over `k ⊗ B`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Lift

open CategoryTheory CategoryTheory.Limits
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open IntegralARC.Line
open scoped TensorProduct DirectSum BigOperators

local instance (priority := high) dgModModuleHighTBC {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

/-- An additive map is linear for any two `ℤ`-module structures. -/
def intLin {V W : Type} [AddCommGroup V] [AddCommGroup W] {iV : Module ℤ V} {iW : Module ℤ W}
    (f : V →+ W) : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) V W _ _ iV iW where
  toFun := f
  map_add' := f.map_add
  map_smul' := by
    intro c x
    obtain rfl := Subsingleton.elim iV (AddCommGroup.toIntModule V)
    obtain rfl := Subsingleton.elim iW (AddCommGroup.toIntModule W)
    simp [map_zsmul]

@[simp] lemma intLin_apply {V W : Type} [AddCommGroup V] [AddCommGroup W] {iV : Module ℤ V}
    {iW : Module ℤ W} (f : V →+ W) (x : V) : (intLin (iV := iV) (iW := iW) f) x = f x := rfl

section TensorBaseChange

variable (k : Type 0) [CommRing k] {B : DifferentialGradedAlgebra.{0, 0} ℤ}

/-- The right action on a module over `k ⊗ B`, with the algebra unfolded. -/
instance bcRModule (N : DifferentialGradedModule.{0, 0, 0} (Line.baseChangeDGA k B)) :
    Module (Line.BaseDGACarrier k B)ᵐᵒᵖ N.M := N.rmodule

instance bcTower (N : DifferentialGradedModule.{0, 0, 0} (Line.baseChangeDGA k B)) :
    IsScalarTower k (Line.BaseDGACarrier k B)ᵐᵒᵖ N.M := N.isScalarTower

/-- The inclusion `b ↦ 1 ⊗ b` of `B` into its scalar extension. -/
def baseIncl : B.A →+* (Line.baseChangeDGA k B).A where
  toFun a := (1 : k) ⊗ₜ[ℤ] (⟨a⟩ : AsRing B.A)
  map_one' := rfl
  map_mul' a b := by
    change (1 : k) ⊗ₜ[ℤ] (⟨a * b⟩ : AsRing B.A) = ((1 : k) ⊗ₜ[ℤ] (⟨a⟩ : AsRing B.A)) *
      ((1 : k) ⊗ₜ[ℤ] (⟨b⟩ : AsRing B.A))
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rfl
  map_zero' := by
    change (1 : k) ⊗ₜ[ℤ] (0 : AsRing B.A) = 0
    exact TensorProduct.tmul_zero _ _
  map_add' a b := by
    change (1 : k) ⊗ₜ[ℤ] ((⟨a⟩ : AsRing B.A) + ⟨b⟩) = _
    exact TensorProduct.tmul_add _ _ _

lemma baseIncl_apply (a : B.A) :
    baseIncl k a = (1 : k) ⊗ₜ[ℤ] (⟨a⟩ : AsRing B.A) := rfl

lemma baseIncl_mem {n : ℤ} {a : B.A} (ha : a ∈ B.grading n) :
    baseIncl k a ∈ (Line.baseChangeDGA k B).grading n :=
  BaseDGACarrier.tmul_mem_grading 1 ha

lemma baseIncl_d (a : B.A) :
    (Line.baseChangeDGA k B).d (baseIncl k a) = baseIncl k (B.d a) :=
  BaseDGACarrier.diff_tmul 1 a

/-- The right action of `B` on a module over `k ⊗ B`. -/
abbrev restrictBCModule (N : DifferentialGradedModule.{0, 0, 0} (Line.baseChangeDGA k B)) :
    Module B.Aᵐᵒᵖ N.M :=
  Module.compHom N.M (RingHom.op (baseIncl k (B := B)))

/-- A DG module over `k ⊗ B`, regarded as a DG module over `B`. -/
def restrictBC (N : DifferentialGradedModule.{0, 0, 0} (Line.baseChangeDGA k B)) :
    DifferentialGradedModule.{0, 0, 0} B where
  M := N.M
  addCommGroup := N.addCommGroup
  module := AddCommGroup.toIntModule N.M
  rmodule := restrictBCModule k N
  isScalarTower :=
    @IsScalarTower.mk ℤ B.Aᵐᵒᵖ N.M (@MulOpposite.instSMul ℤ B.A (@Algebra.toSMul ℤ B.A _ _ B.isAlg))
      (restrictBCModule k N).toSMul (AddCommGroup.toIntModule N.M).toSMul fun c b x ↦ by
        let _ := restrictBCModule k N
        induction b using MulOpposite.rec' with
        | h b =>
          rw [← @MulOpposite.op_smul ℤ B.A (@Algebra.toSMul ℤ B.A _ _ B.isAlg) c b,
            @Algebra.smul_def ℤ B.A _ _ B.isAlg, eq_intCast, Int.cast_comm, MulOpposite.op_mul,
            MulOpposite.op_intCast, mul_smul, Int.cast_smul_eq_zsmul]
  grading n := (N.grading n).restrictScalars ℤ
  decomposition :=
    { decompose' := N.decomposition.decompose'
      left_inv := N.decomposition.left_inv
      right_inv := N.decomposition.right_inv }
  smul_mem n m x a hx ha := N.smul_mem n m x (baseIncl k a) hx (baseIncl_mem k ha)
  d := N.d.toAddMonoidHom.toIntLinearMap
  d_comp_d := LinearMap.ext fun x ↦ LinearMap.congr_fun N.d_comp_d x
  d_mem := N.d_mem
  leibniz n m x a hx ha := by
    change N.d (MulOpposite.op (baseIncl k a) • x) =
      MulOpposite.op (baseIncl k a) • N.d x +
        (n.negOnePow : ℤ) • (MulOpposite.op (baseIncl k (B.d a)) • x)
    rw [N.leibniz n m x (baseIncl k a) hx (baseIncl_mem k ha), baseIncl_d]

lemma restrictBC_smul (N : DifferentialGradedModule.{0, 0, 0} (Line.baseChangeDGA k B))
    (a : B.A) (x : (restrictBC k N).M) :
    MulOpposite.op a • x = (MulOpposite.op (baseIncl k a) • (show N.M from x) : N.M) := rfl

/-- A map of DG modules over `k ⊗ B`, regarded over `B`. -/
def restrictBCMap {N N' : DifferentialGradedModule.{0, 0, 0} (Line.baseChangeDGA k B)}
    (f : N ⟶ N') : restrictBC k N ⟶ restrictBC k N' where
  toFun := f.toFun.toAddMonoidHom.toIntLinearMap
  map_smul x a := f.map_smul x (baseIncl k a)
  map_grading n x hx := f.map_grading n x hx
  map_d := LinearMap.ext fun x ↦ LinearMap.congr_fun f.map_d x

/-- The unit `x ↦ 1 ⊗ x` into the scalar extension. -/
def incBC (M : DifferentialGradedModule.{0, 0, 0} B) :
    M.M →+ (Line.baseChangeDGMod k M).M where
  toFun x := ⟨(1 : k) ⊗ₜ[ℤ] (⟨x⟩ : AsAb M.M)⟩
  map_zero' := BaseDGModCarrier.ext (TensorProduct.tmul_zero _ _)
  map_add' _ _ := BaseDGModCarrier.ext (TensorProduct.tmul_add _ _ _)

lemma incBC_apply (M : DifferentialGradedModule.{0, 0, 0} B) (x : M.M) :
    incBC k M x = ⟨(1 : k) ⊗ₜ[ℤ] (⟨x⟩ : AsAb M.M)⟩ := rfl

lemma incBC_smul (M : DifferentialGradedModule.{0, 0, 0} B) (a : B.A) (x : M.M) :
    incBC k M (MulOpposite.op a • x) = MulOpposite.op (baseIncl k a) • incBC k M x := by
  rw [incBC_apply, incBC_apply, baseIncl_apply, BaseDGModCarrier.op_tmul_smul_tmul, one_mul]

lemma incBC_mem (M : DifferentialGradedModule.{0, 0, 0} B) {p : ℤ} {x : M.M}
    (hx : x ∈ M.grading p) : incBC k M x ∈ (Line.baseChangeDGMod k M).grading p :=
  BaseDGModCarrier.tmul_mem_grading 1 hx

lemma incBC_d (M : DifferentialGradedModule.{0, 0, 0} B) (x : M.M) :
    (Line.baseChangeDGMod k M).d (incBC k M x) = incBC k M (M.d x) :=
  BaseDGModCarrier.diff_tmul 1 x

lemma tmul_eq_smul_incBC (M : DifferentialGradedModule.{0, 0, 0} B) (r : k) (x : M.M) :
    (⟨r ⊗ₜ[ℤ] (⟨x⟩ : AsAb M.M)⟩ : (Line.baseChangeDGMod k M).M) = r • incBC k M x := by
  apply BaseDGModCarrier.ext
  change r ⊗ₜ[ℤ] (⟨x⟩ : AsAb M.M) = r • ((1 : k) ⊗ₜ[ℤ] (⟨x⟩ : AsAb M.M))
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The unit into the scalar extension, as a map of DG `B`-modules. -/
def unitBC (M : DifferentialGradedModule.{0, 0, 0} B) :
    M ⟶ restrictBC k (Line.baseChangeDGMod k M) where
  toFun := intLin (incBC k M)
  map_smul x a := incBC_smul k M a x
  map_grading _ _ hx := incBC_mem k M hx
  map_d := DFunLike.ext _ _ fun x ↦ (incBC_d k M x).symm

/-- In a DG module over `k ⊗ B`, scalars commute with the right action. -/
lemma op_smul_smul_comm (N : DifferentialGradedModule.{0, 0, 0} (Line.baseChangeDGA k B))
    (c : (Line.baseChangeDGA k B).A) (s : k) (w : N.M) :
    MulOpposite.op c • (s • w) = s • (MulOpposite.op c • w) := by
  calc MulOpposite.op c • (s • w)
      = MulOpposite.op c • ((s • (1 : (Line.baseChangeDGA k B).Aᵐᵒᵖ)) • w) := by
        rw [smul_assoc, one_smul]
    _ = (MulOpposite.op c * (s • (1 : (Line.baseChangeDGA k B).Aᵐᵒᵖ))) • w := (mul_smul _ _ _).symm
    _ = (s • MulOpposite.op c) • w := by
        rw [← MulOpposite.op_one, ← MulOpposite.op_smul, ← MulOpposite.op_mul, smul_one_mul,
          MulOpposite.op_smul]
    _ = s • (MulOpposite.op c • w) := smul_assoc _ _ _

/-- The right action of a pure tensor `r ⊗ b` is `r` times the action of `b`. -/
lemma op_tmul_smul_eq (N : DifferentialGradedModule.{0, 0, 0} (Line.baseChangeDGA k B))
    (r : k) (b : B.A) (w : N.M) :
    MulOpposite.op (r ⊗ₜ[ℤ] (⟨b⟩ : AsRing B.A) : (Line.baseChangeDGA k B).A) • w =
      r • (MulOpposite.op (baseIncl k b) • w) := by
  have h : (r ⊗ₜ[ℤ] (⟨b⟩ : AsRing B.A) : (Line.baseChangeDGA k B).A) = r • baseIncl k b := by
    rw [baseIncl_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h, MulOpposite.op_smul, smul_assoc]

/-! ### Generators of scalar extensions -/

lemma bcMod_induction (M : DifferentialGradedModule.{0, 0, 0} B)
    {P : (Line.baseChangeDGMod k M).M → Prop} (hadd : ∀ u v, P u → P v → P (u + v))
    (htmul : ∀ (r : k) (x : M.M), P ⟨r ⊗ₜ[ℤ] (⟨x⟩ : AsAb M.M)⟩) (u : (Line.baseChangeDGMod k M).M) :
    P u := by
  rcases u with ⟨u⟩
  induction u using TensorProduct.inductionOn with
  | tmul r x => exact htmul r x.val
  | add u v hu hv => exact hadd ⟨u⟩ ⟨v⟩ hu hv

lemma bcMod_grading_induction (M : DifferentialGradedModule.{0, 0, 0} B) {p : ℤ}
    {P : (Line.baseChangeDGMod k M).M → Prop} (hadd : ∀ u v, P u → P v → P (u + v))
    (htmul : ∀ (r : k) (x : M.M), x ∈ M.grading p → P ⟨r ⊗ₜ[ℤ] (⟨x⟩ : AsAb M.M)⟩)
    {u : (Line.baseChangeDGMod k M).M} (hu : u ∈ (Line.baseChangeDGMod k M).grading p) : P u := by
  rcases hu with ⟨u, rfl⟩
  induction u using TensorProduct.inductionOn with
  | tmul r x => exact htmul r x.val.1 x.val.2
  | add u v hu hv => rw [map_add]; exact hadd _ _ hu hv

lemma bcAlg_induction {P : (Line.baseChangeDGA k B).A → Prop}
    (hadd : ∀ u v, P u → P v → P (u + v))
    (htmul : ∀ (r : k) (b : B.A), P (r ⊗ₜ[ℤ] (⟨b⟩ : AsRing B.A))) (u : (Line.baseChangeDGA k B).A) :
    P u := by
  induction u using TensorProduct.inductionOn with
  | tmul r b => exact htmul r b.val
  | add u v hu hv => exact hadd u v hu hv

lemma bcAlg_grading_induction {n : ℤ} {P : (Line.baseChangeDGA k B).A → Prop}
    (hadd : ∀ u v, P u → P v → P (u + v))
    (htmul : ∀ (r : k) (b : B.A), b ∈ B.grading n → P (r ⊗ₜ[ℤ] (⟨b⟩ : AsRing B.A)))
    {u : (Line.baseChangeDGA k B).A} (hu : u ∈ (Line.baseChangeDGA k B).grading n) : P u := by
  rcases hu with ⟨u, rfl⟩
  induction u using TensorProduct.inductionOn with
  | tmul r b => exact htmul r b.val.1 b.val.2
  | add u v hu hv => rw [map_add]; exact hadd _ _ hu hv

/-- The left action on a bimodule, read off one degree, is the total left action. -/
lemma bimodule_leftAct_coe {A A' : DifferentialGradedAlgebra.{0, 0} ℤ} (N : Bimodule A A')
    {n q : ℤ} (a : A.grading n) (y : N.rightModule.grading q) :
    ((show N.rightModule.grading (q + n) from
        (N.leftAction.val.action n a).v q (q + n) (by omega) y) : N.rightModule.M) =
      leftActionTotal A A' N.rightModule N.leftAction.val (a : A.A) (y : N.rightModule.M) := by
  rw [leftActionTotal_apply A A' N.rightModule N.leftAction.val n a,
    totalizeCochain_apply_of_eq A' N.rightModule n q (q + n) rfl
      (N.leftAction.val.action n a) y]
  rfl

/-! ### From the integral tensor product -/

variable (M : DifferentialGradedModule.{0, 0, 0} B) (J : Bimodule B B)

/-- The unit into the scalar extension of the bimodule. -/
def incBCJ : J.rightModule.M →+ (baseChangeBimodule k J).rightModule.M := incBC k J.rightModule

lemma incBCJ_apply (y : J.rightModule.M) :
    incBCJ k J y = ⟨(1 : k) ⊗ₜ[ℤ] (⟨y⟩ : AsAb J.rightModule.M)⟩ := rfl

lemma incBCJ_smul (b : B.A) (y : J.rightModule.M) :
    incBCJ k J (MulOpposite.op b • y) = MulOpposite.op (baseIncl k b) • incBCJ k J y :=
  incBC_smul k J.rightModule b y

lemma incBCJ_mem {q : ℤ} {y : J.rightModule.M} (hy : y ∈ J.rightModule.grading q) :
    incBCJ k J y ∈ (baseChangeBimodule k J).rightModule.grading q :=
  incBC_mem k J.rightModule hy

lemma incBCJ_d (y : J.rightModule.M) :
    (baseChangeBimodule k J).rightModule.d (incBCJ k J y) = incBCJ k J (J.rightModule.d y) :=
  incBC_d k J.rightModule y

/-- The tensor product over `k ⊗ B` of the scalar extensions. -/
abbrev tensorBC : DifferentialGradedModule.{0, 0, 0} (Line.baseChangeDGA k B) :=
  tensorObj' (baseChangeBimodule k J) (Line.baseChangeDGMod k M)

/-- The universal pure tensor over `k ⊗ B`. -/
abbrev pureBC := (tensorDGFunctor (baseChangeBimodule k J)).pure (Line.baseChangeDGMod k M)

/-- The balanced map `(x, y) ↦ (1 ⊗ x) ⊗ (1 ⊗ y)`. -/
def betaBC : BalancedBilinearMap M J (restrictBC k (tensorBC k M J)) where
  toLinearMap :=
    intLin
      { toFun := fun x ↦ intLin (((pureBC k M J).toLinearMap (incBC k M x)).toAddMonoidHom.comp
          (incBCJ k J))
        map_zero' := DFunLike.ext _ _ fun y ↦ by
          change (pureBC k M J).toLinearMap (incBC k M 0) (incBCJ k J y) = 0
          rw [map_zero, map_zero, LinearMap.zero_apply]
        map_add' := fun x x' ↦ DFunLike.ext _ _ fun y ↦ by
          change (pureBC k M J).toLinearMap (incBC k M (x + x')) (incBCJ k J y) =
            (pureBC k M J).toLinearMap (incBC k M x) (incBCJ k J y) +
              (pureBC k M J).toLinearMap (incBC k M x') (incBCJ k J y)
          rw [map_add, map_add, LinearMap.add_apply] }
  map_grading p q x y :=
    (pureBC k M J).map_grading p q ⟨_, incBC_mem k M x.2⟩ ⟨_, incBCJ_mem k J y.2⟩
  map_d p x y := by
    have h := (pureBC k M J).map_d p ⟨_, incBC_mem k M x.2⟩ (incBCJ k J y)
    change (tensorBC k M J).d ((pureBC k M J).toLinearMap (incBC k M x)
        (incBCJ k J y)) = _ at h
    change (tensorBC k M J).d ((pureBC k M J).toLinearMap (incBC k M x)
        (incBCJ k J y)) =
      (pureBC k M J).toLinearMap (incBC k M (M.d x)) (incBCJ k J y) +
        (p.negOnePow : ℤ) • (pureBC k M J).toLinearMap (incBC k M x)
          (incBCJ k J (J.rightModule.d y))
    rw [h, ← incBC_d, ← incBCJ_d]
  balance p q n x y a := by
    change (pureBC k M J).toLinearMap (incBC k M (MulOpposite.op (a : B.A) • (x : M.M)))
        (incBCJ k J y) = (pureBC k M J).toLinearMap (incBC k M x)
          (incBCJ k J _)
    rw [incBC_smul]
    refine ((pureBC k M J).balance p q n ⟨_, incBC_mem k M x.2⟩
      ⟨_, incBCJ_mem k J y.2⟩ ⟨_, baseIncl_mem k a.2⟩).trans ?_
    congr 1
    rw [baseChangeBimodule_leftAction_v, bimodule_leftAct_coe]
    change baseChangeLeftAct k J ((1 : k) ⊗ₜ[ℤ] (⟨(a : B.A)⟩ : AsRing B.A))
        ⟨(1 : k) ⊗ₜ[ℤ] (⟨(y : J.rightModule.M)⟩ : AsAb J.rightModule.M)⟩ = _
    rw [baseChangeLeftAct_tmul, one_mul]
    rfl
  map_right x y b := by
    change (pureBC k M J).toLinearMap (incBC k M x) (incBCJ k J (MulOpposite.op b • y)) =
      MulOpposite.op (baseIncl k b) •
        (pureBC k M J).toLinearMap (incBC k M x) (incBCJ k J y)
    rw [incBCJ_smul]
    exact (pureBC k M J).map_right _ _ _

/-- The map from the integral tensor product into the restricted tensor product. -/
def toRestrictBC : tensorObj' J M ⟶ restrictBC k (tensorBC k M J) :=
  ((tensorDGFunctor J).universal M _ (betaBC k M J)).exists.choose

lemma toRestrictBC_pure (x : M.M) (y : J.rightModule.M) :
    (toRestrictBC k M J).toFun (((tensorDGFunctor J).pure M).toLinearMap x y) =
      (pureBC k M J).toLinearMap (incBC k M x) (incBCJ k J y) :=
  ((tensorDGFunctor J).universal M _ (betaBC k M J)).exists.choose_spec x y

/-- The forward comparison on an integral tensor, as an element over `k ⊗ B`. -/
abbrev toRBC (x : (tensorObj' J M).M) : (tensorBC k M J).M := (toRestrictBC k M J).toFun x

lemma toRBC_smul (x : (tensorObj' J M).M) (b : B.A) :
    toRBC k M J (MulOpposite.op b • x) = MulOpposite.op (baseIncl k b) • toRBC k M J x :=
  (toRestrictBC k M J).map_smul x b

lemma toRBC_mem {n : ℤ} {x : (tensorObj' J M).M} (hx : x ∈ (tensorObj' J M).grading n) :
    toRBC k M J x ∈ (tensorBC k M J).grading n :=
  (toRestrictBC k M J).map_grading n x hx

lemma toRBC_d (x : (tensorObj' J M).M) :
    toRBC k M J ((tensorObj' J M).d x) = (tensorBC k M J).d (toRBC k M J x) :=
  DFunLike.congr_fun (toRestrictBC k M J).map_d x

lemma toRBC_pure (x : M.M) (y : J.rightModule.M) :
    toRBC k M J (((tensorDGFunctor J).pure M).toLinearMap x y) =
      (pureBC k M J).toLinearMap (incBC k M x) (incBCJ k J y) :=
  toRestrictBC_pure k M J x y

/-- The underlying linear map of the forward comparison. -/
def fwdBCLin : (Line.baseChangeDGMod k (tensorObj' J M)).M →ₗ[k] (tensorBC k M J).M :=
  (LinearMap.liftBaseChange k
    (({ toFun := fun x ↦ toRBC k M J x.val
        map_zero' := map_zero (toRestrictBC k M J).toFun
        map_add' := fun x y ↦ map_add (toRestrictBC k M J).toFun x.val y.val } :
      AsAb (tensorObj' J M).M →+ (tensorBC k M J).M).toIntLinearMap)).comp
    BaseDGModCarrier.toTensorEquiv.toLinearMap

lemma fwdBCLin_tmul (r : k) (x : (tensorObj' J M).M) :
    fwdBCLin k M J ⟨r ⊗ₜ[ℤ] (⟨x⟩ : AsAb (tensorObj' J M).M)⟩ = r • toRBC k M J x :=
  LinearMap.liftBaseChange_tmul _ _ _ _

/-- The forward comparison `k ⊗ (M ⊗_B J) → (k ⊗ M) ⊗_{k ⊗ B} (k ⊗ J)`. -/
def fwdBC : Line.baseChangeDGMod k (tensorObj' J M) ⟶ tensorBC k M J where
  toFun := fwdBCLin k M J
  map_smul z a := by
    induction z using bcMod_induction k (tensorObj' J M) with
    | hadd u v hu hv => rw [smul_add, map_add, map_add, smul_add, hu, hv]
    | htmul s x =>
      induction a using bcAlg_induction k with
      | hadd a a' ha ha' => rw [MulOpposite.op_add, add_smul, map_add, add_smul, ha, ha']
      | htmul r b =>
        rw [BaseDGModCarrier.op_tmul_smul_tmul, fwdBCLin_tmul, fwdBCLin_tmul, toRBC_smul,
          op_tmul_smul_eq, op_smul_smul_comm, smul_smul]
  map_grading n z hz := by
    refine bcMod_grading_induction (P := fun z ↦ fwdBCLin k M J z ∈ (tensorBC k M J).grading n)
      k (tensorObj' J M) ?_ ?_ hz
    · intro u v hu hv
      rw [map_add]
      exact add_mem hu hv
    · intro r x hx
      rw [fwdBCLin_tmul]
      exact Submodule.smul_mem _ r (toRBC_mem k M J hx)
  map_d := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply]
    induction z using bcMod_induction k (tensorObj' J M) with
    | hadd u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
    | htmul r x =>
      change fwdBCLin k M J (BaseDGModCarrier.diff k (tensorObj' J M) ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩) =
        (tensorBC k M J).d (fwdBCLin k M J ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩)
      rw [BaseDGModCarrier.diff_tmul, fwdBCLin_tmul, fwdBCLin_tmul, map_smul, toRBC_d]

/-! ### From the tensor product over `k ⊗ B` -/

lemma bcJ_induction {P : (baseChangeBimodule k J).rightModule.M → Prop}
    (hadd : ∀ u v, P u → P v → P (u + v))
    (htmul : ∀ (r : k) (y : J.rightModule.M),
      P (⟨r ⊗ₜ[ℤ] (⟨y⟩ : AsAb J.rightModule.M)⟩ : (baseChangeBimodule k J).rightModule.M))
    (u : (baseChangeBimodule k J).rightModule.M) : P u :=
  bcMod_induction k J.rightModule hadd htmul u

lemma bcJ_grading_induction {q : ℤ} {P : (baseChangeBimodule k J).rightModule.M → Prop}
    (hadd : ∀ u v, P u → P v → P (u + v))
    (htmul : ∀ (r : k) (y : J.rightModule.M), y ∈ J.rightModule.grading q →
      P (⟨r ⊗ₜ[ℤ] (⟨y⟩ : AsAb J.rightModule.M)⟩ : (baseChangeBimodule k J).rightModule.M))
    {u : (baseChangeBimodule k J).rightModule.M}
    (hu : u ∈ (baseChangeBimodule k J).rightModule.grading q) : P u :=
  bcMod_grading_induction k J.rightModule hadd htmul hu

/-- The integral pure tensor on the wrapped carriers. -/
def pureZ : AsAb M.M →ₗ[ℤ] AsAb J.rightModule.M →ₗ[ℤ] AsAb (tensorObj' J M).M :=
  intLin
    { toFun := fun x ↦ intLin
        { toFun := fun y ↦ ⟨((tensorDGFunctor J).pure M).toLinearMap x.val y.val⟩
          map_zero' := AsAb.ext (LinearMap.map_zero (((tensorDGFunctor J).pure M).toLinearMap x.val))
          map_add' := fun y y' ↦ AsAb.ext
            (LinearMap.map_add (((tensorDGFunctor J).pure M).toLinearMap x.val) y.val y'.val) }
      map_zero' := DFunLike.ext _ _ fun y ↦ AsAb.ext (by
        change ((tensorDGFunctor J).pure M).toLinearMap 0 y.val = 0
        rw [map_zero, LinearMap.zero_apply])
      map_add' := fun x x' ↦ DFunLike.ext _ _ fun y ↦ AsAb.ext (by
        change ((tensorDGFunctor J).pure M).toLinearMap (x.val + x'.val) y.val =
          ((tensorDGFunctor J).pure M).toLinearMap x.val y.val +
            ((tensorDGFunctor J).pure M).toLinearMap x'.val y.val
        rw [map_add, LinearMap.add_apply]) }

/-- Its scalar extension in the second variable. -/
def pureZK : AsAb M.M →ₗ[ℤ]
    (k ⊗[ℤ] AsAb J.rightModule.M →ₗ[k] k ⊗[ℤ] AsAb (tensorObj' J M).M) :=
  intLin
    { toFun := fun x ↦ (pureZ M J x).baseChange k
      map_zero' := by rw [map_zero, LinearMap.baseChange_zero]
      map_add' := fun x x' ↦ by rw [map_add, LinearMap.baseChange_add] }

/-- The bilinear map `(r ⊗ x, s ⊗ y) ↦ r s ⊗ (x ⊗ y)`. -/
def gammaBCLin : (Line.baseChangeDGMod k M).M →ₗ[k] (baseChangeBimodule k J).rightModule.M →ₗ[k]
    (Line.baseChangeDGMod k (tensorObj' J M)).M :=
  ((LinearMap.liftBaseChange k (pureZK k M J)).compl₁₂
    (BaseDGModCarrier.toTensorEquiv (R := k) (M := M)).toLinearMap
    (BaseDGModCarrier.toTensorEquiv (R := k) (M := J.rightModule)).toLinearMap).compr₂
    (BaseDGModCarrier.toTensorEquiv (R := k) (M := tensorObj' J M)).symm.toLinearMap

lemma gammaBCLin_tmul (r s : k) (x : M.M) (y : J.rightModule.M) :
    gammaBCLin k M J ⟨r ⊗ₜ[ℤ] (⟨x⟩ : AsAb M.M)⟩ ⟨s ⊗ₜ[ℤ] (⟨y⟩ : AsAb J.rightModule.M)⟩ =
      ⟨(r * s) ⊗ₜ[ℤ] (⟨((tensorDGFunctor J).pure M).toLinearMap x y⟩ : AsAb (tensorObj' J M).M)⟩ := by
  apply BaseDGModCarrier.ext
  change LinearMap.liftBaseChange k (pureZK k M J) (r ⊗ₜ[ℤ] ⟨x⟩) (s ⊗ₜ[ℤ] ⟨y⟩) = _
  rw [LinearMap.liftBaseChange_tmul, LinearMap.smul_apply]
  change r • ((pureZ M J ⟨x⟩).baseChange k (s ⊗ₜ[ℤ] ⟨y⟩)) = _
  rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]
  rfl

lemma gammaBCLin_mem {p q : ℤ} {u : (Line.baseChangeDGMod k M).M}
    (hu : u ∈ (Line.baseChangeDGMod k M).grading p) {v : (baseChangeBimodule k J).rightModule.M}
    (hv : v ∈ (baseChangeBimodule k J).rightModule.grading q) :
    gammaBCLin k M J u v ∈ (Line.baseChangeDGMod k (tensorObj' J M)).grading (p + q) := by
  revert v
  refine bcMod_grading_induction (P := fun u ↦ ∀ {v : (baseChangeBimodule k J).rightModule.M},
    v ∈ (baseChangeBimodule k J).rightModule.grading q →
      gammaBCLin k M J u v ∈ (Line.baseChangeDGMod k (tensorObj' J M)).grading (p + q))
    k M ?_ ?_ hu
  · intro u u' hu hu' v hv
    rw [map_add, LinearMap.add_apply]
    exact add_mem (hu hv) (hu' hv)
  · intro r x hx v hv
    refine bcJ_grading_induction (P := fun v ↦
      gammaBCLin k M J ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩ v ∈ (Line.baseChangeDGMod k (tensorObj' J M)).grading (p + q))
      k J ?_ ?_ hv
    · intro v v' hv hv'
      rw [map_add]
      exact add_mem hv hv'
    · intro s y hy
      rw [gammaBCLin_tmul]
      exact BaseDGModCarrier.tmul_mem_grading (r * s)
        (((tensorDGFunctor J).pure M).map_grading p q ⟨x, hx⟩ ⟨y, hy⟩)

lemma gammaBCLin_d {p : ℤ} {u : (Line.baseChangeDGMod k M).M}
    (hu : u ∈ (Line.baseChangeDGMod k M).grading p) (v : (baseChangeBimodule k J).rightModule.M) :
    (Line.baseChangeDGMod k (tensorObj' J M)).d (gammaBCLin k M J u v) =
      gammaBCLin k M J ((Line.baseChangeDGMod k M).d u) v +
        (p.negOnePow : ℤ) • gammaBCLin k M J u ((baseChangeBimodule k J).rightModule.d v) := by
  revert v
  refine bcMod_grading_induction (P := fun u ↦ ∀ v : (baseChangeBimodule k J).rightModule.M,
    (Line.baseChangeDGMod k (tensorObj' J M)).d (gammaBCLin k M J u v) =
      gammaBCLin k M J ((Line.baseChangeDGMod k M).d u) v +
        (p.negOnePow : ℤ) • gammaBCLin k M J u ((baseChangeBimodule k J).rightModule.d v))
    k M ?_ ?_ hu
  · intro u u' hu hu' v
    rw [map_add, LinearMap.add_apply, map_add, hu, hu']
    simp only [map_add, LinearMap.add_apply, smul_add]
    abel
  · intro r x hx v
    refine bcJ_induction (P := fun v ↦
      (Line.baseChangeDGMod k (tensorObj' J M)).d (gammaBCLin k M J ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩ v) =
        gammaBCLin k M J ((Line.baseChangeDGMod k M).d ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩) v +
          (p.negOnePow : ℤ) • gammaBCLin k M J ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩
            ((baseChangeBimodule k J).rightModule.d v)) k J ?_ ?_ v
    · intro v v' hv hv'
      simp only [map_add] at hv hv' ⊢
      rw [hv, hv', smul_add]
      abel
    · intro s y
      have hd := ((tensorDGFunctor J).pure M).map_d p ⟨x, hx⟩ y
      change (Line.baseChangeDGMod k (tensorObj' J M)).d (gammaBCLin k M J ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩
          ⟨s ⊗ₜ[ℤ] ⟨y⟩⟩) = gammaBCLin k M J (BaseDGModCarrier.diff k M ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩)
          ⟨s ⊗ₜ[ℤ] ⟨y⟩⟩ + (p.negOnePow : ℤ) • gammaBCLin k M J ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩
            (BaseDGModCarrier.diff k J.rightModule ⟨s ⊗ₜ[ℤ] ⟨y⟩⟩)
      rw [BaseDGModCarrier.diff_tmul, BaseDGModCarrier.diff_tmul, gammaBCLin_tmul,
        gammaBCLin_tmul, gammaBCLin_tmul]
      change BaseDGModCarrier.diff k (tensorObj' J M) _ = _
      rw [BaseDGModCarrier.diff_tmul]
      apply BaseDGModCarrier.ext
      change (r * s) ⊗ₜ[ℤ] (⟨(tensorObj' J M).d (((tensorDGFunctor J).pure M).toLinearMap x y)⟩ :
          AsAb (tensorObj' J M).M) = _
      rw [hd]
      change (r * s) ⊗ₜ[ℤ] ((⟨((tensorDGFunctor J).pure M).toLinearMap (M.d x) y⟩ :
          AsAb (tensorObj' J M).M) + (p.negOnePow : ℤ) •
            ⟨((tensorDGFunctor J).pure M).toLinearMap x (J.rightModule.d y)⟩) = _
      rw [TensorProduct.tmul_add]
      exact congrArg (_ + ·) (map_zsmul (TensorProduct.mk ℤ k (AsAb (tensorObj' J M).M) (r * s)) _ _)

lemma gammaBCLin_balance {n p q : ℤ} {a : (Line.baseChangeDGA k B).A}
    (ha : a ∈ (Line.baseChangeDGA k B).grading n) {u : (Line.baseChangeDGMod k M).M}
    (hu : u ∈ (Line.baseChangeDGMod k M).grading p) {v : (baseChangeBimodule k J).rightModule.M}
    (hv : v ∈ (baseChangeBimodule k J).rightModule.grading q) :
    gammaBCLin k M J (MulOpposite.op a • u) v = gammaBCLin k M J u (baseChangeLeftAct k J a v) := by
  revert u v
  refine bcAlg_grading_induction (P := fun a ↦ ∀ {u : (Line.baseChangeDGMod k M).M},
    u ∈ (Line.baseChangeDGMod k M).grading p → ∀ {v : (baseChangeBimodule k J).rightModule.M},
    v ∈ (baseChangeBimodule k J).rightModule.grading q →
      gammaBCLin k M J (MulOpposite.op a • u) v = gammaBCLin k M J u (baseChangeLeftAct k J a v))
    k ?_ ?_ ha
  · intro a a' ha ha' u hu v hv
    rw [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply, ha hu hv, ha' hu hv]
    erw [map_add, LinearMap.add_apply, map_add]
  · intro t b hb u hu
    refine bcMod_grading_induction (P := fun u ↦
      ∀ {v : (baseChangeBimodule k J).rightModule.M},
      v ∈ (baseChangeBimodule k J).rightModule.grading q →
        gammaBCLin k M J (MulOpposite.op (t ⊗ₜ[ℤ] (⟨b⟩ : AsRing B.A)) • u) v =
          gammaBCLin k M J u (baseChangeLeftAct k J (t ⊗ₜ[ℤ] ⟨b⟩) v)) k M ?_ ?_ hu
    · intro u u' hu hu' v hv
      rw [smul_add, map_add, LinearMap.add_apply, hu hv, hu' hv]
      erw [map_add, LinearMap.add_apply]
    · intro r x hx v hv
      refine bcJ_grading_induction (P := fun v ↦
        gammaBCLin k M J (MulOpposite.op (t ⊗ₜ[ℤ] (⟨b⟩ : AsRing B.A)) •
            (⟨r ⊗ₜ[ℤ] ⟨x⟩⟩ : BaseDGModCarrier k M)) v =
          gammaBCLin k M J ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩ (baseChangeLeftAct k J (t ⊗ₜ[ℤ] ⟨b⟩) v)) k J ?_ ?_ hv
      · intro v v' hv hv'
        simp only [map_add] at hv hv' ⊢
        rw [hv, hv']
        erw [map_add (baseChangeLeftAct k J (t ⊗ₜ[ℤ] (⟨b⟩ : AsRing B.A))) v v', map_add]
        rfl
      · intro s y hy
        have hbal := ((tensorDGFunctor J).pure M).balance p q n ⟨x, hx⟩ ⟨y, hy⟩ ⟨b, hb⟩
        rw [bimodule_leftAct_coe] at hbal
        change gammaBCLin k M J (MulOpposite.op (t ⊗ₜ[ℤ] (⟨b⟩ : AsRing B.A)) •
            (⟨r ⊗ₜ[ℤ] ⟨x⟩⟩ : BaseDGModCarrier k M)) ⟨s ⊗ₜ[ℤ] ⟨y⟩⟩ =
          gammaBCLin k M J ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩ (baseChangeLeftAct k J (t ⊗ₜ[ℤ] ⟨b⟩) ⟨s ⊗ₜ[ℤ] ⟨y⟩⟩)
        rw [BaseDGModCarrier.op_tmul_smul_tmul, baseChangeLeftAct_tmul, gammaBCLin_tmul,
          gammaBCLin_tmul]
        change (⟨(t * r * s) ⊗ₜ[ℤ] (⟨((tensorDGFunctor J).pure M).toLinearMap
            (MulOpposite.op b • x) y⟩ : AsAb (tensorObj' J M).M)⟩ :
            BaseDGModCarrier k (tensorObj' J M)) =
          ⟨(r * (t * s)) ⊗ₜ[ℤ] (⟨((tensorDGFunctor J).pure M).toLinearMap x
            (leftActionTotal B B J.rightModule J.leftAction.val b y)⟩ :
              AsAb (tensorObj' J M).M)⟩
        rw [hbal, mul_left_comm, mul_assoc]

lemma gammaBCLin_right (u : (Line.baseChangeDGMod k M).M)
    (v : (baseChangeBimodule k J).rightModule.M) (b : (Line.baseChangeDGA k B).A) :
    gammaBCLin k M J u (MulOpposite.op b • v) = MulOpposite.op b • gammaBCLin k M J u v := by
  induction b using bcAlg_induction k with
  | hadd b b' hb hb' => rw [MulOpposite.op_add, add_smul, add_smul, map_add, hb, hb']
  | htmul t c =>
    induction u using bcMod_induction k M with
    | hadd u u' hu hu' => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hu, hu', smul_add]
    | htmul r x =>
      refine bcJ_induction (P := fun v ↦
        gammaBCLin k M J ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩ (MulOpposite.op (t ⊗ₜ[ℤ] (⟨c⟩ : AsRing B.A)) • v) =
          MulOpposite.op (t ⊗ₜ[ℤ] (⟨c⟩ : AsRing B.A)) • gammaBCLin k M J ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩ v)
        k J ?_ ?_ v
      · intro v v' hv hv'
        rw [smul_add, map_add, map_add, hv, hv', smul_add]
      · intro s y
        change gammaBCLin k M J ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩ (MulOpposite.op (t ⊗ₜ[ℤ] (⟨c⟩ : AsRing B.A)) •
            (⟨s ⊗ₜ[ℤ] ⟨y⟩⟩ : BaseDGModCarrier k J.rightModule)) =
          MulOpposite.op (t ⊗ₜ[ℤ] (⟨c⟩ : AsRing B.A)) • gammaBCLin k M J ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩
            ⟨s ⊗ₜ[ℤ] ⟨y⟩⟩
        rw [BaseDGModCarrier.op_tmul_smul_tmul, gammaBCLin_tmul, gammaBCLin_tmul,
          BaseDGModCarrier.op_tmul_smul_tmul, ((tensorDGFunctor J).pure M).map_right,
          mul_left_comm]

/-- The balanced map `(r ⊗ x, s ⊗ y) ↦ r s ⊗ (x ⊗ y)`. -/
def gammaBC : BalancedBilinearMap (Line.baseChangeDGMod k M) (baseChangeBimodule k J)
    (Line.baseChangeDGMod k (tensorObj' J M)) where
  toLinearMap := gammaBCLin k M J
  map_grading _ _ x y := gammaBCLin_mem k M J x.2 y.2
  map_d _ x y := gammaBCLin_d k M J x.2 y
  balance _ _ _ x y a := gammaBCLin_balance k M J a.2 x.2 y.2
  map_right x y b := gammaBCLin_right k M J x y b

/-- The inverse comparison `(k ⊗ M) ⊗_{k ⊗ B} (k ⊗ J) → k ⊗ (M ⊗_B J)`. -/
def invBC : tensorBC k M J ⟶ Line.baseChangeDGMod k (tensorObj' J M) :=
  ((tensorDGFunctor (baseChangeBimodule k J)).universal _ _ (gammaBC k M J)).exists.choose

lemma invBC_pure (u : (Line.baseChangeDGMod k M).M) (v : (baseChangeBimodule k J).rightModule.M) :
    (invBC k M J).toFun ((pureBC k M J).toLinearMap u v) = gammaBCLin k M J u v :=
  ((tensorDGFunctor (baseChangeBimodule k J)).universal _ _ (gammaBC k M J)).exists.choose_spec u v

lemma invBC_toRBC (x : (tensorObj' J M).M) :
    (invBC k M J).toFun (toRBC k M J x) = incBC k (tensorObj' J M) x := by
  have h : toRestrictBC k M J ≫ restrictBCMap k (invBC k M J) = unitBC k (tensorObj' J M) := by
    refine tensorObj_hom_ext' J M _ _ fun x y ↦ ?_
    change (invBC k M J).toFun (toRBC k M J _) = incBC k (tensorObj' J M) _
    rw [toRBC_pure, invBC_pure]
    change gammaBCLin k M J ⟨(1 : k) ⊗ₜ[ℤ] ⟨x⟩⟩ ⟨(1 : k) ⊗ₜ[ℤ] ⟨y⟩⟩ = _
    rw [gammaBCLin_tmul, one_mul]
    rfl
  exact congrArg (fun f ↦ f.toFun x) h

lemma fwdBC_gamma (u : (Line.baseChangeDGMod k M).M) (v : (baseChangeBimodule k J).rightModule.M) :
    fwdBCLin k M J (gammaBCLin k M J u v) = (pureBC k M J).toLinearMap u v := by
  induction u using bcMod_induction k M with
  | hadd u u' hu hu' => rw [map_add, LinearMap.add_apply, map_add, hu, hu', map_add,
      LinearMap.add_apply]
  | htmul r x =>
    refine bcJ_induction (P := fun v ↦ fwdBCLin k M J (gammaBCLin k M J ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩ v) =
      (pureBC k M J).toLinearMap ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩ v) k J ?_ ?_ v
    · intro v v' hv hv'
      rw [map_add, map_add, hv, hv', map_add]
    · intro s y
      have h1 : (⟨r ⊗ₜ[ℤ] (⟨x⟩ : AsAb M.M)⟩ : (Line.baseChangeDGMod k M).M) = r • incBC k M x :=
        tmul_eq_smul_incBC k M r x
      have h2 : (⟨s ⊗ₜ[ℤ] (⟨y⟩ : AsAb J.rightModule.M)⟩ : (baseChangeBimodule k J).rightModule.M) =
          s • incBCJ k J y := tmul_eq_smul_incBC k J.rightModule s y
      rw [gammaBCLin_tmul, fwdBCLin_tmul, toRBC_pure, h1, h2]
      simp only [map_smul, LinearMap.smul_apply, smul_smul]
      rw [mul_comm]

/-- **Scalar extension commutes with the tensor product.** -/
def tensorBaseChangeIso :
    Line.baseChangeDGMod k (tensorObj' J M) ≅ tensorBC k M J where
  hom := fwdBC k M J
  inv := invBC k M J
  hom_inv_id := by
    apply DifferentialGradedModule.Hom.ext
    apply LinearMap.ext
    intro z
    change (invBC k M J).toFun (fwdBCLin k M J z) = z
    induction z using bcMod_induction k (tensorObj' J M) with
    | hadd u v hu hv => rw [map_add, map_add, hu, hv]
    | htmul r x =>
      rw [fwdBCLin_tmul, map_smul, invBC_toRBC, tmul_eq_smul_incBC]
  inv_hom_id := by
    refine tensorObj_hom_ext' (baseChangeBimodule k J) (Line.baseChangeDGMod k M) _ _
      fun u v ↦ ?_
    change fwdBCLin k M J ((invBC k M J).toFun ((pureBC k M J).toLinearMap u v)) = _
    rw [invBC_pure, fwdBC_gamma]
    rfl

end TensorBaseChange

end IntegralARC.Lift
