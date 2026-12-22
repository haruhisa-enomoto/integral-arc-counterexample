module

public import IntegralARC.Kernel.CornerAdj

/-! # Scalar extension commutes with exterior products on the left factor

For DG algebras `A₁, A₂` over `ℤ`, modules `V` over `A₁` and `Z` over `A₂`, and a commutative
ring `k`, the restriction of `k ⊗ (V ⊠ Z)` to `A₁ ⊗ A₂` is strictly isomorphic to
`(k ⊗ V)|_{A₁} ⊠ Z`. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule MulOpposite IntegralARC.Lift IntegralARC.Line
open DifferentialGraded DifferentialGradedAlgebra
open scoped TensorProduct

/-- A bi-additive map lifts to the tensor product over `ℤ`, for any `ℤ`-module structures. -/
def intLift {X Y P : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup P]
    {iX : Module ℤ X} {iY : Module ℤ Y} {iT : Module ℤ (@TensorProduct ℤ _ X Y _ _ iX iY)}
    {iP : Module ℤ P} (f : X →+ Y →+ P) :
    @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) (@TensorProduct ℤ _ X Y _ _ iX iY) P _ _ iT iP :=
  intLin (@TensorProduct.liftAddHom ℤ _ X Y P _ _ _ iX iY f (fun c x y ↦ by
    clear iT
    obtain rfl := Subsingleton.elim iX (AddCommGroup.toIntModule X)
    obtain rfl := Subsingleton.elim iY (AddCommGroup.toIntModule Y)
    rw [map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply]))

theorem intLift_tmul {X Y P : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup P]
    {iX : Module ℤ X} {iY : Module ℤ Y} {iT : Module ℤ (@TensorProduct ℤ _ X Y _ _ iX iY)}
    {iP : Module ℤ P} (f : X →+ Y →+ P) (x : X) (y : Y) :
    @intLift X Y P _ _ _ iX iY iT iP f (@TensorProduct.tmul ℤ _ X Y _ _ iX iY x y) = f x y :=
  rfl

/-- A bi-additive map lifts additively to the tensor product over `ℤ`, for any `ℤ`-module
structures. -/
def intLiftAdd {X Y P : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup P]
    {iX : Module ℤ X} {iY : Module ℤ Y} (f : X →+ Y →+ P) :
    @TensorProduct ℤ _ X Y _ _ iX iY →+ P :=
  @TensorProduct.liftAddHom ℤ _ X Y P _ _ _ iX iY f (fun c x y ↦ by
    obtain rfl := Subsingleton.elim iX (AddCommGroup.toIntModule X)
    obtain rfl := Subsingleton.elim iY (AddCommGroup.toIntModule Y)
    rw [map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply])

theorem intLiftAdd_tmul {X Y P : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup P]
    {iX : Module ℤ X} {iY : Module ℤ Y} (f : X →+ Y →+ P) (x : X) (y : Y) :
    @intLiftAdd X Y P _ _ _ iX iY f (@TensorProduct.tmul ℤ _ X Y _ _ iX iY x y) = f x y :=
  rfl

/-- A pure tensor of an exterior product. -/
abbrev extT {R : Type} [CommRing R] {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (m₁ : M₁.M) (m₂ : M₂.M) : (dgExtModule M₁ M₂).M :=
  m₁ ⊗ₜ[R] m₂

/-- A pure tensor of a tensor product of DG algebras. -/
abbrev ttA {R : Type} [CommRing R] {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R} (a₁ : A₁.A)
    (a₂ : A₂.A) : (tensorProduct A₁ A₂).A :=
  GradedTensorProduct.of R A₁.grading A₂.grading (a₁ ⊗ₜ[R] a₂)

section ExtT

variable {R : Type} [CommRing R] {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
  (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)

theorem extT_zero_left (m₂ : M₂.M) : extT M₁ M₂ 0 m₂ = 0 := TensorProduct.zero_tmul _ _
theorem extT_zero_right (m₁ : M₁.M) : extT M₁ M₂ m₁ 0 = 0 := TensorProduct.tmul_zero _ _
theorem extT_add_left (m₁ m₁' : M₁.M) (m₂ : M₂.M) :
    extT M₁ M₂ (m₁ + m₁') m₂ = extT M₁ M₂ m₁ m₂ + extT M₁ M₂ m₁' m₂ := TensorProduct.add_tmul _ _ _
theorem extT_add_right (m₁ : M₁.M) (m₂ m₂' : M₂.M) :
    extT M₁ M₂ m₁ (m₂ + m₂') = extT M₁ M₂ m₁ m₂ + extT M₁ M₂ m₁ m₂' := TensorProduct.tmul_add _ _ _

/-- Induction on an exterior product over homogeneous pure tensors. -/
theorem extInduction {P : (dgExtModule M₁ M₂).M → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (htmul : ∀ (p q : ℤ) (m₁ : M₁.M) (m₂ : M₂.M), m₁ ∈ M₁.grading p → m₂ ∈ M₂.grading q →
      P (extT M₁ M₂ m₁ m₂))
    (x : (dgExtModule M₁ M₂).M) : P x := by
  change M₁.M ⊗[R] M₂.M at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact hadd _ _ hx hy
  | tmul m₁ m₂ =>
    induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
    | zero => rw [TensorProduct.zero_tmul]; exact h0
    | add a b ha hb => rw [TensorProduct.add_tmul]; exact hadd _ _ ha hb
    | @homogeneous p m₁ =>
      induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
      | zero => rw [TensorProduct.tmul_zero]; exact h0
      | add a b ha hb => rw [TensorProduct.tmul_add]; exact hadd _ _ ha hb
      | @homogeneous q m₂ => exact htmul p q m₁ m₂ m₁.2 m₂.2

theorem extT_smul {r q : ℤ} (a₁ : A₁.A) (ha₁ : a₁ ∈ A₁.grading r) (a₂ : A₂.A) (m₁ : M₁.M)
    (m₂ : M₂.M) (hm₂ : m₂ ∈ M₂.grading q) :
    letI := (dgExtModule M₁ M₂).rmodule
    op (ttA a₁ a₂) • extT M₁ M₂ m₁ m₂ =
      ((r * q).negOnePow : ℤ) • extT M₁ M₂ (op a₁ • m₁) (op a₂ • m₂) :=
  dgExtModule_smul_tmul M₁ M₂ ⟨a₁, ha₁⟩ a₂ m₁ ⟨m₂, hm₂⟩

theorem extT_mem {p q : ℤ} {m₁ : M₁.M} {m₂ : M₂.M} (h₁ : m₁ ∈ M₁.grading p)
    (h₂ : m₂ ∈ M₂.grading q) : extT M₁ M₂ m₁ m₂ ∈ (dgExtModule M₁ M₂).grading (p + q) :=
  dgExtTmul_mem M₁ M₂ h₁ h₂

theorem extT_d {p : ℤ} (m₁ : M₁.M) (h₁ : m₁ ∈ M₁.grading p) (m₂ : M₂.M) :
    (dgExtModule M₁ M₂).d (extT M₁ M₂ m₁ m₂) =
      extT M₁ M₂ (M₁.d m₁) m₂ + (p.negOnePow : ℤ) • extT M₁ M₂ m₁ (M₂.d m₂) :=
  dgExtDifferential_tmul M₁ M₂ p ⟨m₁, h₁⟩ m₂

end ExtT

variable (k : Type) [CommRing k] {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} ℤ}
  (V : DifferentialGradedModule.{0, 0, 0} A₁) (Z : DifferentialGradedModule.{0, 0, 0} A₂)

/-- A pure tensor of the restricted scalar extension. -/
abbrev bcEl {A : DifferentialGradedAlgebra.{0, 0} ℤ} (M : DifferentialGradedModule.{0, 0, 0} A)
    (r : k) (m : M.M) : (restrictBC k (baseChangeDGMod k M)).M :=
  (⟨r ⊗ₜ[ℤ] (⟨m⟩ : AsAb M.M)⟩ : BaseDGModCarrier k M)

/-- The map `v ↦ v ⊗ z`. -/
def iotaZ (z : Z.M) : AsAb V.M →ₗ[ℤ] AsAb (dgExtModule V Z).M :=
  intLin
    { toFun := fun v ↦ ⟨extT V Z v.val z⟩
      map_zero' := AsAb.ext (extT_zero_left V Z z)
      map_add' := fun _ _ ↦ AsAb.ext (extT_add_left V Z _ _ z) }

theorem iotaZ_add (z z' : Z.M) : iotaZ V Z (z + z') = iotaZ V Z z + iotaZ V Z z' :=
  LinearMap.ext fun _ ↦ AsAb.ext (extT_add_right V Z _ _ _)

theorem iotaZ_zero : iotaZ V Z 0 = 0 :=
  LinearMap.ext fun _ ↦ AsAb.ext (extT_zero_right V Z _)

/-- The bi-additive comparison `x, z ↦ x ⊗ z`. -/
def bcExtBi : BaseDGModCarrier k V →+ Z.M →+ BaseDGModCarrier k (dgExtModule V Z) where
  toFun x :=
    { toFun := fun z ↦ ⟨((iotaZ V Z z).lTensor k) x.val⟩
      map_zero' := BaseDGModCarrier.ext (by
        change ((iotaZ V Z 0).lTensor k) x.val = 0
        rw [iotaZ_zero, LinearMap.lTensor_zero, LinearMap.zero_apply])
      map_add' := fun z z' ↦ BaseDGModCarrier.ext (by
        change ((iotaZ V Z (z + z')).lTensor k) x.val = ((iotaZ V Z z).lTensor k) x.val +
          ((iotaZ V Z z').lTensor k) x.val
        rw [iotaZ_add, LinearMap.lTensor_add, LinearMap.add_apply]) }
  map_zero' := AddMonoidHom.ext fun z ↦ BaseDGModCarrier.ext (map_zero _)
  map_add' x y := AddMonoidHom.ext fun z ↦ BaseDGModCarrier.ext (map_add _ _ _)

/-- The comparison on carriers. -/
def bcExtLin : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ)
    (dgExtModule (restrictBC k (baseChangeDGMod k V)) Z).M
    (restrictBC k (baseChangeDGMod k (dgExtModule V Z))).M _ _
    (dgExtModule (restrictBC k (baseChangeDGMod k V)) Z).module
    (restrictBC k (baseChangeDGMod k (dgExtModule V Z))).module :=
  intLift (bcExtBi k V Z)

theorem bcExtLin_tmul (r : k) (v : V.M) (z : Z.M) :
    bcExtLin k V Z (extT (restrictBC k (baseChangeDGMod k V)) Z (bcEl k V r v) z) =
      bcEl k (dgExtModule V Z) r (extT V Z v z) :=
  intLift_tmul _ _ _

end IntegralARC.Kernel

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule MulOpposite IntegralARC.Lift IntegralARC.Line
open DifferentialGraded DifferentialGradedAlgebra
open scoped TensorProduct

variable (k : Type) [CommRing k] {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} ℤ}
  (V : DifferentialGradedModule.{0, 0, 0} A₁) (Z : DifferentialGradedModule.{0, 0, 0} A₂)

theorem bc_tmul_zsmul (r : k) (n : ℤ) (t : (dgExtModule V Z).M) :
    bcEl k (dgExtModule V Z) r (n • t) = n • bcEl k (dgExtModule V Z) r t := by
  apply BaseDGModCarrier.ext
  change (TensorProduct.mk ℤ k (AsAb (dgExtModule V Z).M) r) (n • (⟨t⟩ : AsAb _)) =
    n • (TensorProduct.mk ℤ k (AsAb (dgExtModule V Z).M) r) (⟨t⟩ : AsAb _)
  rw [map_zsmul]

theorem bcEl_smul {A : DifferentialGradedAlgebra.{0, 0} ℤ} (M : DifferentialGradedModule.{0, 0, 0} A)
    (a : A.A) (r : k) (m : M.M) : op a • bcEl k M r m = bcEl k M r (op a • m) := by
  rw [restrictBC_smul, baseIncl_apply]
  have := BaseDGModCarrier.op_tmul_smul_tmul (M := M) (1 : k) r a m
  rw [one_mul] at this
  exact this

theorem bcExt_act_gen {p q : ℤ} (a₁ : A₁.A) (ha₁ : a₁ ∈ A₁.grading p) (a₂ : A₂.A) (r : k)
    (v : V.M) (z : Z.M) (hz : z ∈ Z.grading q) :
    letI := (dgExtModule (restrictBC k (baseChangeDGMod k V)) Z).rmodule
    letI := (restrictBC k (baseChangeDGMod k (dgExtModule V Z))).rmodule
    bcExtLin k V Z (op (ttA a₁ a₂) • extT (restrictBC k (baseChangeDGMod k V)) Z
          (bcEl k V r v) z) =
      op (ttA a₁ a₂) • bcExtLin k V Z (extT (restrictBC k (baseChangeDGMod k V)) Z
          (bcEl k V r v) z) := by
  rw [extT_smul _ _ a₁ ha₁ a₂ _ z hz, map_zsmul, bcEl_smul, bcExtLin_tmul, bcExtLin_tmul, bcEl_smul,
    extT_smul _ _ a₁ ha₁ a₂ _ z hz, bc_tmul_zsmul]

theorem bcEl_add {A : DifferentialGradedAlgebra.{0, 0} ℤ} (M : DifferentialGradedModule.{0, 0, 0} A)
    (r : k) (m m' : M.M) : bcEl k M r (m + m') = bcEl k M r m + bcEl k M r m' :=
  BaseDGModCarrier.ext (TensorProduct.tmul_add _ _ _)

theorem bcEl_d {A : DifferentialGradedAlgebra.{0, 0} ℤ} (M : DifferentialGradedModule.{0, 0, 0} A)
    (r : k) (m : M.M) :
    (restrictBC k (baseChangeDGMod k M)).d (bcEl k M r m) = bcEl k M r (M.d m) :=
  BaseDGModCarrier.diff_tmul r m

theorem bcEl_mem {A : DifferentialGradedAlgebra.{0, 0} ℤ} (M : DifferentialGradedModule.{0, 0, 0} A)
    (r : k) {n : ℤ} {m : M.M} (hm : m ∈ M.grading n) :
    bcEl k M r m ∈ (restrictBC k (baseChangeDGMod k M)).grading n :=
  BaseDGModCarrier.tmul_mem_grading r hm

theorem rbc_grading_induction {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    (M : DifferentialGradedModule.{0, 0, 0} A) {p : ℤ}
    {P : (restrictBC k (baseChangeDGMod k M)).M → Prop} (hadd : ∀ u v, P u → P v → P (u + v))
    (htmul : ∀ (r : k) (m : M.M), m ∈ M.grading p → P (bcEl k M r m))
    {u : (restrictBC k (baseChangeDGMod k M)).M}
    (hu : u ∈ (restrictBC k (baseChangeDGMod k M)).grading p) : P u :=
  bcMod_grading_induction k M hadd htmul hu

/-- **The comparison `(k ⊗ V)|_{A₁} ⊠ Z ⟶ (k ⊗ (V ⊠ Z))|_{A₁ ⊗ A₂}`.** -/
def bcExtHom : dgExtModule (restrictBC k (baseChangeDGMod k V)) Z ⟶
    restrictBC k (baseChangeDGMod k (dgExtModule V Z)) where
  toFun := bcExtLin k V Z
  map_smul x a := by
    induction a using dgaTensor_induction A₁ A₂ with
    | hzero => rw [MulOpposite.op_zero, zero_smul, zero_smul, map_zero]
    | hadd a b ha hb => rw [MulOpposite.op_add, add_smul, add_smul, map_add, ha, hb]
    | htmul r s a₁ a₂ =>
      change bcExtLin k V Z (op (ttA a₁.1 a₂.1) • x) = op (ttA a₁.1 a₂.1) • bcExtLin k V Z x
      induction x using extInduction (restrictBC k (baseChangeDGMod k V)) Z with
      | h0 => rw [smul_zero, map_zero, smul_zero]
      | hadd x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
      | htmul p q m₁ m₂ hm₁ hm₂ =>
        refine rbc_grading_induction (P := fun m₁ ↦ bcExtLin k V Z
            (op (ttA a₁.1 a₂.1) • extT (restrictBC k (baseChangeDGMod k V)) Z m₁ m₂) =
            op (ttA a₁.1 a₂.1) • bcExtLin k V Z (extT (restrictBC k (baseChangeDGMod k V)) Z m₁ m₂))
          k V ?_ ?_ hm₁
        · intro u v hu hv
          rw [extT_add_left, smul_add, map_add, hu, hv, map_add, smul_add]
        · intro r v _
          exact bcExt_act_gen k V Z a₁.1 a₁.2 a₂.1 r v m₂ hm₂
  map_grading n x hx := by
    refine Submodule.span_induction (p := fun x _ ↦ bcExtLin k V Z x ∈
        (restrictBC k (baseChangeDGMod k (dgExtModule V Z))).grading n)
      ?_ (by simp only [map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hx
    rintro _ ⟨p, q, m₁, m₂, hm₁, hm₂, hpq, rfl⟩
    refine rbc_grading_induction (P := fun m₁ ↦ bcExtLin k V Z
        (extT (restrictBC k (baseChangeDGMod k V)) Z m₁ m₂) ∈
          (restrictBC k (baseChangeDGMod k (dgExtModule V Z))).grading n) k V ?_ ?_ hm₁
    · intro u v hu hv
      rw [extT_add_left, map_add]
      exact add_mem hu hv
    · intro r v hv
      rw [bcExtLin_tmul, ← hpq]
      exact bcEl_mem k _ r (extT_mem V Z hv hm₂)
  map_d := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply]
    induction x using extInduction (restrictBC k (baseChangeDGMod k V)) Z with
    | h0 => rw [map_zero, map_zero, map_zero]
    | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | htmul p q m₁ m₂ hm₁ _ =>
      rw [extT_d _ _ m₁ hm₁]
      refine rbc_grading_induction (P := fun m₁ ↦ bcExtLin k V Z
          (extT (restrictBC k (baseChangeDGMod k V)) Z
            ((restrictBC k (baseChangeDGMod k V)).d m₁) m₂ +
            (p.negOnePow : ℤ) • extT (restrictBC k (baseChangeDGMod k V)) Z m₁ (Z.d m₂)) =
          (restrictBC k (baseChangeDGMod k (dgExtModule V Z))).d
            (bcExtLin k V Z (extT (restrictBC k (baseChangeDGMod k V)) Z m₁ m₂))) k V ?_ ?_ hm₁
      · intro u v hu hv
        rw [(restrictBC k (baseChangeDGMod k V)).d.map_add u v, extT_add_left, extT_add_left,
          extT_add_left]
        simp only [map_add, smul_add] at hu hv ⊢
        rw [← hu, ← hv]
        abel
      · intro r v hv
        rw [map_add, map_zsmul, bcEl_d, bcExtLin_tmul, bcExtLin_tmul, bcExtLin_tmul, bcEl_d,
          extT_d _ _ v hv, bcEl_add, bc_tmul_zsmul]

/-- The pieces of the inverse: `v, z ↦ (r ⊗ v) ⊗ z`. -/
def bcExtInvG (r : k) : V.M →+ Z.M →+ (dgExtModule (restrictBC k (baseChangeDGMod k V)) Z).M where
  toFun v :=
    { toFun := fun z ↦ extT (restrictBC k (baseChangeDGMod k V)) Z (bcEl k V r v) z
      map_zero' := extT_zero_right _ _ _
      map_add' := fun z z' ↦ extT_add_right _ _ _ _ _ }
  map_zero' := AddMonoidHom.ext fun z ↦ by
    change extT _ Z (bcEl k V r 0) z = 0
    rw [show bcEl k V r 0 = 0 from BaseDGModCarrier.ext (by
      change r ⊗ₜ[ℤ] (⟨0⟩ : AsAb V.M) = 0
      exact TensorProduct.tmul_zero _ _)]
    exact extT_zero_left _ _ _
  map_add' v v' := AddMonoidHom.ext fun z ↦ by
    change extT _ Z (bcEl k V r (v + v')) z = extT _ Z (bcEl k V r v) z + extT _ Z (bcEl k V r v') z
    rw [bcEl_add, extT_add_left]

/-- The inverse comparison on a pure scalar. -/
def bcExtInvR (r : k) : AsAb (dgExtModule V Z).M →+
    (dgExtModule (restrictBC k (baseChangeDGMod k V)) Z).M where
  toFun t := intLiftAdd (iX := V.module) (iY := Z.module) (bcExtInvG k V Z r) t.val
  map_zero' := map_zero _
  map_add' t t' := map_add _ t.val t'.val

theorem bcExtInvR_extT (r : k) (v : V.M) (z : Z.M) :
    bcExtInvR k V Z r ⟨extT V Z v z⟩ =
      extT (restrictBC k (baseChangeDGMod k V)) Z (bcEl k V r v) z := rfl

theorem bcExtInvR_add (r r' : k) (t : AsAb (dgExtModule V Z).M) :
    bcExtInvR k V Z (r + r') t = bcExtInvR k V Z r t + bcExtInvR k V Z r' t := by
  obtain ⟨t⟩ := t
  induction t using extInduction V Z with
  | h0 => exact (by rw [show (⟨0⟩ : AsAb (dgExtModule V Z).M) = 0 from rfl, map_zero, map_zero,
      map_zero, add_zero])
  | hadd x y hx hy =>
    rw [show (⟨x + y⟩ : AsAb (dgExtModule V Z).M) = ⟨x⟩ + ⟨y⟩ from rfl, map_add, map_add,
      map_add, hx, hy]
    abel
  | htmul p q v z _ _ =>
    rw [bcExtInvR_extT, bcExtInvR_extT, bcExtInvR_extT]
    rw [show bcEl k V (r + r') v = bcEl k V r v + bcEl k V r' v from
      BaseDGModCarrier.ext (TensorProduct.add_tmul _ _ _), extT_add_left]

/-- The inverse comparison on carriers. -/
def bcExtInvLin : (restrictBC k (baseChangeDGMod k (dgExtModule V Z))).M →+
    (dgExtModule (restrictBC k (baseChangeDGMod k V)) Z).M where
  toFun x := intLiftAdd
    { toFun := fun r ↦ bcExtInvR k V Z r
      map_zero' := AddMonoidHom.ext fun t ↦ by
        obtain ⟨t⟩ := t
        induction t using extInduction V Z with
        | h0 => exact map_zero _
        | hadd x y hx hy =>
          change bcExtInvR k V Z 0 (⟨x⟩ + ⟨y⟩) = 0
          rw [map_add]
          rw [show bcExtInvR k V Z 0 ⟨x⟩ = 0 from hx, show bcExtInvR k V Z 0 ⟨y⟩ = 0 from hy,
            add_zero]
        | htmul p q v z _ _ =>
          change bcExtInvR k V Z 0 ⟨extT V Z v z⟩ = 0
          rw [bcExtInvR_extT, show bcEl k V 0 v = 0 from BaseDGModCarrier.ext
            (TensorProduct.zero_tmul _ _), extT_zero_left]
      map_add' := fun r r' ↦ AddMonoidHom.ext fun t ↦ bcExtInvR_add k V Z r r' t }
      (show BaseDGModCarrier k (dgExtModule V Z) from x).val
  map_zero' := map_zero _
  map_add' x y := map_add _ (show BaseDGModCarrier k (dgExtModule V Z) from x).val
    (show BaseDGModCarrier k (dgExtModule V Z) from y).val

theorem bcExtInvLin_bcEl (r : k) (v : V.M) (z : Z.M) :
    bcExtInvLin k V Z (bcEl k (dgExtModule V Z) r (extT V Z v z)) =
      extT (restrictBC k (baseChangeDGMod k V)) Z (bcEl k V r v) z := rfl

theorem bcExtInv_left (x : (dgExtModule (restrictBC k (baseChangeDGMod k V)) Z).M) :
    bcExtInvLin k V Z (bcExtLin k V Z x) = x := by
  induction x using extInduction (restrictBC k (baseChangeDGMod k V)) Z with
  | h0 => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | htmul p q m₁ m₂ hm₁ _ =>
    refine rbc_grading_induction (P := fun m₁ ↦ bcExtInvLin k V Z (bcExtLin k V Z
        (extT (restrictBC k (baseChangeDGMod k V)) Z m₁ m₂)) =
        extT (restrictBC k (baseChangeDGMod k V)) Z m₁ m₂) k V ?_ ?_ hm₁
    · intro u v hu hv
      rw [extT_add_left, map_add, map_add, hu, hv]
    · intro r v _
      rw [bcExtLin_tmul, bcExtInvLin_bcEl]

theorem rbc_induction {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    (M : DifferentialGradedModule.{0, 0, 0} A)
    {P : (restrictBC k (baseChangeDGMod k M)).M → Prop} (hadd : ∀ u v, P u → P v → P (u + v))
    (htmul : ∀ (r : k) (m : M.M), P (bcEl k M r m))
    (u : (restrictBC k (baseChangeDGMod k M)).M) : P u :=
  bcMod_induction k M hadd htmul u

theorem bcExtInv_right (y : (restrictBC k (baseChangeDGMod k (dgExtModule V Z))).M) :
    bcExtLin k V Z (bcExtInvLin k V Z y) = y := by
  induction y using rbc_induction k (dgExtModule V Z) with
  | hadd u v hu hv => rw [map_add, map_add, hu, hv]
  | htmul r t =>
    induction t using extInduction V Z with
    | h0 =>
      rw [show bcEl k (dgExtModule V Z) r 0 = 0 from BaseDGModCarrier.ext
        (TensorProduct.tmul_zero _ _), map_zero, map_zero]
    | hadd x y hx hy => rw [bcEl_add, map_add, map_add, hx, hy]
    | htmul p q v z _ _ => rw [bcExtInvLin_bcEl, bcExtLin_tmul]

instance : IsIso (bcExtHom k V Z) :=
  isIso_of_bijective _ ⟨Function.LeftInverse.injective (g := bcExtInvLin k V Z) (bcExtInv_left k V Z),
    Function.RightInverse.surjective (g := bcExtInvLin k V Z) (bcExtInv_right k V Z)⟩

/-- **`(k ⊗ V)|_{A₁} ⊠ Z ≅ (k ⊗ (V ⊠ Z))|_{A₁ ⊗ A₂}`.** -/
def bcExtIso : dgExtModule (restrictBC k (baseChangeDGMod k V)) Z ≅
    restrictBC k (baseChangeDGMod k (dgExtModule V Z)) :=
  asIso (bcExtHom k V Z)

end IntegralARC.Kernel
