module

public import IntegralARC.Line.IntegralDGA
public import IntegralARC.BaseChange.Lattice

/-! # Scalar extension of right DG modules -/

@[expose] public noncomputable section

namespace IntegralARC.Line

open TensorProduct
open IntegralARC.BaseChange

universe u

section BaseChangeDGMod

/-- Wrapper for `R ⊗[ℤ] AsAb M.M` carrying the right `(BaseDGACarrier R T)`-module structure
without typeclass diamonds. -/
@[ext]
structure BaseDGModCarrier (R : Type u) [CommRing R] {T : DifferentialGradedAlgebra.{0, 0} ℤ}
    (M : DifferentialGradedModule.{0, 0, 0} T) : Type u where
  val : R ⊗[ℤ] AsAb M.M

namespace BaseDGModCarrier

variable {R : Type u} [CommRing R] {T : DifferentialGradedAlgebra.{0, 0} ℤ}
  {M : DifferentialGradedModule.{0, 0, 0} T}

instance : AddCommGroup (BaseDGModCarrier R M) :=
  Equiv.addCommGroup
    { toFun := BaseDGModCarrier.val
      invFun := BaseDGModCarrier.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp] lemma val_zero : (0 : BaseDGModCarrier R M).val = 0 := rfl
@[simp] lemma val_add (x y : BaseDGModCarrier R M) : (x + y).val = x.val + y.val := rfl
@[simp] lemma val_zsmul (n : ℤ) (x : BaseDGModCarrier R M) : (n • x).val = n • x.val := rfl

instance : Module R (BaseDGModCarrier R M) where
  smul r x := ⟨r • x.val⟩
  one_smul x := BaseDGModCarrier.ext (one_smul R x.val)
  mul_smul r s x := BaseDGModCarrier.ext (mul_smul r s x.val)
  smul_zero r := BaseDGModCarrier.ext (smul_zero r)
  smul_add r x y := BaseDGModCarrier.ext (smul_add r x.val y.val)
  add_smul r s x := BaseDGModCarrier.ext (add_smul r s x.val)
  zero_smul x := BaseDGModCarrier.ext (zero_smul R x.val)

@[simp] lemma val_smul (r : R) (x : BaseDGModCarrier R M) : (r • x).val = r • x.val := rfl

/-- `R`-linear equivalence `BaseDGModCarrier R M ≃ₗ[R] (R ⊗[ℤ] AsAb M.M)`. -/
def toTensorEquiv : BaseDGModCarrier R M ≃ₗ[R] (R ⊗[ℤ] AsAb M.M) where
  toFun := BaseDGModCarrier.val
  invFun := BaseDGModCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forget scalars on the two carriers before extending the right action. -/
def rightActionZ : (AsRing T.A)ᵐᵒᵖ →ₐ[ℤ] Module.End ℤ (AsAb M.M) :=
  let p : AsRing T.A →+* T.A :=
    { toFun := AsRing.val
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let _ := Module.compHom M.M p.op
  let _ := (AsAb.wrap (X := M.M)).symm.toAddEquiv.module (AsRing T.A)ᵐᵒᵖ
  (Module.toModuleEnd ℤ (S := (AsRing T.A)ᵐᵒᵖ) (AsAb M.M)).toIntAlgHom

/-- Right actions extend just like left actions, with values in the
opposite algebra of endomorphisms. -/
def rightActionHom : (BaseDGACarrier R T)ᵐᵒᵖ →ₐ[R] Module.End R (R ⊗[ℤ] AsAb M.M) :=
  AlgHom.opComm <| BaseMod.extendAction (AlgHom.opComm.symm
    ((Module.End.baseChangeHom ℤ R (AsAb M.M)).comp (rightActionZ (M := M)))).toRingHom

instance instModuleOp : Module (BaseDGACarrier R T)ᵐᵒᵖ (BaseDGModCarrier R M) :=
  letI := Module.compHom (R ⊗[ℤ] AsAb M.M) (rightActionHom (R := R) (M := M)).toRingHom
  (toTensorEquiv (R := R) (M := M)).toAddEquiv.module _

lemma op_tmul_smul_tmul (r s : R) (a : T.A) (m : M.M) :
    MulOpposite.op (r ⊗ₜ[ℤ] (⟨a⟩ : AsRing T.A)) • (⟨s ⊗ₜ[ℤ] ⟨m⟩⟩ : BaseDGModCarrier R M) =
      ⟨(r * s) ⊗ₜ[ℤ] ⟨MulOpposite.op a • m⟩⟩ := by
  apply BaseDGModCarrier.ext
  let ρ := (Module.End.baseChangeHom ℤ R (AsAb M.M)).comp (rightActionZ (M := M))
  let ψ : AsRing T.A →+* (Module.End R (R ⊗[ℤ] AsAb M.M))ᵐᵒᵖ := (AlgHom.opComm.symm ρ).toRingHom
  change (BaseMod.extendAction (R := R) ψ
    (r ⊗ₜ[ℤ] ⟨a⟩)).unop (s ⊗ₜ[ℤ] ⟨m⟩) = (r * s) ⊗ₜ[ℤ] ⟨MulOpposite.op a • m⟩
  refine (congrArg (fun b : (Module.End R (R ⊗[ℤ] AsAb M.M))ᵐᵒᵖ ↦ b.unop (s ⊗ₜ[ℤ] ⟨m⟩))
    (BaseMod.extendAction_tmul ψ r ⟨a⟩)).trans ?_
  change r • (s ⊗ₜ[ℤ] (⟨MulOpposite.op a • m⟩ : AsAb M.M)) =
    (r * s) ⊗ₜ[ℤ] ⟨MulOpposite.op a • m⟩
  rw [TensorProduct.smul_tmul', smul_eq_mul]

instance instIsScalarTower : IsScalarTower R (BaseDGACarrier R T)ᵐᵒᵖ (BaseDGModCarrier R M) where
  smul_assoc r a x := by
    apply BaseDGModCarrier.ext
    change rightActionHom (r • a) x.val = r • (rightActionHom a x.val)
    rw [map_smul]
    rfl

instance instSMulCommClass : SMulCommClass R (BaseDGACarrier R T)ᵐᵒᵖ (BaseDGModCarrier R M) where
  smul_comm r a x := BaseDGModCarrier.ext (map_smul (rightActionHom a) r x.val).symm

/-- `ℤ`-linear subtype inclusion `AsAb (M.grading n) →ₗ[ℤ] AsAb M.M`. -/
def modSubtypeZ (M : DifferentialGradedModule.{0, 0, 0} T) (n : ℤ) :
    AsAb (M.grading n) →ₗ[ℤ] AsAb M.M :=
  ({ toFun := fun x ↦ ⟨x.val.1⟩
     map_zero' := rfl
     map_add' := fun _ _ ↦ rfl } : AsAb (M.grading n) →+ AsAb M.M).toIntLinearMap

/-- `ℤ`-linear projection `AsAb M.M →ₗ[ℤ] AsAb (M.grading n)`. -/
def modProjZ (M : DifferentialGradedModule.{0, 0, 0} T) (n : ℤ) :
    AsAb M.M →ₗ[ℤ] AsAb (M.grading n) :=
  ({ toFun := fun m ↦ ⟨DirectSum.decompose M.grading m.val n⟩
     map_zero' := by apply AsAb.ext; simp
     map_add' := fun m₁ m₂ ↦ by apply AsAb.ext; simp } :
    AsAb M.M →+ AsAb (M.grading n)).toIntLinearMap

/-- `ℤ`-linear differential `AsAb M.M →ₗ[ℤ] AsAb M.M`. -/
def modDiffZ (M : DifferentialGradedModule.{0, 0, 0} T) :
    AsAb M.M →ₗ[ℤ] AsAb M.M :=
  ({ toFun := fun m ↦ ⟨M.d m.val⟩
     map_zero' := AsAb.ext (map_zero M.d)
     map_add' := fun m₁ m₂ ↦ AsAb.ext (map_add M.d m₁.val m₂.val) } :
    AsAb M.M →+ AsAb M.M).toIntLinearMap

lemma modProjZ_comp_subtypeZ (M : DifferentialGradedModule.{0, 0, 0} T) (n : ℤ) :
    (modProjZ M n).comp (modSubtypeZ M n) = LinearMap.id := by
  ext x
  change (DirectSum.decompose M.grading x.val.1 n : M.M) = x.val.1
  exact DirectSum.decompose_of_mem_same M.grading x.val.2

/-- Inclusion `R ⊗[ℤ] AsAb (M.grading n) →ₗ[R] BaseDGModCarrier R M`. -/
def modInclR (R : Type u) [CommRing R] {T : DifferentialGradedAlgebra.{0, 0} ℤ}
    (M : DifferentialGradedModule.{0, 0, 0} T) (n : ℤ) :
    (R ⊗[ℤ] AsAb (M.grading n)) →ₗ[R] BaseDGModCarrier R M :=
  toTensorEquiv.symm.toLinearMap.comp ((modSubtypeZ M n).baseChange R)

lemma modInclR_injective (n : ℤ) : Function.Injective (modInclR R M n) := by
  have hl : Function.LeftInverse (((modProjZ M n).baseChange R).comp toTensorEquiv.toLinearMap)
      (modInclR R M n) := fun x ↦ by
    change (((modProjZ M n).baseChange R).comp ((modSubtypeZ M n).baseChange R)) x = x
    rw [← LinearMap.baseChange_comp, modProjZ_comp_subtypeZ, LinearMap.baseChange_id,
      LinearMap.id_apply]
  exact hl.injective

/-- Degree-`n` graded piece of `BaseDGModCarrier R M`. -/
def grading (R : Type u) [CommRing R] {T : DifferentialGradedAlgebra.{0, 0} ℤ}
    (M : DifferentialGradedModule.{0, 0, 0} T) (n : ℤ) : Submodule R (BaseDGModCarrier R M) :=
  LinearMap.range (modInclR R M n)

/-- Equivalence `(R ⊗[ℤ] AsAb (M.grading n)) ≃ₗ[R] grading R M n`. -/
def gradingEquiv (n : ℤ) : (R ⊗[ℤ] AsAb (M.grading n)) ≃ₗ[R] grading R M n :=
  LinearEquiv.ofInjective (modInclR R M n) (modInclR_injective n)

lemma tmul_mem_grading {n : ℤ} (r : R) {m : M.M} (hm : m ∈ M.grading n) :
    (⟨r ⊗ₜ[ℤ] ⟨m⟩⟩ : BaseDGModCarrier R M) ∈ grading R M n :=
  ⟨r ⊗ₜ[ℤ] ⟨⟨m, hm⟩⟩, rfl⟩

/-- Distribute scalar extension over the homogeneous pieces of the module. -/
instance instDecomposition : DirectSum.Decomposition (grading R M) :=
  letI : Module ℤ M.M := M.module
  letI (i : ℤ) : Module ℤ (M.grading i) := (M.grading i).module
  Grading.decomposition M.grading (grading R M)
    (LinearEquiv.baseChange ℤ R _ _ AsAb.wrap ≪≫ₗ toTensorEquiv.symm)
    (fun n ↦ LinearEquiv.baseChange ℤ R _ _ AsAb.wrap ≪≫ₗ gradingEquiv n)
    (fun _ _ _ ↦ rfl)

/-- Differential on `BaseDGModCarrier R M`. -/
def diff (R : Type u) [CommRing R] {T : DifferentialGradedAlgebra.{0, 0} ℤ}
    (M : DifferentialGradedModule.{0, 0, 0} T) :
    BaseDGModCarrier R M →ₗ[R] BaseDGModCarrier R M :=
  toTensorEquiv.symm.toLinearMap.comp (((modDiffZ M).baseChange R).comp toTensorEquiv.toLinearMap)

lemma diff_tmul (r : R) (m : M.M) :
    diff R M ⟨r ⊗ₜ[ℤ] ⟨m⟩⟩ = ⟨r ⊗ₜ[ℤ] ⟨M.d m⟩⟩ :=
  BaseDGModCarrier.ext (LinearMap.baseChange_tmul (modDiffZ M) r ⟨m⟩)

end BaseDGModCarrier

/-- Base change of a right DG `T`-module `M` to `baseChangeDGA R T`. -/
abbrev baseChangeDGMod (R : Type u) [CommRing R] {T : DifferentialGradedAlgebra.{0, 0} ℤ}
    (M : DifferentialGradedModule.{0, 0, 0} T) :
    DifferentialGradedModule.{u, u, u} (baseChangeDGA R T) where
  M := BaseDGModCarrier R M
  grading := BaseDGModCarrier.grading R M
  d := BaseDGModCarrier.diff R M
  d_comp_d := LinearMap.ext fun x ↦ BaseDGModCarrier.ext <| by
    change (((BaseDGModCarrier.modDiffZ M).baseChange R).comp
      ((BaseDGModCarrier.modDiffZ M).baseChange R)) x.val = 0
    rw [← LinearMap.baseChange_comp]
    have h0 : (BaseDGModCarrier.modDiffZ M).comp (BaseDGModCarrier.modDiffZ M) = 0 :=
      LinearMap.ext fun m ↦ AsAb.ext (congrArg (fun f ↦ f m.val) M.d_comp_d)
    rw [h0, LinearMap.baseChange_zero, LinearMap.zero_apply]
  d_mem n x hx := by
    rcases hx with ⟨u, rfl⟩
    induction u using TensorProduct.inductionOn with
    | tmul r m =>
      change BaseDGModCarrier.diff R M ⟨r ⊗ₜ[ℤ] ⟨m.val.1⟩⟩ ∈ BaseDGModCarrier.grading R M (n + 1)
      rw [BaseDGModCarrier.diff_tmul]
      exact BaseDGModCarrier.tmul_mem_grading r (M.d_mem n m.val.1 m.val.2)
    | add u₁ u₂ h₁ h₂ =>
      rw [map_add, map_add]
      exact add_mem h₁ h₂
  smul_mem n m x a hx ha := by
    rcases hx with ⟨u, rfl⟩
    rcases ha with ⟨v, rfl⟩
    induction u using TensorProduct.inductionOn with
    | tmul s y =>
      induction v using TensorProduct.inductionOn with
      | tmul r b =>
        change MulOpposite.op (r ⊗ₜ[ℤ] (⟨b.val.1⟩ : AsRing T.A)) • (⟨s ⊗ₜ[ℤ] ⟨y.val.1⟩⟩ : BaseDGModCarrier R M) ∈
          BaseDGModCarrier.grading R M (n + m)
        rw [BaseDGModCarrier.op_tmul_smul_tmul]
        exact BaseDGModCarrier.tmul_mem_grading (r * s) (M.smul_mem n m y.val.1 b.val.1 y.val.2 b.val.2)
      | add v₁ v₂ h₁ h₂ =>
        rw [map_add, MulOpposite.op_add, add_smul]
        exact add_mem h₁ h₂
    | add u₁ u₂ h₁ h₂ =>
      rw [map_add, smul_add]
      exact add_mem h₁ h₂
  leibniz n m x a hx ha := by
    rcases hx with ⟨u, rfl⟩
    rcases ha with ⟨v, rfl⟩
    induction u using TensorProduct.inductionOn with
    | tmul s y =>
      induction v using TensorProduct.inductionOn with
      | tmul r b =>
        change BaseDGModCarrier.diff R M (MulOpposite.op (r ⊗ₜ[ℤ] (⟨b.val.1⟩ : AsRing T.A)) •
            (⟨s ⊗ₜ[ℤ] ⟨y.val.1⟩⟩ : BaseDGModCarrier R M)) =
          MulOpposite.op (r ⊗ₜ[ℤ] (⟨b.val.1⟩ : AsRing T.A)) • BaseDGModCarrier.diff R M ⟨s ⊗ₜ[ℤ] ⟨y.val.1⟩⟩ +
            (n.negOnePow : ℤ) • (MulOpposite.op (BaseDGACarrier.diff R T (r ⊗ₜ[ℤ] (⟨b.val.1⟩ : AsRing T.A))) •
              (⟨s ⊗ₜ[ℤ] ⟨y.val.1⟩⟩ : BaseDGModCarrier R M))
        rw [BaseDGModCarrier.op_tmul_smul_tmul, BaseDGModCarrier.diff_tmul,
          BaseDGModCarrier.diff_tmul, BaseDGModCarrier.op_tmul_smul_tmul,
          BaseDGACarrier.diff_tmul, BaseDGModCarrier.op_tmul_smul_tmul]
        have hleib : M.d (MulOpposite.op b.val.1 • y.val.1) =
            MulOpposite.op b.val.1 • M.d y.val.1 +
              (n.negOnePow : ℤ) • (MulOpposite.op (T.d b.val.1) • y.val.1) := by
          have h := M.leibniz n m y.val.1 b.val.1 y.val.2 b.val.2
          have hmod : M.module = AddCommGroup.toIntModule M.M := Subsingleton.elim _ _
          have hsmul : ∀ (k : ℤ) (z : M.M),
              @HSMul.hSMul ℤ M.M M.M (@instHSMul _ _ M.module.toSMul) k z = k • z :=
            fun k z ↦ by rw [hmod]
          simpa [hsmul] using h
        rw [hleib]
        apply BaseDGModCarrier.ext
        have h1 : (⟨MulOpposite.op b.val.1 • M.d y.val.1 +
              (n.negOnePow : ℤ) • (MulOpposite.op (T.d b.val.1) • y.val.1)⟩ : AsAb M.M) =
            ⟨MulOpposite.op b.val.1 • M.d y.val.1⟩ +
              (n.negOnePow : ℤ) • ⟨MulOpposite.op (T.d b.val.1) • y.val.1⟩ := rfl
        rw [BaseDGModCarrier.val_add, BaseDGModCarrier.val_zsmul, h1,
          TensorProduct.tmul_add, TensorProduct.tmul_smul]
      | add v₁ v₂ h₁ h₂ =>
        simp only [map_add, MulOpposite.op_add, add_smul, smul_add, h₁, h₂]
        abel
    | add u₁ u₂ h₁ h₂ =>
      simp only [map_add, smul_add, h₁, h₂]
      abel

instance instIsSupportedInModBaseChangeDGMod (R : Type u) [CommRing R]
    {T : DifferentialGradedAlgebra.{0, 0} ℤ} (M : DifferentialGradedModule.{0, 0, 0} T)
    {d : ℕ} [LineAlg.IsSupportedInMod M d] :
    LineAlg.IsSupportedInMod (baseChangeDGMod R M) d where
  grading_eq_bot n hn := by
    ext x
    simp only [Submodule.mem_bot]
    constructor
    · rintro ⟨u, rfl⟩
      have hbot : M.grading n = ⊥ := LineAlg.IsSupportedInMod.grading_eq_bot n hn
      induction u using TensorProduct.inductionOn with
      | tmul r m =>
        have hm : m.val.1 = 0 := (SetLike.ext_iff.mp hbot m.val.1).mp m.val.2
        apply BaseDGModCarrier.ext
        change r ⊗ₜ[ℤ] (⟨m.val.1⟩ : AsAb M.M) = 0
        rw [hm]; exact TensorProduct.tmul_zero (AsAb M.M) r
      | add u₁ u₂ h₁ h₂ =>
        change BaseDGModCarrier.modInclR R M n (u₁ + u₂) = 0
        rw [map_add, h₁, h₂, add_zero]
    · rintro rfl; exact zero_mem _

lemma baseChangeDGMod_proj_tmul (R : Type u) [CommRing R]
    {T : DifferentialGradedAlgebra.{0, 0} ℤ} (M : DifferentialGradedModule.{0, 0, 0} T)
    {d : ℕ} (i : Fin (d + 1)) (r : R) (m : M.M) :
    LineAlg.OfDG.proj (d := d) (baseChangeDGMod R M) i ⟨r ⊗ₜ[ℤ] ⟨m⟩⟩ =
      ⟨r ⊗ₜ[ℤ] ⟨LineAlg.OfDG.proj (d := d) M i m⟩⟩ := by
  let : Module ℤ M.M := M.module
  let (i : ℤ) : Module ℤ (M.grading i) := (M.grading i).module
  exact congrArg Subtype.val (Grading.split_tmul M.grading (BaseDGModCarrier.grading R M)
    (LinearEquiv.baseChange ℤ R _ _ AsAb.wrap ≪≫ₗ BaseDGModCarrier.toTensorEquiv.symm)
    (fun n ↦ LinearEquiv.baseChange ℤ R _ _ AsAb.wrap ≪≫ₗ BaseDGModCarrier.gradingEquiv n)
    r m (-(i.val : ℤ)))

end BaseChangeDGMod

end IntegralARC.Line
