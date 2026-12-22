module

public import IntegralARC.Kernel.ExtKunneth
public import IntegralARC.Kernel.VertexCharacter

/-! # Vertex filtrations of bimodules

A directed family of idempotents of one factor of `A₁ ⊗ A₂` is a directed family of `A₁ ⊗ A₂`
(`DirectedIdems.tensorRight`, `DirectedIdems.tensorLeft`). A DG `A₁ ⊗ A₂`-module on which `A₂`
acts through a character `χ` is the exterior product of its restriction to `A₁` with the
character module (`scalarRightIso`), and symmetrically (`scalarLeftIso`). The vertex corners of
the filtration by the idempotents `1 ⊗ e_k` of a finite directed `B` are of this form, with the
simple module `S_k` (`cornerRightIso`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule MulOpposite IntegralARC.Lift
open DifferentialGraded DifferentialGradedAlgebra
open scoped TensorProduct DirectSum

variable {R : Type} [CommRing R]

section TensorMul

variable {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}

/-- Multiplying pure tensors has no sign when the first right factor has degree zero. -/
theorem tmul_mul_tmul_of_right (a₁ a₂ : A₁.A) (b₁ b₂ : A₂.A) (hb₁ : b₁ ∈ A₂.grading 0) :
    ((a₁ ᵍ⊗ₜ[R] b₁ : A₁.grading ᵍ⊗[R] A₂.grading) * (a₂ ᵍ⊗ₜ[R] b₂)) =
      ((a₁ * a₂) ᵍ⊗ₜ[R] (b₁ * b₂) : A₁.grading ᵍ⊗[R] A₂.grading) := by
  induction a₂ using DirectSum.Decomposition.inductionOn A₁.grading with
  | zero => simp [GradedTensorProduct.tmul]
  | add x y hx hy =>
    simp only [GradedTensorProduct.tmul, TensorProduct.add_tmul, map_add, mul_add] at hx hy ⊢
    rw [hx, hy]
  | @homogeneous p a₂ =>
    simpa using GradedTensorProduct.tmul_coe_mul_coe_tmul A₁.grading A₂.grading a₁ ⟨b₁, hb₁⟩ a₂ b₂

/-- Multiplying pure tensors has no sign when the second left factor has degree zero. -/
theorem tmul_mul_tmul_of_left (a₁ a₂ : A₁.A) (b₁ b₂ : A₂.A) (ha₂ : a₂ ∈ A₁.grading 0) :
    ((a₁ ᵍ⊗ₜ[R] b₁ : A₁.grading ᵍ⊗[R] A₂.grading) * (a₂ ᵍ⊗ₜ[R] b₂)) =
      ((a₁ * a₂) ᵍ⊗ₜ[R] (b₁ * b₂) : A₁.grading ᵍ⊗[R] A₂.grading) := by
  induction b₁ using DirectSum.Decomposition.inductionOn A₂.grading with
  | zero => simp [GradedTensorProduct.tmul]
  | add x y hx hy =>
    simp only [GradedTensorProduct.tmul, TensorProduct.tmul_add, map_add, add_mul] at hx hy ⊢
    rw [hx, hy]
  | @homogeneous q b₁ =>
    simpa using GradedTensorProduct.tmul_coe_mul_coe_tmul A₁.grading A₂.grading a₁ b₁ ⟨a₂, ha₂⟩ b₂

theorem tmul_zero_right (a : A₁.A) :
    ((a ᵍ⊗ₜ[R] (0 : A₂.A)) : A₁.grading ᵍ⊗[R] A₂.grading) = 0 := by
  rw [GradedTensorProduct.tmul, TensorProduct.tmul_zero, map_zero]

theorem tmul_zero_left (b : A₂.A) :
    (((0 : A₁.A) ᵍ⊗ₜ[R] b) : A₁.grading ᵍ⊗[R] A₂.grading) = 0 := by
  rw [GradedTensorProduct.tmul, TensorProduct.zero_tmul, map_zero]

end TensorMul

namespace DirectedIdems

variable {n : ℕ}

/-- The idempotents `1 ⊗ ε_v` of `A₁ ⊗ A₂`. -/
def tensorRight (A₁ : DifferentialGradedAlgebra.{0, 0} R) {A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (E : DirectedIdems A₂ n) : DirectedIdems (tensorProduct A₁ A₂) n where
  ε v := ((1 : A₁.A) ᵍ⊗ₜ[R] E.ε v : A₁.grading ᵍ⊗[R] A₂.grading)
  mul i j := by
    change ((1 : A₁.A) ᵍ⊗ₜ[R] E.ε i : A₁.grading ᵍ⊗[R] A₂.grading) * ((1 : A₁.A) ᵍ⊗ₜ[R] E.ε j) = _
    rw [tmul_mul_tmul_of_right _ _ _ _ (E.mem i), one_mul, E.mul]
    split_ifs
    · rfl
    · exact tmul_zero_right _
  sum := by
    change ∑ v, GradedTensorProduct.of R A₁.grading A₂.grading ((1 : A₁.A) ⊗ₜ[R] E.ε v) = 1
    rw [← map_sum, ← TensorProduct.tmul_sum, E.sum]
    rfl
  mem v := by
    simpa using tmul_mem_grading A₁ A₂ 0 0 1 (E.ε v) (SetLike.one_mem_graded A₁.grading) (E.mem v)
  d_eq v := by
    have h := includeRight_map_d A₁ A₂ (E.ε v)
    rw [E.d_eq, map_zero] at h
    exact h.symm
  directed i j hij a := by
    induction a using dgaTensor_induction A₁ A₂ with
    | hzero => rw [mul_zero, zero_mul]
    | hadd x y hx hy => rw [mul_add, add_mul, hx, hy, add_zero]
    | htmul m l a b =>
      change ((1 : A₁.A) ᵍ⊗ₜ[R] E.ε i : A₁.grading ᵍ⊗[R] A₂.grading) *
        ((a : A₁.A) ᵍ⊗ₜ[R] b.1 : A₁.grading ᵍ⊗[R] A₂.grading) *
        ((1 : A₁.A) ᵍ⊗ₜ[R] E.ε j : A₁.grading ᵍ⊗[R] A₂.grading) = 0
      rw [tmul_mul_tmul_of_right _ _ _ _ (E.mem i),
        tmul_mul_tmul_of_left _ _ _ _ (SetLike.one_mem_graded A₁.grading), E.directed i j hij]
      exact tmul_zero_right _

theorem tensorRight_ε (A₁ : DifferentialGradedAlgebra.{0, 0} R)
    {A₂ : DifferentialGradedAlgebra.{0, 0} R} (E : DirectedIdems A₂ n) (v : Fin n) :
    (E.tensorRight A₁).ε v = ((1 : A₁.A) ᵍ⊗ₜ[R] E.ε v : A₁.grading ᵍ⊗[R] A₂.grading) := rfl

/-- The idempotents `ε_v ⊗ 1` of `A₁ ⊗ A₂`. -/
def tensorLeft {A₁ : DifferentialGradedAlgebra.{0, 0} R} (E : DirectedIdems A₁ n)
    (A₂ : DifferentialGradedAlgebra.{0, 0} R) : DirectedIdems (tensorProduct A₁ A₂) n where
  ε v := (E.ε v ᵍ⊗ₜ[R] (1 : A₂.A) : A₁.grading ᵍ⊗[R] A₂.grading)
  mul i j := by
    change (E.ε i ᵍ⊗ₜ[R] (1 : A₂.A) : A₁.grading ᵍ⊗[R] A₂.grading) * (E.ε j ᵍ⊗ₜ[R] (1 : A₂.A)) = _
    rw [tmul_mul_tmul_of_right _ _ _ _ (SetLike.one_mem_graded A₂.grading), one_mul, E.mul]
    split_ifs
    · rfl
    · exact tmul_zero_left _
  sum := by
    change ∑ v, GradedTensorProduct.of R A₁.grading A₂.grading (E.ε v ⊗ₜ[R] (1 : A₂.A)) = 1
    rw [← map_sum, ← TensorProduct.sum_tmul, E.sum]
    rfl
  mem v := by
    simpa using tmul_mem_grading A₁ A₂ 0 0 (E.ε v) 1 (E.mem v) (SetLike.one_mem_graded A₂.grading)
  d_eq v := by
    have h := includeLeft_map_d A₁ A₂ (E.ε v)
    rw [E.d_eq, map_zero] at h
    exact h.symm
  directed i j hij a := by
    induction a using dgaTensor_induction A₁ A₂ with
    | hzero => rw [mul_zero, zero_mul]
    | hadd x y hx hy => rw [mul_add, add_mul, hx, hy, add_zero]
    | htmul m l a b =>
      change (E.ε i ᵍ⊗ₜ[R] (1 : A₂.A) : A₁.grading ᵍ⊗[R] A₂.grading) *
        ((a : A₁.A) ᵍ⊗ₜ[R] b.1 : A₁.grading ᵍ⊗[R] A₂.grading) *
        (E.ε j ᵍ⊗ₜ[R] (1 : A₂.A) : A₁.grading ᵍ⊗[R] A₂.grading) = 0
      rw [tmul_mul_tmul_of_right _ _ _ _ (SetLike.one_mem_graded A₂.grading),
        tmul_mul_tmul_of_left _ _ _ _ (E.mem j), E.directed i j hij]
      exact tmul_zero_left _

theorem tensorLeft_ε {A₁ : DifferentialGradedAlgebra.{0, 0} R} (E : DirectedIdems A₁ n)
    (A₂ : DifferentialGradedAlgebra.{0, 0} R) (v : Fin n) :
    (E.tensorLeft A₂).ε v = (E.ε v ᵍ⊗ₜ[R] (1 : A₂.A) : A₁.grading ᵍ⊗[R] A₂.grading) := rfl

end DirectedIdems

section ScalarFactor

/-- The base ring, with `A` acting through a character. -/
abbrev charModule {A : DifferentialGradedAlgebra.{0, 0} R} (χ : A.Hom (degreeZero R R)) :
    DifferentialGradedModule.{0, 0, 0} A :=
  restrictScalars χ (regularModule (degreeZero R R))

variable {A : DifferentialGradedAlgebra.{0, 0} R} (χ : A.Hom (degreeZero R R))

theorem charModule_mem (r : R) : (show (charModule χ).M from r) ∈ (charModule χ).grading 0 := by
  change r ∈ degreeZeroGrading R R 0
  rw [degreeZeroGrading_zero]
  trivial

theorem charModule_eq_zero {q : ℤ} (hq : q ≠ 0) {r : R}
    (h : (show (charModule χ).M from r) ∈ (charModule χ).grading q) : r = 0 := by
  change r ∈ degreeZeroGrading R R q at h
  rw [degreeZeroGrading_eq_bot R R hq] at h
  exact h

/-- The value of a character, in `R`. -/
def charVal (a : A.A) : R := χ.toAlgebraHom a

theorem charModule_smul (a : A.A) (r : R) :
    (op a • (show (charModule χ).M from r) : (charModule χ).M) = r * charVal χ a := rfl

theorem charModule_d (r : R) : (charModule χ).d r = 0 := rfl

instance : Module.Projective R (charModule χ).M :=
  inferInstanceAs (Module.Projective R R)

theorem charModule_bounded : ∀ q, q < 0 ∨ 0 < q → (charModule χ).grading q = ⊥ := fun q hq ↦
  degreeZeroGrading_eq_bot R R (by omega)

end ScalarFactor

section ScalarRight

variable {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R} (χ : A₂.Hom (degreeZero R R))
  (X : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ A₂))

/-- `A₂` acts on `X` through the character `χ`. -/
def ActsRightBy : Prop :=
  ∀ (x : X.M) (a₁ : A₁.A) (a₂ : A₂.A),
    op (show (tensorProduct A₁ A₂).A from
        GradedTensorProduct.of R A₁.grading A₂.grading (a₁ ⊗ₜ[R] a₂)) • x =
      charVal χ a₂ • (op (show (tensorProduct A₁ A₂).A from
        GradedTensorProduct.of R A₁.grading A₂.grading (a₁ ⊗ₜ[R] 1)) • x)

variable {χ X}

/-- The comparison map `X|_{A₁} ⊠ R_χ → X`, `x ⊗ r ↦ r x`. -/
def scalarRightHom (h : ActsRightBy χ X) :
    dgExtModule (restrictScalars (tensorInclLeft A₁ A₂) X) (charModule χ) ⟶ X where
  toFun := ((TensorProduct.rid R X.M : X.M ⊗[R] R ≃ₗ[R] X.M) : X.M ⊗[R] R →ₗ[R] X.M)
  map_smul z c := by
    let N := restrictScalars (tensorInclLeft A₁ A₂) X
    let e : X.M ⊗[R] R →ₗ[R] X.M := TensorProduct.rid R X.M
    change e (dgExtAct N (charModule χ) c z) = op c • e z
    suffices hw : ∀ w : N.M ⊗[R] (charModule χ).M,
        e (dgExtAct N (charModule χ) c w) = op c • e w from hw z
    intro w
    induction c using dgaTensor_induction A₁ A₂ with
    | hzero => rw [map_zero, LinearMap.zero_apply, map_zero, MulOpposite.op_zero, zero_smul]
    | hadd c₁ c₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, MulOpposite.op_add, add_smul]
    | htmul m l a₁ a₂ =>
      induction w using TensorProduct.inductionOn with
      | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, smul_add]
      | tmul x r =>
        have h1 := dgExtAct_tmul N (charModule χ) a₁ a₂.1 x ⟨r, charModule_mem χ r⟩
        rw [h1, mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul]
        have h3 : e ((op (a₁ : A₁.A) • x : N.M) ⊗ₜ[R] (op a₂.1 • (show (charModule χ).M from r))) =
            ((show R from r) * charVal χ a₂.1) • (op (show (tensorProduct A₁ A₂).A from
              GradedTensorProduct.of R A₁.grading A₂.grading ((a₁ : A₁.A) ⊗ₜ[R] 1)) •
                (show X.M from x)) :=
          TensorProduct.rid_tmul _ _
        have h4 : e (x ⊗ₜ[R] r) = (show R from r) • (show X.M from x) := TensorProduct.rid_tmul _ _
        rw [h3, h4, smul_comm _ (show R from r) (show X.M from x), h x a₁ a₂.1, mul_smul]
  map_grading n z hz := by
    let N := restrictScalars (tensorInclLeft A₁ A₂) X
    let e : X.M ⊗[R] R →ₗ[R] X.M := TensorProduct.rid R X.M
    change e z ∈ X.grading n
    change z ∈ dgExtGrading N (charModule χ) n at hz
    suffices hw : ∀ w : N.M ⊗[R] (charModule χ).M, w ∈ dgExtGrading N (charModule χ) n →
        e w ∈ X.grading n from hw z hz
    intro w hw
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hw
    rintro _ ⟨p, q, x, r, hx, hr, hpq, rfl⟩
    by_cases hq : q = 0
    · subst hq
      have h4 : e (x ⊗ₜ[R] r) = (show R from r) • (show X.M from x) := TensorProduct.rid_tmul _ _
      rw [h4, show n = p by omega]
      exact Submodule.smul_mem _ _ hx
    · rw [charModule_eq_zero χ hq hr, TensorProduct.tmul_zero, map_zero]
      exact Submodule.zero_mem _
  map_d := by
    refine TensorProduct.ext' fun x r ↦ ?_
    change (TensorProduct.rid R X.M) (dgExtDifferential _ (charModule χ) (x ⊗ₜ[R] r)) =
      X.d ((TensorProduct.rid R X.M) (x ⊗ₜ[R] r))
    rw [dgExtDifferential_eq, LinearMap.add_apply]
    simp only [dleft, dright, TensorProduct.map_tmul, LinearMap.id_apply]
    rw [charModule_d, TensorProduct.tmul_zero, add_zero, TensorProduct.rid_tmul,
      TensorProduct.rid_tmul, map_smul]

/-- **Scalar factor.** If `A₂` acts on `X` through a character `χ`, then `X ≅ X|_{A₁} ⊠ R_χ`. -/
def scalarRightIso (h : ActsRightBy χ X) :
    dgExtModule (restrictScalars (tensorInclLeft A₁ A₂) X) (charModule χ) ≅ X where
  hom := scalarRightHom h
  inv :=
    { toFun := (((TensorProduct.rid R X.M).symm : X.M ≃ₗ[R] X.M ⊗[R] R) : X.M →ₗ[R] X.M ⊗[R] R)
      map_smul x c := by
        apply (TensorProduct.rid R X.M).injective
        have h1 := (scalarRightHom h).map_smul ((TensorProduct.rid R X.M).symm x) c
        have h2 : (scalarRightHom h).toFun ((TensorProduct.rid R X.M).symm x) = x :=
          (TensorProduct.rid R X.M).apply_symm_apply x
        rw [h2] at h1
        refine ((TensorProduct.rid R X.M).apply_symm_apply _).trans ?_
        exact h1.symm
      map_grading n x hx := by
        have h1 := dgExtTmul_mem (restrictScalars (tensorInclLeft A₁ A₂) X) (charModule χ) hx
          (charModule_mem χ 1)
        rw [add_zero] at h1
        exact h1
      map_d := by
        refine LinearMap.ext fun x ↦ (TensorProduct.rid R X.M).injective ?_
        have h1 := LinearMap.congr_fun (scalarRightHom h).map_d ((TensorProduct.rid R X.M).symm x)
        have h2 : (scalarRightHom h).toFun ((TensorProduct.rid R X.M).symm x) = x :=
          (TensorProduct.rid R X.M).apply_symm_apply x
        change (scalarRightHom h).toFun ((dgExtModule (restrictScalars (tensorInclLeft A₁ A₂) X)
            (charModule χ)).d ((TensorProduct.rid R X.M).symm x)) =
          X.d ((scalarRightHom h).toFun ((TensorProduct.rid R X.M).symm x)) at h1
        rw [h2] at h1
        refine ((TensorProduct.rid R X.M).apply_symm_apply _).trans ?_
        exact h1.symm }
  hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
    (TensorProduct.rid R X.M).symm_apply_apply z)
  inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦
    (TensorProduct.rid R X.M).apply_symm_apply x)

end ScalarRight

section ScalarLeft

theorem charVal_eq_zero {A : DifferentialGradedAlgebra.{0, 0} R} (χ : A.Hom (degreeZero R R))
    {m : ℤ} (hm : m ≠ 0) {a : A.A} (ha : a ∈ A.grading m) : charVal χ a = 0 := by
  have h := χ.map_grading m a ha
  change χ.toAlgebraHom a ∈ degreeZeroGrading R R m at h
  rw [degreeZeroGrading_eq_bot R R hm] at h
  exact h

variable {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R} (χ : A₁.Hom (degreeZero R R))
  (X : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ A₂))

/-- `A₁` acts on `X` through the character `χ`. -/
def ActsLeftBy : Prop :=
  ∀ (x : X.M) (a₁ : A₁.A) (a₂ : A₂.A),
    op (show (tensorProduct A₁ A₂).A from
        GradedTensorProduct.of R A₁.grading A₂.grading (a₁ ⊗ₜ[R] a₂)) • x =
      charVal χ a₁ • (op (show (tensorProduct A₁ A₂).A from
        GradedTensorProduct.of R A₁.grading A₂.grading (1 ⊗ₜ[R] a₂)) • x)

variable {χ X}

/-- The comparison map `R_χ ⊠ X|_{A₂} → X`, `r ⊗ x ↦ r x`. -/
def scalarLeftHom (h : ActsLeftBy χ X) :
    dgExtModule (charModule χ) (restrictScalars (tensorInclRight A₁ A₂) X) ⟶ X where
  toFun := ((TensorProduct.lid R X.M : R ⊗[R] X.M ≃ₗ[R] X.M) : R ⊗[R] X.M →ₗ[R] X.M)
  map_smul z c := by
    let N := restrictScalars (tensorInclRight A₁ A₂) X
    let e : R ⊗[R] X.M →ₗ[R] X.M := TensorProduct.lid R X.M
    change e (dgExtAct (charModule χ) N c z) = op c • e z
    suffices hw : ∀ w : (charModule χ).M ⊗[R] N.M,
        e (dgExtAct (charModule χ) N c w) = op c • e w from hw z
    intro w
    induction c using dgaTensor_induction A₁ A₂ with
    | hzero => rw [map_zero, LinearMap.zero_apply, map_zero, MulOpposite.op_zero, zero_smul]
    | hadd c₁ c₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, MulOpposite.op_add, add_smul]
    | htmul m l a₁ a₂ =>
      induction w using TensorProduct.inductionOn with
      | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, smul_add]
      | tmul r x =>
        induction x using DirectSum.Decomposition.inductionOn X.grading with
        | zero => simp only [TensorProduct.tmul_zero, map_zero, smul_zero]
        | add u v hu hv =>
          rw [TensorProduct.tmul_add, map_add, map_add, hu, hv, map_add, smul_add]
        | @homogeneous q x =>
          have h1 := dgExtAct_tmul (charModule χ) N a₁ a₂.1 r (show N.grading q from x)
          rw [h1]
          have h3 : e ((op (a₁ : A₁.A) • (show (charModule χ).M from r)) ⊗ₜ[R]
              (op a₂.1 • (show N.M from x.1))) =
              ((show R from r) * charVal χ a₁) • (op (show (tensorProduct A₁ A₂).A from
                GradedTensorProduct.of R A₁.grading A₂.grading (1 ⊗ₜ[R] a₂.1)) •
                  (show X.M from x.1)) :=
            TensorProduct.lid_tmul _ _
          have h4 : e (r ⊗ₜ[R] x.1) = (show R from r) • (show X.M from x.1) :=
            TensorProduct.lid_tmul _ _
          rw [map_zsmul, h3, h4, smul_comm _ (show R from r) (show X.M from x.1), h x.1 a₁ a₂.1,
            mul_smul]
          by_cases hm : m = 0
          · subst hm
            rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
          · simp only [charVal_eq_zero χ hm a₁.2, zero_smul, smul_zero]
  map_grading n z hz := by
    let N := restrictScalars (tensorInclRight A₁ A₂) X
    let e : R ⊗[R] X.M →ₗ[R] X.M := TensorProduct.lid R X.M
    change e z ∈ X.grading n
    change z ∈ dgExtGrading (charModule χ) N n at hz
    suffices hw : ∀ w : (charModule χ).M ⊗[R] N.M, w ∈ dgExtGrading (charModule χ) N n →
        e w ∈ X.grading n from hw z hz
    intro w hw
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hw
    rintro _ ⟨p, q, r, x, hr, hx, hpq, rfl⟩
    by_cases hp : p = 0
    · subst hp
      have h4 : e (r ⊗ₜ[R] x) = (show R from r) • (show X.M from x) := TensorProduct.lid_tmul _ _
      rw [h4, show n = q by omega]
      exact Submodule.smul_mem _ _ hx
    · rw [charModule_eq_zero χ hp hr, TensorProduct.zero_tmul, map_zero]
      exact Submodule.zero_mem _
  map_d := by
    refine TensorProduct.ext' fun r x ↦ ?_
    change (TensorProduct.lid R X.M) (dgExtDifferential (charModule χ) _ (r ⊗ₜ[R] x)) =
      X.d ((TensorProduct.lid R X.M) (r ⊗ₜ[R] x))
    rw [dgExtDifferential_eq, LinearMap.add_apply]
    simp only [dleft, dright, TensorProduct.map_tmul, LinearMap.id_apply]
    have hk : koszulPower (charModule χ) 1 r = r := by
      have := koszulPower_apply_coe (charModule χ) 1 0 ⟨r, charModule_mem χ r⟩
      rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at this
      exact this
    rw [charModule_d, TensorProduct.zero_tmul, zero_add, hk, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul, map_smul]

/-- **Scalar factor on the left.** If `A₁` acts on `X` through a character `χ`, then
`X ≅ R_χ ⊠ X|_{A₂}`. -/
def scalarLeftIso (h : ActsLeftBy χ X) :
    dgExtModule (charModule χ) (restrictScalars (tensorInclRight A₁ A₂) X) ≅ X where
  hom := scalarLeftHom h
  inv :=
    { toFun := (((TensorProduct.lid R X.M).symm : X.M ≃ₗ[R] R ⊗[R] X.M) : X.M →ₗ[R] R ⊗[R] X.M)
      map_smul x c := by
        apply (TensorProduct.lid R X.M).injective
        have h1 := (scalarLeftHom h).map_smul ((TensorProduct.lid R X.M).symm x) c
        have h2 : (scalarLeftHom h).toFun ((TensorProduct.lid R X.M).symm x) = x :=
          (TensorProduct.lid R X.M).apply_symm_apply x
        rw [h2] at h1
        refine ((TensorProduct.lid R X.M).apply_symm_apply _).trans ?_
        exact h1.symm
      map_grading n x hx := by
        have h1 := dgExtTmul_mem (charModule χ) (restrictScalars (tensorInclRight A₁ A₂) X)
          (charModule_mem χ 1) hx
        rw [zero_add] at h1
        exact h1
      map_d := by
        refine LinearMap.ext fun x ↦ (TensorProduct.lid R X.M).injective ?_
        have h1 := LinearMap.congr_fun (scalarLeftHom h).map_d ((TensorProduct.lid R X.M).symm x)
        have h2 : (scalarLeftHom h).toFun ((TensorProduct.lid R X.M).symm x) = x :=
          (TensorProduct.lid R X.M).apply_symm_apply x
        change (scalarLeftHom h).toFun ((dgExtModule (charModule χ)
            (restrictScalars (tensorInclRight A₁ A₂) X)).d ((TensorProduct.lid R X.M).symm x)) =
          X.d ((scalarLeftHom h).toFun ((TensorProduct.lid R X.M).symm x)) at h1
        rw [h2] at h1
        refine ((TensorProduct.lid R X.M).apply_symm_apply _).trans ?_
        exact h1.symm }
  hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
    (TensorProduct.lid R X.M).symm_apply_apply z)
  inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦
    (TensorProduct.lid R X.M).apply_symm_apply x)

end ScalarLeft

section VertexCorners

theorem CornerIdem.smul_of_fixed {A : DifferentialGradedAlgebra.{0, 0} R}
    {M : DifferentialGradedModule.{0, 0, 0} A} (f c : A.A) {v : M.M} (hv : op f • v = v) :
    op f • (op c • v) = op (f * c * f) • v := by
  conv_lhs => rw [← hv]
  rw [smul_smul, ← op_mul, smul_smul, ← op_mul, mul_assoc]

open FiniteDirectedDGA' in
/-- A corner at `1 ⊗ e_k` is acted on by `B` through `ε_k`. -/
theorem actsRightBy_of_f {A₁ : DifferentialGradedAlgebra.{0, 0} R} {B : FiniteDirectedDGA R}
    {M : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ B.toDGA)} {k : Fin B.numVertices}
    (E : CornerIdem (tensorProduct A₁ B.toDGA))
    (hf : E.f = ((1 : A₁.A) ᵍ⊗ₜ[R] B.idem k : A₁.grading ᵍ⊗[R] B.toDGA.grading)) :
    ActsRightBy (vertexChar B k) (E.corner M) := by
  intro y a₁ a₂
  apply E.val_injective M
  have hv := E.val_mem M y
  have e1 : E.val M (op (show (tensorProduct A₁ B.toDGA).A from
      GradedTensorProduct.of R A₁.grading B.toDGA.grading (a₁ ⊗ₜ[R] a₂)) • y) =
      op (E.f * (show (tensorProduct A₁ B.toDGA).A from (a₁ ᵍ⊗ₜ[R] a₂ : A₁.grading ᵍ⊗[R] B.toDGA.grading)) * E.f) • E.val M y :=
    (E.val_smul M y _).trans (CornerIdem.smul_of_fixed _ _ hv)
  have e2 : E.val M (op (show (tensorProduct A₁ B.toDGA).A from
      GradedTensorProduct.of R A₁.grading B.toDGA.grading (a₁ ⊗ₜ[R] 1)) • y) =
      op (E.f * (show (tensorProduct A₁ B.toDGA).A from (a₁ ᵍ⊗ₜ[R] (1 : B.toDGA.A) : A₁.grading ᵍ⊗[R] B.toDGA.grading)) * E.f) •
        E.val M y :=
    (E.val_smul M y _).trans (CornerIdem.smul_of_fixed _ _ hv)
  have e3 : E.f * (show (tensorProduct A₁ B.toDGA).A from (a₁ ᵍ⊗ₜ[R] a₂ : A₁.grading ᵍ⊗[R] B.toDGA.grading)) * E.f =
      charVal (vertexChar B k) a₂ •
        (E.f * (show (tensorProduct A₁ B.toDGA).A from (a₁ ᵍ⊗ₜ[R] (1 : B.toDGA.A) : A₁.grading ᵍ⊗[R] B.toDGA.grading)) * E.f) := by
    rw [hf, tmul_mul_tmul_of_right _ _ _ _ (B.idem_deg0 k),
      tmul_mul_tmul_of_left _ _ _ _ (SetLike.one_mem_graded A₁.grading),
      tmul_mul_tmul_of_right _ _ _ _ (B.idem_deg0 k),
      tmul_mul_tmul_of_left _ _ _ _ (SetLike.one_mem_graded A₁.grading),
      one_mul, mul_one, mul_one, B.idem_self, coeff_spec]
    change (a₁ ᵍ⊗ₜ[R] (coeff B k a₂ • B.idem k) : A₁.grading ᵍ⊗[R] B.toDGA.grading) =
      coeff B k a₂ • (a₁ ᵍ⊗ₜ[R] B.idem k : A₁.grading ᵍ⊗[R] B.toDGA.grading)
    rw [GradedTensorProduct.tmul, GradedTensorProduct.tmul, TensorProduct.tmul_smul, map_smul]
  have e4 : E.val M (charVal (vertexChar B k) a₂ • (op (show (tensorProduct A₁ B.toDGA).A from
      GradedTensorProduct.of R A₁.grading B.toDGA.grading (a₁ ⊗ₜ[R] 1)) • y)) =
      charVal (vertexChar B k) a₂ • E.val M (op (show (tensorProduct A₁ B.toDGA).A from
        GradedTensorProduct.of R A₁.grading B.toDGA.grading (a₁ ⊗ₜ[R] 1)) • y) := rfl
  rw [e4, e1, e2, e3, op_smul, smul_assoc]

open FiniteDirectedDGA' in
/-- The vertex corners of the filtration by `1 ⊗ e_k` are acted on by `B` through `ε_k`. -/
theorem actsRightBy_vertexCorner (A₁ : DifferentialGradedAlgebra.{0, 0} R) (B : FiniteDirectedDGA R)
    (M : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ B.toDGA)) (k : Fin B.numVertices) :
    ActsRightBy (vertexChar B k)
      ((((directedIdems B).tensorRight A₁).vertexIdem k).corner M) :=
  actsRightBy_of_f _ (by rw [DirectedIdems.vertexIdem_f]; rfl)

open FiniteDirectedDGA' in
/-- A corner at `e_k ⊗ 1` is acted on by `B` through `ε_k`. -/
theorem actsLeftBy_of_f {B : FiniteDirectedDGA R} {A₂ : DifferentialGradedAlgebra.{0, 0} R}
    {M : DifferentialGradedModule.{0, 0, 0} (tensorProduct B.toDGA A₂)} {k : Fin B.numVertices}
    (E : CornerIdem (tensorProduct B.toDGA A₂))
    (hf : E.f = (B.idem k ᵍ⊗ₜ[R] (1 : A₂.A) : B.toDGA.grading ᵍ⊗[R] A₂.grading)) :
    ActsLeftBy (vertexChar B k) (E.corner M) := by
  intro y a₁ a₂
  apply E.val_injective M
  have hv := E.val_mem M y
  have e1 : E.val M (op (show (tensorProduct B.toDGA A₂).A from
      GradedTensorProduct.of R B.toDGA.grading A₂.grading (a₁ ⊗ₜ[R] a₂)) • y) =
      op (E.f * (show (tensorProduct B.toDGA A₂).A from
        (a₁ ᵍ⊗ₜ[R] a₂ : B.toDGA.grading ᵍ⊗[R] A₂.grading)) * E.f) • E.val M y :=
    (E.val_smul M y _).trans (CornerIdem.smul_of_fixed _ _ hv)
  have e2 : E.val M (op (show (tensorProduct B.toDGA A₂).A from
      GradedTensorProduct.of R B.toDGA.grading A₂.grading (1 ⊗ₜ[R] a₂)) • y) =
      op (E.f * (show (tensorProduct B.toDGA A₂).A from
        ((1 : B.toDGA.A) ᵍ⊗ₜ[R] a₂ : B.toDGA.grading ᵍ⊗[R] A₂.grading)) * E.f) • E.val M y :=
    (E.val_smul M y _).trans (CornerIdem.smul_of_fixed _ _ hv)
  have e3 : E.f * (show (tensorProduct B.toDGA A₂).A from
        (a₁ ᵍ⊗ₜ[R] a₂ : B.toDGA.grading ᵍ⊗[R] A₂.grading)) * E.f =
      charVal (vertexChar B k) a₁ • (E.f * (show (tensorProduct B.toDGA A₂).A from
        ((1 : B.toDGA.A) ᵍ⊗ₜ[R] a₂ : B.toDGA.grading ᵍ⊗[R] A₂.grading)) * E.f) := by
    rw [hf, tmul_mul_tmul_of_right _ _ _ _ (SetLike.one_mem_graded A₂.grading),
      tmul_mul_tmul_of_left _ _ _ _ (B.idem_deg0 k),
      tmul_mul_tmul_of_right _ _ _ _ (SetLike.one_mem_graded A₂.grading),
      tmul_mul_tmul_of_left _ _ _ _ (B.idem_deg0 k),
      one_mul, mul_one, mul_one, B.idem_self, coeff_spec]
    change ((coeff B k a₁ • B.idem k) ᵍ⊗ₜ[R] a₂ : B.toDGA.grading ᵍ⊗[R] A₂.grading) =
      coeff B k a₁ • (B.idem k ᵍ⊗ₜ[R] a₂ : B.toDGA.grading ᵍ⊗[R] A₂.grading)
    rw [GradedTensorProduct.tmul, GradedTensorProduct.tmul, ← TensorProduct.smul_tmul', map_smul]
  have e4 : E.val M (charVal (vertexChar B k) a₁ • (op (show (tensorProduct B.toDGA A₂).A from
      GradedTensorProduct.of R B.toDGA.grading A₂.grading (1 ⊗ₜ[R] a₂)) • y)) =
      charVal (vertexChar B k) a₁ • E.val M (op (show (tensorProduct B.toDGA A₂).A from
        GradedTensorProduct.of R B.toDGA.grading A₂.grading (1 ⊗ₜ[R] a₂)) • y) := rfl
  rw [e4, e1, e2, e3, op_smul, smul_assoc]

open FiniteDirectedDGA' in
/-- The vertex corners of the filtration by `e_k ⊗ 1` are acted on by `B` through `ε_k`. -/
theorem actsLeftBy_vertexCorner (B : FiniteDirectedDGA R) (A₂ : DifferentialGradedAlgebra.{0, 0} R)
    (M : DifferentialGradedModule.{0, 0, 0} (tensorProduct B.toDGA A₂)) (k : Fin B.numVertices) :
    ActsLeftBy (vertexChar B k)
      ((((directedIdems B).tensorLeft A₂).vertexIdem k).corner M) :=
  actsLeftBy_of_f _ (by rw [DirectedIdems.vertexIdem_f]; rfl)

end VertexCorners

end IntegralARC.Kernel
