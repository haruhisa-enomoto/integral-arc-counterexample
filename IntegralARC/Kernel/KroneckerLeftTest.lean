module

public import IntegralARC.Kernel.ExtRetract
public import IntegralARC.Kernel.EvaluationBimodule

/-! # The Kronecker mark kills the opposite Kronecker test

The derived tensor with the evaluation bimodule of the Kronecker mark `Z_W` kills
`K_W^∨ ⊠ W` (`isZero_evalTensor_kroneckerTestOpp`). The test is the cone of
`ℓᵒᵖ ⊠ W : (W e₀)[2] ⊠ W ⟶ W e₁ ⊠ W`, and tensoring this map with `Z_W ⊠ W` is right
multiplication by `ℓ` from `Z_W e₀ ⊗ W` onto `Z_W e₁ ⊗ W`, which is bijective. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits MulOpposite IntegralARC.Lift
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open scoped TensorProduct GradedTensorProduct

variable (R : Type) [CommRing R]

section Corner

/-- Right multiplication on the Kronecker mark. -/
def markMul (a : KroneckerCarrier R) : (kroneckerMark R).M →ₗ[R] (kroneckerMark R).M where
  toFun y := op a • y
  map_add' := smul_add _
  map_smul' r y := smul_comm _ r y

/-- The two coordinates of the Kronecker mark. -/
def markV0 : (kroneckerMark R).M →ₗ[R] R where
  toFun y := (show KroneckerMarkCarrier R from y).v0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def markV1 : (kroneckerMark R).M →ₗ[R] R where
  toFun y := (show KroneckerMarkCarrier R from y).v1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The basis vectors of the Kronecker mark. -/
def markB0 : (kroneckerMark R).M := (⟨1, 0⟩ : KroneckerMarkCarrier R)
def markB1 : (kroneckerMark R).M := (⟨0, 1⟩ : KroneckerMarkCarrier R)

theorem mark_eq (y : (kroneckerMark R).M) : y = markV0 R y • markB0 R + markV1 R y • markB1 R := by
  apply KroneckerMarkCarrier.ext
  · change (show KroneckerMarkCarrier R from y).v0 = (show KroneckerMarkCarrier R from y).v0 * 1 +
      (show KroneckerMarkCarrier R from y).v1 * 0
    ring
  · change (show KroneckerMarkCarrier R from y).v1 = (show KroneckerMarkCarrier R from y).v0 * 0 +
      (show KroneckerMarkCarrier R from y).v1 * 1
    ring

variable (X : Type) [AddCommGroup X] [Module R X]

/-- The coordinates of `Z_W ⊗ X`. -/
def kap0 : (kroneckerMark R).M ⊗[R] X →ₗ[R] X := TensorProduct.lift ((LinearMap.lsmul R X).comp (markV0 R))
def kap1 : (kroneckerMark R).M ⊗[R] X →ₗ[R] X := TensorProduct.lift ((LinearMap.lsmul R X).comp (markV1 R))

/-- The embeddings `X → Z_W ⊗ X`. -/
def sig0 : X →ₗ[R] (kroneckerMark R).M ⊗[R] X := TensorProduct.mk R _ X (markB0 R)
def sig1 : X →ₗ[R] (kroneckerMark R).M ⊗[R] X := TensorProduct.mk R _ X (markB1 R)

theorem kap0_tmul (y : (kroneckerMark R).M) (x : X) : kap0 R X (y ⊗ₜ x) = markV0 R y • x :=
  TensorProduct.lift.tmul _ _
theorem kap1_tmul (y : (kroneckerMark R).M) (x : X) : kap1 R X (y ⊗ₜ x) = markV1 R y • x :=
  TensorProduct.lift.tmul _ _

theorem kap0_sig0 (x : X) : kap0 R X (sig0 R X x) = x := by
  change kap0 R X (markB0 R ⊗ₜ x) = x
  rw [kap0_tmul]; exact one_smul R x

theorem kap1_sig1 (x : X) : kap1 R X (sig1 R X x) = x := by
  change kap1 R X (markB1 R ⊗ₜ x) = x
  rw [kap1_tmul]; exact one_smul R x

theorem kap1_sig0 (x : X) : kap1 R X (sig0 R X x) = 0 := by
  change kap1 R X (markB0 R ⊗ₜ x) = 0
  rw [kap1_tmul]; exact zero_smul R x

theorem markMul_e0 (y : (kroneckerMark R).M) :
    markMul R (KroneckerCarrier.e0 R) y = markV0 R y • markB0 R := by
  apply KroneckerMarkCarrier.ext
  · change (1 : R) * (show KroneckerMarkCarrier R from y).v0 = (show KroneckerMarkCarrier R from y).v0 * 1
    ring
  · change (0 : R) * (show KroneckerMarkCarrier R from y).v1 + 0 * (show KroneckerMarkCarrier R from y).v0 =
      (show KroneckerMarkCarrier R from y).v0 * 0
    ring

theorem markMul_e1 (y : (kroneckerMark R).M) :
    markMul R (KroneckerCarrier.e1 R) y = markV1 R y • markB1 R := by
  apply KroneckerMarkCarrier.ext
  · change (0 : R) * (show KroneckerMarkCarrier R from y).v0 = (show KroneckerMarkCarrier R from y).v1 * 0
    ring
  · change (1 : R) * (show KroneckerMarkCarrier R from y).v1 + 0 * (show KroneckerMarkCarrier R from y).v0 =
      (show KroneckerMarkCarrier R from y).v1 * 1
    ring

theorem markMul_ell (y : (kroneckerMark R).M) :
    markMul R (KroneckerCarrier.ell R) y = markV0 R y • markB1 R := by
  apply KroneckerMarkCarrier.ext
  · change (0 : R) * (show KroneckerMarkCarrier R from y).v0 = (show KroneckerMarkCarrier R from y).v0 * 0
    ring
  · change (0 : R) * (show KroneckerMarkCarrier R from y).v1 + 1 * (show KroneckerMarkCarrier R from y).v0 =
      (show KroneckerMarkCarrier R from y).v0 * 1
    ring

theorem map_e0 (t : (kroneckerMark R).M ⊗[R] X) :
    TensorProduct.map (markMul R (KroneckerCarrier.e0 R)) LinearMap.id t = sig0 R X (kap0 R X t) := by
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | tmul y x =>
    rw [TensorProduct.map_tmul, markMul_e0, kap0_tmul, LinearMap.id_apply]
    change _ = markB0 R ⊗ₜ (markV0 R y • x)
    rw [TensorProduct.smul_tmul]

theorem map_e1 (t : (kroneckerMark R).M ⊗[R] X) :
    TensorProduct.map (markMul R (KroneckerCarrier.e1 R)) LinearMap.id t = sig1 R X (kap1 R X t) := by
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | tmul y x =>
    rw [TensorProduct.map_tmul, markMul_e1, kap1_tmul, LinearMap.id_apply]
    change _ = markB1 R ⊗ₜ (markV1 R y • x)
    rw [TensorProduct.smul_tmul]

theorem map_ell (t : (kroneckerMark R).M ⊗[R] X) :
    TensorProduct.map (markMul R (KroneckerCarrier.ell R)) LinearMap.id t = sig1 R X (kap0 R X t) := by
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | tmul y x =>
    rw [TensorProduct.map_tmul, markMul_ell, kap0_tmul, LinearMap.id_apply]
    change _ = markB1 R ⊗ₜ (markV0 R y • x)
    rw [TensorProduct.smul_tmul]

/-- Right multiplication by `ℓ` is a bijection from the `e₀`-corner onto the `e₁`-corner. -/
theorem corner_bij (y : (kroneckerMark R).M ⊗[R] X)
    (hy : TensorProduct.map (markMul R (KroneckerCarrier.e1 R)) LinearMap.id y = y) :
    ∃! v, TensorProduct.map (markMul R (KroneckerCarrier.e0 R)) LinearMap.id v = v ∧
      TensorProduct.map (markMul R (KroneckerCarrier.ell R)) LinearMap.id v = y := by
  rw [map_e1] at hy
  refine ⟨sig0 R X (kap1 R X y), ⟨?_, ?_⟩, fun v ⟨hv, hv'⟩ ↦ ?_⟩
  · rw [map_e0, kap0_sig0]
  · rw [map_ell, kap0_sig0, hy]
  · rw [map_e0] at hv
    rw [map_ell] at hv'
    rw [← hv, ← hv', kap1_sig1]

end Corner

section Test

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

/-- The left action of `aᵒᵖ ⊗ 1` on `Z_W ⊠ W` is right multiplication by `a` on `Z_W`. -/
theorem lact_evalMark (a : KroneckerCarrier R) (m : ℤ) (ha : a ∈ (kroneckerDGA R).toDGA.grading m) :
    leftE (kroneckerMark R)
      (GradedTensorProduct.of R (oppAlgebra (kroneckerDGA R).toDGA).grading
        (kroneckerDGA R).toDGA.grading
        ((DifferentialGradedAlgebra.opposite R (kroneckerDGA R).toDGA).equiv.symm a ⊗ₜ[R] 1)) =
      TensorProduct.map (markMul R a) LinearMap.id := by
  let _ : DirectSum.Decomposition (kroneckerMark R).grading := (kroneckerMark R).decomposition
  refine TensorProduct.ext' fun y x ↦ ?_
  induction y using DirectSum.Decomposition.inductionOn (kroneckerMark R).grading with
  | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
  | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, hu, hv]
  | @homogeneous p y =>
    induction x using DirectSum.Decomposition.inductionOn (regΔ (kroneckerDGA R).toDGA).grading with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
    | @homogeneous q x =>
      have h := evalBimodule_leftAction (kroneckerMark R) ⟨a, ha⟩
        ⟨1, SetLike.GradedOne.one_mem⟩ y x
      refine h.trans ?_
      rw [one_mul, LinearEquiv.symm_apply_apply]
      by_cases ha0 : a = 0
      · subst ha0
        change _ • ((op (0 : KroneckerCarrier R) • y.1) ⊗ₜ[R] x.1) =
          (op (0 : KroneckerCarrier R) • y.1) ⊗ₜ[R] x.1
        rw [MulOpposite.op_zero, zero_smul, TensorProduct.zero_tmul, smul_zero]
      have hm := kroneckerDGA_even R m a ha ha0
      have hs : (((m + 0) * p).negOnePow : ℤ) = 1 := by
        rw [Int.negOnePow_even _ ((by simpa using hm : Even (m + 0)).mul_right p)]; rfl
      rw [hs, one_smul]
      rfl

/-- **The Kronecker mark kills the opposite Kronecker test.** -/
theorem isZero_evalTensor_kroneckerTestOpp :
    IsZero ((derivedTensorFunctor (evalBimodule (kroneckerMark R))).obj
      ((toDerivedCategory' (tensorAlgebra (kroneckerDGA R).toDGA (kroneckerDGA R).toDGA)).obj
        (dgExtModule (kroneckerTestOpp R) (regularModule (kroneckerDGA R).toDGA)))) := by
  let F := (kroneckerDGA R).oppFD
  let Wd := (kroneckerDGA R).toDGA
  let J := evalBimodule (kroneckerMark R)
  let S₀ := extVertexRetract F Wd (Fin.rev (0 : Fin 2) : Fin F.numVertices) 2
  let S₁ := ShiftRetract.ofIso (dgExtModuleIso (dgShiftZeroIso _) (Iso.refl (regularModule Wd)))
    (extVertexRetract F Wd (Fin.rev (1 : Fin 2) : Fin F.numVertices) 0)
  let g := dgExtMap (kroneckerEllOppMap R) (𝟙 (regularModule Wd))
  let c := eTens F Wd ((kroneckerOppEquiv R).symm (KroneckerCarrier.ell R) ⊗ₜ[R] 1)
  have hc : ∀ x, (show (tensorProduct F.toDGA Wd).A from S₁.ι.toFun (g.toFun x)) =
      c * (show (tensorProduct F.toDGA Wd).A from S₀.ι.toFun x) := by
    intro x
    have := TensorProduct.ext' (R := R)
      (g := (show (dgExtModule (shift (F.vertexProj _) 2) (regularModule Wd)).M →ₗ[R]
          (tensorProduct F.toDGA Wd).A from S₁.ι.toFun ∘ₗ g.toFun))
      (h := (LinearMap.mulLeft R c) ∘ₗ
        (show (dgExtModule (shift (F.vertexProj _) 2) (regularModule Wd)).M →ₗ[R]
          (tensorProduct F.toDGA Wd).A from S₀.ι.toFun)) (fun u w ↦ by
        change eTens F Wd (((kroneckerOppEquiv R).symm (KroneckerCarrier.ell R) *
          (show F.toDGA.A from (show F.vertexProjSubmodule _ from u).1)) ⊗ₜ[R] w) =
          c * eTens F Wd ((show F.vertexProjSubmodule _ from u).1 ⊗ₜ[R] w)
        rw [tmul_one_mul])
    exact LinearMap.congr_fun this x
  have hε₀ : S₀.ε = GradedTensorProduct.of R (oppAlgebra Wd).grading Wd.grading
      ((DifferentialGradedAlgebra.opposite R Wd).equiv.symm (KroneckerCarrier.e0 R) ⊗ₜ[R] 1) := rfl
  have hε₁ : S₁.ε = GradedTensorProduct.of R (oppAlgebra Wd).grading Wd.grading
      ((DifferentialGradedAlgebra.opposite R Wd).equiv.symm (KroneckerCarrier.e1 R) ⊗ₜ[R] 1) := rfl
  have hell : KroneckerCarrier.ell R ∈ (kroneckerDGA R).toDGA.grading (-2) := ⟨rfl, rfl, rfl⟩
  have e₀ := lact_evalMark R (KroneckerCarrier.e0 R) 0 rfl
  have e₁ := lact_evalMark R (KroneckerCarrier.e1 R) 0 rfl
  have eℓ := lact_evalMark R (KroneckerCarrier.ell R) (-2) hell
  have hb := bijective_tensor_of_retract (J := J) S₀ S₁ g c hc (fun y hy ↦ by
    have hy' := (LinearMap.congr_fun e₁ y).symm.trans hy
    obtain ⟨v, ⟨hv₀, hv₁⟩, huniq⟩ := corner_bij R _ y hy'
    exact ⟨v, ⟨(LinearMap.congr_fun e₀ v).trans hv₀, (LinearMap.congr_fun eℓ v).trans hv₁⟩,
      fun v' ⟨h₀, h₁⟩ ↦ huniq v' ⟨(LinearMap.congr_fun e₀ v').symm.trans h₀,
        (LinearMap.congr_fun eℓ v').symm.trans h₁⟩⟩)
  have := isIso_of_bijective _ hb
  have h₀ := FiniteDirectedDGA.HasFiniteVertexCell.leftOrthogonal_acyclic _
    (hasFiniteVertexCell_dgExtModule F (kroneckerDGA R)
      ((FiniteDirectedDGA.HasFiniteVertexCell.vertexProj (Fin.rev (0 : Fin 2) : Fin F.numVertices)).shift 2)
      (hasFiniteVertexCell_regularModule (kroneckerDGA R)))
  have h₁ := FiniteDirectedDGA.HasFiniteVertexCell.leftOrthogonal_acyclic _
    (hasFiniteVertexCell_dgExtModule F (kroneckerDGA R)
      (FiniteDirectedDGA.HasFiniteVertexCell.vertexProj (Fin.rev (1 : Fin 2) : Fin F.numVertices))
      (hasFiniteVertexCell_regularModule (kroneckerDGA R)))
  exact (isZero_derivedTensor_cone J h₀ h₁ g).of_iso
    ((derivedTensorFunctor J).mapIso ((toDerivedCategory' _).mapIso
      (dgExtModule_cone_left_iso (kroneckerEllOppMap R) (regularModule Wd))))

end Test

end IntegralARC.Kernel
