module

public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorPureSpan
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorUnit
public import StacksFrontier.Algebra.DifferentialGraded.Module.Bijective
public import StacksFrontier.Algebra.DifferentialGraded.Module.CanonicalDeltaFunctorStacksSign
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorCounitDevissage

/-! # Tensoring maps between retracts of shifted regular modules

Let `J` be a `(C, B)`-bimodule. If `M` is a retract of `C[k]` whose idempotent `C[k] → C[k]` is
left multiplication by `ε`, then `M ⊗_C J` is the corner `{y ∈ J | ε y = y}`. A map between two
such retracts that is left multiplication by `c` on the ambient regular modules tensors to a
bijection as soon as left multiplication by `c` is a bijection of the corners
(`bijective_tensor_of_retract`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule

variable {R : Type} [CommRing R] {C B : DifferentialGradedAlgebra.{0, 0} R} (J : Bimodule C B)

/-- The left action on a bimodule. -/
abbrev lact (a : C.A) : J.rightModule.M →ₗ[R] J.rightModule.M :=
  leftActionTotal C B J.rightModule J.leftAction.val a

theorem lact_mul (a b : C.A) (y : J.rightModule.M) : lact J (a * b) y = lact J a (lact J b y) := by
  have h := (leftActionAlgHom C B J.rightModule J.leftAction.val).map_mul a b
  exact LinearMap.congr_fun h y

/-- `M` is a retract of `C[k]`, with idempotent left multiplication by `ε`. -/
structure ShiftRetract (M : DifferentialGradedModule.{0, 0, 0} C) where
  k : ℤ
  ι : M ⟶ shift (regularModule C) k
  π : shift (regularModule C) k ⟶ M
  ι_π : ι ≫ π = 𝟙 M
  ε : C.A
  π_ι : ∀ a : C.A, (show C.A from ι.toFun (π.toFun a)) = ε * a

variable {J}

/-- The pure tensors of `M ⊗_C J`. -/
abbrev pureT (M : DifferentialGradedModule.{0, 0, 0} C) :
    M.M →ₗ[R] J.rightModule.M →ₗ[R] (tensorObj' J M).M :=
  ((tensorDGFunctor J).pure M).toLinearMap

theorem tensorMap_pure {M M' : DifferentialGradedModule.{0, 0, 0} C} (g : M ⟶ M') (x : M.M)
    (y : J.rightModule.M) :
    ((tensorCompFunctor J).map g).toFun (pureT M x y) = pureT M' (g.toFun x) y :=
  tensorCompFunctor_map_pure' J g x y

/-- The unit isomorphism `C[k] ⊗ J ≅ J[k]` on underlying modules. -/
abbrev shiftUnit (k : ℤ) : (tensorObj' J (shift (regularModule C) k)).M →ₗ[R] J.rightModule.M :=
  (tensorShiftRegularIso J k).hom.toFun

theorem shiftUnit_pure (k : ℤ) (a : C.A) (y : J.rightModule.M) :
    shiftUnit k (pureT (shift (regularModule C) k) a y) = lact J a y :=
  tensorShiftRegularIso_hom_pure J k a y

theorem shiftUnit_bijective (k : ℤ) : Function.Bijective (shiftUnit (J := J) k) := by
  refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨(tensorShiftRegularIso J k).inv.toFun y, ?_⟩⟩
  · have hx := congrArg (fun φ ↦ φ.toFun x) (tensorShiftRegularIso J k).hom_inv_id
    have hy := congrArg (fun φ ↦ φ.toFun y) (tensorShiftRegularIso J k).hom_inv_id
    change (tensorShiftRegularIso J k).inv.toFun (shiftUnit k x) = x at hx
    change (tensorShiftRegularIso J k).inv.toFun (shiftUnit k y) = y at hy
    rw [← hx, ← hy, h]
  · exact congrArg (fun φ ↦ φ.toFun y) (tensorShiftRegularIso J k).inv_hom_id

variable {M : DifferentialGradedModule.{0, 0, 0} C} (S : ShiftRetract M)

namespace ShiftRetract

/-- The embedding of `M ⊗ J` into `J`. -/
def u : (tensorObj' J M).M →ₗ[R] J.rightModule.M :=
  shiftUnit S.k ∘ₗ ((tensorCompFunctor J).map S.ι).toFun

theorem u_pure (x : M.M) (y : J.rightModule.M) :
    S.u (pureT M x y) = lact J (S.ι.toFun x) y := by
  change shiftUnit S.k (((tensorCompFunctor J).map S.ι).toFun (pureT M x y)) = _
  rw [tensorMap_pure, shiftUnit_pure]

theorem u_injective : Function.Injective (S.u (J := J)) := by
  intro z z' h
  have hι : ∀ w, ((tensorCompFunctor J).map S.π).toFun (((tensorCompFunctor J).map S.ι).toFun w) =
      w := fun w ↦ by
    have := congrArg (fun φ ↦ φ.toFun w)
      (((tensorCompFunctor J).map_comp S.ι S.π).symm.trans
        ((congrArg (tensorCompFunctor J).map S.ι_π).trans ((tensorCompFunctor J).map_id M)))
    exact this
  have h' := (shiftUnit_bijective S.k).1 h
  rw [← hι z, ← hι z']
  exact congrArg _ h'

/-- Conjugating the idempotent by the unit isomorphism gives left multiplication by `ε`. -/
theorem shiftUnit_ιπ (w : (tensorObj' J (shift (regularModule C) S.k)).M) :
    shiftUnit S.k (((tensorCompFunctor J).map S.ι).toFun (((tensorCompFunctor J).map S.π).toFun w)) =
      lact J S.ε (shiftUnit S.k w) := by
  have := tensorObj_linearMap_ext J (shift (regularModule C) S.k)
    (shiftUnit S.k ∘ₗ ((tensorCompFunctor J).map S.ι).toFun ∘ₗ ((tensorCompFunctor J).map S.π).toFun)
    (lact J S.ε ∘ₗ shiftUnit S.k) (fun a y ↦ by
      change shiftUnit S.k (((tensorCompFunctor J).map S.ι).toFun
        (((tensorCompFunctor J).map S.π).toFun (pureT _ a y))) = lact J S.ε (shiftUnit S.k (pureT _ a y))
      rw [tensorMap_pure, tensorMap_pure, shiftUnit_pure, shiftUnit_pure, ← lact_mul]
      exact congrArg (fun b ↦ lact J b y) (S.π_ι a))
  exact LinearMap.congr_fun this w

theorem u_mem (z : (tensorObj' J M).M) : lact J S.ε (S.u z) = S.u z := by
  have := tensorObj_linearMap_ext J M (lact J S.ε ∘ₗ S.u) S.u (fun x y ↦ by
    change lact J S.ε (S.u (pureT M x y)) = S.u (pureT M x y)
    rw [u_pure, ← lact_mul]
    have h1 := S.π_ι (S.ι.toFun x)
    have h2 : S.π.toFun (S.ι.toFun x) = x := congrArg (fun φ ↦ φ.toFun x) S.ι_π
    rw [h2] at h1
    rw [← h1])
  exact LinearMap.congr_fun this z

theorem exists_u_eq {y : J.rightModule.M} (hy : lact J S.ε y = y) : ∃ z, S.u z = y := by
  obtain ⟨w, hw⟩ := (shiftUnit_bijective (J := J) S.k).2 y
  refine ⟨((tensorCompFunctor J).map S.π).toFun w, ?_⟩
  change shiftUnit S.k (((tensorCompFunctor J).map S.ι).toFun (((tensorCompFunctor J).map S.π).toFun w)) = y
  rw [shiftUnit_ιπ, hw, hy]

end ShiftRetract

/-- **Tensoring a map of retracts.** If `ι₁ ∘ g = c · ι₀` and left multiplication by `c` is a
bijection from the `ε₀`-corner of `J` onto the `ε₁`-corner, then `g ⊗ J` is bijective. -/
theorem bijective_tensor_of_retract {M₀ M₁ : DifferentialGradedModule.{0, 0, 0} C}
    (S₀ : ShiftRetract M₀) (S₁ : ShiftRetract M₁) (g : M₀ ⟶ M₁) (c : C.A)
    (hc : ∀ x, (show C.A from S₁.ι.toFun (g.toFun x)) = c * (show C.A from S₀.ι.toFun x))
    (hbij : ∀ y, lact J S₁.ε y = y → ∃! v, lact J S₀.ε v = v ∧ lact J c v = y) :
    Function.Bijective ((tensorCompFunctor J).map g).toFun := by
  have key : ∀ z, S₁.u (((tensorCompFunctor J).map g).toFun z) = lact J c (S₀.u z) := fun z ↦ by
    have := tensorObj_linearMap_ext J M₀ (S₁.u ∘ₗ ((tensorCompFunctor J).map g).toFun)
      (lact J c ∘ₗ S₀.u) (fun x y ↦ by
        change S₁.u (((tensorCompFunctor J).map g).toFun (pureT M₀ x y)) = lact J c (S₀.u (pureT M₀ x y))
        rw [tensorMap_pure, ShiftRetract.u_pure, ShiftRetract.u_pure, ← lact_mul]
        exact congrArg (fun b ↦ lact J b y) (hc x))
    exact LinearMap.congr_fun this z
  refine ⟨fun z z' h ↦ ?_, fun w ↦ ?_⟩
  · have h1 := congrArg S₁.u h
    rw [key, key] at h1
    obtain ⟨v, _, huniq⟩ := hbij _ (S₁.u_mem (((tensorCompFunctor J).map g).toFun z))
    have hz := huniq (S₀.u z) ⟨S₀.u_mem z, (key z).symm⟩
    have hz' := huniq (S₀.u z') ⟨S₀.u_mem z', h1 ▸ (key z).symm⟩
    exact S₀.u_injective (hz.trans hz'.symm)
  · obtain ⟨v, ⟨hv, hcv⟩, _⟩ := hbij _ (S₁.u_mem w)
    obtain ⟨z, hz⟩ := S₀.exists_u_eq hv
    refine ⟨z, S₁.u_injective ?_⟩
    exact (key z).trans (by rw [hz, hcv])

end IntegralARC.Kernel

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

variable {R : Type} [CommRing R] {A B : DifferentialGradedAlgebra.{0, 0} R} (N : Bimodule A B)

/-- If `g ⊗ N` is an isomorphism between homotopically projective modules, the derived tensor of
`g` is an isomorphism. -/
theorem isIso_derivedTensor_map_of_isIso {M₀ M₁ : DifferentialGradedModule.{0, 0, 0} A}
    (h₀ : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj M₀))
    (h₁ : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj M₁))
    (g : M₀ ⟶ M₁) [IsIso ((tensorCompFunctor N).map g)] :
    IsIso ((derivedTensorFunctor N).map ((toDerivedCategory' A).map g)) := by
  have c₀ : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj M₀)) :=
    isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal N _ h₀
  have c₁ : IsIso ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj M₁)) :=
    isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal N _ h₁
  have hT : IsIso ((tensorFunctorToDerivedCategory N).map ((toHomotopyCategory A).map g)) := by
    have hn := (tensorCompFunctor_quotient N).hom.naturality g
    have h1 : IsIso ((tensorCompFunctor_quotient N).hom.app M₀ ≫
        (tensorHomotopyFunctor N).map ((toHomotopyCategory A).map g)) := by
      refine (show _ = _ from hn) ▸ ?_
      exact (show IsIso ((toHomotopyCategory B).map ((tensorCompFunctor N).map g) ≫
        (tensorCompFunctor_quotient N).hom.app M₁) from inferInstance)
    have : IsIso ((tensorHomotopyFunctor N).map ((toHomotopyCategory A).map g)) :=
      IsIso.of_isIso_comp_left ((tensorCompFunctor_quotient N).hom.app M₀) _
    change IsIso ((quasiIsomorphisms' B).Q.map _)
    infer_instance
  have hn := (derivedTensorFunctorCounit N).naturality ((toHomotopyCategory A).map g)
  have h2 : IsIso ((derivedTensorFunctor N).map ((toDerivedCategory' A).map g) ≫
      (derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj M₁)) := by
    refine (show _ = _ from hn) ▸ ?_
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((derivedTensorFunctorCounit N).app ((toHomotopyCategory A).obj M₁))

/-- If `g ⊗ N` is an isomorphism between homotopically projective modules, the derived tensor
kills the cone of `g`. -/
theorem isZero_derivedTensor_cone {M₀ M₁ : DifferentialGradedModule.{0, 0, 0} A}
    (h₀ : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj M₀))
    (h₁ : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj M₁))
    (g : M₀ ⟶ M₁) [IsIso ((tensorCompFunctor N).map g)] :
    IsZero ((derivedTensorFunctor N).obj ((toDerivedCategory' A).obj (coneModule g))) := by
  let Q := (quasiIsomorphisms' A).Q
  have hT : Q.mapTriangle.obj (mappingConeTriangle g) ∈ distTriang (derivedCategory' A) :=
    Q.map_distinguished _ (mappingConeTriangle_mem_distTriang g)
  have hT' := (derivedTensorFunctor N).map_distinguished _ hT
  have := isIso_derivedTensor_map_of_isIso N h₀ h₁ g
  exact Triangle.isZero₃_of_isIso₁ _ hT' this

end IntegralARC.Kernel
