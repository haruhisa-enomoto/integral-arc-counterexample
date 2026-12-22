module

public import IntegralARC.Line.IntegralOrbit
public import IntegralARC.Line.ReturningOrbit
public import IntegralARC.Lift.HomDualBaseChange
public import IntegralARC.Lift.FiniteDirectedResolution

/-! # Integral returning orbits

A finite directed DG algebra, a kernel and a first mark give a common
square-zero extension and an inflated mark. Over each prime field,
the returning adjunction gives a degree-gap presentation of the fibre.
The strict construction adds scalar endomorphisms and strict separation
in `StrictOrbit`. The weaker application is in `OrbitRefutation`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Line

open CategoryTheory CategoryTheory.Limits
open DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule
open IntegralARC.Lift

universe u

/-! ### Gradings after base change -/

section Grading

variable (R : Type) [CommRing R] {T : DifferentialGradedAlgebra.{0, 0} ℤ}

/-- A vanishing grade stays zero after scalar extension. -/
theorem baseChangeDGMod_grading_eq_bot (M : DifferentialGradedModule.{0, 0, 0} T) {n : ℤ}
    (hbot : M.grading n = ⊥) : (baseChangeDGMod R M).grading n = ⊥ := by
  ext x
  simp only [Submodule.mem_bot]
  constructor
  · rintro ⟨u, rfl⟩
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

variable (B : DifferentialGradedAlgebra.{0, 0} ℤ) (J : Bimodule B B) {d : ℕ}

/-- The square-zero extension of the scalar extensions is supported where the integral
square-zero extension is. -/
theorem isSupportedIn_squareZeroExt_baseChange [IsSupportedIn (squareZeroExt B J) d] :
    IsSupportedIn (squareZeroExt (baseChangeDGA R B) (baseChangeBimodule R J)) d where
  grading_eq_bot n hn := by
    have hA : (baseChangeDGA R (squareZeroExt B J)).grading n = ⊥ :=
      (instIsSupportedInBaseChangeDGA R (squareZeroExt B J) (d := d)).grading_eq_bot n hn
    ext x
    simp only [Submodule.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ zero_mem _⟩
    let e := baseChangeSquareZeroAlgEquiv R B J
    have hx' : e (e.symm x) ∈
        (squareZeroExt (baseChangeDGA R B) (baseChangeBimodule R J)).grading n := by
      rwa [AlgEquiv.apply_symm_apply]
    have hmem := (baseChangeSquareZeroAlgEquiv_grading R B J n (e.symm x)).mp hx'
    rw [hA, Submodule.mem_bot] at hmem
    rw [← AlgEquiv.apply_symm_apply e x, hmem, map_zero]

/-- An inflated module has the grading of the original module. -/
theorem isSupportedInMod_inflate {C : DifferentialGradedAlgebra.{0, 0} R} (K : Bimodule C C)
    (Q : DifferentialGradedModule.{0, 0, 0} C) [h : LineAlg.IsSupportedInMod Q d] :
    LineAlg.IsSupportedInMod (SquareZeroExt.inflate C K Q) d :=
  ⟨h.grading_eq_bot⟩

end Grading

/-! ### The input over one field -/

/-- An orbit of marks over a field `k` for the scalar extension of an integral kernel `T`
with first mark `P`. The derived Hom out of the kernel advances the orbit, tensor with the
kernel returns it, and the marks satisfy the Hom conditions of the degree-gap line. -/
structure FieldReturningOrbit (k : Type) [Field k] (D : FiniteDirectedDGA ℤ)
    (T : Bimodule D.toDGA D.toDGA) (P : DifferentialGradedModule.{0, 0, 0} D.toDGA) where
  E : ℕ → derivedCategory' (baseChangeDGA k D.toDGA)
  initial : E 0 ≅ (toDerivedCategory' (baseChangeDGA k D.toDGA)).obj (baseChangeDGMod k P)
  nonzero : ¬ IsZero (E 0)
  advance : ∀ n, (derivedHomData (baseChangeDGA k D.toDGA) (baseChangeDGA k D.toDGA)
      (baseChangeBimodule k T).rightModule (baseChangeBimodule k T).leftAction).functor.obj
        (E n) ≅ E (n + 1)
  back : ∀ n, (derivedTensorFunctor (baseChangeBimodule k T)).obj (E (n + 1)) ≅ E n
  dedekindFinite : ∀ n, IsDedekindFiniteMonoid (End (E n))
  nonpositive : ∀ n, ∃ Y : DifferentialGradedModule.{0, 0, 0} (baseChangeDGA k D.toDGA),
    (∀ j : ℤ, 0 < j → Y.grading j = ⊥) ∧
      Nonempty (E n ≅ (toDerivedCategory' (baseChangeDGA k D.toDGA)).obj Y)
  self : ∀ j : ℤ, 0 < j →
    Subsingleton ((toDerivedCategory' (baseChangeDGA k D.toDGA)).obj (baseChangeDGMod k P) ⟶
      ((toDerivedCategory' (baseChangeDGA k D.toDGA)).obj (baseChangeDGMod k P))⟦j⟧)
  laterToFirst : ∀ (n : ℕ), 0 < n → ∀ j : ℤ,
    Subsingleton (E n ⟶
      ((toDerivedCategory' (baseChangeDGA k D.toDGA)).obj (baseChangeDGMod k P))⟦j⟧)

/-- The integral input: a finite directed DG algebra on a finite line, a returning kernel with
finite vertex-cell right module, a finite cell first mark with the gap bounds, and orbits over
`ℚ` and every prime field. -/
structure IntegralReturningOrbit where
  D : FiniteDirectedDGA ℤ
  d : ℕ
  [supported : IsSupportedIn D.toDGA d]
  T : Bimodule D.toDGA D.toDGA
  kernelCell : D.HasFiniteVertexCell T.rightModule
  [extensionSupported : IsSupportedIn (squareZeroExt D.toDGA (homDualBimodule T)) d]
  [extensionFree : Module.Free ℤ (squareZeroExt D.toDGA (homDualBimodule T)).A]
  [extensionFinite : Module.Finite ℤ (squareZeroExt D.toDGA (homDualBimodule T)).A]
  P : DifferentialGradedModule.{0, 0, 0} D.toDGA
  markCell : D.HasFiniteVertexCell P
  [markSupported : LineAlg.IsSupportedInMod P d]
  supJ : ℤ
  infP : ℤ
  supP : ℤ
  gap : supJ + supP < -(d : ℤ)
  separation : supJ ≤ infP
  idealTop : ∀ n : ℤ, supJ < n → (homDualBimodule T).rightModule.grading n = ⊥
  markBottom : ∀ n : ℤ, n < infP → P.grading n = ⊥
  markTop : ∀ n : ℤ, supP < n → P.grading n = ⊥
  rational : FieldReturningOrbit ℚ D T P
  prime : ∀ (p : ℕ) [Fact p.Prime], FieldReturningOrbit (ZMod p) D T P

namespace IntegralReturningOrbit

variable (I : IntegralReturningOrbit)

attribute [instance] IntegralReturningOrbit.supported IntegralReturningOrbit.extensionSupported
  IntegralReturningOrbit.extensionFree IntegralReturningOrbit.extensionFinite
  IntegralReturningOrbit.markSupported

/-- The degree-gap orbit data over one field. -/
def orbitData (k : Type) [Field k] (O : FieldReturningOrbit k I.D I.T I.P) :
    letI := isSupportedIn_squareZeroExt_baseChange k I.D.toDGA (homDualBimodule I.T) (d := I.d)
    DegreeGapOrbitData (baseChangeDGA k I.D.toDGA) (baseChangeBimodule k (homDualBimodule I.T))
      I.d :=
  letI := isSupportedIn_squareZeroExt_baseChange k I.D.toDGA (homDualBimodule I.T) (d := I.d)
  let adj := baseChangeHomDualAdjunction k I.D I.T I.kernelCell
  let hPk := baseChangeDGMod_hasFiniteVertexCell k I.D I.markCell
  DegreeGapOrbitData.ofReturningAdjunction (baseChangeDGMod k I.P) I.supJ I.infP I.supP I.gap
    I.separation (fun n hn ↦ baseChangeDGMod_grading_eq_bot k _ (I.idealTop n hn))
    (isSupportedInMod_inflate k _ _)
    (fun n hn ↦ baseChangeDGMod_grading_eq_bot k _ (I.markBottom n hn))
    (fun n hn ↦ baseChangeDGMod_grading_eq_bot k _ (I.markTop n hn))
    (FiniteDirectedDGA.HasFiniteVertexCell.gradedSplitProjective (baseChangeFD k I.D) hPk)
    (FiniteDirectedDGA.HasFiniteVertexCell.leftOrthogonal_acyclic (baseChangeFD k I.D) hPk)
    _ adj O.E O.initial O.nonzero
    (fun n ↦ (O.advance n).symm ≪≫
      ((derivedTensor_baseChangeHomDual_iso_derivedHom k I.D I.T I.kernelCell).app (O.E n)).symm)
    (fun n ↦ letI := O.dedekindFinite n
      baseChangeHomDualAdjunction_counit_isIso k I.D I.T I.kernelCell (O.advance n) (O.back n))
    O.nonpositive O.self O.laterToFirst

end IntegralReturningOrbit

namespace IntegralReturningOrbit

variable (I : IntegralReturningOrbit)

local instance (priority := high) dgModModuleHighOrbit {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) dgaModuleHighOrbit {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) :
    Module R A.A := A.isAlg.toModule

/-- A strict isomorphism of DG modules is a linear equivalence of carriers. -/
def carrierEquivOfIso {R : Type 0} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (e : M ≅ N) : M.M ≃ₗ[R] N.M :=
  LinearEquiv.ofLinearMap e.hom.toFun e.inv.toFun
    (congrArg (fun f : N ⟶ N ↦ f.toFun) e.inv_hom_id)
    (congrArg (fun f : M ⟶ M ↦ f.toFun) e.hom_inv_id)

/-- The degree-gap presentation over one field. -/
theorem presentation (k : Type) [Field k] (O : FieldReturningOrbit k I.D I.T I.P) :
    letI := isSupportedInMod_inflate ℤ (homDualBimodule I.T) I.P (d := I.d)
    letI := instIsSupportedInBaseChangeDGA k (squareZeroExt I.D.toDGA (homDualBimodule I.T))
      (d := I.d)
    Nonempty (DegreeGapPresentation k I.d
      (LineAlg (baseChangeDGA k (squareZeroExt I.D.toDGA (homDualBimodule I.T))) I.d)
      (LineAlg.ofDG (d := I.d)
        (baseChangeDGMod k (SquareZeroExt.inflate I.D.toDGA (homDualBimodule I.T) I.P)))) := by
  let := isSupportedInMod_inflate ℤ (homDualBimodule I.T) I.P (d := I.d)
  let := instIsSupportedInBaseChangeDGA k (squareZeroExt I.D.toDGA (homDualBimodule I.T))
    (d := I.d)
  let := isSupportedIn_squareZeroExt_baseChange k I.D.toDGA (homDualBimodule I.T) (d := I.d)
  have hPk := baseChangeDGMod_hasFiniteVertexCell k I.D I.markCell
  have hTk := baseChangeDGMod_hasFiniteVertexCell k I.D I.kernelCell
  refine DegreeGapPresentation.of_squareZero_baseChange k I.D.toDGA (homDualBimodule I.T) I.P
    I.d (I.orbitData k O) rfl ?_ ?_ ?_
  · exact Module.Finite.of_basis (baseChangeFD k I.D).basis
  · have h := (homDualModule_free_finite (baseChangeFD k I.D) (baseChangeBimodule k I.T) hTk).2
    let i := baseChangeBimodule_homDual_iso k I.D I.T I.kernelCell
    let e : (baseChangeBimodule k (homDualBimodule I.T)).rightModule.M ≃ₗ[k]
        (homDualModule (baseChangeBimodule k I.T)).M :=
      LinearEquiv.ofLinearMap i.hom.rightHom.toFun i.inv.rightHom.toFun
        (congrArg (fun f ↦ f.rightHom.toFun) i.inv_hom_id)
        (congrArg (fun f ↦ f.rightHom.toFun) i.hom_inv_id)
    exact @Module.Finite.equiv _ _ _ _ _ _ _ _ h e.symm
  · exact (hasFiniteVertexCell_free_finite_bounded (baseChangeFD k I.D) hPk).2.1

end IntegralReturningOrbit

end IntegralARC.Line
