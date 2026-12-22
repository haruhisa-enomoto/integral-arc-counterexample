module

public import IntegralARC.Kernel.CellInduction
public import IntegralARC.Kernel.KunnethTensor

/-! # Exterior products with finite cells over the base ring

For a DG module `S` over `A` and a finite cell `C` over the base ring `R`, the exterior products
`C ⊠ S` and `S ⊠ C`, read over `A`, are built from shifts of `S` by cones, finite sums and
retracts. So every cell-closed property of `S` holds for them (`CellClosed.extG`,
`CellClosed.extG'`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits MulOpposite IntegralARC.Lift
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open scoped TensorProduct

variable {R : Type} [CommRing R]

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

/-- The base ring as a DG algebra. -/
abbrev groundDGA (R : Type) [CommRing R] : DifferentialGradedAlgebra.{0, 0} R := (FiniteDirectedDGA.baseRingFD R).toDGA

theorem ground_mem (r : (groundDGA R).A) : r ∈ (groundDGA R).grading 0 := by
  change r ∈ degreeZeroGrading R R 0
  rw [degreeZeroGrading_zero]
  trivial

theorem ground_eq_zero {n : ℤ} (hn : n ≠ 0) {r : (groundDGA R).A}
    (hr : r ∈ (groundDGA R).grading n) : r = 0 := by
  change r ∈ degreeZeroGrading R R n at hr
  rw [degreeZeroGrading_eq_bot R R hn] at hr
  exact hr

variable {A : DifferentialGradedAlgebra.{0, 0} R}

/-- `C ⊠ S`, read over `A`. -/
abbrev extG (C : DifferentialGradedModule.{0, 0, 0} (groundDGA R))
    (S : DifferentialGradedModule.{0, 0, 0} A) : DifferentialGradedModule.{0, 0, 0} A :=
  restrictScalars (inclRightDGA (groundDGA R) A) (dgExtModule C S)

/-- `S ⊠ C`, read over `A`. -/
abbrev extG' (S : DifferentialGradedModule.{0, 0, 0} A)
    (C : DifferentialGradedModule.{0, 0, 0} (groundDGA R)) : DifferentialGradedModule.{0, 0, 0} A :=
  restrictScalars (inclLeftDGA A (groundDGA R)) (dgExtModule S C)

/-- Right multiplication by `c` on `S`, as a linear map. -/
def opSmulLin (S : DifferentialGradedModule.{0, 0, 0} A) (c : A.A) : S.M →ₗ[R] S.M where
  toFun y := op c • y
  map_add' := smul_add _
  map_smul' _ _ := (smul_comm _ _ _).symm

/-- The unit map `R ⊗ S → S` on the carrier of `R ⊠ S`. -/
def lidG (S : DifferentialGradedModule.{0, 0, 0} A) :
    (regularModule (groundDGA R)).M ⊗[R] S.M →ₗ[R] S.M :=
  TensorProduct.lift ((LinearMap.lsmul R S.M).comp
    (show (regularModule (groundDGA R)).M →ₗ[R] R from LinearMap.id))

theorem lidG_tmul (S : DifferentialGradedModule.{0, 0, 0} A) (r : (regularModule (groundDGA R)).M)
    (y : S.M) : lidG S (r ⊗ₜ[R] y) = (show R from r) • y := rfl

theorem lidG_dgExtAct (S : DifferentialGradedModule.{0, 0, 0} A) (c : A.A) :
    lidG S ∘ₗ dgExtAct (regularModule (groundDGA R)) S
        (GradedTensorProduct.of R (groundDGA R).grading A.grading (1 ⊗ₜ[R] c)) =
      opSmulLin S c ∘ₗ lidG S := by
  refine TensorProduct.ext' fun r y ↦ ?_
  induction y using DirectSum.Decomposition.inductionOn S.grading with
  | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
  | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
  | @homogeneous q y =>
    have h := dgExtAct_tmul (regularModule (groundDGA R)) S ⟨1, ground_mem 1⟩ c r y
    simp only [LinearMap.comp_apply]
    rw [h, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, lidG_tmul, lidG_tmul]
    change ((show R from r) * 1) • (op c • (y : S.M)) = op c • ((show R from r) • (y : S.M))
    rw [mul_one]
    exact smul_comm _ _ _

theorem lidG_bijective (S : DifferentialGradedModule.{0, 0, 0} A) : Function.Bijective (lidG S) := by
  let g : S.M →ₗ[R] (regularModule (groundDGA R)).M ⊗[R] S.M :=
    TensorProduct.mk R _ _ (show (regularModule (groundDGA R)).M from (1 : R))
  have h1 : ∀ y, lidG S (g y) = y := fun y ↦ by
    change (1 : R) • y = y
    exact one_smul R y
  have h2 : ∀ z, g (lidG S z) = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul r y =>
      change (show (regularModule (groundDGA R)).M from (1 : R)) ⊗ₜ[R] ((show R from r) • y) = r ⊗ₜ[R] y
      rw [← TensorProduct.smul_tmul]
      congr 1
      change (show R from r) * 1 = r
      exact mul_one _
  exact ⟨Function.LeftInverse.injective h2, Function.RightInverse.surjective h1⟩

/-- The unit map `R ⊠ S ⟶ S`, `r ⊗ s ↦ r s`. -/
def regExtHom (S : DifferentialGradedModule.{0, 0, 0} A) :
    extG (regularModule (groundDGA R)) S ⟶ S where
  toFun := lidG S
  map_smul z c := LinearMap.congr_fun (lidG_dgExtAct S c) z
  map_grading n z hz := by
    refine Submodule.span_induction (p := fun w _ ↦ lidG S w ∈ S.grading n)
      ?_ (by rw [map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hz
    rintro _ ⟨p, q, r, y, hr, hy, hpq, rfl⟩
    by_cases hp : p = 0
    · subst hp
      rw [lidG_tmul, ← hpq, zero_add]
      exact Submodule.smul_mem _ _ hy
    · rw [ground_eq_zero hp hr, TensorProduct.zero_tmul, map_zero]
      exact zero_mem _
  map_d := LinearMap.ext fun z ↦ by
    change lidG S (dgExtDifferential (regularModule (groundDGA R)) S z) = S.d (lidG S z)
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
    | tmul r y =>
      have h := dgExtDifferential_tmul (regularModule (groundDGA R)) S 0
        ⟨r, ground_mem (R := R) r⟩ y
      rw [h]
      change lidG S ((0 : (regularModule (groundDGA R)).M) ⊗ₜ[R] y + _) = _
      rw [TensorProduct.zero_tmul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul,
        lidG_tmul, lidG_tmul, map_smul]

/-- `R ⊠ S ≅ S`. -/
def regExtIso (S : DifferentialGradedModule.{0, 0, 0} A) :
    extG (regularModule (groundDGA R)) S ≅ S :=
  Hom.isoOfBijective (regExtHom S) (lidG_bijective S)

/-- `Q` turns a strict isomorphism into an isomorphism. -/
def dQMapIso {B : DifferentialGradedAlgebra.{0, 0} R} {X Y : DifferentialGradedModule.{0, 0, 0} B}
    (e : X ≅ Y) : UpperIdem.dQ X ≅ UpperIdem.dQ Y :=
  (toHomotopyCategory B ⋙ (quasiIsomorphisms' B).Q).mapIso e

/-- A cell-closed property of `S` holds for `C ⊠ S` for every finite cell `C` over `R`. -/
theorem CellClosed.extG {P : DifferentialGradedModule.{0, 0, 0} A → Prop} (hP : CellClosed P)
    {S : DifferentialGradedModule.{0, 0, 0} A} (hS : P S)
    {C : DifferentialGradedModule.{0, 0, 0} (groundDGA R)}
    (hC : (FiniteDirectedDGA.baseRingFD R).HasFiniteVertexCell C) : P (extG C S) := by
  have hP' := hP.restrict (inclRightDGA (groundDGA R) A)
  let J := dgExtLeftBimodule (groundDGA R) S
  have hJ : P (restrictScalars (inclRightDGA (groundDGA R) A) J.rightModule) := by
    refine hP.iso ⟨dQMapIso ((regExtIso S).symm ≪≫
      (restrictScalarsFunctor (inclRightDGA (groundDGA R) A)).mapIso
        ((tensorObj_dgExtLeftBimodule_iso (regularModule (groundDGA R)) S).symm ≪≫
          (tensorRegularIso J).val))⟩ hS
  have h := hP'.tensorObj (FiniteDirectedDGA.baseRingFD R) J hJ hC
  exact hP.iso ⟨dQMapIso ((restrictScalarsFunctor (inclRightDGA (groundDGA R) A)).mapIso
    (tensorObj_dgExtLeftBimodule_iso C S))⟩ h

theorem ground_d (r : (regularModule (groundDGA R)).M) : (regularModule (groundDGA R)).d r = 0 :=
  ground_eq_zero (R := R) (n := 0 + 1) (by norm_num)
    ((regularModule (groundDGA R)).d_mem 0 r (ground_mem (R := R) r))

/-- The unit map `S ⊗ R → S` on the carrier of `S ⊠ R`. -/
def ridG (S : DifferentialGradedModule.{0, 0, 0} A) :
    S.M ⊗[R] (regularModule (groundDGA R)).M →ₗ[R] S.M :=
  TensorProduct.lift ((LinearMap.lsmul R S.M).comp
    (show (regularModule (groundDGA R)).M →ₗ[R] R from LinearMap.id)).flip

theorem ridG_tmul (S : DifferentialGradedModule.{0, 0, 0} A) (y : S.M)
    (r : (regularModule (groundDGA R)).M) : ridG S (y ⊗ₜ[R] r) = (show R from r) • y := rfl

theorem ridG_dgExtAct (S : DifferentialGradedModule.{0, 0, 0} A) (c : A.A) :
    ridG S ∘ₗ dgExtAct S (regularModule (groundDGA R))
        (GradedTensorProduct.of R A.grading (groundDGA R).grading (c ⊗ₜ 1)) =
      opSmulLin S c ∘ₗ ridG S := by
  induction c using DirectSum.Decomposition.inductionOn A.grading with
  | zero =>
    refine TensorProduct.ext' fun y r ↦ ?_
    simp only [LinearMap.comp_apply, TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply]
    change (0 : S.M) = op (0 : A.A) • _
    rw [MulOpposite.op_zero, zero_smul]
  | add u v hu hv =>
    refine TensorProduct.ext' fun y r ↦ ?_
    have hu' := LinearMap.congr_fun hu (y ⊗ₜ r)
    have hv' := LinearMap.congr_fun hv (y ⊗ₜ r)
    simp only [LinearMap.comp_apply] at hu' hv' ⊢
    rw [TensorProduct.add_tmul, map_add, map_add, LinearMap.add_apply, map_add, hu', hv']
    change op u • (ridG S (y ⊗ₜ r)) + op v • (ridG S (y ⊗ₜ r)) = op (u + v) • (ridG S (y ⊗ₜ r))
    rw [MulOpposite.op_add, add_smul]
  | @homogeneous p c =>
    refine TensorProduct.ext' fun y r ↦ ?_
    have h := dgExtAct_tmul S (regularModule (groundDGA R)) c 1 y ⟨r, ground_mem (R := R) r⟩
    simp only [LinearMap.comp_apply]
    rw [h, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, ridG_tmul, ridG_tmul]
    change ((show R from r) * 1) • (op (c : A.A) • y) = op (c : A.A) • ((show R from r) • y)
    rw [mul_one]
    exact smul_comm _ _ _

theorem ridG_bijective (S : DifferentialGradedModule.{0, 0, 0} A) : Function.Bijective (ridG S) := by
  let g : S.M →ₗ[R] S.M ⊗[R] (regularModule (groundDGA R)).M :=
    (TensorProduct.mk R _ _).flip (show (regularModule (groundDGA R)).M from (1 : R))
  have h1 : ∀ y, ridG S (g y) = y := fun y ↦ by
    change (1 : R) • y = y
    exact one_smul R y
  have h2 : ∀ z, g (ridG S z) = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul y r =>
      change ((show R from r) • y) ⊗ₜ[R] (show (regularModule (groundDGA R)).M from (1 : R)) =
        y ⊗ₜ[R] r
      rw [TensorProduct.smul_tmul]
      congr 1
      change (show R from r) * 1 = r
      exact mul_one _
  exact ⟨Function.LeftInverse.injective h2, Function.RightInverse.surjective h1⟩

/-- The unit map `S ⊠ R ⟶ S`, `s ⊗ r ↦ s r`. -/
def extRegHom (S : DifferentialGradedModule.{0, 0, 0} A) :
    extG' S (regularModule (groundDGA R)) ⟶ S where
  toFun := ridG S
  map_smul z c := LinearMap.congr_fun (ridG_dgExtAct S c) z
  map_grading n z hz := by
    refine Submodule.span_induction (p := fun w _ ↦ ridG S w ∈ S.grading n)
      ?_ (by rw [map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hz
    rintro _ ⟨p, q, y, r, hy, hr, hpq, rfl⟩
    by_cases hq : q = 0
    · subst hq
      rw [ridG_tmul, ← hpq, add_zero]
      exact Submodule.smul_mem _ _ hy
    · rw [ground_eq_zero hq hr, TensorProduct.tmul_zero, map_zero]
      exact zero_mem _
  map_d := LinearMap.ext fun z ↦ by
    change ridG S (dgExtDifferential S (regularModule (groundDGA R)) z) = S.d (ridG S z)
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
    | tmul y r =>
      induction y using DirectSum.Decomposition.inductionOn S.grading with
      | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
      | add u v hu hv =>
        rw [TensorProduct.add_tmul, map_add, map_add, hu, hv, map_add, map_add]
      | @homogeneous p y =>
        rw [dgExtDifferential_tmul S (regularModule (groundDGA R)) p y r, ground_d,
          TensorProduct.tmul_zero, smul_zero, add_zero, ridG_tmul, ridG_tmul, map_smul]

/-- `S ⊠ R ≅ S`. -/
def extRegIso (S : DifferentialGradedModule.{0, 0, 0} A) :
    extG' S (regularModule (groundDGA R)) ≅ S :=
  Hom.isoOfBijective (extRegHom S) (ridG_bijective S)

/-- A cell-closed property of `S` holds for `S ⊠ C` for every finite cell `C` over `R`. -/
theorem CellClosed.extG' {P : DifferentialGradedModule.{0, 0, 0} A → Prop} (hP : CellClosed P)
    {S : DifferentialGradedModule.{0, 0, 0} A} (hS : P S)
    {C : DifferentialGradedModule.{0, 0, 0} (groundDGA R)}
    (hC : (FiniteDirectedDGA.baseRingFD R).HasFiniteVertexCell C) : P (extG' S C) := by
  have hP' := hP.restrict (inclLeftDGA A (groundDGA R))
  let J := dgExtRightBimodule S (groundDGA R)
  have hJ : P (restrictScalars (inclLeftDGA A (groundDGA R)) J.rightModule) := by
    refine hP.iso ⟨dQMapIso ((extRegIso S).symm ≪≫
      (restrictScalarsFunctor (inclLeftDGA A (groundDGA R))).mapIso
        ((tensorObj_dgExtRightBimodule_iso S (regularModule (groundDGA R))).symm ≪≫
          (tensorRegularIso J).val))⟩ hS
  have h := hP'.tensorObj (FiniteDirectedDGA.baseRingFD R) J hJ hC
  exact hP.iso ⟨dQMapIso ((restrictScalarsFunctor (inclLeftDGA A (groundDGA R))).mapIso
    (tensorObj_dgExtRightBimodule_iso S C))⟩ h

end IntegralARC.Kernel
