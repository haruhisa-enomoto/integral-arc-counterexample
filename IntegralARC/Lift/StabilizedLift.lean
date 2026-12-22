module

public import IntegralARC.Lift.BimoduleTwoSidedLift
public import IntegralARC.Lift.RestrictionCone
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryCoproducts

/-!
# Stabilized Two-Sided Compact Bimodule Lift over a PID (`ℤ`)

For any finite directed DG `R`-algebra `B` over a PID `R` (in particular `R = ℤ`), left/right
compact test families `L_tests` on `Bᵒᵖ` and `R_tests` on `B` satisfying `HasFiniteVertexCell`,
and an object `M : derivedCategory' B.envelopingFD.toDGA` that admits separate compact one-sided
lifts `M_L` (matching `M` in the left localization `K₁(B)`) and `M_R` (matching `M` in the right
localization `K₂(B)`), stabilizing by the 4-dimensional nonpositive two-arrow Kronecker DG algebra
`W := kroneckerDGA R` yields a finite vertex-projective cell bimodule `K` over
`(B.tensorFD W).envelopingFD` whose **both** one-sided localizations match `M ⊠ Δ_W`!

Key results exported:
1. `kroneckerC1_iso_dgExtModule` and `kroneckerC2_iso_dgExtModule`: strict DG module isomorphisms
   identifying `kroneckerC1 R ≅ (Wᵒᵖ e₀) ⊠ K_W` and `kroneckerC2 R ≅ K_W^∨ ⊠ (e₁ W)`.
2. `dgExtModule_middleFour_iso` and `dgExtModule_envMiddleFour_iso`: middle-four exterior-product
   interchange isomorphism for DG modules.
3. `stabLTests`, `stabRTests`, `extLeftEnv`, `extRightEnv`: stabilized test families and exterior
   product functors on `D((B ⊗ W)ᵉ)`.
4. `exists_finiteVertexCell_twoSided_lift`: main two-sided compact bimodule lift over any PID `R`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Lift

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ObjectProperty
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open scoped TensorProduct DirectSum GradedTensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

local instance (priority := high) dgModModuleHighS {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) dgaModuleHighS {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) :
    Module R A.A := A.isAlg.toModule

/-! ## Section 1: Cone Isomorphisms and Kronecker `C₁`, `C₂` Factorizations -/

section KroneckerConeFactorizations

variable {R : Type 0} [CommRing R]

/-- Isomorphism of mapping cones induced by a commutative square of DG module isomorphisms. -/
def coneModuleIso {A : DifferentialGradedAlgebra.{0, 0} R}
    {K₁ L₁ K₂ L₂ : DifferentialGradedModule.{0, 0, 0} A}
    {f₁ : K₁ ⟶ L₁} {f₂ : K₂ ⟶ L₂}
    (eK : K₁ ≅ K₂) (eL : L₁ ≅ L₂) (hcomm : eK.hom ≫ f₂ = f₁ ≫ eL.hom) :
    coneModule f₁ ≅ coneModule f₂ := by
  let c₁ := DifferentialGradedModule.cone f₁
  let c₂ := DifferentialGradedModule.cone f₂
  have hcomm_inv : eK.inv ≫ f₁ = f₂ ≫ eL.inv := by
    calc eK.inv ≫ f₁ = eK.inv ≫ (f₁ ≫ eL.hom) ≫ eL.inv := by simp [Category.assoc]
      _ = eK.inv ≫ (eK.hom ≫ f₂) ≫ eL.inv := by rw [← hcomm]
      _ = f₂ ≫ eL.inv := by simp [Category.assoc]
  let mkHom : ∀ {U₁ V₁ U₂ V₂ : DifferentialGradedModule.{0, 0, 0} A}
      {g₁ : U₁ ⟶ V₁} {g₂ : U₂ ⟶ V₂}
      (u : U₁ ⟶ U₂) (v : V₁ ⟶ V₂), u ≫ g₂ = g₁ ≫ v →
      (coneModule g₁ ⟶ coneModule g₂) := by
    intro U₁ V₁ U₂ V₂ g₁ g₂ u v huv
    let d₁ := DifferentialGradedModule.cone g₁
    let d₂ := DifferentialGradedModule.cone g₂
    let uSh : DifferentialGradedModule.shift U₁ 1 ⟶ DifferentialGradedModule.shift U₂ 1 :=
      { toFun := u.toFun
        map_smul := u.map_smul
        map_grading := fun n x hx ↦ u.map_grading (n + 1) x hx
        map_d := LinearMap.ext fun x ↦ by
          change u.toFun (((1 : ℤ).negOnePow : ℤ) • U₁.d x) =
            ((1 : ℤ).negOnePow : ℤ) • U₂.d (u.toFun x)
          have hu : u.toFun (U₁.d x) = U₂.d (u.toFun x) := LinearMap.congr_fun u.map_d x
          rw [map_zsmul, hu] }
    let toLin : (coneModule g₁).M →ₗ[R] (coneModule g₂).M :=
      d₂.coordinates.symm.toLinearMap.comp ((LinearMap.prodMap v.toFun uSh.toFun).comp d₁.coordinates.toLinearMap)
    refine
      { toFun := toLin
        map_smul := fun z a ↦ by
          apply d₂.coordinates.injective
          change d₂.coordinates (d₂.coordinates.symm
              (v.toFun (d₁.coordinates (MulOpposite.op a • z)).1,
               u.toFun (d₁.coordinates (MulOpposite.op a • z)).2)) =
            d₂.coordinates (MulOpposite.op a • d₂.coordinates.symm
              (v.toFun (d₁.coordinates z).1, u.toFun (d₁.coordinates z).2))
          rw [LinearEquiv.apply_symm_apply]
          have h1 : d₁.coordinates (MulOpposite.op a • z) =
              (MulOpposite.op a • (d₁.coordinates z).1, MulOpposite.op a • (d₁.coordinates z).2) := rfl
          have h2 : ∀ p : V₂.M × (DifferentialGradedModule.shift U₂ 1).M,
              d₂.coordinates (MulOpposite.op a • d₂.coordinates.symm p) =
                (MulOpposite.op a • p.1, MulOpposite.op a • p.2) := fun p ↦ by
            have hr : d₂.coordinates (MulOpposite.op a • d₂.coordinates.symm p) =
                (MulOpposite.op a • (d₂.coordinates (d₂.coordinates.symm p)).1,
                 MulOpposite.op a • (d₂.coordinates (d₂.coordinates.symm p)).2) := rfl
            rw [hr, LinearEquiv.apply_symm_apply]
          rw [h1, h2]
          exact Prod.ext (v.map_smul _ a) (u.map_smul _ a)
        map_grading := fun n z hz ↦ by
          rw [d₂.grading_iff]
          have hz' := (d₁.grading_iff n z).mp hz
          have hc : d₂.coordinates (toLin z) = (v.toFun (d₁.coordinates z).1, u.toFun (d₁.coordinates z).2) :=
            d₂.coordinates.apply_symm_apply _
          rw [hc]
          exact ⟨v.map_grading n _ hz'.1, u.map_grading (n + 1) _ hz'.2⟩
        map_d := LinearMap.ext fun z ↦ by
          apply d₂.coordinates.injective
          have hc1 : d₂.coordinates (toLin ((coneModule g₁).d z)) =
              (v.toFun ((d₁.coordinates ((coneModule g₁).d z)).1),
               u.toFun ((d₁.coordinates ((coneModule g₁).d z)).2)) :=
            d₂.coordinates.apply_symm_apply _
          have hd1 : d₁.coordinates ((coneModule g₁).d z) =
              (V₁.d (d₁.coordinates z).1 + g₁.toFun (d₁.coordinates z).2,
               -(U₁.d (d₁.coordinates z).2)) := rfl
          have hc2 : d₂.coordinates ((coneModule g₂).d (toLin z)) =
              (V₂.d (d₂.coordinates (toLin z)).1 + g₂.toFun (d₂.coordinates (toLin z)).2,
               -(U₂.d (d₂.coordinates (toLin z)).2)) := rfl
          have hc0 : d₂.coordinates (toLin z) = (v.toFun (d₁.coordinates z).1, u.toFun (d₁.coordinates z).2) :=
            d₂.coordinates.apply_symm_apply _
          change d₂.coordinates (toLin ((coneModule g₁).d z)) = d₂.coordinates ((coneModule g₂).d (toLin z))
          rw [hc1, hd1, hc2, hc0]
          apply Prod.ext
          · dsimp only
            have hv : v.toFun (V₁.d (d₁.coordinates z).1) = V₂.d (v.toFun (d₁.coordinates z).1) :=
              LinearMap.congr_fun v.map_d (d₁.coordinates z).1
            rw [map_add, hv]
            congr 1
            exact (congrArg (fun φ : U₁ ⟶ V₂ ↦ φ.toFun (d₁.coordinates z).2) huv).symm
          · dsimp only
            have hu : u.toFun (U₁.d (d₁.coordinates z).2) = U₂.d (u.toFun (d₁.coordinates z).2) :=
              LinearMap.congr_fun u.map_d (d₁.coordinates z).2
            rw [map_neg, hu] }
  let fwd := mkHom eK.hom eL.hom hcomm
  let bwd := mkHom eK.inv eL.inv hcomm_inv
  refine ⟨fwd, bwd, ?_, ?_⟩
  · apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro z
    apply c₁.coordinates.injective
    change c₁.coordinates (c₁.coordinates.symm
      (eL.inv.toFun (c₂.coordinates (c₂.coordinates.symm (eL.hom.toFun (c₁.coordinates z).1,
        eK.hom.toFun (c₁.coordinates z).2))).1,
       eK.inv.toFun (c₂.coordinates (c₂.coordinates.symm (eL.hom.toFun (c₁.coordinates z).1,
        eK.hom.toFun (c₁.coordinates z).2))).2)) = c₁.coordinates z
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact Prod.ext
      (congrArg (fun φ : L₁ ⟶ L₁ ↦ φ.toFun (c₁.coordinates z).1) eL.hom_inv_id)
      (congrArg (fun φ : K₁ ⟶ K₁ ↦ φ.toFun (c₁.coordinates z).2) eK.hom_inv_id)
  · apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro z
    apply c₂.coordinates.injective
    change c₂.coordinates (c₂.coordinates.symm
      (eL.hom.toFun (c₁.coordinates (c₁.coordinates.symm (eL.inv.toFun (c₂.coordinates z).1,
        eK.inv.toFun (c₂.coordinates z).2))).1,
       eK.hom.toFun (c₁.coordinates (c₁.coordinates.symm (eL.inv.toFun (c₂.coordinates z).1,
        eK.inv.toFun (c₂.coordinates z).2))).2)) = c₂.coordinates z
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact Prod.ext
      (congrArg (fun φ : L₂ ⟶ L₂ ↦ φ.toFun (c₂.coordinates z).1) eL.inv_hom_id)
      (congrArg (fun φ : K₂ ⟶ K₂ ↦ φ.toFun (c₂.coordinates z).2) eK.inv_hom_id)

/-- Naturality of `dgExtModule_swap_iso` in the second variable. -/
lemma dgExtModule_swap_iso_natural_right {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁)
    {K L : DifferentialGradedModule.{0, 0, 0} A₂} (f : K ⟶ L) :
    (dgExtModule_swap_iso M₁ K).hom ≫ (restrictScalarsFunctor (tensorSwap A₁ A₂)).map (dgExtMap f (𝟙 M₁)) =
      dgExtMap (𝟙 M₁) f ≫ (dgExtModule_swap_iso M₁ L).hom := by
  apply DifferentialGradedModule.Hom.ext
  let lhs : (M₁.M ⊗[R] K.M) →ₗ[R] (L.M ⊗[R] M₁.M) :=
    ((dgExtModule_swap_iso M₁ K).hom ≫ (restrictScalarsFunctor (tensorSwap A₁ A₂)).map (dgExtMap f (𝟙 M₁))).toFun
  let rhs : (M₁.M ⊗[R] K.M) →ₗ[R] (L.M ⊗[R] M₁.M) :=
    (dgExtMap (𝟙 M₁) f ≫ (dgExtModule_swap_iso M₁ L).hom).toFun
  show lhs = rhs
  refine TensorProduct.ext' fun m₁ k ↦ ?_
  induction m₁ using DirectSum.Decomposition.inductionOn M₁.grading with
  | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
  | add u v hu hv =>
    rw [TensorProduct.add_tmul, map_add, map_add, hu, hv]
  | @homogeneous p m₁ =>
    induction k using DirectSum.Decomposition.inductionOn K.grading with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add u v hu hv =>
      rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
    | @homogeneous q k =>
      have hfk : f.toFun k.1 ∈ L.grading q := f.map_grading q k.1 k.2
      have hsw : ∀ {N : DifferentialGradedModule.{0, 0, 0} A₂} (y : N.grading q),
          ((dgExtModule_swap_iso M₁ N).hom.toFun (m₁.1 ⊗ₜ[R] y.1) : N.M ⊗[R] M₁.M) =
            ((p * q).negOnePow : ℤ) • (y.1 ⊗ₜ[R] m₁.1) := fun {N} y ↦ by
        let bil : M₁.M →ₗ[R] N.M →ₗ[R] (N.M ⊗[R] M₁.M) :=
          (DirectSum.toModule R ℤ (N.M →ₗ[R] (N.M ⊗[R] M₁.M)) fun p' ↦
            { toFun := fun a₁ ↦
                { toFun := fun a₂ ↦ (koszulPower N p' a₂) ⊗ₜ[R] a₁.1
                  map_add' := fun u v ↦ by rw [map_add, TensorProduct.add_tmul]
                  map_smul' := fun r u ↦ by rw [RingHom.id_apply, map_smul, TensorProduct.smul_tmul'] }
              map_add' := fun u v ↦ LinearMap.ext fun a₂ ↦ by
                change (koszulPower N p' a₂) ⊗ₜ[R] (u.1 + v.1) =
                  (koszulPower N p' a₂) ⊗ₜ[R] u.1 + (koszulPower N p' a₂) ⊗ₜ[R] v.1
                rw [TensorProduct.tmul_add]
              map_smul' := fun r u ↦ LinearMap.ext fun a₂ ↦ by
                change (koszulPower N p' a₂) ⊗ₜ[R] (r • u.1) = r • ((koszulPower N p' a₂) ⊗ₜ[R] u.1)
                rw [TensorProduct.tmul_smul] }).comp
            (DirectSum.decomposeLinearEquiv M₁.grading).toLinearMap
        change TensorProduct.lift bil (m₁.1 ⊗ₜ[R] y.1) = _
        rw [TensorProduct.lift.tmul]
        simp only [bil, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof, LinearMap.coe_mk,
          AddHom.coe_mk, koszulPower_apply_coe, ← Int.cast_smul_eq_zsmul R, ← TensorProduct.smul_tmul']
      change (dgExtMap f (𝟙 M₁)).toFun ((dgExtModule_swap_iso M₁ K).hom.toFun (m₁.1 ⊗ₜ[R] k.1)) =
        (dgExtModule_swap_iso M₁ L).hom.toFun ((dgExtMap (𝟙 M₁) f).toFun (m₁.1 ⊗ₜ[R] k.1))
      have h1 : (dgExtMap (𝟙 M₁) f).toFun (m₁.1 ⊗ₜ[R] k.1) = m₁.1 ⊗ₜ[R] f.toFun k.1 := rfl
      have h2 : (dgExtModule_swap_iso M₁ K).hom.toFun (m₁.1 ⊗ₜ[R] k.1) =
          ((p * q).negOnePow : ℤ) • ((k.1 ⊗ₜ[R] m₁.1 : K.M ⊗[R] M₁.M) : (dgExtModule K M₁).M) :=
        hsw k
      rw [h1, h2, hsw ⟨f.toFun k.1, hfk⟩]
      exact map_zsmul (dgExtMap f (𝟙 M₁)).toFun ((p * q).negOnePow : ℤ) (k.1 ⊗ₜ[R] m₁.1)

/-- `dgExtModule M₁ (coneModule f) ≅ coneModule (dgExtMap (𝟙 M₁) f)`. -/
def dgExtModule_cone_right_iso {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁)
    {K L : DifferentialGradedModule.{0, 0, 0} A₂} (f : K ⟶ L) :
    dgExtModule M₁ (coneModule f) ≅ coneModule (dgExtMap (𝟙 M₁) f) :=
  dgExtModule_swap_iso M₁ (coneModule f) ≪≫
    (restrictScalarsFunctor (tensorSwap A₁ A₂)).mapIso (dgExtModule_cone_left_iso f M₁) ≪≫
    restrictScalarsConeIso (tensorSwap A₁ A₂) (dgExtMap f (𝟙 M₁)) ≪≫
    coneModuleIso (dgExtModule_swap_iso M₁ K).symm (dgExtModule_swap_iso M₁ L).symm
      (by
        have h := dgExtModule_swap_iso_natural_right M₁ f
        let g₁ : restrictScalars (tensorSwap A₁ A₂) (dgExtModule K M₁) ⟶
            restrictScalars (tensorSwap A₁ A₂) (dgExtModule L M₁) :=
          (restrictScalarsFunctor (tensorSwap A₁ A₂)).map (dgExtMap f (𝟙 M₁))
        change (dgExtModule_swap_iso M₁ K).inv ≫ dgExtMap (𝟙 M₁) f = g₁ ≫ (dgExtModule_swap_iso M₁ L).inv
        have h' : (dgExtModule_swap_iso M₁ K).hom ≫ g₁ = dgExtMap (𝟙 M₁) f ≫ (dgExtModule_swap_iso M₁ L).hom := h
        rw [Iso.inv_comp_eq, ← Category.assoc, h', Category.assoc, Iso.hom_inv_id, Category.comp_id])

/-- Shift functoriality on DG module isomorphisms. -/
def dgModShiftIso {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (e : M ≅ N) (k : ℤ) :
    DifferentialGradedModule.shift M k ≅ DifferentialGradedModule.shift N k where
  hom :=
    { toFun := e.hom.toFun
      map_smul := e.hom.map_smul
      map_grading := fun n x hx ↦ e.hom.map_grading (n + k) x hx
      map_d := LinearMap.ext fun x ↦ by
        change e.hom.toFun ((k.negOnePow : ℤ) • M.d x) = (k.negOnePow : ℤ) • N.d (e.hom.toFun x)
        have hd : e.hom.toFun (M.d x) = N.d (e.hom.toFun x) := LinearMap.congr_fun e.hom.map_d x
        rw [map_zsmul, hd] }
  inv :=
    { toFun := e.inv.toFun
      map_smul := e.inv.map_smul
      map_grading := fun n x hx ↦ e.inv.map_grading (n + k) x hx
      map_d := LinearMap.ext fun x ↦ by
        change e.inv.toFun ((k.negOnePow : ℤ) • N.d x) = (k.negOnePow : ℤ) • M.d (e.inv.toFun x)
        have hd : e.inv.toFun (N.d x) = M.d (e.inv.toFun x) := LinearMap.congr_fun e.inv.map_d x
        rw [map_zsmul, hd] }
  hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦
    congrArg (fun φ : M ⟶ M ↦ φ.toFun x) e.hom_inv_id)
  inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦
    congrArg (fun φ : N ⟶ N ↦ φ.toFun x) e.inv_hom_id)

/-- **`kroneckerC1 R ≅ (Wᵒᵖ e₀) ⊠ kroneckerTestRight R`** strictly in `Mod^{dg}_{Wᵉ}`. -/
def kroneckerC1_iso_dgExtModule (R : Type 0) [CommRing R] :
    kroneckerC1 R ≅
      dgExtModule ((kroneckerDGA R).oppFD.vertexProj (Fin.rev (0 : Fin 2) : Fin (kroneckerDGA R).oppFD.numVertices))
        (kroneckerTestRight R) := by
  let W := kroneckerDGA R
  let v0 : Fin W.oppFD.numVertices := Fin.rev (0 : Fin 2)
  let eK : dgExtModule (W.oppFD.vertexProj v0) (DifferentialGradedModule.shift (W.vertexProj 1) 2) ≅
      kroneckerX R :=
    dgExtModule_shift_right_iso (W.oppFD.vertexProj v0) (W.vertexProj 1) 2 ≪≫
      dgModShiftIso (dgExtModule_vertexProj_iso W.oppFD W v0 1) 2
  let eL : dgExtModule (W.oppFD.vertexProj v0) (W.vertexProj 0) ≅ kroneckerP00 R :=
    dgExtModule_vertexProj_iso W.oppFD W v0 0
  have hcomm : eK.hom ≫ kroneckerI1 R = dgExtMap (𝟙 (W.oppFD.vertexProj v0)) (kroneckerEllMap R) ≫ eL.hom := by
    apply DifferentialGradedModule.Hom.ext
    let lhs : ((W.oppFD.vertexProj v0).M ⊗[R] (DifferentialGradedModule.shift (W.vertexProj 1) 2).M) →ₗ[R]
        (kroneckerP00 R).M := (eK.hom ≫ kroneckerI1 R).toFun
    let rhs : ((W.oppFD.vertexProj v0).M ⊗[R] (DifferentialGradedModule.shift (W.vertexProj 1) 2).M) →ₗ[R]
        (kroneckerP00 R).M := (dgExtMap (𝟙 (W.oppFD.vertexProj v0)) (kroneckerEllMap R) ≫ eL.hom).toFun
    show lhs = rhs
    refine TensorProduct.ext' fun a b ↦ ?_
    induction a using DirectSum.Decomposition.inductionOn (W.oppFD.vertexProj v0).grading with
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
    | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, hu, hv]
    | @homogeneous p a =>
      have hk2 : ((2 * p).negOnePow : ℤ) = 1 := by
        rw [Int.negOnePow_even _ ⟨p, by ring⟩]; rfl
      have hkosz : koszulPower (W.oppFD.vertexProj v0) 2 a.1 = a.1 := by
        rw [koszulPower_apply_coe (W.oppFD.vertexProj v0) 2 p a, hk2, one_zsmul]
      apply Subtype.ext
      let e0Opp : W.oppFD.toDGA.A := (opposite R W.toDGA).equiv.symm (KroneckerCarrier.e0 R)
      change (GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading
          (e0Opp ⊗ₜ[R] (KroneckerCarrier.ell R))) *
          GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading
            ((koszulPower (W.oppFD.vertexProj v0) 2 a.1).1 ⊗ₜ[R] b.1) =
        GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading
          (a.1.1 ⊗ₜ[R] (KroneckerCarrier.ell R * b.1))
      rw [hkosz]
      have ha_deg : a.1.1 ∈ W.oppFD.toDGA.grading p := a.2
      have hell : KroneckerCarrier.ell R ∈ W.toDGA.grading (-2) := ⟨rfl, rfl, rfl⟩
      have hmul := GradedTensorProduct.tmul_coe_mul_coe_tmul W.oppFD.toDGA.grading W.toDGA.grading
        e0Opp (⟨KroneckerCarrier.ell R, hell⟩ : W.toDGA.grading (-2)) ⟨a.1.1, ha_deg⟩ b.1
      have hsign : ((-2 : ℤ) * p).negOnePow = 1 :=
        Int.negOnePow_even _ ⟨-p, by ring⟩
      have hmul' : GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading
            (e0Opp ⊗ₜ[R] (KroneckerCarrier.ell R)) *
          GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading (a.1.1 ⊗ₜ[R] b.1) =
          GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading
            ((e0Opp * a.1.1) ⊗ₜ[R] (KroneckerCarrier.ell R * b.1)) := by
        simpa only [GradedTensorProduct.tmul, ← Int.negOnePow_def, hsign, one_smul] using hmul
      rw [hmul']
      have ha_idem : e0Opp * a.1.1 = a.1.1 := a.1.2
      rw [ha_idem]
  exact (coneModuleIso eK eL hcomm).symm ≪≫
    (dgExtModule_cone_right_iso (W.oppFD.vertexProj v0) (kroneckerEllMap R)).symm

/-- **`kroneckerC2 R ≅ kroneckerTestOpp R ⊠ (e₁ W)`** strictly in `Mod^{dg}_{Wᵉ}`. -/
def kroneckerC2_iso_dgExtModule (R : Type 0) [CommRing R] :
    kroneckerC2 R ≅ dgExtModule (kroneckerTestOpp R) ((kroneckerDGA R).vertexProj 1) := by
  let W := kroneckerDGA R
  let v0 : Fin W.oppFD.numVertices := Fin.rev (0 : Fin 2)
  let v1 : Fin W.oppFD.numVertices := Fin.rev (1 : Fin 2)
  let eK : dgExtModule (DifferentialGradedModule.shift (W.oppFD.vertexProj v0) 2) (W.vertexProj 1) ≅
      kroneckerX R :=
    dgExtModule_shift_left_iso (W.oppFD.vertexProj v0) (W.vertexProj 1) 2 ≪≫
      dgModShiftIso (dgExtModule_vertexProj_iso W.oppFD W v0 1) 2
  let eL : dgExtModule (W.oppFD.vertexProj v1) (W.vertexProj 1) ≅ kroneckerP11 R :=
    dgExtModule_vertexProj_iso W.oppFD W v1 1
  have hcomm : eK.hom ≫ kroneckerI2 R = dgExtMap (kroneckerEllOppMap R) (𝟙 (W.vertexProj 1)) ≫ eL.hom := by
    apply DifferentialGradedModule.Hom.ext
    let lhs : ((W.oppFD.vertexProj v0).M ⊗[R] (W.vertexProj 1).M) →ₗ[R] (kroneckerP11 R).M :=
      (eK.hom ≫ kroneckerI2 R).toFun
    let rhs : ((W.oppFD.vertexProj v0).M ⊗[R] (W.vertexProj 1).M) →ₗ[R] (kroneckerP11 R).M :=
      (dgExtMap (kroneckerEllOppMap R) (𝟙 (W.vertexProj 1)) ≫ eL.hom).toFun
    show lhs = rhs
    refine TensorProduct.ext' fun a b ↦ ?_
    induction a using DirectSum.Decomposition.inductionOn (W.oppFD.vertexProj v0).grading with
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
    | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, hu, hv]
    | @homogeneous p a =>
      apply Subtype.ext
      let ellOpp : W.oppFD.toDGA.A := (opposite R W.toDGA).equiv.symm (KroneckerCarrier.ell R)
      change (GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading
          (ellOpp ⊗ₜ[R] (KroneckerCarrier.e1 R))) *
          GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading (a.1.1 ⊗ₜ[R] b.1) =
        GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading
          ((ellOpp * a.1.1) ⊗ₜ[R] b.1)
      have ha_deg : a.1.1 ∈ W.oppFD.toDGA.grading p := a.2
      have he1 : KroneckerCarrier.e1 R ∈ W.toDGA.grading 0 := rfl
      have hmul := GradedTensorProduct.tmul_coe_mul_coe_tmul W.oppFD.toDGA.grading W.toDGA.grading
        ellOpp (⟨KroneckerCarrier.e1 R, he1⟩ : W.toDGA.grading 0) ⟨a.1.1, ha_deg⟩ b.1
      have hmul' : GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading
            (ellOpp ⊗ₜ[R] (KroneckerCarrier.e1 R)) *
          GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading (a.1.1 ⊗ₜ[R] b.1) =
          GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading
            ((ellOpp * a.1.1) ⊗ₜ[R] (KroneckerCarrier.e1 R * b.1)) := by
        simpa only [GradedTensorProduct.tmul, zero_mul, zpow_zero, one_smul] using hmul
      have hb1 : KroneckerCarrier.e1 R * b.1 = b.1 := b.2
      rw [hmul', hb1]
  exact (coneModuleIso eK eL hcomm).symm ≪≫
    (dgExtModule_cone_left_iso (kroneckerEllOppMap R) (W.vertexProj 1)).symm

end KroneckerConeFactorizations

/-! ## Section 2: Middle-Four Exterior Product Interchange for DG Modules -/

section MiddleFourModule

variable {R : Type 0} [CommRing R]

private def dgExtMiddleFourLin {A₁ B₁ A₂ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    (X₁ : DifferentialGradedModule.{0, 0, 0} A₁) (Y₁ : DifferentialGradedModule.{0, 0, 0} B₁)
    (X₂ : DifferentialGradedModule.{0, 0, 0} A₂) (Y₂ : DifferentialGradedModule.{0, 0, 0} B₂) :
    ((X₁.M ⊗[R] Y₁.M) ⊗[R] (X₂.M ⊗[R] Y₂.M)) →ₗ[R] ((X₁.M ⊗[R] X₂.M) ⊗[R] (Y₁.M ⊗[R] Y₂.M)) :=
  TensorProduct.lift
    (TensorProduct.lift
      { toFun := fun x₁ ↦
          (DirectSum.toModule R ℤ ((X₂.M ⊗[R] Y₂.M) →ₗ[R] ((X₁.M ⊗[R] X₂.M) ⊗[R] (Y₁.M ⊗[R] Y₂.M))) fun q₁ ↦
            { toFun := fun y₁ ↦
                TensorProduct.lift
                  { toFun := fun x₂ ↦
                      { toFun := fun y₂ ↦ (x₁ ⊗ₜ[R] koszulPower X₂ q₁ x₂) ⊗ₜ[R] (y₁.1 ⊗ₜ[R] y₂)
                        map_add' := fun u v ↦ by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
                        map_smul' := fun r u ↦ by
                          rw [RingHom.id_apply, TensorProduct.tmul_smul, TensorProduct.tmul_smul] }
                    map_add' := fun u v ↦ LinearMap.ext fun y₂ ↦ by
                      change (x₁ ⊗ₜ[R] koszulPower X₂ q₁ (u + v)) ⊗ₜ[R] (y₁.1 ⊗ₜ[R] y₂) =
                        (x₁ ⊗ₜ[R] koszulPower X₂ q₁ u) ⊗ₜ[R] (y₁.1 ⊗ₜ[R] y₂) +
                        (x₁ ⊗ₜ[R] koszulPower X₂ q₁ v) ⊗ₜ[R] (y₁.1 ⊗ₜ[R] y₂)
                      rw [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
                    map_smul' := fun r u ↦ LinearMap.ext fun y₂ ↦ by
                      change (x₁ ⊗ₜ[R] koszulPower X₂ q₁ (r • u)) ⊗ₜ[R] (y₁.1 ⊗ₜ[R] y₂) =
                        r • ((x₁ ⊗ₜ[R] koszulPower X₂ q₁ u) ⊗ₜ[R] (y₁.1 ⊗ₜ[R] y₂))
                      rw [map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul'] }
              map_add' := fun u v ↦ TensorProduct.ext' fun x₂ y₂ ↦ by
                change (x₁ ⊗ₜ[R] koszulPower X₂ q₁ x₂) ⊗ₜ[R] ((u.1 + v.1) ⊗ₜ[R] y₂) =
                  (x₁ ⊗ₜ[R] koszulPower X₂ q₁ x₂) ⊗ₜ[R] (u.1 ⊗ₜ[R] y₂) +
                  (x₁ ⊗ₜ[R] koszulPower X₂ q₁ x₂) ⊗ₜ[R] (v.1 ⊗ₜ[R] y₂)
                rw [TensorProduct.add_tmul, TensorProduct.tmul_add]
              map_smul' := fun r u ↦ TensorProduct.ext' fun x₂ y₂ ↦ by
                change (x₁ ⊗ₜ[R] koszulPower X₂ q₁ x₂) ⊗ₜ[R] ((r • u.1) ⊗ₜ[R] y₂) =
                  r • ((x₁ ⊗ₜ[R] koszulPower X₂ q₁ x₂) ⊗ₜ[R] (u.1 ⊗ₜ[R] y₂))
                rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul] }).comp
            (DirectSum.decomposeLinearEquiv Y₁.grading).toLinearMap
        map_add' := fun u v ↦ LinearMap.ext fun y₁ ↦ by
          induction y₁ using DirectSum.Decomposition.inductionOn Y₁.grading with
          | zero => simp only [map_zero]
          | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
          | @homogeneous q₁ y₁ =>
            refine TensorProduct.ext' fun x₂ y₂ ↦ ?_
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.add_apply,
              DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof, LinearMap.coe_mk,
              AddHom.coe_mk, TensorProduct.lift.tmul, TensorProduct.add_tmul]
        map_smul' := fun r u ↦ LinearMap.ext fun y₁ ↦ by
          induction y₁ using DirectSum.Decomposition.inductionOn Y₁.grading with
          | zero => simp only [map_zero]
          | add a b ha hb => simp only [map_add, LinearMap.smul_apply, ha, hb]
          | @homogeneous q₁ y₁ =>
            refine TensorProduct.ext' fun x₂ y₂ ↦ ?_
            simp only [RingHom.id_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              LinearMap.smul_apply, DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof,
              LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul, TensorProduct.smul_tmul'] })

private lemma dgExtMiddleFourLin_tmul {A₁ B₁ A₂ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    (X₁ : DifferentialGradedModule.{0, 0, 0} A₁) (Y₁ : DifferentialGradedModule.{0, 0, 0} B₁)
    (X₂ : DifferentialGradedModule.{0, 0, 0} A₂) (Y₂ : DifferentialGradedModule.{0, 0, 0} B₂)
    {q₁ p₂ : ℤ} (x₁ : X₁.M) (y₁ : Y₁.grading q₁) (x₂ : X₂.grading p₂) (y₂ : Y₂.M) :
    dgExtMiddleFourLin X₁ Y₁ X₂ Y₂ ((x₁ ⊗ₜ[R] y₁.1) ⊗ₜ[R] (x₂.1 ⊗ₜ[R] y₂)) =
      ((q₁ * p₂).negOnePow : ℤ) • ((x₁ ⊗ₜ[R] x₂.1) ⊗ₜ[R] (y₁.1 ⊗ₜ[R] y₂)) := by
  unfold dgExtMiddleFourLin
  rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [TensorProduct.lift.tmul]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [koszulPower_apply_coe, ← Int.cast_smul_eq_zsmul R, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul']
  exact Int.cast_smul_eq_zsmul R ((q₁ * p₂).negOnePow : ℤ) ((x₁ ⊗ₜ[R] x₂.1) ⊗ₜ[R] (y₁.1 ⊗ₜ[R] y₂))

private lemma dgExtMiddleFourLin_comp_self {A₁ B₁ A₂ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    (X₁ : DifferentialGradedModule.{0, 0, 0} A₁) (Y₁ : DifferentialGradedModule.{0, 0, 0} B₁)
    (X₂ : DifferentialGradedModule.{0, 0, 0} A₂) (Y₂ : DifferentialGradedModule.{0, 0, 0} B₂) :
    (dgExtMiddleFourLin X₁ X₂ Y₁ Y₂).comp (dgExtMiddleFourLin X₁ Y₁ X₂ Y₂) = LinearMap.id := by
  refine TensorProduct.ext' fun t₁ t₂ ↦ ?_
  induction t₁ using TensorProduct.inductionOn with
  | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, LinearMap.comp_apply] at hu hv ⊢; rw [hu, hv]
  | tmul x₁ y₁ =>
    induction t₂ using TensorProduct.inductionOn with
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, LinearMap.comp_apply] at hu hv ⊢; rw [hu, hv]
    | tmul x₂ y₂ =>
      induction y₁ using DirectSum.Decomposition.inductionOn Y₁.grading with
      | zero => simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero]
      | add u v hu hv =>
        simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, LinearMap.comp_apply] at hu hv ⊢
        rw [hu, hv]
      | @homogeneous q₁ y₁ =>
        induction x₂ using DirectSum.Decomposition.inductionOn X₂.grading with
        | zero => simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
        | add u v hu hv =>
          simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, LinearMap.comp_apply] at hu hv ⊢
          rw [hu, hv]
        | @homogeneous p₂ x₂ =>
          change dgExtMiddleFourLin X₁ X₂ Y₁ Y₂ (dgExtMiddleFourLin X₁ Y₁ X₂ Y₂
            ((x₁ ⊗ₜ[R] y₁.1) ⊗ₜ[R] (x₂.1 ⊗ₜ[R] y₂))) = (x₁ ⊗ₜ[R] y₁.1) ⊗ₜ[R] (x₂.1 ⊗ₜ[R] y₂)
          rw [dgExtMiddleFourLin_tmul X₁ Y₁ X₂ Y₂ x₁ y₁ x₂ y₂, map_zsmul,
            dgExtMiddleFourLin_tmul X₁ X₂ Y₁ Y₂ x₁ x₂ y₁ y₂, smul_smul, mul_comm p₂ q₁,
            ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _),
            Units.val_one, one_zsmul]

set_option maxRecDepth 2000 in
/-- **Middle-four interchange isomorphism of exterior products of DG modules**:
`restrictScalars (tensorMiddleFour A₁ A₂ B₁ B₂) ((X₁ ⊠ Y₁) ⊠ (X₂ ⊠ Y₂)) ≅ (X₁ ⊠ X₂) ⊠ (Y₁ ⊠ Y₂)`. -/
@[no_expose] def dgExtModule_middleFour_iso {A₁ B₁ A₂ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    (X₁ : DifferentialGradedModule.{0, 0, 0} A₁) (Y₁ : DifferentialGradedModule.{0, 0, 0} B₁)
    (X₂ : DifferentialGradedModule.{0, 0, 0} A₂) (Y₂ : DifferentialGradedModule.{0, 0, 0} B₂) :
    restrictScalars (tensorMiddleFour A₁ A₂ B₁ B₂)
        (dgExtModule (dgExtModule X₁ Y₁) (dgExtModule X₂ Y₂)) ≅
      dgExtModule (dgExtModule X₁ X₂) (dgExtModule Y₁ Y₂) := by
  let M1 := (X₁.M ⊗[R] Y₁.M) ⊗[R] (X₂.M ⊗[R] Y₂.M)
  let M2 := (X₁.M ⊗[R] X₂.M) ⊗[R] (Y₁.M ⊗[R] Y₂.M)
  let fwdLin : M1 →ₗ[R] M2 := dgExtMiddleFourLin X₁ Y₁ X₂ Y₂
  let bwdLin : M2 →ₗ[R] M1 := dgExtMiddleFourLin X₁ X₂ Y₁ Y₂
  let act1 (c : ((tensorProduct A₁ B₁).tensorProduct (tensorProduct A₂ B₂)).A) : M1 →ₗ[R] M1 :=
    dgExtAct (dgExtModule X₁ Y₁) (dgExtModule X₂ Y₂) c
  let act2 (c : ((tensorProduct A₁ A₂).tensorProduct (tensorProduct B₁ B₂)).A) : M2 →ₗ[R] M2 :=
    dgExtAct (dgExtModule X₁ X₂) (dgExtModule Y₁ Y₂) c
  have act1_zero : act1 0 = 0 := map_zero (dgExtAct (dgExtModule X₁ Y₁) (dgExtModule X₂ Y₂))
  have act2_zero : act2 0 = 0 := map_zero (dgExtAct (dgExtModule X₁ X₂) (dgExtModule Y₁ Y₂))
  have act1_add : ∀ c₁ c₂, act1 (c₁ + c₂) = act1 c₁ + act1 c₂ := fun c₁ c₂ ↦
    map_add (dgExtAct (dgExtModule X₁ Y₁) (dgExtModule X₂ Y₂)) c₁ c₂
  have act2_add : ∀ c₁ c₂, act2 (c₁ + c₂) = act2 c₁ + act2 c₂ := fun c₁ c₂ ↦
    map_add (dgExtAct (dgExtModule X₁ X₂) (dgExtModule Y₁ Y₂)) c₁ c₂
  let diff1 : M1 →ₗ[R] M1 := dgExtDifferential (dgExtModule X₁ Y₁) (dgExtModule X₂ Y₂)
  let diff2 : M2 →ₗ[R] M2 := dgExtDifferential (dgExtModule X₁ X₂) (dgExtModule Y₁ Y₂)
  have hleft : ∀ z : M1, bwdLin (fwdLin z) = z := fun z ↦
    LinearMap.congr_fun (dgExtMiddleFourLin_comp_self X₁ Y₁ X₂ Y₂) z
  have hright : ∀ z : M2, fwdLin (bwdLin z) = z := fun z ↦
    LinearMap.congr_fun (dgExtMiddleFourLin_comp_self X₁ X₂ Y₁ Y₂) z
  have hgr_aux : ∀ {C₁ D₁ C₂ D₂ : DifferentialGradedAlgebra.{0, 0} R}
      (U₁ : DifferentialGradedModule.{0, 0, 0} C₁) (V₁ : DifferentialGradedModule.{0, 0, 0} D₁)
      (U₂ : DifferentialGradedModule.{0, 0, 0} C₂) (V₂ : DifferentialGradedModule.{0, 0, 0} D₂)
      (n : ℤ) (z : (U₁.M ⊗[R] V₁.M) ⊗[R] (U₂.M ⊗[R] V₂.M)),
      z ∈ dgExtGrading (dgExtModule U₁ V₁) (dgExtModule U₂ V₂) n →
      dgExtMiddleFourLin U₁ V₁ U₂ V₂ z ∈ dgExtGrading (dgExtModule U₁ U₂) (dgExtModule V₁ V₂) n := by
    intro C₁ D₁ C₂ D₂ U₁ V₁ U₂ V₂ n z hz
    refine Submodule.span_induction
      (p := fun w _ ↦ dgExtMiddleFourLin U₁ V₁ U₂ V₂ w ∈ dgExtGrading (dgExtModule U₁ U₂) (dgExtModule V₁ V₂) n)
      ?_ (by rw [map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hz
    rintro _ ⟨s₁, s₂, t₁, t₂, ht₁, ht₂, hs, rfl⟩
    let t₁' : U₁.M ⊗[R] V₁.M := t₁
    let t₂' : U₂.M ⊗[R] V₂.M := t₂
    change t₁' ∈ dgExtGrading U₁ V₁ s₁ at ht₁
    change t₂' ∈ dgExtGrading U₂ V₂ s₂ at ht₂
    change dgExtMiddleFourLin U₁ V₁ U₂ V₂ (t₁' ⊗ₜ[R] t₂') ∈ dgExtGrading (dgExtModule U₁ U₂) (dgExtModule V₁ V₂) n
    refine Submodule.span_induction
      (p := fun w₁ _ ↦ dgExtMiddleFourLin U₁ V₁ U₂ V₂ (w₁ ⊗ₜ[R] t₂') ∈ dgExtGrading (dgExtModule U₁ U₂) (dgExtModule V₁ V₂) n)
      ?_ (by rw [TensorProduct.zero_tmul, map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [TensorProduct.add_tmul, map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by erw [← TensorProduct.smul_tmul', map_smul]; exact Submodule.smul_mem _ c hu) ht₁
    rintro _ ⟨p₁, q₁, u₁, v₁, hu₁, hv₁, hpq₁, rfl⟩
    refine Submodule.span_induction
      (p := fun w₂ _ ↦ dgExtMiddleFourLin U₁ V₁ U₂ V₂ ((u₁ ⊗ₜ[R] v₁) ⊗ₜ[R] w₂) ∈ dgExtGrading (dgExtModule U₁ U₂) (dgExtModule V₁ V₂) n)
      ?_ (by rw [TensorProduct.tmul_zero, map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [TensorProduct.tmul_add, map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by erw [TensorProduct.tmul_smul, map_smul]; exact Submodule.smul_mem _ c hu) ht₂
    rintro _ ⟨p₂, q₂, u₂, v₂, hu₂, hv₂, hpq₂, rfl⟩
    have htm := dgExtMiddleFourLin_tmul U₁ V₁ U₂ V₂ u₁ ⟨v₁, hv₁⟩ ⟨u₂, hu₂⟩ v₂
    have hmem : ((u₁ ⊗ₜ[R] u₂) ⊗ₜ[R] (v₁ ⊗ₜ[R] v₂) : (dgExtModule (dgExtModule U₁ U₂) (dgExtModule V₁ V₂)).M) ∈
        dgExtGrading (dgExtModule U₁ U₂) (dgExtModule V₁ V₂) ((p₁ + p₂) + (q₁ + q₂)) :=
      dgExtTmul_mem (dgExtModule U₁ U₂) (dgExtModule V₁ V₂)
        (dgExtTmul_mem U₁ U₂ hu₁ hu₂) (dgExtTmul_mem V₁ V₂ hv₁ hv₂)
    rw [show n = (p₁ + p₂) + (q₁ + q₂) by omega]
    change dgExtMiddleFourLin U₁ V₁ U₂ V₂ ((u₁ ⊗ₜ[R] v₁) ⊗ₜ[R] (u₂ ⊗ₜ[R] v₂)) ∈ _
    rw [htm, ← Int.cast_smul_eq_zsmul R]
    exact Submodule.smul_mem _ _ hmem
  have hsmul : ∀ (z : M1) c,
      fwdLin (act1 ((tensorMiddleFour A₁ A₂ B₁ B₂).toAlgebraHom c) z) = act2 c (fwdLin z) := by
    intro z c
    induction c using dgaTensor_induction (tensorProduct A₁ A₂) (tensorProduct B₁ B₂) with
    | hzero => rw [map_zero, act1_zero, act2_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    | hadd c₁ c₂ h₁ h₂ =>
      rw [map_add, act1_add, act2_add, LinearMap.add_apply, LinearMap.add_apply, map_add, h₁, h₂]
    | htmul _ _ cA cB =>
      rcases cA with ⟨cA, hcA⟩; rcases cB with ⟨cB, hcB⟩; dsimp only; clear hcA hcB
      induction cA using dgaTensor_induction A₁ A₂ with
      | hzero =>
        rw [TensorProduct.zero_tmul, map_zero, map_zero, act1_zero, act2_zero, LinearMap.zero_apply,
          LinearMap.zero_apply, map_zero]
      | hadd u v hu hv =>
        rw [TensorProduct.add_tmul, map_add, map_add, act1_add, act2_add, LinearMap.add_apply,
          LinearMap.add_apply, map_add]
        exact congrArg₂ (· + ·) hu hv
      | htmul r₁ r₂ a₁ a₂ =>
        let a12 : (tensorProduct A₁ A₂).A := GradedTensorProduct.of R A₁.grading A₂.grading (a₁.1 ⊗ₜ[R] a₂.1)
        induction cB using dgaTensor_induction B₁ B₂ with
        | hzero =>
          rw [TensorProduct.tmul_zero, map_zero, map_zero, act1_zero, act2_zero, LinearMap.zero_apply,
            LinearMap.zero_apply, map_zero]
        | hadd u v hu hv =>
          rw [TensorProduct.tmul_add, map_add, map_add, act1_add, act2_add, LinearMap.add_apply,
            LinearMap.add_apply, map_add]
          exact congrArg₂ (· + ·) hu hv
        | htmul s₁ s₂ b₁ b₂ =>
          let cc := GradedTensorProduct.of R (tensorProduct A₁ A₂).grading (tensorProduct B₁ B₂).grading
            (a12 ⊗ₜ[R] GradedTensorProduct.of R B₁.grading B₂.grading (b₁.1 ⊗ₜ[R] b₂.1))
          let lhsL : M1 →ₗ[R] M2 := fwdLin.comp (act1 ((tensorMiddleFour A₁ A₂ B₁ B₂).toAlgebraHom cc))
          let rhsL : M1 →ₗ[R] M2 := (act2 cc).comp fwdLin
          have hlin : lhsL = rhsL := by
            refine TensorProduct.ext' fun t₁ t₂ ↦ ?_
            induction t₁ using TensorProduct.inductionOn with
            | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, hu, hv]
            | tmul x₁ y₁ =>
              induction t₂ using TensorProduct.inductionOn with
              | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
              | tmul x₂ y₂ =>
                induction y₁ using DirectSum.Decomposition.inductionOn Y₁.grading with
                | zero => rw [TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero, map_zero]
                | add u v hu hv => rw [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, map_add, hu, hv]
                | @homogeneous q₁ y₁ =>
                  induction x₂ using DirectSum.Decomposition.inductionOn X₂.grading with
                  | zero => rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, map_zero]
                  | add u v hu hv => rw [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, map_add, hu, hv]
                  | @homogeneous p₂ x₂ =>
                    induction y₂ using DirectSum.Decomposition.inductionOn Y₂.grading with
                    | zero => rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero, map_zero, map_zero]
                    | add u v hu hv => rw [TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add, hu, hv]
                    | @homogeneous q₂ y₂ =>
                      have hab₁ : GradedTensorProduct.of R A₁.grading B₁.grading (a₁.1 ⊗ₜ[R] b₁.1) ∈
                          (tensorProduct A₁ B₁).grading (r₁ + s₁) :=
                        tmul_mem_grading A₁ B₁ r₁ s₁ a₁.1 b₁.1 a₁.2 b₁.2
                      have ha12 : a12 ∈ (tensorProduct A₁ A₂).grading (r₁ + r₂) :=
                        tmul_mem_grading A₁ A₂ r₁ r₂ a₁.1 a₂.1 a₁.2 a₂.2
                      have hxy₂ : x₂.1 ⊗ₜ[R] y₂.1 ∈ (dgExtModule X₂ Y₂).grading (p₂ + q₂) :=
                        dgExtTmul_mem X₂ Y₂ x₂.2 y₂.2
                      have hy12 : y₁.1 ⊗ₜ[R] y₂.1 ∈ (dgExtModule Y₁ Y₂).grading (q₁ + q₂) :=
                        dgExtTmul_mem Y₁ Y₂ y₁.2 y₂.2
                      have hy₁b : MulOpposite.op b₁.1 • y₁.1 ∈ Y₁.grading (q₁ + s₁) :=
                        Y₁.smul_mem q₁ s₁ y₁.1 b₁.1 y₁.2 b₁.2
                      have hx₂a : MulOpposite.op a₂.1 • x₂.1 ∈ X₂.grading (p₂ + r₂) :=
                        X₂.smul_mem p₂ r₂ x₂.1 a₂.1 x₂.2 a₂.2
                      have htm4 := tensorMiddleFour_tmul A₁ A₂ B₁ B₂ a₁.1 a₂ b₁ b₂.1
                      have hact1 : act1 ((tensorMiddleFour A₁ A₂ B₁ B₂).toAlgebraHom cc)
                            ((x₁ ⊗ₜ[R] y₁.1) ⊗ₜ[R] (x₂.1 ⊗ₜ[R] y₂.1)) =
                          ((r₂ * s₁).negOnePow : ℤ) •
                            (((r₁ + s₁) * (p₂ + q₂)).negOnePow : ℤ) •
                              ((((r₁ * q₁).negOnePow : ℤ) • ((MulOpposite.op a₁.1 • x₁) ⊗ₜ[R] (MulOpposite.op b₁.1 • y₁.1))) ⊗ₜ[R]
                               (((r₂ * q₂).negOnePow : ℤ) • ((MulOpposite.op a₂.1 • x₂.1) ⊗ₜ[R] (MulOpposite.op b₂.1 • y₂.1)))) := by
                        let txy₁ : (dgExtModule X₁ Y₁).M := x₁ ⊗ₜ[R] y₁.1
                        let txy₂ : (dgExtModule X₂ Y₂).grading (p₂ + q₂) := ⟨x₂.1 ⊗ₜ[R] y₂.1, hxy₂⟩
                        let hab₁' : (tensorProduct A₁ B₁).grading (r₁ + s₁) := ⟨_, hab₁⟩
                        change dgExtAct (dgExtModule X₁ Y₁) (dgExtModule X₂ Y₂)
                          ((tensorMiddleFour A₁ A₂ B₁ B₂).toAlgebraHom cc) (txy₁ ⊗ₜ[R] txy₂.1) = _
                        rw [htm4, ← Int.cast_smul_eq_zsmul R ((r₂ * s₁).negOnePow : ℤ),
                          (dgExtAct (dgExtModule X₁ Y₁) (dgExtModule X₂ Y₂)).map_smul,
                          LinearMap.smul_apply, Int.cast_smul_eq_zsmul,
                          dgExtAct_tmul (dgExtModule X₁ Y₁) (dgExtModule X₂ Y₂) hab₁' _ txy₁ txy₂]
                        change ((r₂ * s₁).negOnePow : ℤ) •
                          (((r₁ + s₁) * (p₂ + q₂)).negOnePow : ℤ) •
                            ((MulOpposite.op hab₁'.1 • txy₁) ⊗ₜ[R] (MulOpposite.op _ • txy₂.1)) = _
                        rw [dgExtModule_smul_tmul X₁ Y₁ a₁ b₁.1 x₁ y₁,
                          dgExtModule_smul_tmul X₂ Y₂ a₂ b₂.1 x₂.1 y₂]
                        rfl
                      have hact2 : act2 cc ((x₁ ⊗ₜ[R] x₂.1) ⊗ₜ[R] (y₁.1 ⊗ₜ[R] y₂.1)) =
                          (((r₁ + r₂) * (q₁ + q₂)).negOnePow : ℤ) •
                            ((((r₁ * p₂).negOnePow : ℤ) • ((MulOpposite.op a₁.1 • x₁) ⊗ₜ[R] (MulOpposite.op a₂.1 • x₂.1))) ⊗ₜ[R]
                             (((s₁ * q₂).negOnePow : ℤ) • ((MulOpposite.op b₁.1 • y₁.1) ⊗ₜ[R] (MulOpposite.op b₂.1 • y₂.1)))) := by
                        let txx : (dgExtModule X₁ X₂).M := x₁ ⊗ₜ[R] x₂.1
                        let tyy : (dgExtModule Y₁ Y₂).grading (q₁ + q₂) := ⟨y₁.1 ⊗ₜ[R] y₂.1, hy12⟩
                        let ha12' : (tensorProduct A₁ A₂).grading (r₁ + r₂) := ⟨a12, ha12⟩
                        change dgExtAct (dgExtModule X₁ X₂) (dgExtModule Y₁ Y₂) cc (txx ⊗ₜ[R] tyy.1) = _
                        rw [dgExtAct_tmul (dgExtModule X₁ X₂) (dgExtModule Y₁ Y₂) ha12' _ txx tyy]
                        change (((r₁ + r₂) * (q₁ + q₂)).negOnePow : ℤ) •
                            ((MulOpposite.op ha12'.1 • txx) ⊗ₜ[R] (MulOpposite.op _ • tyy.1)) = _
                        rw [dgExtModule_smul_tmul X₁ X₂ a₁ a₂.1 x₁ x₂,
                          dgExtModule_smul_tmul Y₁ Y₂ b₁ b₂.1 y₁.1 y₂]
                        rfl
                      have hzl : ∀ (n : ℤ) (u : X₁.M ⊗[R] Y₁.M) (v : X₂.M ⊗[R] Y₂.M),
                          (n • u) ⊗ₜ[R] v = n • (u ⊗ₜ[R] v) := fun n u v ↦ by
                        rw [← Int.cast_smul_eq_zsmul R n u, ← TensorProduct.smul_tmul',
                          Int.cast_smul_eq_zsmul R n (u ⊗ₜ[R] v)]
                      have hzr : ∀ (n : ℤ) (u : X₁.M ⊗[R] Y₁.M) (v : X₂.M ⊗[R] Y₂.M),
                          u ⊗ₜ[R] (n • v) = n • (u ⊗ₜ[R] v) := fun n u v ↦ by
                        rw [← Int.cast_smul_eq_zsmul R n v, TensorProduct.tmul_smul,
                          Int.cast_smul_eq_zsmul R n (u ⊗ₜ[R] v)]
                      have hzl2 : ∀ (n : ℤ) (u : X₁.M ⊗[R] X₂.M) (v : Y₁.M ⊗[R] Y₂.M),
                          (n • u) ⊗ₜ[R] v = n • (u ⊗ₜ[R] v) := fun n u v ↦ by
                        rw [← Int.cast_smul_eq_zsmul R n u, ← TensorProduct.smul_tmul',
                          Int.cast_smul_eq_zsmul R n (u ⊗ₜ[R] v)]
                      have hzr2 : ∀ (n : ℤ) (u : X₁.M ⊗[R] X₂.M) (v : Y₁.M ⊗[R] Y₂.M),
                          u ⊗ₜ[R] (n • v) = n • (u ⊗ₜ[R] v) := fun n u v ↦ by
                        rw [← Int.cast_smul_eq_zsmul R n v, TensorProduct.tmul_smul,
                          Int.cast_smul_eq_zsmul R n (u ⊗ₜ[R] v)]
                      change fwdLin (act1 ((tensorMiddleFour A₁ A₂ B₁ B₂).toAlgebraHom cc)
                          ((x₁ ⊗ₜ[R] y₁.1) ⊗ₜ[R] (x₂.1 ⊗ₜ[R] y₂.1))) =
                        act2 cc (fwdLin ((x₁ ⊗ₜ[R] y₁.1) ⊗ₜ[R] (x₂.1 ⊗ₜ[R] y₂.1)))
                      rw [hact1, dgExtMiddleFourLin_tmul X₁ Y₁ X₂ Y₂ x₁ y₁ x₂ y₂.1,
                        map_zsmul fwdLin, map_zsmul (act2 cc), hact2,
                        hzl, hzr, map_zsmul, map_zsmul, map_zsmul,
                        dgExtMiddleFourLin_tmul X₁ Y₁ X₂ Y₂ _ ⟨_, hy₁b⟩ ⟨_, hx₂a⟩ _,
                        hzl2, hzr2]
                      simp only [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
                      congr 2
                      have hparity : r₂ * s₁ + ((r₁ + s₁) * (p₂ + q₂) + (r₁ * q₁ + (r₂ * q₂ + (q₁ + s₁) * (p₂ + r₂)))) =
                          (q₁ * p₂ + ((r₁ + r₂) * (q₁ + q₂) + (r₁ * p₂ + s₁ * q₂))) +
                            2 * (r₂ * s₁ + s₁ * p₂) := by ring
                      rw [hparity, Int.negOnePow_add,
                        Int.negOnePow_even (2 * (r₂ * s₁ + s₁ * p₂)) ⟨r₂ * s₁ + s₁ * p₂, by ring⟩, mul_one]
          exact LinearMap.congr_fun hlin z
  have hd : fwdLin.comp diff1 = diff2.comp fwdLin := by
    refine TensorProduct.ext' fun t₁ t₂ ↦ ?_
    induction t₁ using TensorProduct.inductionOn with
    | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, hu, hv]
    | tmul x₁ y₁ =>
      induction t₂ using TensorProduct.inductionOn with
      | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
      | tmul x₂ y₂ =>
        induction x₁ using DirectSum.Decomposition.inductionOn X₁.grading with
        | zero => rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul, map_zero, map_zero]
        | add u v hu hv =>
          rw [TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, hu, hv]
        | @homogeneous p₁ x₁ =>
          induction y₁ using DirectSum.Decomposition.inductionOn Y₁.grading with
          | zero => rw [TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero, map_zero]
          | add u v hu hv =>
            rw [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, map_add, hu, hv]
          | @homogeneous q₁ y₁ =>
            induction x₂ using DirectSum.Decomposition.inductionOn X₂.grading with
            | zero => rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, map_zero]
            | add u v hu hv =>
              rw [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, map_add, hu, hv]
            | @homogeneous p₂ x₂ =>
              have hxy₁ : x₁.1 ⊗ₜ[R] y₁.1 ∈ (dgExtModule X₁ Y₁).grading (p₁ + q₁) :=
                dgExtTmul_mem X₁ Y₁ x₁.2 y₁.2
              have hxx : x₁.1 ⊗ₜ[R] x₂.1 ∈ (dgExtModule X₁ X₂).grading (p₁ + p₂) :=
                dgExtTmul_mem X₁ X₂ x₁.2 x₂.2
              have hdy₁ : Y₁.d y₁.1 ∈ Y₁.grading (q₁ + 1) := Y₁.d_mem q₁ y₁.1 y₁.2
              have hdx₂ : X₂.d x₂.1 ∈ X₂.grading (p₂ + 1) := X₂.d_mem p₂ x₂.1 x₂.2
              have hd1 : diff1 ((x₁.1 ⊗ₜ[R] y₁.1) ⊗ₜ[R] (x₂.1 ⊗ₜ[R] y₂)) =
                  (X₁.d x₁.1 ⊗ₜ[R] y₁.1 + (p₁.negOnePow : ℤ) • (x₁.1 ⊗ₜ[R] Y₁.d y₁.1)) ⊗ₜ[R] (x₂.1 ⊗ₜ[R] y₂) +
                    ((p₁ + q₁).negOnePow : ℤ) • ((x₁.1 ⊗ₜ[R] y₁.1) ⊗ₜ[R]
                      (X₂.d x₂.1 ⊗ₜ[R] y₂ + (p₂.negOnePow : ℤ) • (x₂.1 ⊗ₜ[R] Y₂.d y₂))) := by
                let txy₁ : (dgExtModule X₁ Y₁).grading (p₁ + q₁) := ⟨x₁.1 ⊗ₜ[R] y₁.1, hxy₁⟩
                let txy₂ : (dgExtModule X₂ Y₂).M := x₂.1 ⊗ₜ[R] y₂
                change dgExtDifferential (dgExtModule X₁ Y₁) (dgExtModule X₂ Y₂) (txy₁.1 ⊗ₜ[R] txy₂) = _
                rw [dgExtDifferential_tmul (dgExtModule X₁ Y₁) (dgExtModule X₂ Y₂) (p₁ + q₁) txy₁ txy₂]
                change (dgExtDifferential X₁ Y₁ (x₁.1 ⊗ₜ[R] y₁.1)) ⊗ₜ[R] (x₂.1 ⊗ₜ[R] y₂) +
                  ((p₁ + q₁).negOnePow : ℤ) • ((x₁.1 ⊗ₜ[R] y₁.1) ⊗ₜ[R] dgExtDifferential X₂ Y₂ (x₂.1 ⊗ₜ[R] y₂)) = _
                rw [dgExtDifferential_tmul X₁ Y₁ p₁ x₁ y₁.1, dgExtDifferential_tmul X₂ Y₂ p₂ x₂ y₂]
              have hd2 : diff2 ((x₁.1 ⊗ₜ[R] x₂.1) ⊗ₜ[R] (y₁.1 ⊗ₜ[R] y₂)) =
                  (X₁.d x₁.1 ⊗ₜ[R] x₂.1 + (p₁.negOnePow : ℤ) • (x₁.1 ⊗ₜ[R] X₂.d x₂.1)) ⊗ₜ[R] (y₁.1 ⊗ₜ[R] y₂) +
                    ((p₁ + p₂).negOnePow : ℤ) • ((x₁.1 ⊗ₜ[R] x₂.1) ⊗ₜ[R]
                      (Y₁.d y₁.1 ⊗ₜ[R] y₂ + (q₁.negOnePow : ℤ) • (y₁.1 ⊗ₜ[R] Y₂.d y₂))) := by
                let txx : (dgExtModule X₁ X₂).grading (p₁ + p₂) := ⟨x₁.1 ⊗ₜ[R] x₂.1, hxx⟩
                let tyy : (dgExtModule Y₁ Y₂).M := y₁.1 ⊗ₜ[R] y₂
                change dgExtDifferential (dgExtModule X₁ X₂) (dgExtModule Y₁ Y₂) (txx.1 ⊗ₜ[R] tyy) = _
                rw [dgExtDifferential_tmul (dgExtModule X₁ X₂) (dgExtModule Y₁ Y₂) (p₁ + p₂) txx tyy]
                change (dgExtDifferential X₁ X₂ (x₁.1 ⊗ₜ[R] x₂.1)) ⊗ₜ[R] (y₁.1 ⊗ₜ[R] y₂) +
                  ((p₁ + p₂).negOnePow : ℤ) • ((x₁.1 ⊗ₜ[R] x₂.1) ⊗ₜ[R] dgExtDifferential Y₁ Y₂ (y₁.1 ⊗ₜ[R] y₂)) = _
                rw [dgExtDifferential_tmul X₁ X₂ p₁ x₁ x₂.1, dgExtDifferential_tmul Y₁ Y₂ q₁ y₁ y₂]
              have hzl : ∀ (n : ℤ) (u : X₁.M ⊗[R] Y₁.M) (v : X₂.M ⊗[R] Y₂.M),
                  (n • u) ⊗ₜ[R] v = n • (u ⊗ₜ[R] v) := fun n u v ↦ by
                rw [← Int.cast_smul_eq_zsmul R n u, ← TensorProduct.smul_tmul',
                  Int.cast_smul_eq_zsmul R n (u ⊗ₜ[R] v)]
              have hzr : ∀ (n : ℤ) (u : X₁.M ⊗[R] Y₁.M) (v : X₂.M ⊗[R] Y₂.M),
                  u ⊗ₜ[R] (n • v) = n • (u ⊗ₜ[R] v) := fun n u v ↦ by
                rw [← Int.cast_smul_eq_zsmul R n v, TensorProduct.tmul_smul,
                  Int.cast_smul_eq_zsmul R n (u ⊗ₜ[R] v)]
              have hzl2 : ∀ (n : ℤ) (u : X₁.M ⊗[R] X₂.M) (v : Y₁.M ⊗[R] Y₂.M),
                  (n • u) ⊗ₜ[R] v = n • (u ⊗ₜ[R] v) := fun n u v ↦ by
                rw [← Int.cast_smul_eq_zsmul R n u, ← TensorProduct.smul_tmul',
                  Int.cast_smul_eq_zsmul R n (u ⊗ₜ[R] v)]
              have hzr2 : ∀ (n : ℤ) (u : X₁.M ⊗[R] X₂.M) (v : Y₁.M ⊗[R] Y₂.M),
                  u ⊗ₜ[R] (n • v) = n • (u ⊗ₜ[R] v) := fun n u v ↦ by
                rw [← Int.cast_smul_eq_zsmul R n v, TensorProduct.tmul_smul,
                  Int.cast_smul_eq_zsmul R n (u ⊗ₜ[R] v)]
              change fwdLin (diff1 ((x₁.1 ⊗ₜ[R] y₁.1) ⊗ₜ[R] (x₂.1 ⊗ₜ[R] y₂))) =
                diff2 (fwdLin ((x₁.1 ⊗ₜ[R] y₁.1) ⊗ₜ[R] (x₂.1 ⊗ₜ[R] y₂)))
              rw [hd1, dgExtMiddleFourLin_tmul X₁ Y₁ X₂ Y₂ x₁.1 y₁ x₂ y₂, map_zsmul, hd2,
                TensorProduct.add_tmul, TensorProduct.tmul_add, hzl, hzr,
                map_add, map_add, map_zsmul, map_zsmul, map_add, map_zsmul,
                dgExtMiddleFourLin_tmul X₁ Y₁ X₂ Y₂ (X₁.d x₁.1) y₁ x₂ y₂,
                dgExtMiddleFourLin_tmul X₁ Y₁ X₂ Y₂ x₁.1 ⟨_, hdy₁⟩ x₂ y₂,
                dgExtMiddleFourLin_tmul X₁ Y₁ X₂ Y₂ x₁.1 y₁ ⟨_, hdx₂⟩ y₂,
                dgExtMiddleFourLin_tmul X₁ Y₁ X₂ Y₂ x₁.1 y₁ x₂ (Y₂.d y₂),
                TensorProduct.add_tmul, TensorProduct.tmul_add, hzl2, hzr2]
              simp only [zsmul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
              have e1 : (p₁ + (q₁ + 1) * p₂).negOnePow = (q₁ * p₂ + (p₁ + p₂)).negOnePow := by
                congr 1; ring
              have e2 : (p₁ + q₁ + q₁ * (p₂ + 1)).negOnePow = (q₁ * p₂ + p₁).negOnePow := by
                rw [show p₁ + q₁ + q₁ * (p₂ + 1) = (q₁ * p₂ + p₁) + 2 * q₁ by ring,
                  Int.negOnePow_add, Int.negOnePow_even (2 * q₁) ⟨q₁, by ring⟩, mul_one]
              have e3 : (p₁ + q₁ + (p₂ + q₁ * p₂)).negOnePow = (q₁ * p₂ + (p₁ + p₂ + q₁)).negOnePow := by
                congr 1; ring
              rw [e1, e2, e3]; abel
  refine
    { hom := { toFun := fwdLin, map_smul := hsmul, map_grading := hgr_aux X₁ Y₁ X₂ Y₂, map_d := hd }
      inv :=
        { toFun := bwdLin
          map_smul := fun w c ↦ by
            let w' : M2 := w
            have h1 : bwdLin (fwdLin (act1 ((tensorMiddleFour A₁ A₂ B₁ B₂).toAlgebraHom c) (bwdLin w'))) =
                bwdLin (act2 c (fwdLin (bwdLin w'))) := congrArg bwdLin (hsmul (bwdLin w') c)
            rw [hleft, hright] at h1
            exact h1.symm
          map_grading := hgr_aux X₁ X₂ Y₁ Y₂
          map_d := LinearMap.ext fun w ↦ by
            let w' : M2 := w
            have h1 : bwdLin (fwdLin (diff1 (bwdLin w'))) = bwdLin (diff2 (fwdLin (bwdLin w'))) :=
              congrArg bwdLin (LinearMap.congr_fun hd (bwdLin w'))
            rw [hleft, hright] at h1
            exact h1.symm }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hleft)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hright) }

/-- Restricting along `tensorHomPair f g` on an exterior product `M₁ ⊠ M₂` gives
`(restrictScalars f M₁) ⊠ (restrictScalars g M₂)`. -/
def dgExtModule_restrictScalars_pair_iso {A₁ A₂ B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    (f : A₁.Hom B₁) (g : A₂.Hom B₂)
    (M₁ : DifferentialGradedModule.{0, 0, 0} B₁) (M₂ : DifferentialGradedModule.{0, 0, 0} B₂) :
    restrictScalars (tensorHomPair f g) (dgExtModule M₁ M₂) ≅
      dgExtModule (restrictScalars f M₁) (restrictScalars g M₂) := by
  have hsmul : ∀ (z : M₁.M ⊗[R] M₂.M) c,
      dgExtAct M₁ M₂ ((tensorHomPair f g).toAlgebraHom c) z =
        dgExtAct (restrictScalars f M₁) (restrictScalars g M₂) c z := fun z c ↦ by
    induction c using dgaTensor_induction A₁ A₂ with
    | hzero => rw [map_zero, map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
    | hadd c₁ c₂ h₁ h₂ => rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, h₁, h₂]
    | htmul r s a₁ a₂ =>
      induction z using TensorProduct.inductionOn with
      | add u v hu hv => rw [map_add, map_add, hu, hv]
      | tmul m₁ m₂ =>
        induction m₂ using DirectSum.Decomposition.inductionOn M₂.grading with
        | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
        | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
        | @homogeneous q m₂ =>
          rw [tensorHomPair_tmul f g a₁.1 a₂.1,
            dgExtAct_tmul M₁ M₂ ⟨f.toAlgebraHom a₁.1, f.map_grading r a₁.1 a₁.2⟩ (g.toAlgebraHom a₂.1) m₁ m₂,
            dgExtAct_tmul (restrictScalars f M₁) (restrictScalars g M₂) a₁ a₂.1 m₁ m₂]
          rfl
  exact
    { hom := { toFun := LinearMap.id, map_smul := hsmul, map_grading := fun _ _ h ↦ h, map_d := rfl }
      inv := { toFun := LinearMap.id, map_smul := fun z c ↦ (hsmul z c).symm, map_grading := fun _ _ h ↦ h, map_d := rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }

/-- **Enveloping middle-four interchange**:
`restrictScalars (envelopingTensorToProdHom B W B W) ((X₁ ⊠ Y₁) ⊠ (X₂ ⊠ Y₂)) ≅ (restrictScalars (oppTensorInv B W) (X₁ ⊠ X₂)) ⊠ (Y₁ ⊠ Y₂)`. -/
def dgExtModule_envMiddleFour_iso {B W : DifferentialGradedAlgebra.{0, 0} R}
    (X₁ : DifferentialGradedModule.{0, 0, 0} (oppAlgebra B))
    (Y₁ : DifferentialGradedModule.{0, 0, 0} B)
    (X₂ : DifferentialGradedModule.{0, 0, 0} (oppAlgebra W))
    (Y₂ : DifferentialGradedModule.{0, 0, 0} W) :
    restrictScalars (envelopingTensorToProdHom B W B W)
        (dgExtModule (dgExtModule X₁ Y₁) (dgExtModule X₂ Y₂)) ≅
      dgExtModule (restrictScalars (oppTensorInv B W) (dgExtModule X₁ X₂))
        (dgExtModule Y₁ Y₂) := by
  let eComp : restrictScalars (envelopingTensorToProdHom B W B W)
        (dgExtModule (dgExtModule X₁ Y₁) (dgExtModule X₂ Y₂)) ≅
      restrictScalars (tensorHomPair (oppTensorInv B W) (tensorProduct B W).idHom)
        (restrictScalars (tensorMiddleFour (oppAlgebra B) (oppAlgebra W) B W)
          (dgExtModule (dgExtModule X₁ Y₁) (dgExtModule X₂ Y₂))) :=
    { hom := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
      inv := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let eId : restrictScalars (tensorProduct B W).idHom (dgExtModule Y₁ Y₂) ≅ dgExtModule Y₁ Y₂ :=
    { hom := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
      inv := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  exact eComp ≪≫
    (restrictScalarsFunctor (tensorHomPair (oppTensorInv B W) (tensorProduct B W).idHom)).mapIso
      (dgExtModule_middleFour_iso X₁ Y₁ X₂ Y₂) ≪≫
    dgExtModule_restrictScalars_pair_iso (oppTensorInv B W) (tensorProduct B W).idHom
      (dgExtModule X₁ X₂) (dgExtModule Y₁ Y₂) ≪≫
    dgExtModuleIso (Iso.refl _) eId

/-- Regular module of a tensor product splits as an exterior product:
`dgExtModule (regularModule A₁) (regularModule A₂) ≅ regularModule (tensorProduct A₁ A₂)`. -/
def dgExtModule_regular_iso (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R) :
    dgExtModule (regularModule A₁) (regularModule A₂) ≅ regularModule (tensorProduct A₁ A₂) := by
  let eT : (A₁.A ⊗[R] A₂.A) ≃ₗ[R] (tensorProduct A₁ A₂).A :=
    GradedTensorProduct.of R A₁.grading A₂.grading
  have hsmul : ∀ (z : A₁.A ⊗[R] A₂.A) c, eT (dgExtAct (regularModule A₁) (regularModule A₂) c z) = eT z * c :=
    fun z c ↦ by
      induction c using dgaTensor_induction A₁ A₂ with
      | hzero => rw [map_zero, LinearMap.zero_apply, map_zero, mul_zero]
      | hadd c₁ c₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, mul_add]
      | htmul r s c₁ c₂ =>
        induction z using TensorProduct.inductionOn with
        | add u v hu hv => rw [map_add, map_add, map_add, add_mul, hu, hv]
        | tmul a₁ a₂ =>
          induction a₂ using DirectSum.Decomposition.inductionOn A₂.grading with
          | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, zero_mul]
          | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, map_add, add_mul, hu, hv]
          | @homogeneous q a₂ =>
            rw [dgExtAct_tmul (regularModule A₁) (regularModule A₂) c₁ c₂.1 a₁ a₂, map_zsmul]
            have hm := GradedTensorProduct.tmul_coe_mul_coe_tmul A₁.grading A₂.grading a₁ a₂ c₁ c₂.1
            change ((r * q).negOnePow : ℤ) •
                GradedTensorProduct.of R A₁.grading A₂.grading ((a₁ * c₁.1) ⊗ₜ[R] (a₂.1 * c₂.1)) =
              GradedTensorProduct.of R A₁.grading A₂.grading (a₁ ⊗ₜ[R] a₂.1) *
                GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1)
            simpa only [GradedTensorProduct.tmul, ← Int.negOnePow_def, Units.smul_def,
              mul_comm q r] using hm.symm
  have hgr : ∀ n z, z ∈ dgExtGrading (regularModule A₁) (regularModule A₂) n →
      eT z ∈ (tensorProduct A₁ A₂).grading n := fun n z hz ↦ by
    refine Submodule.span_induction (p := fun w _ ↦ eT w ∈ (tensorProduct A₁ A₂).grading n)
      ?_ (by rw [map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hz
    rintro _ ⟨p, q, a₁, a₂, ha₁, ha₂, hpq, rfl⟩
    rw [← hpq]; exact tmul_mem_grading A₁ A₂ p q a₁ a₂ ha₁ ha₂
  have hgr_inv : ∀ n y, y ∈ (tensorProduct A₁ A₂).grading n →
      eT.symm y ∈ dgExtGrading (regularModule A₁) (regularModule A₂) n := fun n y hy ↦ by
    refine Submodule.span_induction
      (p := fun w _ ↦ eT.symm w ∈ dgExtGrading (regularModule A₁) (regularModule A₂) n)
      ?_ (by rw [map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hy
    rintro _ ⟨p, q, a₁, a₂, ha₁, ha₂, hpq, rfl⟩
    have hs : eT.symm (GradedTensorProduct.of R A₁.grading A₂.grading (a₁ ⊗ₜ[R] a₂)) = a₁ ⊗ₜ[R] a₂ :=
      eT.symm_apply_apply _
    rw [hs, ← hpq]; exact dgExtTmul_mem (regularModule A₁) (regularModule A₂) ha₁ ha₂
  have hd : ∀ z, eT (dgExtDifferential (regularModule A₁) (regularModule A₂) z) =
      (tensorProduct A₁ A₂).d (eT z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
    | tmul a₁ a₂ =>
      induction a₁ using DirectSum.Decomposition.inductionOn A₁.grading with
      | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
      | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hu, hv]
      | @homogeneous p a₁ =>
        rw [dgExtDifferential_tmul (regularModule A₁) (regularModule A₂) p a₁ a₂, map_add, map_zsmul]
        exact (tensorProductDifferential_tmul A₁ A₂ p a₁ a₂).symm
  refine
    { hom := { toFun := eT.toLinearMap, map_smul := hsmul, map_grading := hgr, map_d := LinearMap.ext hd }
      inv :=
        { toFun := eT.symm.toLinearMap
          map_smul := fun y c ↦ by
            let yA : (tensorProduct A₁ A₂).A := y
            apply eT.injective
            have h1 := hsmul (eT.symm yA) c
            rw [eT.apply_symm_apply] at h1
            exact (eT.apply_symm_apply (yA * c)).trans h1.symm
          map_grading := hgr_inv
          map_d := LinearMap.ext fun y ↦ by
            let yA : (tensorProduct A₁ A₂).A := y
            apply eT.injective
            have h1 := hd (eT.symm yA)
            rw [eT.apply_symm_apply] at h1
            exact (eT.apply_symm_apply ((tensorProduct A₁ A₂).d yA)).trans h1.symm }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ eT.symm_apply_apply x)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun y ↦ eT.apply_symm_apply y) }

/-- Regular module of `oppAlgebra (A₁ ⊗ A₂)` is isomorphic to
`restrictScalars (oppTensorInv A₁ A₂) (regularModule A₁ᵒᵖ ⊠ regularModule A₂ᵒᵖ)`. -/
def restrictScalars_oppTensorInv_regular_iso (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R) :
    restrictScalars (oppTensorInv A₁ A₂)
        (dgExtModule (regularModule (oppAlgebra A₁)) (regularModule (oppAlgebra A₂))) ≅
      regularModule (oppAlgebra (tensorProduct A₁ A₂)) := by
  let e1 := (restrictScalarsFunctor (oppTensorInv A₁ A₂)).mapIso
    (dgExtModule_regular_iso (oppAlgebra A₁) (oppAlgebra A₂))
  have hlr : ∀ x, (oppTensorHom A₁ A₂).toAlgebraHom ((oppTensorInv A₁ A₂).toAlgebraHom x) = x := fun x ↦
    congrArg (fun φ : (oppAlgebra (tensorProduct A₁ A₂)).Hom _ ↦ φ.toAlgebraHom x) (oppTensorHom_comp_inv A₁ A₂)
  have hrl : ∀ y, (oppTensorInv A₁ A₂).toAlgebraHom ((oppTensorHom A₁ A₂).toAlgebraHom y) = y := fun y ↦
    congrArg (fun φ : (tensorProduct (oppAlgebra A₁) (oppAlgebra A₂)).Hom _ ↦ φ.toAlgebraHom y) (oppTensorInv_comp_hom A₁ A₂)
  let e2 : restrictScalars (oppTensorInv A₁ A₂) (regularModule (tensorProduct (oppAlgebra A₁) (oppAlgebra A₂))) ≅
      regularModule (oppAlgebra (tensorProduct A₁ A₂)) :=
    { hom :=
        { toFun := (oppTensorHom A₁ A₂).toAlgebraHom.toLinearMap
          map_smul := fun y a ↦ by
            let y' : (tensorProduct (oppAlgebra A₁) (oppAlgebra A₂)).A := y
            change (oppTensorHom A₁ A₂).toAlgebraHom (y' * (oppTensorInv A₁ A₂).toAlgebraHom a) =
              (oppTensorHom A₁ A₂).toAlgebraHom y' * a
            rw [map_mul, hlr]
          map_grading := fun n y hy ↦ (oppTensorHom A₁ A₂).map_grading n y hy
          map_d := LinearMap.ext fun y ↦ (oppTensorHom A₁ A₂).map_d y }
      inv :=
        { toFun := (oppTensorInv A₁ A₂).toAlgebraHom.toLinearMap
          map_smul := fun x a ↦ map_mul (oppTensorInv A₁ A₂).toAlgebraHom x a
          map_grading := fun n x hx ↦ (oppTensorInv A₁ A₂).map_grading n x hx
          map_d := LinearMap.ext fun x ↦ (oppTensorInv A₁ A₂).map_d x }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hrl)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hlr) }
  exact e1 ≪≫ e2

end MiddleFourModule

/-! ## Section 3: Stabilized Tests, Localization Transport, and Killing Conditions -/

section StabilizedTransport

variable {R : Type 0} [CommRing R]

/-- Derived equivalence `D(A) ≌ D(B)` induced by mutually inverse DGA homomorphisms `φ, ψ`. -/
def derivedRestrictionEquivOfIso {A B : DifferentialGradedAlgebra.{0, 0} R}
    (φ : A.Hom B) (ψ : B.Hom A) (hψφ : ψ.comp φ = A.idHom) (hφψ : φ.comp ψ = B.idHom) :
    derivedCategory' B ≌ derivedCategory' A :=
  let F := derivedRestriction φ
  let G := derivedRestriction ψ
  let hunit : 𝟭 (derivedCategory' B) ≅ F ⋙ G :=
    (derivedRestrictionIdIso (A := B)).symm ≪≫
      eqToIso (congrArg derivedRestriction hφψ.symm) ≪≫
      (derivedRestrictionComp ψ φ).symm
  let hcounit : G ⋙ F ≅ 𝟭 (derivedCategory' A) :=
    derivedRestrictionComp φ ψ ≪≫
      eqToIso (congrArg derivedRestriction hψφ) ≪≫
      derivedRestrictionIdIso (A := A)
  CategoryTheory.Equivalence.mk F G hunit hcounit

/-- Stabilized left test family on `(B ⊗ W)ᵒᵖ`: old tests `L_i ⊠ Wᵒᵖ` plus `Bᵒᵖ ⊠ K_W^∨`. -/
def stabLTests (B : FiniteDirectedDGA R) {ιL : Type 0}
    (L_tests : ιL → DifferentialGradedModule.{0, 0, 0} B.oppFD.toDGA) :
    (ιL ⊕ Unit) → DifferentialGradedModule.{0, 0, 0} (B.tensorFD (kroneckerDGA R)).oppFD.toDGA
  | Sum.inl i =>
      restrictScalars (oppTensorInv B.toDGA (kroneckerDGA R).toDGA)
        (dgExtModule (L_tests i) (regularModule (kroneckerDGA R).oppFD.toDGA))
  | Sum.inr () =>
      restrictScalars (oppTensorInv B.toDGA (kroneckerDGA R).toDGA)
        (dgExtModule (regularModule B.oppFD.toDGA) (kroneckerTestOpp R))

/-- Stabilized right test family on `B ⊗ W`: old tests `R_j ⊠ W` plus `B ⊠ K_W`. -/
def stabRTests (B : FiniteDirectedDGA R) {ιR : Type 0}
    (R_tests : ιR → DifferentialGradedModule.{0, 0, 0} B.toDGA) :
    (ιR ⊕ Unit) → DifferentialGradedModule.{0, 0, 0} (B.tensorFD (kroneckerDGA R)).toDGA
  | Sum.inl j => dgExtModule (R_tests j) (regularModule (kroneckerDGA R).toDGA)
  | Sum.inr () => dgExtModule (regularModule B.toDGA) (kroneckerTestRight R)

/-- Every stabilized left test satisfies `HasFiniteVertexCell` over `(B ⊗ W)ᵒᵖ`. -/
theorem stabLTests_cell (B : FiniteDirectedDGA R) {ιL : Type 0}
    (L_tests : ιL → DifferentialGradedModule.{0, 0, 0} B.oppFD.toDGA)
    (hL : ∀ i, B.oppFD.HasFiniteVertexCell (L_tests i)) :
    ∀ s : ιL ⊕ Unit, (B.tensorFD (kroneckerDGA R)).oppFD.HasFiniteVertexCell (stabLTests B L_tests s) := by
  let W := kroneckerDGA R
  let σ : Fin (B.tensorFD W).oppFD.numVertices ≃ Fin (B.oppFD.tensorFD W.oppFD).numVertices :=
    { toFun := fun k ↦
        finProdFinEquiv (Fin.rev (finProdFinEquiv.symm (Fin.rev k)).1,
                         Fin.rev (finProdFinEquiv.symm (Fin.rev k)).2)
      invFun := fun k ↦
        Fin.rev (finProdFinEquiv (Fin.rev (finProdFinEquiv.symm k).1,
                                  Fin.rev (finProdFinEquiv.symm k).2))
      left_inv := fun k ↦ by
        dsimp only
        erw [Equiv.symm_apply_apply, Fin.rev_rev, Fin.rev_rev, Prod.mk.eta, Equiv.apply_symm_apply,
          Fin.rev_rev]
      right_inv := fun k ↦ by
        dsimp only
        erw [Fin.rev_rev, Equiv.symm_apply_apply, Fin.rev_rev, Fin.rev_rev, Prod.mk.eta,
          Equiv.apply_symm_apply] }
  have hidem : ∀ k, (oppTensorInv B.toDGA W.toDGA).toAlgebraHom ((B.tensorFD W).oppFD.idem k) =
      (B.oppFD.tensorFD W.oppFD).idem (σ k) := fun k ↦ by
    change (oppTensorInv B.toDGA W.toDGA).toAlgebraHom
      ((opposite R (tensorProduct B.toDGA W.toDGA)).equiv.symm
        (GradedTensorProduct.of R B.toDGA.grading W.toDGA.grading
          (B.idem (finProdFinEquiv.symm (Fin.rev k)).1 ⊗ₜ[R]
           W.idem (finProdFinEquiv.symm (Fin.rev k)).2))) = _
    rw [oppTensorInv_tmul]
    change GradedTensorProduct.of R B.oppFD.toDGA.grading W.oppFD.toDGA.grading _ =
      GradedTensorProduct.of R B.oppFD.toDGA.grading W.oppFD.toDGA.grading
        (B.oppFD.idem (finProdFinEquiv.symm (σ k)).1 ⊗ₜ[R]
         W.oppFD.idem (finProdFinEquiv.symm (σ k)).2)
    have hσk : finProdFinEquiv.symm (σ k) =
        (Fin.rev (finProdFinEquiv.symm (Fin.rev k)).1,
         Fin.rev (finProdFinEquiv.symm (Fin.rev k)).2) := Equiv.symm_apply_apply _ _
    rw [hσk]
    simp only [FiniteDirectedDGA.oppFD, Fin.rev_rev]
    rfl
  intro s
  cases s with
  | inl i =>
    exact hasFiniteVertexCell_restrictScalars_of_idemEquiv
      (A := (B.tensorFD W).oppFD) (B := B.oppFD.tensorFD W.oppFD)
      (oppTensorInv B.toDGA W.toDGA) (oppTensorHom B.toDGA W.toDGA)
      (oppTensorHom_comp_inv B.toDGA W.toDGA) (oppTensorInv_comp_hom B.toDGA W.toDGA)
      σ hidem (hasFiniteVertexCell_dgExtModule B.oppFD W.oppFD (hL i) (hasFiniteVertexCell_regularModule W.oppFD))
  | inr u =>
    cases u
    exact hasFiniteVertexCell_restrictScalars_of_idemEquiv
      (A := (B.tensorFD W).oppFD) (B := B.oppFD.tensorFD W.oppFD)
      (oppTensorInv B.toDGA W.toDGA) (oppTensorHom B.toDGA W.toDGA)
      (oppTensorHom_comp_inv B.toDGA W.toDGA) (oppTensorInv_comp_hom B.toDGA W.toDGA)
      σ hidem (hasFiniteVertexCell_dgExtModule B.oppFD W.oppFD (hasFiniteVertexCell_regularModule B.oppFD)
        (kroneckerTestOpp_cell R))

/-- Every stabilized right test satisfies `HasFiniteVertexCell` over `B ⊗ W`. -/
theorem stabRTests_cell (B : FiniteDirectedDGA R) {ιR : Type 0}
    (R_tests : ιR → DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (hR : ∀ j, B.HasFiniteVertexCell (R_tests j)) :
    ∀ t : ιR ⊕ Unit, (B.tensorFD (kroneckerDGA R)).HasFiniteVertexCell (stabRTests B R_tests t) := by
  intro t
  cases t with
  | inl j =>
    exact hasFiniteVertexCell_dgExtModule B (kroneckerDGA R) (hR j)
      (hasFiniteVertexCell_regularModule (kroneckerDGA R))
  | inr u =>
    cases u
    exact hasFiniteVertexCell_dgExtModule B (kroneckerDGA R) (hasFiniteVertexCell_regularModule B)
      (kroneckerTestRight_cell R)

/-- Enveloping exterior product functor `- ⊠ N : D(Bᵉ) ⥤ D((B ⊗ W)ᵉ)` for a fixed `Wᵉ`-module `N`. -/
def extLeftEnv (B : FiniteDirectedDGA R)
    (N : DifferentialGradedModule.{0, 0, 0} (kroneckerDGA R).envelopingFD.toDGA) :
    derivedCategory' B.envelopingFD.toDGA ⥤
      derivedCategory' (B.tensorFD (kroneckerDGA R)).envelopingFD.toDGA :=
  dgExtLeftFunctor B.envelopingFD.toDGA N ⋙
    derivedRestriction (envelopingTensorToProdHom B.toDGA (kroneckerDGA R).toDGA B.toDGA (kroneckerDGA R).toDGA)

/-- Enveloping exterior product functor `M ⊠ - : D(Wᵉ) ⥤ D((B ⊗ W)ᵉ)` for a fixed `Bᵉ`-module `M`. -/
def extRightEnv (B : FiniteDirectedDGA R)
    (M : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA) :
    derivedCategory' (kroneckerDGA R).envelopingFD.toDGA ⥤
      derivedCategory' (B.tensorFD (kroneckerDGA R)).envelopingFD.toDGA :=
  dgExtRightFunctor M (kroneckerDGA R).envelopingFD.toDGA ⋙
    derivedRestriction (envelopingTensorToProdHom B.toDGA (kroneckerDGA R).toDGA B.toDGA (kroneckerDGA R).toDGA)

instance extLeftEnv_commShift (B : FiniteDirectedDGA R)
    (N : DifferentialGradedModule.{0, 0, 0} (kroneckerDGA R).envelopingFD.toDGA) :
    (extLeftEnv B N).CommShift ℤ := by
  let W := kroneckerDGA R
  let φ := envelopingTensorToProdHom B.toDGA W.toDGA B.toDGA W.toDGA
  let F₁ : derivedCategory' B.envelopingFD.toDGA ⥤
      derivedCategory' (B.envelopingFD.toDGA.tensorProduct W.envelopingFD.toDGA) :=
    dgExtLeftFunctor B.envelopingFD.toDGA N
  let F₂ : derivedCategory' (B.envelopingFD.toDGA.tensorProduct W.envelopingFD.toDGA) ⥤
      derivedCategory' (B.tensorFD W).envelopingFD.toDGA :=
    derivedRestriction φ
  letI : F₁.CommShift ℤ := derivedTensorFunctor_commShift (dgExtLeftBimodule B.envelopingFD.toDGA N)
  letI : F₂.CommShift ℤ := derivedRestriction_commShift φ
  exact Functor.CommShift.comp F₁ F₂

instance extLeftEnv_isTriangulated (B : FiniteDirectedDGA R)
    (N : DifferentialGradedModule.{0, 0, 0} (kroneckerDGA R).envelopingFD.toDGA) :
    (extLeftEnv B N).IsTriangulated := by
  let W := kroneckerDGA R
  let φ := envelopingTensorToProdHom B.toDGA W.toDGA B.toDGA W.toDGA
  let F₁ : derivedCategory' B.envelopingFD.toDGA ⥤
      derivedCategory' (B.envelopingFD.toDGA.tensorProduct W.envelopingFD.toDGA) :=
    dgExtLeftFunctor B.envelopingFD.toDGA N
  let F₂ : derivedCategory' (B.envelopingFD.toDGA.tensorProduct W.envelopingFD.toDGA) ⥤
      derivedCategory' (B.tensorFD W).envelopingFD.toDGA :=
    derivedRestriction φ
  let _ : F₁.CommShift ℤ := derivedTensorFunctor_commShift (dgExtLeftBimodule B.envelopingFD.toDGA N)
  let _ : F₂.CommShift ℤ := derivedRestriction_commShift φ
  have _ : F₁.IsTriangulated := derivedTensorFunctor_isTriangulated (dgExtLeftBimodule B.envelopingFD.toDGA N)
  have _ : F₂.IsTriangulated := derivedRestriction_isTriangulated φ
  exact ⟨fun T hT ↦ Pretriangulated.isomorphic_distinguished _
    (F₂.map_distinguished _ (F₁.map_distinguished T hT)) _
    ((Functor.mapTriangleCompIso F₁ F₂).app T)⟩

instance extRightEnv_commShift (B : FiniteDirectedDGA R)
    (M : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA) :
    (extRightEnv B M).CommShift ℤ := by
  let W := kroneckerDGA R
  let φ := envelopingTensorToProdHom B.toDGA W.toDGA B.toDGA W.toDGA
  let F₁ : derivedCategory' W.envelopingFD.toDGA ⥤
      derivedCategory' (B.envelopingFD.toDGA.tensorProduct W.envelopingFD.toDGA) :=
    dgExtRightFunctor M W.envelopingFD.toDGA
  let F₂ : derivedCategory' (B.envelopingFD.toDGA.tensorProduct W.envelopingFD.toDGA) ⥤
      derivedCategory' (B.tensorFD W).envelopingFD.toDGA :=
    derivedRestriction φ
  letI : F₁.CommShift ℤ := derivedTensorFunctor_commShift (dgExtRightBimodule M W.envelopingFD.toDGA)
  letI : F₂.CommShift ℤ := derivedRestriction_commShift φ
  exact Functor.CommShift.comp F₁ F₂

instance extRightEnv_isTriangulated (B : FiniteDirectedDGA R)
    (M : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA) :
    (extRightEnv B M).IsTriangulated := by
  let W := kroneckerDGA R
  let φ := envelopingTensorToProdHom B.toDGA W.toDGA B.toDGA W.toDGA
  let F₁ : derivedCategory' W.envelopingFD.toDGA ⥤
      derivedCategory' (B.envelopingFD.toDGA.tensorProduct W.envelopingFD.toDGA) :=
    dgExtRightFunctor M W.envelopingFD.toDGA
  let F₂ : derivedCategory' (B.envelopingFD.toDGA.tensorProduct W.envelopingFD.toDGA) ⥤
      derivedCategory' (B.tensorFD W).envelopingFD.toDGA :=
    derivedRestriction φ
  let _ : F₁.CommShift ℤ := derivedTensorFunctor_commShift (dgExtRightBimodule M W.envelopingFD.toDGA)
  let _ : F₂.CommShift ℤ := derivedRestriction_commShift φ
  have _ : F₁.IsTriangulated := derivedTensorFunctor_isTriangulated (dgExtRightBimodule M W.envelopingFD.toDGA)
  have _ : F₂.IsTriangulated := derivedRestriction_isTriangulated φ
  exact ⟨fun T hT ↦ Pretriangulated.isomorphic_distinguished _
    (F₂.map_distinguished _ (F₁.map_distinguished T hT)) _
    ((Functor.mapTriangleCompIso F₁ F₂).app T)⟩

/-- `extLeftEnv B N` evaluates on any K-projective `M` as `QD (restrictScalars φ_env (M ⊠ N))`. -/
def extLeftEnv_obj_iso (B : FiniteDirectedDGA R)
    {M : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA}
    (hM : (acyclic' B.envelopingFD.toDGA).leftOrthogonal ((toHomotopyCategory B.envelopingFD.toDGA).obj M))
    (N : DifferentialGradedModule.{0, 0, 0} (kroneckerDGA R).envelopingFD.toDGA) :
    (extLeftEnv B N).obj ((toDerivedCategory' B.envelopingFD.toDGA).obj M) ≅
      (toDerivedCategory' (B.tensorFD (kroneckerDGA R)).envelopingFD.toDGA).obj
        (restrictScalars
          (envelopingTensorToProdHom B.toDGA (kroneckerDGA R).toDGA B.toDGA (kroneckerDGA R).toDGA)
          (dgExtModule M N)) :=
  let φ := envelopingTensorToProdHom B.toDGA (kroneckerDGA R).toDGA B.toDGA (kroneckerDGA R).toDGA
  (derivedRestriction φ).mapIso (derivedTensor_dgExtLeftBimodule_iso hM N) ≪≫
    (derivedRestrictionFactorization φ).app ((toHomotopyCategory _).obj (dgExtModule M N)) ≪≫
    (quasiIsomorphisms' _).Q.mapIso ((restrictScalarsHomotopyFunctorIso φ).app (dgExtModule M N))

/-- `extRightEnv B M` evaluates on any K-projective `N` as `QD (restrictScalars φ_env (M ⊠ N))`. -/
def extRightEnv_obj_iso (B : FiniteDirectedDGA R)
    (M : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA)
    {N : DifferentialGradedModule.{0, 0, 0} (kroneckerDGA R).envelopingFD.toDGA}
    (hN : (acyclic' (kroneckerDGA R).envelopingFD.toDGA).leftOrthogonal
      ((toHomotopyCategory (kroneckerDGA R).envelopingFD.toDGA).obj N)) :
    (extRightEnv B M).obj ((toDerivedCategory' (kroneckerDGA R).envelopingFD.toDGA).obj N) ≅
      (toDerivedCategory' (B.tensorFD (kroneckerDGA R)).envelopingFD.toDGA).obj
        (restrictScalars
          (envelopingTensorToProdHom B.toDGA (kroneckerDGA R).toDGA B.toDGA (kroneckerDGA R).toDGA)
          (dgExtModule M N)) :=
  let φ := envelopingTensorToProdHom B.toDGA (kroneckerDGA R).toDGA B.toDGA (kroneckerDGA R).toDGA
  (derivedRestriction φ).mapIso (derivedTensor_dgExtRightBimodule_iso M hN) ≪≫
    (derivedRestrictionFactorization φ).app ((toHomotopyCategory _).obj (dgExtModule M N)) ≪≫
    (quasiIsomorphisms' _).Q.mapIso ((restrictScalarsHomotopyFunctorIso φ).app (dgExtModule M N))

/-- `extLeftEnv B N` preserves coproducts (composition of a left adjoint and an equivalence). -/
lemma extLeftEnv_preservesCoproducts (B : FiniteDirectedDGA R)
    (N : DifferentialGradedModule.{0, 0, 0} (kroneckerDGA R).envelopingFD.toDGA) (J : Type 0) :
    PreservesColimitsOfShape (Discrete J) (extLeftEnv B N) := by
  let W := kroneckerDGA R
  let φ := envelopingTensorToProdHom B.toDGA W.toDGA B.toDGA W.toDGA
  let ψ := envelopingTensorToProdInv B.toDGA W.toDGA B.toDGA W.toDGA
  let e := derivedRestrictionEquivOfIso φ ψ
    (envelopingTensorToProdInv_comp_hom B.toDGA W.toDGA B.toDGA W.toDGA)
    (envelopingTensorToProdHom_comp_inv B.toDGA W.toDGA B.toDGA W.toDGA)
  let F₁ : derivedCategory' B.envelopingFD.toDGA ⥤
      derivedCategory' (B.envelopingFD.toDGA.tensorProduct W.envelopingFD.toDGA) :=
    dgExtLeftFunctor B.envelopingFD.toDGA N
  let F₂ : derivedCategory' (B.envelopingFD.toDGA.tensorProduct W.envelopingFD.toDGA) ⥤
      derivedCategory' (B.tensorFD W).envelopingFD.toDGA :=
    derivedRestriction φ
  haveI : PreservesColimitsOfShape (Discrete J) F₂ :=
    e.toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape
  haveI : PreservesColimitsOfShape (Discrete J) F₁ :=
    (derivedTensorFunctor_adj_derivedHomFunctor (dgExtLeftBimodule B.envelopingFD.toDGA N)).leftAdjoint_preservesColimits.preservesColimitsOfShape
  exact comp_preservesColimitsOfShape F₁ F₂

/-- An object lies in `(ofObj K).localizingClosure` iff it is killed by `localize K`. -/
lemma mem_localizingClosure_iff_isZero_localize {D : Type*} [Category D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive]
    [Pretriangulated D] [IsTriangulated D] [LocallySmall.{0} D] [HasCoproducts.{0} D]
    {ι : Type 0} (K : ι → D) [∀ i, IsCompactObject.{0} (K i)] (X : D) :
    (ofObj K).localizingClosure.{0} X ↔ IsZero ((IntegralARC.WindowLift.localize K).obj X) := by
  constructor
  · exact IntegralARC.WindowLift.localize_isZero K
  · intro h0
    obtain ⟨E, g, Z, h, b, hT, hZ, hE⟩ := IntegralARC.WindowLift.exists_local_part K X
    have eE : ((IntegralARC.WindowLift.localize K).obj X).obj ≅ E :=
      IntegralARC.WindowLift.localizeLocalPartIso K g h b hT hZ hE
    have hE0 : IsZero E :=
      eE.isZero_iff.mp ((IntegralARC.WindowLift.localObjects K).ι.map_isZero h0)
    have : IsIso b := (Triangle.isZero₂_iff_isIso₃ _ hT).mp hE0
    let eZX : Z ≅ X⟦(1 : ℤ)⟧ := asIso b
    let eXZ : X ≅ Z⟦(-1 : ℤ)⟧ :=
      (shiftFunctorZero D ℤ).symm.app X ≪≫
      (shiftFunctorAdd' D (1 : ℤ) (-1 : ℤ) 0 (by omega)).app X ≪≫
      (CategoryTheory.shiftFunctor D (-1 : ℤ)).mapIso eZX.symm
    exact (ofObj K).localizingClosure.{0}.prop_of_iso eXZ.symm
      ((ofObj K).localizingClosure.{0}.le_shift (-1) Z hZ)

/-- `IsZero (F.obj X)` is inherited by retracts. -/
private lemma isZero_of_retract {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C]
    [HasZeroMorphisms D] [HasZeroObject D] (F : C ⥤ D) [F.PreservesZeroMorphisms] {X Y : C}
    (i : X ⟶ Y) (p : Y ⟶ X) (hip : i ≫ p = 𝟙 X) (hY : IsZero (F.obj Y)) :
    IsZero (F.obj X) := by
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 (F.obj X) = F.map (𝟙 X) := F.map_id X |>.symm
    _ = F.map (i ≫ p) := by rw [hip]
    _ = F.map i ≫ F.map p := F.map_comp i p
    _ = 0 ≫ F.map p := by rw [hY.eq_of_tgt (F.map i) 0]
    _ = 0 := zero_comp

private def directSumProjS {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type 0} [DecidableEq ι] (F : ι → DifferentialGradedModule.{0, 0, 0} A) (i : ι) :
    directSumObj F ⟶ F i where
  toFun := DirectSum.component R ι (fun j ↦ (F j).M) i
  map_smul := fun x a ↦ by
    let _ := (directSumObj F).rmodule
    let _ := (F i).rmodule
    let y : ⨁ j, (F j).M := x
    change (MulOpposite.op a • y) i = MulOpposite.op a • y i
    exact DirectSum.smul_apply _ _ _
  map_grading := fun _ _ hx ↦ hx i
  map_d := LinearMap.ext fun x ↦ by
    let y : ⨁ j, (F j).M := x
    change (directSumD F y) i = (F i).d (y i)
    induction y using DirectSum.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, DirectSum.add_apply, hu, hv]
    | of j z =>
      rw [directSumD_of]
      by_cases hij : i = j
      · subst hij; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hij, DirectSum.of_eq_of_ne _ _ _ hij, map_zero]

private lemma directSumInj_comp_projS {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type 0} [DecidableEq ι] (F : ι → DifferentialGradedModule.{0, 0, 0} A) (i : ι) :
    directSumInj F i ≫ directSumProjS F i = 𝟙 (F i) := by
  apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
  change (DirectSum.of (fun l ↦ (F l).M) i x) i = x
  exact @DirectSum.of_eq_same ι (fun l ↦ (F l).M) _ _ i x

private lemma dgHom_finset_sum_toFunS {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} {ι : Type*}
    (s : Finset ι) (f : ι → (M ⟶ N)) (x : M.M) :
    (∑ i ∈ s, f i).toFun x = ∑ i ∈ s, (f i).toFun x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact congrArg (fun u ↦ (f i).toFun x + u) ih

private lemma directSum_sum_proj_comp_injS {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type 0} [DecidableEq ι] [Fintype ι] (F : ι → DifferentialGradedModule.{0, 0, 0} A) :
    ∑ s : ι, (directSumProjS F s ≫ directSumInj F s) = 𝟙 (directSumObj F) := by
  apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
  rw [dgHom_finset_sum_toFunS]
  let y : ⨁ j, (F j).M := x
  change (∑ s : ι, DirectSum.of (fun l ↦ (F l).M) s (y s)) = y
  apply DirectSum.ext; intro l
  rw [DirectSum.sum_apply, Finset.sum_eq_single l]
  · exact @DirectSum.of_eq_same ι (fun j ↦ (F j).M) _ _ l (y l)
  · intro s _ hsl; exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hsl)
  · intro hnot; exact absurd (Finset.mem_univ l) hnot

/-- Restriction along `envelopingTensorToProdHom` preserves `HasFiniteVertexCell`. -/
theorem hasFiniteVertexCell_restrictScalars_env (B : FiniteDirectedDGA R)
    {M : DifferentialGradedModule.{0, 0, 0} (B.envelopingFD.tensorFD (kroneckerDGA R).envelopingFD).toDGA}
    (hM : (B.envelopingFD.tensorFD (kroneckerDGA R).envelopingFD).HasFiniteVertexCell M) :
    (B.tensorFD (kroneckerDGA R)).envelopingFD.HasFiniteVertexCell
      (restrictScalars (envelopingTensorToProdHom B.toDGA (kroneckerDGA R).toDGA B.toDGA (kroneckerDGA R).toDGA) M) := by
  let W := kroneckerDGA R
  let BW := B.tensorFD W
  let σ : Fin BW.envelopingFD.numVertices ≃ Fin (B.envelopingFD.tensorFD W.envelopingFD).numVertices :=
    { toFun := fun k ↦
        let ab := finProdFinEquiv.symm k
        let a12 := finProdFinEquiv.symm (Fin.rev ab.1)
        let b12 := finProdFinEquiv.symm ab.2
        finProdFinEquiv (finProdFinEquiv (Fin.rev a12.1, b12.1),
                         finProdFinEquiv (Fin.rev a12.2, b12.2))
      invFun := fun k ↦
        let uv := finProdFinEquiv.symm k
        let u12 := finProdFinEquiv.symm uv.1
        let v12 := finProdFinEquiv.symm uv.2
        finProdFinEquiv (Fin.rev (finProdFinEquiv (Fin.rev u12.1, Fin.rev v12.1)),
                         finProdFinEquiv (u12.2, v12.2))
      left_inv := fun k ↦ by
        dsimp only
        erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          Fin.rev_rev, Fin.rev_rev, Prod.mk.eta, Equiv.apply_symm_apply, Fin.rev_rev,
          Prod.mk.eta, Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun k ↦ by
        dsimp only
        erw [Equiv.symm_apply_apply, Fin.rev_rev, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          Fin.rev_rev, Fin.rev_rev, Prod.mk.eta, Equiv.apply_symm_apply,
          Prod.mk.eta, Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply] }
  have hidem : ∀ k, (envelopingTensorToProdHom B.toDGA W.toDGA B.toDGA W.toDGA).toAlgebraHom
      (BW.envelopingFD.idem k) = (B.envelopingFD.tensorFD W.envelopingFD).idem (σ k) := fun k ↦ by
    let ab := finProdFinEquiv.symm k
    let a12 := finProdFinEquiv.symm (Fin.rev ab.1)
    let b12 := finProdFinEquiv.symm ab.2
    have htm := envelopingTensorToProdHom_tmul B.toDGA W.toDGA B.toDGA W.toDGA
      (B.idem a12.1) ⟨W.idem a12.2, W.idem_deg0 a12.2⟩ ⟨B.idem b12.1, B.idem_deg0 b12.1⟩ (W.idem b12.2)
    have htm' : (envelopingTensorToProdHom B.toDGA W.toDGA B.toDGA W.toDGA).toAlgebraHom
        (BW.envelopingFD.idem k) =
        GradedTensorProduct.of R (tensorAlgebra B.toDGA B.toDGA).grading (tensorAlgebra W.toDGA W.toDGA).grading
          (GradedTensorProduct.of R (oppAlgebra B.toDGA).grading B.toDGA.grading
              ((opposite R B.toDGA).equiv.symm (B.idem a12.1) ⊗ₜ[R] B.idem b12.1) ⊗ₜ[R]
           GradedTensorProduct.of R (oppAlgebra W.toDGA).grading W.toDGA.grading
              ((opposite R W.toDGA).equiv.symm (W.idem a12.2) ⊗ₜ[R] W.idem b12.2)) := by
      change (envelopingTensorToProdHom B.toDGA W.toDGA B.toDGA W.toDGA).toAlgebraHom
        (GradedTensorProduct.of R (oppAlgebra (B.toDGA.tensorProduct W.toDGA)).grading
            (B.toDGA.tensorProduct W.toDGA).grading
          ((opposite R (B.toDGA.tensorProduct W.toDGA)).equiv.symm
              (GradedTensorProduct.of R B.toDGA.grading W.toDGA.grading (B.idem a12.1 ⊗ₜ[R] W.idem a12.2)) ⊗ₜ[R]
            GradedTensorProduct.of R B.toDGA.grading W.toDGA.grading (B.idem b12.1 ⊗ₜ[R] W.idem b12.2))) = _
      simpa only [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] using htm
    rw [htm']
    have hσk : finProdFinEquiv.symm (σ k) =
        (finProdFinEquiv (Fin.rev a12.1, b12.1), finProdFinEquiv (Fin.rev a12.2, b12.2)) :=
      Equiv.symm_apply_apply _ _
    have h1 : finProdFinEquiv.symm (finProdFinEquiv (Fin.rev a12.1, b12.1)) = (Fin.rev a12.1, b12.1) :=
      Equiv.symm_apply_apply _ _
    have h2 : finProdFinEquiv.symm (finProdFinEquiv (Fin.rev a12.2, b12.2)) = (Fin.rev a12.2, b12.2) :=
      Equiv.symm_apply_apply _ _
    have hidemR : (B.envelopingFD.tensorFD W.envelopingFD).idem (σ k) =
        GradedTensorProduct.of R (tensorAlgebra B.toDGA B.toDGA).grading (tensorAlgebra W.toDGA W.toDGA).grading
          (B.envelopingFD.idem (finProdFinEquiv.symm (σ k)).1 ⊗ₜ[R]
           W.envelopingFD.idem (finProdFinEquiv.symm (σ k)).2) := rfl
    rw [hidemR, hσk]
    change GradedTensorProduct.of R (tensorAlgebra B.toDGA B.toDGA).grading (tensorAlgebra W.toDGA W.toDGA).grading _ =
      GradedTensorProduct.of R (tensorAlgebra B.toDGA B.toDGA).grading (tensorAlgebra W.toDGA W.toDGA).grading
        (GradedTensorProduct.of R (oppAlgebra B.toDGA).grading B.toDGA.grading
            ((opposite R B.toDGA).equiv.symm (B.idem (finProdFinEquiv.symm (finProdFinEquiv (Fin.rev a12.1, b12.1))).1.rev) ⊗ₜ[R]
              B.idem (finProdFinEquiv.symm (finProdFinEquiv (Fin.rev a12.1, b12.1))).2) ⊗ₜ[R]
         GradedTensorProduct.of R (oppAlgebra W.toDGA).grading W.toDGA.grading
            ((opposite R W.toDGA).equiv.symm (W.idem (finProdFinEquiv.symm (finProdFinEquiv (Fin.rev a12.2, b12.2))).1.rev) ⊗ₜ[R]
              W.idem (finProdFinEquiv.symm (finProdFinEquiv (Fin.rev a12.2, b12.2))).2))
    rw [h1, h2, Fin.rev_rev, Fin.rev_rev]
  exact hasFiniteVertexCell_restrictScalars_of_idemEquiv
    (A := BW.envelopingFD) (B := B.envelopingFD.tensorFD W.envelopingFD)
    (envelopingTensorToProdHom B.toDGA W.toDGA B.toDGA W.toDGA)
    (envelopingTensorToProdInv B.toDGA W.toDGA B.toDGA W.toDGA)
    (envelopingTensorToProdInv_comp_hom B.toDGA W.toDGA B.toDGA W.toDGA)
    (envelopingTensorToProdHom_comp_inv B.toDGA W.toDGA B.toDGA W.toDGA)
    σ hidem hM

/-- `extLeftEnv B N` sends `HasFiniteVertexCell` objects to compact objects whenever `N` has
`HasFiniteVertexCell`. -/
lemma extLeftEnv_isCompact_of_hasFiniteVertexCell (B : FiniteDirectedDGA R)
    {M : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA}
    (hM : B.envelopingFD.HasFiniteVertexCell M)
    {N : DifferentialGradedModule.{0, 0, 0} (kroneckerDGA R).envelopingFD.toDGA}
    (hN : (kroneckerDGA R).envelopingFD.HasFiniteVertexCell N) :
    IsCompactObject.{0} ((extLeftEnv B N).obj ((toDerivedCategory' B.envelopingFD.toDGA).obj M)) := by
  have hcell : (B.tensorFD (kroneckerDGA R)).envelopingFD.HasFiniteVertexCell
      (restrictScalars
        (envelopingTensorToProdHom B.toDGA (kroneckerDGA R).toDGA B.toDGA (kroneckerDGA R).toDGA)
        (dgExtModule M N)) :=
    hasFiniteVertexCell_restrictScalars_env B (hasFiniteVertexCell_dgExtModule B.envelopingFD (kroneckerDGA R).envelopingFD hM hN)
  exact isCompactObject_of_iso (extLeftEnv_obj_iso B hM.leftOrthogonal_acyclic N)
    hcell.isCompactObject

/-- `extLeftEnv B N` transports `bimodK1`-localizations from `Bᵉ` to `(B ⊗ W)ᵉ` whenever `N` has
`HasFiniteVertexCell`. -/
theorem extLeftEnv_preserves_localize_K1 (B : FiniteDirectedDGA R)
    {ιL : Type 0} (L_tests : ιL → DifferentialGradedModule.{0, 0, 0} B.oppFD.toDGA)
    (hL : ∀ i, B.oppFD.HasFiniteVertexCell (L_tests i))
    {N : DifferentialGradedModule.{0, 0, 0} (kroneckerDGA R).envelopingFD.toDGA}
    (hN : (kroneckerDGA R).envelopingFD.HasFiniteVertexCell N)
    {X Y : derivedCategory' B.envelopingFD.toDGA}
    (e : letI := bimodK1_isCompact B.oppFD B L_tests hL
      (IntegralARC.WindowLift.localize (bimodK1 B.oppFD B L_tests)).obj X ≅
      (IntegralARC.WindowLift.localize (bimodK1 B.oppFD B L_tests)).obj Y) :
    letI := bimodK1_isCompact (B.tensorFD (kroneckerDGA R)).oppFD (B.tensorFD (kroneckerDGA R))
      (stabLTests B L_tests) (stabLTests_cell B L_tests hL)
    Nonempty
      ((IntegralARC.WindowLift.localize
          (bimodK1 (B.tensorFD (kroneckerDGA R)).oppFD (B.tensorFD (kroneckerDGA R)) (stabLTests B L_tests))).obj
        ((extLeftEnv B N).obj X) ≅
       (IntegralARC.WindowLift.localize
          (bimodK1 (B.tensorFD (kroneckerDGA R)).oppFD (B.tensorFD (kroneckerDGA R)) (stabLTests B L_tests))).obj
        ((extLeftEnv B N).obj Y)) := by
  let W := kroneckerDGA R
  let BW := B.tensorFD W
  let K₁_B : ιL → derivedCategory' B.envelopingFD.toDGA := bimodK1 B.oppFD B L_tests
  let K₁_BW : (ιL ⊕ Unit) → derivedCategory' BW.envelopingFD.toDGA :=
    bimodK1 BW.oppFD BW (stabLTests B L_tests)
  haveI : ∀ i, IsCompactObject.{0} (K₁_B i) := bimodK1_isCompact B.oppFD B L_tests hL
  haveI : ∀ i, IsCompactObject.{0} (K₁_BW i) :=
    bimodK1_isCompact BW.oppFD BW (stabLTests B L_tests) (stabLTests_cell B L_tests hL)
  haveI : ∀ J : Type 0, PreservesColimitsOfShape (Discrete J) (extLeftEnv B N) :=
    extLeftEnv_preservesCoproducts B N
  have hF : ∀ i : ιL, (ofObj K₁_BW).localizingClosure.{0} ((extLeftEnv B N).obj (K₁_B i)) := by
    intro i
    let Mi := dgExtModule (L_tests i) (regularModule B.toDGA)
    have hMi_cell : B.envelopingFD.HasFiniteVertexCell Mi :=
      hasFiniteVertexCell_dgExtModule B.oppFD B (hL i) (hasFiniteVertexCell_regularModule B)
    have hRight : ∀ (U : DifferentialGradedModule.{0, 0, 0} W.envelopingFD.toDGA),
        W.envelopingFD.HasFiniteVertexCell U →
        IsZero ((IntegralARC.WindowLift.localize K₁_BW).obj
          ((extRightEnv B Mi).obj ((toDerivedCategory' W.envelopingFD.toDGA).obj U))) := by
      intro U hU
      let Loc := IntegralARC.WindowLift.localize K₁_BW
      let Ψ := extRightEnv B Mi
      let _ : Ψ.CommShift ℤ := extRightEnv_commShift B Mi
      have _ : Ψ.IsTriangulated := extRightEnv_isTriangulated B Mi
      let QD := toDerivedCategory' W.envelopingFD.toDGA
      have adjL := Adjunction.ofIsRightAdjoint (IntegralARC.WindowLift.localObjects K₁_BW).ι
      haveI : Loc.Additive := adjL.left_adjoint_additive
      obtain ⟨Floc, adjF, _, _⟩ := (IntegralARC.WindowLift.localObjects K₁_BW).exists_isTriangulated_leftAdjoint_ι
      let uLoc : Floc ≅ Loc := Adjunction.leftAdjointUniq adjF adjL
      induction hU with
      | @of_subsingleton K hsub =>
        have hzK : IsZero K := by
          rw [IsZero.iff_id_eq_zero]; apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext
          intro x; exact @Subsingleton.elim _ hsub _ _
        exact Loc.map_isZero (Ψ.map_isZero (QD.map_isZero hzK))
      | vertexProj k =>
        have hreg : IsZero (Loc.obj (Ψ.obj (QD.obj (regularModule W.envelopingFD.toDGA)))) := by
          let φ := envelopingTensorToProdHom B.toDGA W.toDGA B.toDGA W.toDGA
          let eRegW := dgExtModule_regular_iso W.oppFD.toDGA W.toDGA
          let eMid := dgExtModule_envMiddleFour_iso (L_tests i) (regularModule B.toDGA)
            (regularModule W.oppFD.toDGA) (regularModule W.toDGA)
          let eBW := dgExtModuleIso (Iso.refl (stabLTests B L_tests (Sum.inl i)))
            (dgExtModule_regular_iso B.toDGA W.toDGA)
          let eMod : restrictScalars φ (dgExtModule Mi (regularModule W.envelopingFD.toDGA)) ≅
              dgExtModule (stabLTests B L_tests (Sum.inl i)) (regularModule BW.toDGA) :=
            (restrictScalarsFunctor φ).mapIso (dgExtModuleIso (Iso.refl Mi) eRegW.symm) ≪≫
              eMid ≪≫ eBW
          let eObj : Ψ.obj (QD.obj (regularModule W.envelopingFD.toDGA)) ≅ K₁_BW (Sum.inl i) :=
            extRightEnv_obj_iso B Mi (hasFiniteVertexCell_regularModule W.envelopingFD).leftOrthogonal_acyclic ≪≫
            (toDerivedCategory' BW.envelopingFD.toDGA).mapIso eMod
          exact (Loc.mapIso eObj).isZero_iff.mpr
            (IntegralARC.WindowLift.localize_test_isZero K₁_BW adjL (Sum.inl i))
        exact isZero_of_retract (QD ⋙ Ψ ⋙ Loc) (W.envelopingFD.vertexProjIncl k)
          (W.envelopingFD.vertexProjProj k) (W.envelopingFD.vertexProjIncl_comp_proj k) hreg
      | @iso K L e _ ih =>
        exact (Loc.mapIso (Ψ.mapIso (QD.mapIso e))).isZero_iff.mp ih
      | @shift K _ s ih =>
        let Qloc := (quasiIsomorphisms' W.envelopingFD.toDGA).Q
        let eSh : QD.obj (DifferentialGradedModule.shift K s) ≅ (QD.obj K)⟦s⟧ :=
          Qloc.mapIso (eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel W.envelopingFD.toDGA) ℤ K s).symm) ≪≫
          (Qloc.commShiftIso s).app ((toHomotopyCategory W.envelopingFD.toDGA).obj K)
        let eF : Floc.obj (Ψ.obj (QD.obj (DifferentialGradedModule.shift K s))) ≅
            (Floc.obj (Ψ.obj (QD.obj K)))⟦s⟧ :=
          Floc.mapIso (Ψ.mapIso eSh) ≪≫ Floc.mapIso ((Ψ.commShiftIso s).app (QD.obj K)) ≪≫
          (Floc.commShiftIso s).app (Ψ.obj (QD.obj K))
        have ihF : IsZero (Floc.obj (Ψ.obj (QD.obj K))) := (uLoc.app _).isZero_iff.mpr ih
        exact (uLoc.app _).isZero_iff.mp
          (eF.isZero_iff.mpr ((CategoryTheory.shiftFunctor _ s).map_isZero ihF))
      | @directSumFin m G _ ih =>
        rw [IsZero.iff_id_eq_zero]
        have hsum : ∑ s : Fin m, (directSumProjS G s ≫ directSumInj G s) = 𝟙 (directSumObj G) :=
          directSum_sum_proj_comp_injS G
        have _ : (QD ⋙ Ψ ⋙ Loc).Additive := inferInstance
        calc 𝟙 (Loc.obj (Ψ.obj (QD.obj (directSumObj G))))
            = (QD ⋙ Ψ ⋙ Loc).map (𝟙 (directSumObj G)) := ((QD ⋙ Ψ ⋙ Loc).map_id _).symm
          _ = (QD ⋙ Ψ ⋙ Loc).map (∑ s : Fin m, (directSumProjS G s ≫ directSumInj G s)) := by rw [hsum]
          _ = ∑ s : Fin m, (QD ⋙ Ψ ⋙ Loc).map (directSumProjS G s ≫ directSumInj G s) := Functor.map_sum _ _ _
          _ = ∑ s : Fin m, (QD ⋙ Ψ ⋙ Loc).map (directSumProjS G s) ≫ (QD ⋙ Ψ ⋙ Loc).map (directSumInj G s) :=
                Finset.sum_congr rfl fun s _ ↦ Functor.map_comp _ _ _
          _ = 0 := Finset.sum_eq_zero fun s _ ↦ by
                rw [(ih s).eq_of_tgt ((QD ⋙ Ψ ⋙ Loc).map (directSumProjS G s)) 0, zero_comp]
      | @cone K L f _ _ ihK ihL =>
        let Qloc := (quasiIsomorphisms' W.envelopingFD.toDGA).Q
        let T := (Floc.mapTriangle).obj ((Ψ.mapTriangle).obj (Qloc.mapTriangle.obj (mappingConeTriangle f)))
        have hT : T ∈ distTriang _ :=
          Floc.map_distinguished _ (Ψ.map_distinguished _ (Qloc.map_distinguished _ (mappingConeTriangle_mem_distTriang f)))
        have h1 : IsZero T.obj₁ := (uLoc.app _).isZero_iff.mpr ihK
        have h2 : IsZero T.obj₂ := (uLoc.app _).isZero_iff.mpr ihL
        have h3 : IsZero T.obj₃ := by
          have : IsIso T.mor₂ := (Triangle.isZero₁_iff_isIso₂ T hT).mp h1
          exact (asIso T.mor₂).isZero_iff.mp h2
        exact (uLoc.app _).isZero_iff.mp
          (show IsZero (Floc.obj (Ψ.obj (QD.obj (coneModule f)))) from h3)
    rw [mem_localizingClosure_iff_isZero_localize K₁_BW]
    let eSwap : (extLeftEnv B N).obj (K₁_B i) ≅ (extRightEnv B Mi).obj ((toDerivedCategory' W.envelopingFD.toDGA).obj N) :=
      extLeftEnv_obj_iso B hMi_cell.leftOrthogonal_acyclic N ≪≫
      (extRightEnv_obj_iso B Mi hN.leftOrthogonal_acyclic).symm
    exact ((IntegralARC.WindowLift.localize K₁_BW).mapIso eSwap).isZero_iff.mpr (hRight N hN)
  exact IntegralARC.WindowLift.nonempty_localize_functor_iso K₁_BW K₁_B (extLeftEnv B N) hF e

/-- `extLeftEnv B N` transports `bimodK2`-localizations from `Bᵉ` to `(B ⊗ W)ᵉ` whenever `N` has
`HasFiniteVertexCell`. -/
theorem extLeftEnv_preserves_localize_K2 (B : FiniteDirectedDGA R)
    {ιR : Type 0} (R_tests : ιR → DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (hR : ∀ j, B.HasFiniteVertexCell (R_tests j))
    {N : DifferentialGradedModule.{0, 0, 0} (kroneckerDGA R).envelopingFD.toDGA}
    (hN : (kroneckerDGA R).envelopingFD.HasFiniteVertexCell N)
    {X Y : derivedCategory' B.envelopingFD.toDGA}
    (e : letI := bimodK2_isCompact B.oppFD B R_tests hR
      (IntegralARC.WindowLift.localize (bimodK2 B.oppFD B R_tests)).obj X ≅
      (IntegralARC.WindowLift.localize (bimodK2 B.oppFD B R_tests)).obj Y) :
    letI := bimodK2_isCompact (B.tensorFD (kroneckerDGA R)).oppFD (B.tensorFD (kroneckerDGA R))
      (stabRTests B R_tests) (stabRTests_cell B R_tests hR)
    Nonempty
      ((IntegralARC.WindowLift.localize
          (bimodK2 (B.tensorFD (kroneckerDGA R)).oppFD (B.tensorFD (kroneckerDGA R)) (stabRTests B R_tests))).obj
        ((extLeftEnv B N).obj X) ≅
       (IntegralARC.WindowLift.localize
          (bimodK2 (B.tensorFD (kroneckerDGA R)).oppFD (B.tensorFD (kroneckerDGA R)) (stabRTests B R_tests))).obj
        ((extLeftEnv B N).obj Y)) := by
  let W := kroneckerDGA R
  let BW := B.tensorFD W
  let K₂_B : ιR → derivedCategory' B.envelopingFD.toDGA := bimodK2 B.oppFD B R_tests
  let K₂_BW : (ιR ⊕ Unit) → derivedCategory' BW.envelopingFD.toDGA :=
    bimodK2 BW.oppFD BW (stabRTests B R_tests)
  haveI : ∀ j, IsCompactObject.{0} (K₂_B j) := bimodK2_isCompact B.oppFD B R_tests hR
  haveI : ∀ j, IsCompactObject.{0} (K₂_BW j) :=
    bimodK2_isCompact BW.oppFD BW (stabRTests B R_tests) (stabRTests_cell B R_tests hR)
  haveI : ∀ J : Type 0, PreservesColimitsOfShape (Discrete J) (extLeftEnv B N) :=
    extLeftEnv_preservesCoproducts B N
  have hF : ∀ j : ιR, (ofObj K₂_BW).localizingClosure.{0} ((extLeftEnv B N).obj (K₂_B j)) := by
    intro j
    let Mj := dgExtModule (regularModule B.oppFD.toDGA) (R_tests j)
    have hMj_cell : B.envelopingFD.HasFiniteVertexCell Mj :=
      hasFiniteVertexCell_dgExtModule B.oppFD B (hasFiniteVertexCell_regularModule B.oppFD) (hR j)
    have hRight : ∀ (U : DifferentialGradedModule.{0, 0, 0} W.envelopingFD.toDGA),
        W.envelopingFD.HasFiniteVertexCell U →
        IsZero ((IntegralARC.WindowLift.localize K₂_BW).obj
          ((extRightEnv B Mj).obj ((toDerivedCategory' W.envelopingFD.toDGA).obj U))) := by
      intro U hU
      let Loc := IntegralARC.WindowLift.localize K₂_BW
      let Ψ := extRightEnv B Mj
      let _ : Ψ.CommShift ℤ := extRightEnv_commShift B Mj
      have _ : Ψ.IsTriangulated := extRightEnv_isTriangulated B Mj
      let QD := toDerivedCategory' W.envelopingFD.toDGA
      have adjL := Adjunction.ofIsRightAdjoint (IntegralARC.WindowLift.localObjects K₂_BW).ι
      haveI : Loc.Additive := adjL.left_adjoint_additive
      obtain ⟨Floc, adjF, _, _⟩ := (IntegralARC.WindowLift.localObjects K₂_BW).exists_isTriangulated_leftAdjoint_ι
      let uLoc : Floc ≅ Loc := Adjunction.leftAdjointUniq adjF adjL
      induction hU with
      | @of_subsingleton K hsub =>
        have hzK : IsZero K := by
          rw [IsZero.iff_id_eq_zero]; apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext
          intro x; exact @Subsingleton.elim _ hsub _ _
        exact Loc.map_isZero (Ψ.map_isZero (QD.map_isZero hzK))
      | vertexProj k =>
        have hreg : IsZero (Loc.obj (Ψ.obj (QD.obj (regularModule W.envelopingFD.toDGA)))) := by
          let φ := envelopingTensorToProdHom B.toDGA W.toDGA B.toDGA W.toDGA
          let eRegW := dgExtModule_regular_iso W.oppFD.toDGA W.toDGA
          let eMid := dgExtModule_envMiddleFour_iso (regularModule B.oppFD.toDGA) (R_tests j)
            (regularModule W.oppFD.toDGA) (regularModule W.toDGA)
          let eBW := dgExtModuleIso (restrictScalars_oppTensorInv_regular_iso B.toDGA W.toDGA)
            (Iso.refl (stabRTests B R_tests (Sum.inl j)))
          let eMod : restrictScalars φ (dgExtModule Mj (regularModule W.envelopingFD.toDGA)) ≅
              dgExtModule (regularModule BW.oppFD.toDGA) (stabRTests B R_tests (Sum.inl j)) :=
            (restrictScalarsFunctor φ).mapIso (dgExtModuleIso (Iso.refl Mj) eRegW.symm) ≪≫
              eMid ≪≫ eBW
          let eObj : Ψ.obj (QD.obj (regularModule W.envelopingFD.toDGA)) ≅ K₂_BW (Sum.inl j) :=
            extRightEnv_obj_iso B Mj (hasFiniteVertexCell_regularModule W.envelopingFD).leftOrthogonal_acyclic ≪≫
            (toDerivedCategory' BW.envelopingFD.toDGA).mapIso eMod
          exact (Loc.mapIso eObj).isZero_iff.mpr
            (IntegralARC.WindowLift.localize_test_isZero K₂_BW adjL (Sum.inl j))
        exact isZero_of_retract (QD ⋙ Ψ ⋙ Loc) (W.envelopingFD.vertexProjIncl k)
          (W.envelopingFD.vertexProjProj k) (W.envelopingFD.vertexProjIncl_comp_proj k) hreg
      | @iso K L e _ ih =>
        exact (Loc.mapIso (Ψ.mapIso (QD.mapIso e))).isZero_iff.mp ih
      | @shift K _ s ih =>
        let Qloc := (quasiIsomorphisms' W.envelopingFD.toDGA).Q
        let eSh : QD.obj (DifferentialGradedModule.shift K s) ≅ (QD.obj K)⟦s⟧ :=
          Qloc.mapIso (eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel W.envelopingFD.toDGA) ℤ K s).symm) ≪≫
          (Qloc.commShiftIso s).app ((toHomotopyCategory W.envelopingFD.toDGA).obj K)
        let eF : Floc.obj (Ψ.obj (QD.obj (DifferentialGradedModule.shift K s))) ≅
            (Floc.obj (Ψ.obj (QD.obj K)))⟦s⟧ :=
          Floc.mapIso (Ψ.mapIso eSh) ≪≫ Floc.mapIso ((Ψ.commShiftIso s).app (QD.obj K)) ≪≫
          (Floc.commShiftIso s).app (Ψ.obj (QD.obj K))
        have ihF : IsZero (Floc.obj (Ψ.obj (QD.obj K))) := (uLoc.app _).isZero_iff.mpr ih
        exact (uLoc.app _).isZero_iff.mp
          (eF.isZero_iff.mpr ((CategoryTheory.shiftFunctor _ s).map_isZero ihF))
      | @directSumFin m G _ ih =>
        rw [IsZero.iff_id_eq_zero]
        have hsum : ∑ s : Fin m, (directSumProjS G s ≫ directSumInj G s) = 𝟙 (directSumObj G) :=
          directSum_sum_proj_comp_injS G
        have _ : (QD ⋙ Ψ ⋙ Loc).Additive := inferInstance
        calc 𝟙 (Loc.obj (Ψ.obj (QD.obj (directSumObj G))))
            = (QD ⋙ Ψ ⋙ Loc).map (𝟙 (directSumObj G)) := ((QD ⋙ Ψ ⋙ Loc).map_id _).symm
          _ = (QD ⋙ Ψ ⋙ Loc).map (∑ s : Fin m, (directSumProjS G s ≫ directSumInj G s)) := by rw [hsum]
          _ = ∑ s : Fin m, (QD ⋙ Ψ ⋙ Loc).map (directSumProjS G s ≫ directSumInj G s) := Functor.map_sum _ _ _
          _ = ∑ s : Fin m, (QD ⋙ Ψ ⋙ Loc).map (directSumProjS G s) ≫ (QD ⋙ Ψ ⋙ Loc).map (directSumInj G s) :=
                Finset.sum_congr rfl fun s _ ↦ Functor.map_comp _ _ _
          _ = 0 := Finset.sum_eq_zero fun s _ ↦ by
                rw [(ih s).eq_of_tgt ((QD ⋙ Ψ ⋙ Loc).map (directSumProjS G s)) 0, zero_comp]
      | @cone K L f _ _ ihK ihL =>
        let Qloc := (quasiIsomorphisms' W.envelopingFD.toDGA).Q
        let T := (Floc.mapTriangle).obj ((Ψ.mapTriangle).obj (Qloc.mapTriangle.obj (mappingConeTriangle f)))
        have hT : T ∈ distTriang _ :=
          Floc.map_distinguished _ (Ψ.map_distinguished _ (Qloc.map_distinguished _ (mappingConeTriangle_mem_distTriang f)))
        have h1 : IsZero T.obj₁ := (uLoc.app _).isZero_iff.mpr ihK
        have h2 : IsZero T.obj₂ := (uLoc.app _).isZero_iff.mpr ihL
        have h3 : IsZero T.obj₃ := by
          have : IsIso T.mor₂ := (Triangle.isZero₁_iff_isIso₂ T hT).mp h1
          exact (asIso T.mor₂).isZero_iff.mp h2
        exact (uLoc.app _).isZero_iff.mp
          (show IsZero (Floc.obj (Ψ.obj (QD.obj (coneModule f)))) from h3)
    rw [mem_localizingClosure_iff_isZero_localize K₂_BW]
    let eSwap : (extLeftEnv B N).obj (K₂_B j) ≅ (extRightEnv B Mj).obj ((toDerivedCategory' W.envelopingFD.toDGA).obj N) :=
      extLeftEnv_obj_iso B hMj_cell.leftOrthogonal_acyclic N ≪≫
      (extRightEnv_obj_iso B Mj hN.leftOrthogonal_acyclic).symm
    exact ((IntegralARC.WindowLift.localize K₂_BW).mapIso eSwap).isZero_iff.mpr (hRight N hN)
  exact IntegralARC.WindowLift.nonempty_localize_functor_iso K₂_BW K₂_B (extLeftEnv B N) hF e

/-- **Killing condition on `C₁`**: for EVERY `Y : D(Bᵉ)`, `Y ⊠ C₁` is killed by the stabilized
right localization `localize K₂_BW`. -/
theorem isZero_localize_K2_extLeftEnv_C1 (B : FiniteDirectedDGA R)
    {ιR : Type 0} (R_tests : ιR → DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (hR : ∀ j, B.HasFiniteVertexCell (R_tests j))
    (Y : derivedCategory' B.envelopingFD.toDGA) :
    letI := bimodK2_isCompact (B.tensorFD (kroneckerDGA R)).oppFD (B.tensorFD (kroneckerDGA R))
      (stabRTests B R_tests) (stabRTests_cell B R_tests hR)
    IsZero ((IntegralARC.WindowLift.localize
        (bimodK2 (B.tensorFD (kroneckerDGA R)).oppFD (B.tensorFD (kroneckerDGA R)) (stabRTests B R_tests))).obj
      ((extLeftEnv B (kroneckerC1 R)).obj Y)) := by
  let W := kroneckerDGA R
  let BW := B.tensorFD W
  let K₂ : (ιR ⊕ Unit) → derivedCategory' BW.envelopingFD.toDGA :=
    bimodK2 BW.oppFD BW (stabRTests B R_tests)
  haveI : ∀ j, IsCompactObject.{0} (K₂ j) :=
    bimodK2_isCompact BW.oppFD BW (stabRTests B R_tests) (stabRTests_cell B R_tests hR)
  let Loc := IntegralARC.WindowLift.localize K₂
  let F := extLeftEnv B (kroneckerC1 R)
  have adjL := Adjunction.ofIsRightAdjoint (IntegralARC.WindowLift.localObjects K₂).ι
  obtain ⟨Floc, adjF, _, _⟩ := (IntegralARC.WindowLift.localObjects K₂).exists_isTriangulated_leftAdjoint_ι
  let uLoc : Floc ≅ Loc := Adjunction.leftAdjointUniq adjF adjL
  haveI : ∀ J : Type 0, PreservesColimitsOfShape (Discrete J) F := extLeftEnv_preservesCoproducts B (kroneckerC1 R)
  haveI : ∀ J : Type 0, PreservesColimitsOfShape (Discrete J) Floc :=
    fun _ ↦ adjF.leftAdjoint_preservesColimits.preservesColimitsOfShape
  haveI : ∀ J : Type 0, PreservesColimitsOfShape (Discrete J) (F ⋙ Floc) :=
    fun _ ↦ comp_preservesColimitsOfShape F Floc
  let P : ObjectProperty (derivedCategory' B.envelopingFD.toDGA) := fun X ↦ IsZero ((F ⋙ Floc).obj X)
  have hP : ∀ X, P X := by
    refine property_of_coproducts_of_two_out_of_three_of_shifts B.envelopingFD.toDGA P
      (fun {J} X hX ↦ ?_) (fun Δ hΔ ↦ ⟨?_, ?_, ?_⟩) (fun s ↦ ?_)
    · -- Closed under coproducts
      let eColim : (∐ fun j ↦ (F ⋙ Floc).obj (X j)) ≅ (F ⋙ Floc).obj (∐ X) :=
        asIso (sigmaComparison (F ⋙ Floc) X)
      refine eColim.isZero_iff.mp ?_
      rw [IsZero.iff_id_eq_zero]
      exact Sigma.hom_ext _ _ fun j ↦ by
        rw [Category.comp_id, Limits.comp_zero]
        exact (hX j).eq_of_src _ _
    · intro h1 h2
      have hT := Floc.map_distinguished _ (F.map_distinguished _ hΔ)
      have : IsIso ((F ⋙ Floc).map Δ.mor₂) := (Triangle.isZero₁_iff_isIso₂ _ hT).mp h1
      exact (asIso ((F ⋙ Floc).map Δ.mor₂)).isZero_iff.mp h2
    · intro h1 h3
      have hT := Floc.map_distinguished _ (F.map_distinguished _ hΔ)
      have h1' : IsZero (((F ⋙ Floc).mapTriangle.obj Δ).obj₁⟦(1 : ℤ)⟧) :=
        (CategoryTheory.shiftFunctor _ (1 : ℤ)).map_isZero h1
      have : IsIso ((F ⋙ Floc).map Δ.mor₁) := (Triangle.isZero₃_iff_isIso₁ _ hT).mp h3
      exact (asIso ((F ⋙ Floc).map Δ.mor₁)).isZero_iff.mp h1
    · intro h2 h3
      have hT := Floc.map_distinguished _ (F.map_distinguished _ hΔ)
      have : IsIso ((F ⋙ Floc).map Δ.mor₁) := (Triangle.isZero₃_iff_isIso₁ _ hT).mp h3
      exact (asIso ((F ⋙ Floc).map Δ.mor₁)).isZero_iff.mpr h2
    · -- Base case: `((toDerivedCategory' Bᵉ).obj (regularModule Bᵉ))⟦s⟧`
      let eSh : (F ⋙ Floc).obj (((toDerivedCategory' B.envelopingFD.toDGA).obj (regularModule B.envelopingFD.toDGA))⟦s⟧) ≅
          ((F ⋙ Floc).obj ((toDerivedCategory' B.envelopingFD.toDGA).obj (regularModule B.envelopingFD.toDGA)))⟦s⟧ :=
        Floc.mapIso ((F.commShiftIso s).app _) ≪≫ (Floc.commShiftIso s).app _
      refine eSh.isZero_iff.mpr ((CategoryTheory.shiftFunctor _ s).map_isZero ?_)
      refine (uLoc.app _).isZero_iff.mpr ?_
      -- Identify `F (regularModule Bᵉ)` as a retract of `K₂ (Sum.inr ())`!
      let v0 : Fin W.oppFD.numVertices := Fin.rev (0 : Fin 2)
      let eRegB := dgExtModule_regular_iso B.oppFD.toDGA B.toDGA
      let eC1 := kroneckerC1_iso_dgExtModule R
      let φ := envelopingTensorToProdHom B.toDGA W.toDGA B.toDGA W.toDGA
      let eMod0 : restrictScalars φ (dgExtModule (regularModule B.envelopingFD.toDGA) (kroneckerC1 R)) ≅
          restrictScalars φ
            (dgExtModule (dgExtModule (regularModule B.oppFD.toDGA) (regularModule B.toDGA))
              (dgExtModule (W.oppFD.vertexProj v0) (kroneckerTestRight R))) :=
        (restrictScalarsFunctor φ).mapIso (dgExtModuleIso eRegB.symm eC1)
      let e0 : F.obj ((toDerivedCategory' B.envelopingFD.toDGA).obj (regularModule B.envelopingFD.toDGA)) ≅
          (toDerivedCategory' BW.envelopingFD.toDGA).obj
            (restrictScalars φ
              (dgExtModule (dgExtModule (regularModule B.oppFD.toDGA) (regularModule B.toDGA))
                (dgExtModule (W.oppFD.vertexProj v0) (kroneckerTestRight R)))) :=
        extLeftEnv_obj_iso B (hasFiniteVertexCell_regularModule B.envelopingFD).leftOrthogonal_acyclic (kroneckerC1 R) ≪≫
        (toDerivedCategory' BW.envelopingFD.toDGA).mapIso eMod0
      -- Retract onto `restrictScalars φ ((Bᵒᵖ ⊠ B) ⊠ (Wᵒᵖ ⊠ K_W)) ≅ BWᵒᵖ ⊠ (B ⊠ K_W) = K₂ (Sum.inr ())`!
      let incl := (restrictScalarsFunctor (envelopingTensorToProdHom B.toDGA W.toDGA B.toDGA W.toDGA)).map
        (dgExtMap (𝟙 (dgExtModule (regularModule B.oppFD.toDGA) (regularModule B.toDGA)))
          (dgExtMap (W.oppFD.vertexProjIncl v0) (𝟙 (kroneckerTestRight R))))
      let proj := (restrictScalarsFunctor (envelopingTensorToProdHom B.toDGA W.toDGA B.toDGA W.toDGA)).map
        (dgExtMap (𝟙 (dgExtModule (regularModule B.oppFD.toDGA) (regularModule B.toDGA)))
          (dgExtMap (W.oppFD.vertexProjProj v0) (𝟙 (kroneckerTestRight R))))
      have hip : incl ≫ proj = 𝟙 _ := by
        apply DifferentialGradedModule.Hom.ext
        let M0 := (dgExtModule (regularModule B.oppFD.toDGA) (regularModule B.toDGA)).M ⊗[R]
            ((W.oppFD.vertexProj v0).M ⊗[R] (kroneckerTestRight R).M)
        let lhs : M0 →ₗ[R] M0 := (incl ≫ proj).toFun
        show lhs = LinearMap.id
        refine TensorProduct.ext' fun x y ↦ ?_
        induction y using TensorProduct.inductionOn with
        | add u v hu hv =>
          change lhs (x ⊗ₜ[R] (u + v)) = x ⊗ₜ[R] (u + v)
          rw [TensorProduct.tmul_add, map_add]
          exact congrArg₂ (· + ·) hu hv
        | tmul w₁ w₂ =>
          change x ⊗ₜ[R] ((W.oppFD.vertexProjProj v0).toFun ((W.oppFD.vertexProjIncl v0).toFun w₁) ⊗ₜ[R] w₂) =
            x ⊗ₜ[R] (w₁ ⊗ₜ[R] w₂)
          have h1 : (W.oppFD.vertexProjProj v0).toFun ((W.oppFD.vertexProjIncl v0).toFun w₁) = w₁ :=
            congrArg (fun u : W.oppFD.vertexProj v0 ⟶ _ ↦ u.toFun w₁) (W.oppFD.vertexProjIncl_comp_proj v0)
          rw [h1]
      let eTarget : (toDerivedCategory' BW.envelopingFD.toDGA).obj
            (restrictScalars (envelopingTensorToProdHom B.toDGA W.toDGA B.toDGA W.toDGA)
              (dgExtModule (dgExtModule (regularModule B.oppFD.toDGA) (regularModule B.toDGA))
                (dgExtModule (regularModule W.oppFD.toDGA) (kroneckerTestRight R)))) ≅
          K₂ (Sum.inr ()) :=
        (toDerivedCategory' BW.envelopingFD.toDGA).mapIso
          (dgExtModule_envMiddleFour_iso (regularModule B.oppFD.toDGA) (regularModule B.toDGA)
              (regularModule W.oppFD.toDGA) (kroneckerTestRight R) ≪≫
            dgExtModuleIso (restrictScalars_oppTensorInv_regular_iso B.toDGA W.toDGA) (Iso.refl _))
      haveI : Loc.Additive := adjL.left_adjoint_additive
      have hT0 : IsZero (Loc.obj ((toDerivedCategory' BW.envelopingFD.toDGA).obj _)) :=
        (Loc.mapIso eTarget).isZero_iff.mpr
          (IntegralARC.WindowLift.localize_test_isZero K₂ adjL (Sum.inr ()))
      exact (Loc.mapIso e0).isZero_iff.mpr
        (isZero_of_retract (toDerivedCategory' BW.envelopingFD.toDGA ⋙ Loc) incl proj hip hT0)
  exact (uLoc.app _).isZero_iff.mp (hP Y)

/-- **Killing condition on `C₂`**: for EVERY `Y : D(Bᵉ)`, `Y ⊠ C₂` is killed by the stabilized
left localization `localize K₁_BW`. -/
theorem isZero_localize_K1_extLeftEnv_C2 (B : FiniteDirectedDGA R)
    {ιL : Type 0} (L_tests : ιL → DifferentialGradedModule.{0, 0, 0} B.oppFD.toDGA)
    (hL : ∀ i, B.oppFD.HasFiniteVertexCell (L_tests i))
    (Y : derivedCategory' B.envelopingFD.toDGA) :
    letI := bimodK1_isCompact (B.tensorFD (kroneckerDGA R)).oppFD (B.tensorFD (kroneckerDGA R))
      (stabLTests B L_tests) (stabLTests_cell B L_tests hL)
    IsZero ((IntegralARC.WindowLift.localize
        (bimodK1 (B.tensorFD (kroneckerDGA R)).oppFD (B.tensorFD (kroneckerDGA R)) (stabLTests B L_tests))).obj
      ((extLeftEnv B (kroneckerC2 R)).obj Y)) := by
  let W := kroneckerDGA R
  let BW := B.tensorFD W
  let K₁ : (ιL ⊕ Unit) → derivedCategory' BW.envelopingFD.toDGA :=
    bimodK1 BW.oppFD BW (stabLTests B L_tests)
  haveI : ∀ i, IsCompactObject.{0} (K₁ i) :=
    bimodK1_isCompact BW.oppFD BW (stabLTests B L_tests) (stabLTests_cell B L_tests hL)
  let Loc := IntegralARC.WindowLift.localize K₁
  let F := extLeftEnv B (kroneckerC2 R)
  have adjL := Adjunction.ofIsRightAdjoint (IntegralARC.WindowLift.localObjects K₁).ι
  obtain ⟨Floc, adjF, _, _⟩ := (IntegralARC.WindowLift.localObjects K₁).exists_isTriangulated_leftAdjoint_ι
  let uLoc : Floc ≅ Loc := Adjunction.leftAdjointUniq adjF adjL
  haveI : ∀ J : Type 0, PreservesColimitsOfShape (Discrete J) F := extLeftEnv_preservesCoproducts B (kroneckerC2 R)
  haveI : ∀ J : Type 0, PreservesColimitsOfShape (Discrete J) Floc :=
    fun _ ↦ adjF.leftAdjoint_preservesColimits.preservesColimitsOfShape
  haveI : ∀ J : Type 0, PreservesColimitsOfShape (Discrete J) (F ⋙ Floc) :=
    fun _ ↦ comp_preservesColimitsOfShape F Floc
  let P : ObjectProperty (derivedCategory' B.envelopingFD.toDGA) := fun X ↦ IsZero ((F ⋙ Floc).obj X)
  have hP : ∀ X, P X := by
    refine property_of_coproducts_of_two_out_of_three_of_shifts B.envelopingFD.toDGA P
      (fun {J} X hX ↦ ?_) (fun Δ hΔ ↦ ⟨?_, ?_, ?_⟩) (fun s ↦ ?_)
    · let eColim : (∐ fun j ↦ (F ⋙ Floc).obj (X j)) ≅ (F ⋙ Floc).obj (∐ X) :=
        asIso (sigmaComparison (F ⋙ Floc) X)
      refine eColim.isZero_iff.mp ?_
      rw [IsZero.iff_id_eq_zero]
      exact Sigma.hom_ext _ _ fun j ↦ by
        rw [Category.comp_id, Limits.comp_zero]
        exact (hX j).eq_of_src _ _
    · intro h1 h2
      have hT := Floc.map_distinguished _ (F.map_distinguished _ hΔ)
      have : IsIso ((F ⋙ Floc).map Δ.mor₂) := (Triangle.isZero₁_iff_isIso₂ _ hT).mp h1
      exact (asIso ((F ⋙ Floc).map Δ.mor₂)).isZero_iff.mp h2
    · intro h1 h3
      have hT := Floc.map_distinguished _ (F.map_distinguished _ hΔ)
      have : IsIso ((F ⋙ Floc).map Δ.mor₁) := (Triangle.isZero₃_iff_isIso₁ _ hT).mp h3
      exact (asIso ((F ⋙ Floc).map Δ.mor₁)).isZero_iff.mp h1
    · intro h2 h3
      have hT := Floc.map_distinguished _ (F.map_distinguished _ hΔ)
      have : IsIso ((F ⋙ Floc).map Δ.mor₁) := (Triangle.isZero₃_iff_isIso₁ _ hT).mp h3
      exact (asIso ((F ⋙ Floc).map Δ.mor₁)).isZero_iff.mpr h2
    · let eSh : (F ⋙ Floc).obj (((toDerivedCategory' B.envelopingFD.toDGA).obj (regularModule B.envelopingFD.toDGA))⟦s⟧) ≅
          ((F ⋙ Floc).obj ((toDerivedCategory' B.envelopingFD.toDGA).obj (regularModule B.envelopingFD.toDGA)))⟦s⟧ :=
        Floc.mapIso ((F.commShiftIso s).app _) ≪≫ (Floc.commShiftIso s).app _
      refine eSh.isZero_iff.mpr ((CategoryTheory.shiftFunctor _ s).map_isZero ?_)
      refine (uLoc.app _).isZero_iff.mpr ?_
      let eRegB := dgExtModule_regular_iso B.oppFD.toDGA B.toDGA
      let eC2 := kroneckerC2_iso_dgExtModule R
      let φ := envelopingTensorToProdHom B.toDGA W.toDGA B.toDGA W.toDGA
      let eMod0 : restrictScalars φ (dgExtModule (regularModule B.envelopingFD.toDGA) (kroneckerC2 R)) ≅
          restrictScalars φ
            (dgExtModule (dgExtModule (regularModule B.oppFD.toDGA) (regularModule B.toDGA))
              (dgExtModule (kroneckerTestOpp R) (W.vertexProj 1))) :=
        (restrictScalarsFunctor φ).mapIso (dgExtModuleIso eRegB.symm eC2)
      let e0 : F.obj ((toDerivedCategory' B.envelopingFD.toDGA).obj (regularModule B.envelopingFD.toDGA)) ≅
          (toDerivedCategory' BW.envelopingFD.toDGA).obj
            (restrictScalars φ
              (dgExtModule (dgExtModule (regularModule B.oppFD.toDGA) (regularModule B.toDGA))
                (dgExtModule (kroneckerTestOpp R) (W.vertexProj 1)))) :=
        extLeftEnv_obj_iso B (hasFiniteVertexCell_regularModule B.envelopingFD).leftOrthogonal_acyclic (kroneckerC2 R) ≪≫
        (toDerivedCategory' BW.envelopingFD.toDGA).mapIso eMod0
      let incl := (restrictScalarsFunctor (envelopingTensorToProdHom B.toDGA W.toDGA B.toDGA W.toDGA)).map
        (dgExtMap (𝟙 (dgExtModule (regularModule B.oppFD.toDGA) (regularModule B.toDGA)))
          (dgExtMap (𝟙 (kroneckerTestOpp R)) (W.vertexProjIncl 1)))
      let proj := (restrictScalarsFunctor (envelopingTensorToProdHom B.toDGA W.toDGA B.toDGA W.toDGA)).map
        (dgExtMap (𝟙 (dgExtModule (regularModule B.oppFD.toDGA) (regularModule B.toDGA)))
          (dgExtMap (𝟙 (kroneckerTestOpp R)) (W.vertexProjProj 1)))
      have hip : incl ≫ proj = 𝟙 _ := by
        apply DifferentialGradedModule.Hom.ext
        let M0 := (dgExtModule (regularModule B.oppFD.toDGA) (regularModule B.toDGA)).M ⊗[R]
            ((kroneckerTestOpp R).M ⊗[R] (W.vertexProj 1).M)
        let lhs : M0 →ₗ[R] M0 := (incl ≫ proj).toFun
        show lhs = LinearMap.id
        refine TensorProduct.ext' fun x y ↦ ?_
        induction y using TensorProduct.inductionOn with
        | add u v hu hv =>
          change lhs (x ⊗ₜ[R] (u + v)) = x ⊗ₜ[R] (u + v)
          rw [TensorProduct.tmul_add, map_add]
          exact congrArg₂ (· + ·) hu hv
        | tmul w₁ w₂ =>
          change x ⊗ₜ[R] (w₁ ⊗ₜ[R] (W.vertexProjProj 1).toFun ((W.vertexProjIncl 1).toFun w₂)) =
            x ⊗ₜ[R] (w₁ ⊗ₜ[R] w₂)
          have h1 : (W.vertexProjProj 1).toFun ((W.vertexProjIncl 1).toFun w₂) = w₂ :=
            congrArg (fun u : W.vertexProj 1 ⟶ _ ↦ u.toFun w₂) (W.vertexProjIncl_comp_proj 1)
          rw [h1]
      let eTarget : (toDerivedCategory' BW.envelopingFD.toDGA).obj
            (restrictScalars (envelopingTensorToProdHom B.toDGA W.toDGA B.toDGA W.toDGA)
              (dgExtModule (dgExtModule (regularModule B.oppFD.toDGA) (regularModule B.toDGA))
                (dgExtModule (kroneckerTestOpp R) (regularModule W.toDGA)))) ≅
          K₁ (Sum.inr ()) :=
        (toDerivedCategory' BW.envelopingFD.toDGA).mapIso
          (dgExtModule_envMiddleFour_iso (regularModule B.oppFD.toDGA) (regularModule B.toDGA)
              (kroneckerTestOpp R) (regularModule W.toDGA) ≪≫
            dgExtModuleIso (Iso.refl _) (dgExtModule_regular_iso B.toDGA W.toDGA))
      haveI : Loc.Additive := adjL.left_adjoint_additive
      have hT0 : IsZero (Loc.obj ((toDerivedCategory' BW.envelopingFD.toDGA).obj _)) :=
        (Loc.mapIso eTarget).isZero_iff.mpr
          (IntegralARC.WindowLift.localize_test_isZero K₁ adjL (Sum.inr ()))
      exact (Loc.mapIso e0).isZero_iff.mpr
        (isZero_of_retract (toDerivedCategory' BW.envelopingFD.toDGA ⋙ Loc) incl proj hip hT0)
  exact (uLoc.app _).isZero_iff.mp (hP Y)

end StabilizedTransport

/-! ## Section 4: Main Two-Sided Compact Bimodule Lift over a PID (`ℤ`) -/

section MainTwoSidedLift

variable {R : Type 0} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- **Main Two-Sided Compact Bimodule Lift Theorem (over any PID `R`, e.g. `ℤ`)**:
Given a finite directed DG `R`-algebra `B`, finite vertex-cell left/right test families `L_tests`
and `R_tests`, a K-projective `Bᵉ`-module `M`, and compact one-sided lifts `M_L` and `M_R` of `M`
in the left and right localizations respectively, there exists a finite vertex-projective cell
module `K` over `(B.tensorFD (kroneckerDGA R)).envelopingFD` whose **both** stabilized one-sided
localizations match `M ⊠ Δ_W` (`(extRightEnv B M).obj (QD (kroneckerDiag R))`)! -/
theorem exists_finiteVertexCell_twoSided_lift (B : FiniteDirectedDGA R)
    {ιL ιR : Type 0}
    (L_tests : ιL → DifferentialGradedModule.{0, 0, 0} B.oppFD.toDGA)
    (R_tests : ιR → DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (hL : ∀ i, B.oppFD.HasFiniteVertexCell (L_tests i))
    (hR : ∀ j, B.HasFiniteVertexCell (R_tests j))
    (M : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA)
    (hM : (acyclic' B.envelopingFD.toDGA).leftOrthogonal ((toHomotopyCategory B.envelopingFD.toDGA).obj M))
    (M_L M_R : derivedCategory' B.envelopingFD.toDGA)
    (hML_c : IsCompactObject.{0} M_L) (hMR_c : IsCompactObject.{0} M_R)
    (hML_loc : letI := bimodK1_isCompact B.oppFD B L_tests hL
      Nonempty ((IntegralARC.WindowLift.localize (bimodK1 B.oppFD B L_tests)).obj M_L ≅
        (IntegralARC.WindowLift.localize (bimodK1 B.oppFD B L_tests)).obj
          ((toDerivedCategory' B.envelopingFD.toDGA).obj M)))
    (hMR_loc : letI := bimodK2_isCompact B.oppFD B R_tests hR
      Nonempty ((IntegralARC.WindowLift.localize (bimodK2 B.oppFD B R_tests)).obj M_R ≅
        (IntegralARC.WindowLift.localize (bimodK2 B.oppFD B R_tests)).obj
          ((toDerivedCategory' B.envelopingFD.toDGA).obj M))) :
    let W := kroneckerDGA R
    let BW := B.tensorFD W
    letI := bimodK1_isCompact BW.oppFD BW (stabLTests B L_tests) (stabLTests_cell B L_tests hL)
    letI := bimodK2_isCompact BW.oppFD BW (stabRTests B R_tests) (stabRTests_cell B R_tests hR)
    ∃ K : DifferentialGradedModule.{0, 0, 0} BW.envelopingFD.toDGA,
      BW.envelopingFD.HasFiniteVertexCell K ∧
      Nonempty ((IntegralARC.WindowLift.localize (bimodK1 BW.oppFD BW (stabLTests B L_tests))).obj
          ((toDerivedCategory' BW.envelopingFD.toDGA).obj K) ≅
        (IntegralARC.WindowLift.localize (bimodK1 BW.oppFD BW (stabLTests B L_tests))).obj
          ((extRightEnv B M).obj ((toDerivedCategory' W.envelopingFD.toDGA).obj (kroneckerDiag R)))) ∧
      Nonempty ((IntegralARC.WindowLift.localize (bimodK2 BW.oppFD BW (stabRTests B R_tests))).obj
          ((toDerivedCategory' BW.envelopingFD.toDGA).obj K) ≅
        (IntegralARC.WindowLift.localize (bimodK2 BW.oppFD BW (stabRTests B R_tests))).obj
          ((extRightEnv B M).obj ((toDerivedCategory' W.envelopingFD.toDGA).obj (kroneckerDiag R)))) := by
  let W := kroneckerDGA R
  let BW := B.tensorFD W
  let sL := stabLTests B L_tests
  let sR := stabRTests B R_tests
  have hsL := stabLTests_cell B L_tests hL
  have hsR := stabRTests_cell B R_tests hR
  let K₁ := bimodK1 BW.oppFD BW sL
  let K₂ := bimodK2 BW.oppFD BW sR
  let K₃ := bimodK3 BW.oppFD BW sL sR
  haveI : ∀ i, IsCompactObject.{0} (bimodK1 B.oppFD B L_tests i) := bimodK1_isCompact B.oppFD B L_tests hL
  haveI : ∀ j, IsCompactObject.{0} (bimodK2 B.oppFD B R_tests j) := bimodK2_isCompact B.oppFD B R_tests hR
  haveI : ∀ i, IsCompactObject.{0} (bimodK1 BW.oppFD BW sL i) := bimodK1_isCompact BW.oppFD BW sL hsL
  haveI : ∀ j, IsCompactObject.{0} (bimodK2 BW.oppFD BW sR j) := bimodK2_isCompact BW.oppFD BW sR hsR
  haveI : ∀ t, IsCompactObject.{0} (bimodK3 BW.oppFD BW sL sR t) := bimodK3_isCompact BW.oppFD BW sL sR hsL hsR
  obtain ⟨eML⟩ := hML_loc
  obtain ⟨eMR⟩ := hMR_loc
  -- Resolve compact `M_L` and `M_R` to finite vertex-cell modules over `B.envelopingFD`!
  obtain ⟨CL, hCL_cell, ⟨eCL⟩⟩ := B.envelopingFD.exists_finiteVertexCell_of_compact M_L hML_c
  obtain ⟨CR, hCR_cell, ⟨eCR⟩⟩ := B.envelopingFD.exists_finiteVertexCell_of_compact M_R hMR_c
  -- Helper: `extLeftEnv B N` preserves compactness for any `Wᵉ`-cell module `N`!
  have hcompL : ∀ (N : DifferentialGradedModule.{0, 0, 0} W.envelopingFD.toDGA),
      W.envelopingFD.HasFiniteVertexCell N → IsCompactObject.{0} ((extLeftEnv B N).obj M_L) :=
    fun N hN ↦ isCompactObject_of_iso ((extLeftEnv B N).mapIso eCL).symm
      (extLeftEnv_isCompact_of_hasFiniteVertexCell B hCL_cell hN)
  have hcompR : ∀ (N : DifferentialGradedModule.{0, 0, 0} W.envelopingFD.toDGA),
      W.envelopingFD.HasFiniteVertexCell N → IsCompactObject.{0} ((extLeftEnv B N).obj M_R) :=
    fun N hN ↦ isCompactObject_of_iso ((extLeftEnv B N).mapIso eCR).symm
      (extLeftEnv_isCompact_of_hasFiniteVertexCell B hCR_cell hN)
  -- Helper: `(extLeftEnv B N).obj (QD M) ≅ (extRightEnv B M).obj (QD N)` for `Wᵉ`-cell `N`!
  let hSwapMN : (N : DifferentialGradedModule.{0, 0, 0} W.envelopingFD.toDGA) →
      W.envelopingFD.HasFiniteVertexCell N →
      ((extLeftEnv B N).obj ((toDerivedCategory' B.envelopingFD.toDGA).obj M) ≅
        (extRightEnv B M).obj ((toDerivedCategory' W.envelopingFD.toDGA).obj N)) :=
    fun N hN ↦ extLeftEnv_obj_iso B hM N ≪≫ (extRightEnv_obj_iso B M hN.leftOrthogonal_acyclic).symm
  -- Cell proofs for the Kronecker enveloping pieces!
  have hX_cell : W.envelopingFD.HasFiniteVertexCell (kroneckerX R) :=
    (FiniteDirectedDGA.HasFiniteVertexCell.vertexProj (kroneckerV01 R)).shift 2
  have hP00_cell : W.envelopingFD.HasFiniteVertexCell (kroneckerP00 R) :=
    FiniteDirectedDGA.HasFiniteVertexCell.vertexProj (kroneckerV00 R)
  have hP11_cell : W.envelopingFD.HasFiniteVertexCell (kroneckerP11 R) :=
    FiniteDirectedDGA.HasFiniteVertexCell.vertexProj (kroneckerV11 R)
  have hY_cell : W.envelopingFD.HasFiniteVertexCell (directSumObj ![kroneckerP00 R, kroneckerP11 R]) :=
    FiniteDirectedDGA.HasFiniteVertexCell.directSumFin fun s ↦ match s with | 0 => hP00_cell | 1 => hP11_cell
  have hC1_cell : W.envelopingFD.HasFiniteVertexCell (kroneckerC1 R) :=
    hX_cell.cone (kroneckerI1 R) hP00_cell
  have hC2_cell : W.envelopingFD.HasFiniteVertexCell (kroneckerC2 R) :=
    hX_cell.cone (kroneckerI2 R) hP11_cell
  -- Construct `τ` and `σ` directly from `kroneckerTauMap R` and `kroneckerSigmaMap R` so `σ.obj₂` is explicit!
  let Qw := (quasiIsomorphisms' W.envelopingFD.toDGA).Q
  let QDw := toDerivedCategory' W.envelopingFD.toDGA
  let τ := Qw.mapTriangle.obj (mappingConeTriangle (kroneckerTauMap R))
  let σ := Qw.mapTriangle.obj (mappingConeTriangle (kroneckerSigmaMap R))
  have hτ : τ ∈ distTriang (derivedCategory' W.envelopingFD.toDGA) :=
    Qw.map_distinguished _ (mappingConeTriangle_mem_distTriang (kroneckerTauMap R))
  have hσ : σ ∈ distTriang (derivedCategory' W.envelopingFD.toDGA) :=
    Qw.map_distinguished _ (mappingConeTriangle_mem_distTriang (kroneckerSigmaMap R))
  -- Biproduct iso for 2-term `directSumObj ![A, B]` in `D(Wᵉ)`!
  let hBip : (A₁ A₂ : DifferentialGradedModule.{0, 0, 0} W.envelopingFD.toDGA) →
      (QDw.obj (directSumObj ![A₁, A₂]) ≅ QDw.obj A₁ ⊞ QDw.obj A₂) := fun A₁ A₂ ↦ by
    let f : Fin 2 → DifferentialGradedModule.{0, 0, 0} W.envelopingFD.toDGA := ![A₁, A₂]
    let p0 : directSumObj f ⟶ A₁ := directSumProjS f 0
    let p1 : directSumObj f ⟶ A₂ := directSumProjS f 1
    let i0 : A₁ ⟶ directSumObj f := directSumInj f 0
    let i1 : A₂ ⟶ directSumObj f := directSumInj f 1
    have h00 : i0 ≫ p0 = 𝟙 A₁ := directSumInj_comp_projS f 0
    have h11 : i1 ≫ p1 = 𝟙 A₂ := directSumInj_comp_projS f 1
    have h01 : i0 ≫ p1 = 0 := by
      apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
      exact @DirectSum.of_eq_of_ne (Fin 2) (fun j ↦ (f j).M) _ _ 0 1 x (by decide)
    have h10 : i1 ≫ p0 = 0 := by
      apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
      exact @DirectSum.of_eq_of_ne (Fin 2) (fun j ↦ (f j).M) _ _ 1 0 x (by decide)
    have hsum : p0 ≫ i0 + p1 ≫ i1 = 𝟙 (directSumObj f) := by
      change directSumProjS f 0 ≫ directSumInj f 0 + directSumProjS f 1 ≫ directSumInj f 1 = 𝟙 (directSumObj f)
      simpa [Fin.sum_univ_two] using directSum_sum_proj_comp_injS f
    refine
      { hom := biprod.lift (QDw.map p0) (QDw.map p1)
        inv := biprod.desc (QDw.map i0) (QDw.map i1)
        hom_inv_id := by rw [biprod.lift_desc, ← QDw.map_comp, ← QDw.map_comp, ← QDw.map_add, hsum, QDw.map_id]
        inv_hom_id := by
          apply biprod.hom_ext'
          · apply biprod.hom_ext
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, ← QDw.map_comp, h00, QDw.map_id,
                Category.comp_id, biprod.inl_fst]
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, ← QDw.map_comp, h01, QDw.map_zero,
                Category.comp_id, biprod.inl_snd]
          · apply biprod.hom_ext
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, ← QDw.map_comp, h10, QDw.map_zero,
                Category.comp_id, biprod.inr_fst]
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, ← QDw.map_comp, h11, QDw.map_id,
                Category.comp_id, biprod.inr_snd] }
  let eShX : QDw.obj (kroneckerX0 R) ≅ (QDw.obj (kroneckerX R))⟦(-2 : ℤ)⟧ :=
    (shiftFunctorZero (derivedCategory' W.envelopingFD.toDGA) ℤ).symm.app (QDw.obj (kroneckerX0 R)) ≪≫
    (shiftFunctorAdd' (derivedCategory' W.envelopingFD.toDGA) (2 : ℤ) (-2 : ℤ) 0 (by omega)).app (QDw.obj (kroneckerX0 R)) ≪≫
    (CategoryTheory.shiftFunctor (derivedCategory' W.envelopingFD.toDGA) (-2 : ℤ)).mapIso
      (((Qw.commShiftIso (2 : ℤ)).symm.app ((toHomotopyCategory W.envelopingFD.toDGA).obj (kroneckerX0 R))) ≪≫
        Qw.mapIso (eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel W.envelopingFD.toDGA) ℤ (kroneckerX0 R) 2)))
  let eτ : τ.obj₁ ≅ QDw.obj (kroneckerX R) ⊞ (QDw.obj (kroneckerX R))⟦(-2 : ℤ)⟧ :=
    hBip (kroneckerX R) (kroneckerX0 R) ≪≫ biprod.mapIso (Iso.refl _) eShX
  let eσ : σ.obj₁ ≅ QDw.obj (kroneckerX R) ⊞ QDw.obj (kroneckerX R) :=
    hBip (kroneckerX R) (kroneckerX R)
  let eC : σ.obj₃ ≅ QDw.obj (kroneckerC1 R) ⊞ QDw.obj (kroneckerC2 R) :=
    QDw.mapIso (kroneckerSigmaConeIso R) ≪≫ hBip (kroneckerC1 R) (kroneckerC2 R)
  have hqTau : IsIso (QDw.map (coneToCoker (kroneckerTauMap R) (kroneckerTauProj R) (kroneckerTauProj_comp_tauMap R))) :=
    (isIso_q_map_toHomotopyCategory_map_iff W.envelopingFD.toDGA _).mpr (kroneckerTau_quasiIso R)
  let eTauDiag : τ.obj₃ ≅ QDw.obj (kroneckerDiag R) := @asIso _ _ _ _ (QDw.map _) hqTau
  -- Check the 4 local compactness hypotheses (`hN₁, hN₂, hy₁, hy₂`) via `extLeftEnv_preserves_localize`!
  have hN₁ : IsCompactObject.{0} ((IntegralARC.WindowLift.localize K₁).obj
      ((extRightEnv B M).obj (QDw.obj (kroneckerX R)))) := by
    obtain ⟨e1⟩ := extLeftEnv_preserves_localize_K1 B L_tests hL hX_cell eML
    exact IntegralARC.WindowLift.isCompactObject_localize_of_liftable K₁
      ⟨(extLeftEnv B (kroneckerX R)).obj M_L, hcompL (kroneckerX R) hX_cell,
        ⟨e1 ≪≫ (IntegralARC.WindowLift.localize K₁).mapIso (hSwapMN (kroneckerX R) hX_cell)⟩⟩
  have hN₂ : IsCompactObject.{0} ((IntegralARC.WindowLift.localize K₂).obj
      ((extRightEnv B M).obj (QDw.obj (kroneckerX R)))) := by
    obtain ⟨e2⟩ := extLeftEnv_preserves_localize_K2 B R_tests hR hX_cell eMR
    exact IntegralARC.WindowLift.isCompactObject_localize_of_liftable K₂
      ⟨(extLeftEnv B (kroneckerX R)).obj M_R, hcompR (kroneckerX R) hX_cell,
        ⟨e2 ≪≫ (IntegralARC.WindowLift.localize K₂).mapIso (hSwapMN (kroneckerX R) hX_cell)⟩⟩
  have hy₁ : IsCompactObject.{0} ((IntegralARC.WindowLift.localize K₁).obj
      ((extRightEnv B M).obj σ.obj₂)) := by
    obtain ⟨e1⟩ := extLeftEnv_preserves_localize_K1 B L_tests hL hY_cell eML
    exact IntegralARC.WindowLift.isCompactObject_localize_of_liftable K₁
      ⟨(extLeftEnv B _).obj M_L, hcompL _ hY_cell,
        ⟨e1 ≪≫ (IntegralARC.WindowLift.localize K₁).mapIso (hSwapMN _ hY_cell)⟩⟩
  have hy₂ : IsCompactObject.{0} ((IntegralARC.WindowLift.localize K₂).obj
      ((extRightEnv B M).obj σ.obj₂)) := by
    obtain ⟨e2⟩ := extLeftEnv_preserves_localize_K2 B R_tests hR hY_cell eMR
    exact IntegralARC.WindowLift.isCompactObject_localize_of_liftable K₂
      ⟨(extLeftEnv B _).obj M_R, hcompR _ hY_cell,
        ⟨e2 ≪≫ (IntegralARC.WindowLift.localize K₂).mapIso (hSwapMN _ hY_cell)⟩⟩
  -- Build the two `K₃`-localization correction isomorphisms `eU` (for `C₁`) and `eV` (for `C₂`)!
  let U := (extLeftEnv B (kroneckerC1 R)).obj M_L
  let V := (extLeftEnv B (kroneckerC2 R)).obj M_R
  have hU_c : IsCompactObject.{0} U := hcompL (kroneckerC1 R) hC1_cell
  have hV_c : IsCompactObject.{0} V := hcompR (kroneckerC2 R) hC2_cell
  obtain ⟨eU₁⟩ := extLeftEnv_preserves_localize_K1 B L_tests hL hC1_cell eML
  obtain ⟨eV₂⟩ := extLeftEnv_preserves_localize_K2 B R_tests hR hC2_cell eMR
  let eU : (IntegralARC.WindowLift.localize K₃).obj U ≅
      (IntegralARC.WindowLift.localize K₃).obj ((extRightEnv B M).obj (QDw.obj (kroneckerC1 R))) :=
    IntegralARC.WindowLift.localize₃IsoOfLeft
      (bimod_h1 BW.oppFD BW sL sR hsL hsR)
      (bimod_h2 BW.oppFD BW sL sR hsL hsR)
      (bimod_hker BW.oppFD BW sL sR hsL hsR)
      (isZero_localize_K2_extLeftEnv_C1 B R_tests hR M_L)
      (isZero_localize_K2_extLeftEnv_C1 B R_tests hR ((toDerivedCategory' B.envelopingFD.toDGA).obj M))
      eU₁ ≪≫
    (IntegralARC.WindowLift.localize K₃).mapIso (hSwapMN (kroneckerC1 R) hC1_cell)
  let eV : (IntegralARC.WindowLift.localize K₃).obj V ≅
      (IntegralARC.WindowLift.localize K₃).obj ((extRightEnv B M).obj (QDw.obj (kroneckerC2 R))) :=
    IntegralARC.WindowLift.localize₃IsoOfRight
      (bimod_h1 BW.oppFD BW sL sR hsL hsR)
      (bimod_h2 BW.oppFD BW sL sR hsL hsR)
      (bimod_hker_symm BW.oppFD BW sL sR hsL hsR)
      (isZero_localize_K1_extLeftEnv_C2 B L_tests hL M_R)
      (isZero_localize_K1_extLeftEnv_C2 B L_tests hL ((toDerivedCategory' B.envelopingFD.toDGA).obj M))
      eV₂ ≪≫
    (IntegralARC.WindowLift.localize K₃).mapIso (hSwapMN (kroneckerC2 R) hC2_cell)
  -- Generator `regularModule BWᵉ` is compact and a weak triangulated generator!
  let gen : PUnit → derivedCategory' BW.envelopingFD.toDGA :=
    fun _ ↦ (toDerivedCategory' BW.envelopingFD.toDGA).obj (regularModule BW.envelopingFD.toDGA)
  have hgen_c : ∀ j : PUnit, IsCompactObject.{0} (gen j) := fun _ ↦
    (hasFiniteVertexCell_regularModule BW.envelopingFD).isCompactObject
  have hgen_w : (ofObj gen).IsWeakTriangulatedGenerator := by
    have hEq : ofObj gen = ObjectProperty.singleton
        ((toHomotopyCategory BW.envelopingFD.toDGA ⋙ (quasiIsomorphisms' BW.envelopingFD.toDGA).Q).obj
          (regularModule BW.envelopingFD.toDGA)) := by
      ext X; constructor
      · rintro ⟨⟨⟩⟩; exact (ObjectProperty.singleton_iff _ _).mpr rfl
      · intro hX; rw [ObjectProperty.singleton_iff] at hX; subst hX; exact ⟨⟨⟩⟩
    rw [hEq]
    exact isWeakTriangulatedGenerator_q_regularModule BW.envelopingFD.toDGA
  -- Apply `exists_compact_stabilized`!
  let F_env : derivedCategory' W.envelopingFD.toDGA ⥤
      derivedCategory' (BW.oppFD.tensorFD BW).toDGA := extRightEnv B M
  letI : F_env.CommShift ℤ := extRightEnv_commShift B M
  haveI : F_env.IsTriangulated := extRightEnv_isTriangulated B M
  obtain ⟨E, hE_c, ⟨eE₁⟩, ⟨eE₂⟩⟩ :=
    IntegralARC.WindowLift.exists_compact_stabilized K₁ K₂ K₃
      (bimod_h1 BW.oppFD BW sL sR hsL hsR)
      (bimod_h2 BW.oppFD BW sL sR hsL hsR)
      (bimod_hker BW.oppFD BW sL sR hsL hsR)
      gen hgen_c hgen_w F_env τ σ hτ hσ eτ eσ (Iso.refl _) eC
      hN₁ hN₂ hy₁ hy₂ hU_c hV_c eU eV
  -- Resolve compact `E` to a finite vertex-cell module `K` over `BW.envelopingFD`!
  obtain ⟨K, hK_cell, ⟨eKE⟩⟩ := BW.envelopingFD.exists_finiteVertexCell_of_compact E hE_c
  refine ⟨K, hK_cell,
    ⟨(IntegralARC.WindowLift.localize K₁).mapIso eKE ≪≫ eE₁ ≪≫
      (IntegralARC.WindowLift.localize K₁).mapIso ((extRightEnv B M).mapIso eTauDiag)⟩,
    ⟨(IntegralARC.WindowLift.localize K₂).mapIso eKE ≪≫ eE₂ ≪≫
      (IntegralARC.WindowLift.localize K₂).mapIso ((extRightEnv B M).mapIso eTauDiag)⟩⟩

end MainTwoSidedLift

end IntegralARC.Lift
