module

public import IntegralARC.Kernel.GroundCell
public import IntegralARC.Kernel.HomTransfer
public import IntegralARC.Kernel.ExtKunneth
public import IntegralARC.Kernel.FiniteCarrier
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryDevissage
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorTriangulated
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleCohomology

/-! # Killing right tests by maps into a fixed object

If all maps from the right module of a bimodule `N` into the shifts of `Y` vanish, then all
maps from `X ⊗ᴸ N` into the shifts of `Y` vanish, for every `X` (`homOut_derivedTensor`).
For the bimodule tests of the advancing transfer this reduces its hypothesis to the right
modules of the tests (`hY_of_rightModule`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated IntegralARC.Lift
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule

variable {R : Type} [CommRing R]

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

section Devissage

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- All maps from `X` into the shifts of `Y` vanish. -/
def HomOutAll (Y X : C) : Prop := ∀ (m : ℤ) (g : X ⟶ Y⟦m⟧), g = 0

theorem homOutAll_two_out_of_three (Y : C) (Δ : Triangle C) (hΔ : Δ ∈ distTriang C) :
    (HomOutAll Y Δ.obj₁ → HomOutAll Y Δ.obj₂ → HomOutAll Y Δ.obj₃) ∧
      (HomOutAll Y Δ.obj₁ → HomOutAll Y Δ.obj₃ → HomOutAll Y Δ.obj₂) ∧
      (HomOutAll Y Δ.obj₂ → HomOutAll Y Δ.obj₃ → HomOutAll Y Δ.obj₁) := by
  refine ⟨fun h₁ h₂ m g ↦ ?_, fun h₁ h₃ m g ↦ ?_, fun h₂ h₃ m g ↦ ?_⟩
  · obtain ⟨g', hg'⟩ := Triangle.yoneda_exact₃ _ hΔ g (h₂ m _)
    rw [hg', shift_hom_eq_zero h₁ 1 m g']
    exact comp_zero
  · obtain ⟨g', hg'⟩ := Triangle.yoneda_exact₂ _ hΔ g (h₁ m _)
    rw [hg', h₃ m g']
    exact comp_zero
  · have hΔ' := inv_rot_of_distTriang _ hΔ
    obtain ⟨g', hg'⟩ := Triangle.yoneda_exact₂ _ hΔ' g (shift_hom_eq_zero h₃ (-1) m _)
    rw [hg', h₂ m g']
    exact comp_zero

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
theorem homOutAll_of_iso (Y : C) {X X' : C} (e : X ≅ X') (h : HomOutAll Y X) :
    HomOutAll Y X' := fun m g ↦ by
  have := h m (e.hom ≫ g)
  simpa only [Preadditive.IsIso.comp_left_eq_zero] using this

end Devissage

section Tensor

variable {A B : DifferentialGradedAlgebra.{0, 0} R}

/-- **Right modules control maps out of derived tensors.** -/
theorem homOut_derivedTensor (N : Bimodule A B) (Y : derivedCategory' B)
    (h : HomOutAll Y ((toDerivedCategory' B).obj N.rightModule)) (X : derivedCategory' A) :
    HomOutAll Y ((derivedTensorFunctor N).obj X) := by
  let F := derivedTensorFunctor N
  have adj := derivedTensorFunctor_adj_derivedHomFunctor N
  have : PreservesColimitsOfSize.{0, 0} F := adj.leftAdjoint_preservesColimits
  refine property_of_coproducts_of_two_out_of_three_of_shifts A (fun X ↦ HomOutAll Y (F.obj X))
    ?_ ?_ ?_ X
  · intro ι K hK m g
    have e : F.obj (∐ K) ≅ ∐ fun i ↦ F.obj (K i) := PreservesCoproduct.iso F K
    have : e.inv ≫ g = 0 := Sigma.hom_ext _ _ fun i ↦ by
      rw [comp_zero]; exact hK i m _
    simpa only [Preadditive.IsIso.comp_left_eq_zero] using this
  · intro Δ hΔ
    exact homOutAll_two_out_of_three Y _ (F.map_distinguished Δ hΔ)
  · intro k m g
    have e₁ : F.obj ((toDerivedCategory' A).obj (regularModule A)) ≅
        (toDerivedCategory' B).obj N.rightModule :=
      tensorDerivedIso N (leftOrthogonal_acyclic_toHomotopyCategory_regularModule (A := A)) ≪≫
        (toDerivedCategory' B).mapIso (tensorRegularIso N).val
    have e : F.obj (((toHomotopyCategory A ⋙ (quasiIsomorphisms' A).Q).obj
        (regularModule A))⟦k⟧) ≅ ((toDerivedCategory' B).obj N.rightModule)⟦k⟧ :=
      (F.commShiftIso k).app _ ≪≫ (CategoryTheory.shiftFunctor _ k).mapIso e₁
    have := shift_hom_eq_zero h k m (e.inv ≫ g)
    simpa only [Preadditive.IsIso.comp_left_eq_zero] using this

end Tensor

section Transfer

variable {D : DifferentialGradedAlgebra.{0, 0} R}

/-- **The advancing test hypothesis from right modules.** If each test is `Q` of a K-projective
bimodule whose right module maps to no shift of `Y`, then `Θ_Z` of the shifted tests maps to
`Y` only by zero, for every K-projective `Z`. -/
theorem hY_of_rightModule {ι : Type} (t : ι → DifferentialGradedModule.{0, 0, 0} (tensorAlgebra D D))
    (ht : ∀ i, kProj _ (t i)) (Y : derivedCategory' D)
    (h : ∀ i, HomOutAll Y ((toDerivedCategory' D).obj (bimOf (t i)).rightModule)) :
    ∀ (Z : DifferentialGradedModule.{0, 0, 0} D), kProj D Z → ∀ i (n : ℤ)
      (f : (derivedTensorFunctor (evalBimodule Z)).obj
        (((toDerivedCategory' _).obj (t i))⟦n⟧) ⟶ Y), f = 0 := by
  intro Z hZ i n f
  have h₁ := homOut_derivedTensor (bimOf (t i)) Y (h i) ((toDerivedCategory' D).obj Z)
  have h₂ := homOutAll_of_iso Y (swapIso (ht i) hZ) h₁
  let e := ((derivedTensorFunctor (evalBimodule Z)).commShiftIso n).app
    ((toDerivedCategory' _).obj (t i))
  have := shift_hom_eq_zero h₂ n 0 (e.inv ≫ f ≫ (shiftFunctorZero _ ℤ).inv.app Y)
  simpa only [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] using this

end Transfer

section Restrict

variable {G' A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}

/-- Restricting the left factor of an exterior product, read on the right factor. -/
def restrictExtIso (ψ : G'.Hom A₁) (X : DifferentialGradedModule.{0, 0, 0} A₁)
    (S : DifferentialGradedModule.{0, 0, 0} A₂) :
    restrictScalars (inclRightDGA A₁ A₂) (dgExtModule X S) ≅
      restrictScalars (inclRightDGA G' A₂) (dgExtModule (restrictScalars ψ X) S) :=
  Hom.isoOfBijective
    { toFun := LinearMap.id
      map_smul := fun z c ↦ by
        change dgExtAct X S (GradedTensorProduct.of R A₁.grading A₂.grading ((1 : A₁.A) ⊗ₜ[R] c)) z =
          dgExtAct (restrictScalars ψ X) S
            (GradedTensorProduct.of R G'.grading A₂.grading ((1 : G'.A) ⊗ₜ[R] c)) z
        induction z using TensorProduct.inductionOn with
        | add u v hu hv => rw [map_add, map_add, hu, hv]
        | tmul x y =>
          induction y using DirectSum.Decomposition.inductionOn S.grading with
          | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
          | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
          | @homogeneous q y =>
            have h₁ := dgExtAct_tmul (restrictScalars ψ X) S ⟨1, SetLike.GradedOne.one_mem⟩ c x y
            have h₂ := dgExtAct_tmul X S ⟨1, SetLike.GradedOne.one_mem⟩ c x y
            refine h₂.trans (Eq.trans ?_ h₁.symm)
            congr 2
            change MulOpposite.op 1 • x = MulOpposite.op (ψ.toAlgebraHom 1) • x
            rw [map_one]
      map_grading := fun n x hx ↦ hx
      map_d := rfl }
    Function.bijective_id

end Restrict

section Ground

variable [IsDomain R] [IsPrincipalIdealRing R] {D : DifferentialGradedAlgebra.{0, 0} R}

/-- **Maps out of `C ⊠ S` for a finite complex `C` over the base ring.** -/
theorem homOut_extG (Y : derivedCategory' D) (S : DifferentialGradedModule.{0, 0, 0} D)
    [Module.Projective R S.M] {a b : ℤ} (hSb : ∀ q, q < a ∨ b < q → S.grading q = ⊥)
    (hS : HomOutAll Y ((toDerivedCategory' D).obj S))
    (C : DifferentialGradedModule.{0, 0, 0} (groundDGA R)) [Module.Finite R C.M] {lo hi : ℤ}
    (hCb : ∀ n, n < lo ∨ hi < n → C.grading n = ⊥) :
    HomOutAll Y ((toDerivedCategory' D).obj (extG C S)) := by
  obtain ⟨K, q, hK, hq⟩ := (FiniteDirectedDGA.baseRingFD R).exists_finiteVertexCell_qiso_of_boundedFGCohomology
    C (hasBoundedFGCohomology_of_finite _ C hCb)
  have h₁ : HomOutZero Y (extG K S) := (cellClosed_homOut Y).extG hS hK
  have hq' := (isIso_q_map_toHomotopyCategory_map_iff _ q).2 hq
  have h₂ := isIso_Q_map_dgExtMap_left q hq' S a b hSb
  let φ := inclRightDGA (groundDGA R) D
  let e : UpperIdem.dQ (extG K S) ≅ UpperIdem.dQ (extG C S) :=
    (dQRestrictIso φ _).symm ≪≫ (derivedRestriction φ).mapIso (@asIso _ _ _ _ _ h₂) ≪≫
      dQRestrictIso φ _
  exact homOutAll_of_iso Y e h₁

/-- **Maps out of the right module of a free right test.** For `t = Dᵒᵖ ⊠ S`, the right module
of `t` is `Dᵒᵖ|_R ⊠ S`, so it maps to no shift of `Y` when `S` does not. -/
theorem homOut_rightModule_freeTest (Y : derivedCategory' D) (S : DifferentialGradedModule.{0, 0, 0} D)
    [Module.Projective R S.M] {a b : ℤ} (hSb : ∀ q, q < a ∨ b < q → S.grading q = ⊥)
    (hS : HomOutAll Y ((toDerivedCategory' D).obj S))
    [Module.Finite R (oppAlgebra D).A] {lo hi : ℤ}
    (hDb : ∀ n, n < lo ∨ hi < n → (oppAlgebra D).grading n = ⊥) :
    HomOutAll Y ((toDerivedCategory' D).obj
      (bimOf (dgExtModule (regularModule (oppAlgebra D)) S)).rightModule) := by
  let C : DifferentialGradedModule.{0, 0, 0} (groundDGA R) :=
    restrictScalars (baseHom (oppAlgebra D)) (regularModule (oppAlgebra D))
  have : Module.Finite R C.M := inferInstanceAs (Module.Finite R (oppAlgebra D).A)
  have h := homOut_extG Y S hSb hS C (lo := lo) (hi := hi) hDb
  exact homOutAll_of_iso Y ((toDerivedCategory' D).mapIso
    (restrictExtIso (baseHom (oppAlgebra D)) (regularModule (oppAlgebra D)) S).symm) h

end Ground

end IntegralARC.Kernel
