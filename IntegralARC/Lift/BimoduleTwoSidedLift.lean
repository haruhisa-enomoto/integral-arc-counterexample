module

public import IntegralARC.Lift.GradedDualBasis

public import IntegralARC.Lift.ExteriorProduct
public import IntegralARC.Lift.KroneckerTwoArrow
public import IntegralARC.Lift.Triangulated.TwoSidedLift
public import IntegralARC.Lift.Triangulated.LocalizeTransport
public import StacksFrontier.CategoryTheory.Triangulated.CompactGenerationAdjunction
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomBimodule
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomTensorComparison
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorHomAdjunction
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomLeftOrthogonal
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomCoproducts
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleCompact
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorPureSpan
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorUnit
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionComposite
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionShift

/-!
# Two-Sided Bimodule Lifting and Hom-Dual Isomorphism over Arbitrary Commutative Rings

This file establishes:
1. **Abstract `WindowLift` stabilized-lift helpers** (`localizeBiprodIso`,
   `isCompactObject_localize_obj`, `isCompactObject_localize_of_liftable`,
   `localize₃IsoOfLeft`, `localize₃IsoOfRight`, `exists_compact_stabilized`).
2. **Strict and derived Hom-dual isomorphism for finite vertex-cell modules** over any
   commutative ring `R`: for a finite directed DG `R`-algebra `B` and a DG `(A, B)`-bimodule `T`
   whose underlying right `B`-module satisfies `B.HasFiniteVertexCell T.rightModule`:
   - `evalHomIso_of_hasFiniteVertexCell`: strict DG isomorphism
     `N ⊗_B Hom_B(T, B) ≅ Hom_B(T, N)` for every right DG `B`-module `N`;
   - `homDualModule_free_finite` and `homDualModule_bounded`: `Hom_B(T, B)` is finite free over `R`
     with bounded degree support;
   - `derivedTensor_homDualBimodule_iso_derivedHom`: natural isomorphism of derived functors
     `- ⊗_B^L Hom_B(T, B) ≅ RHom_B(T, -) : D(B) ⥤ D(A)`.
3. **Bimodule kernel conditions (`h₁`, `h₂`, `hker`, `hker_symm`)** in `D(Bᵉ)` for left/right
   finite vertex-cell test families `K₁ = {L_i ⊠ B}`, `K₂ = {Bᵒᵖ ⊠ R_j}`, `K₃ = {L_i ⊠ R_j}`.
4. **Main two-sided compact bimodule lift over `ℤ`** (`exists_finiteVertexCell_twoSided_lift`)
   and field-fiber transport to every field `k : Type 0`.
-/

@[expose] public noncomputable section

/-! ## Section 1: Abstract `WindowLift` Stabilized-Lift Helpers -/

namespace IntegralARC.WindowLift

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ObjectProperty

universe w v u v' u'

section StabilizedHelpers

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [LocallySmall.{w} D] [HasCoproducts.{w} D]

/-- The localization functor preserves binary biproducts. -/
def localizeBiprodIso {ι : Type w} (K : ι → D) [∀ i, IsCompactObject.{w} (K i)] (X Y : D) :
    (localize K).obj (X ⊞ Y) ≅ (localize K).obj X ⊞ (localize K).obj Y :=
  have adj := Adjunction.ofIsRightAdjoint (localObjects K).ι
  have : PreservesColimitsOfSize.{0, 0} (localize K) := adj.leftAdjoint_preservesColimits
  have : PreservesBinaryBiproduct X Y (localize K) :=
    preservesBinaryBiproduct_of_preservesBinaryCoproduct _
  (localize K).mapBiprod X Y

/-- Localization sends compact objects of `D` to compact objects of `localObjects K`. -/
lemma isCompactObject_localize_obj {ι : Type w} (K : ι → D) [∀ i, IsCompactObject.{w} (K i)]
    {X : D} (hX : IsCompactObject.{w} X) :
    IsCompactObject.{w} ((localize K).obj X) := by
  have adj := Adjunction.ofIsRightAdjoint (localObjects K).ι
  have : (localize K).Additive := adj.left_adjoint_additive
  have : (localObjects K).ι.Additive := inferInstance
  have : ∀ J : Type w, PreservesColimitsOfShape (Discrete J) (localObjects K).ι :=
    fun _ ↦ inferInstance
  exact isCompactObject_map_of_adjunction adj hX

/-- Compactness in `localObjects K` is invariant under isomorphism. -/
lemma isCompactObject_localize_of_iso {ι : Type w} (K : ι → D) [∀ i, IsCompactObject.{w} (K i)]
    {X Y : D} (e : (localize K).obj X ≅ (localize K).obj Y)
    (hX : IsCompactObject.{w} ((localize K).obj X)) :
    IsCompactObject.{w} ((localize K).obj Y) :=
  isCompactObject_of_iso e.symm hX

/-- An object whose `K`-localization is isomorphic to that of a compact object has compact
`K`-localization. -/
lemma isCompactObject_localize_of_liftable {ι : Type w} (K : ι → D)
    [∀ i, IsCompactObject.{w} (K i)] {X : D}
    (h : ∃ W : D, IsCompactObject.{w} W ∧ Nonempty ((localize K).obj W ≅ (localize K).obj X)) :
    IsCompactObject.{w} ((localize K).obj X) := by
  obtain ⟨W, hW, ⟨e⟩⟩ := h
  exact isCompactObject_localize_of_iso K e (isCompactObject_localize_obj K hW)

/-- If `Z` is killed by `localize K₂`, then under `h₁`, `h₂`, `hker`, its `K₃`-localization
agrees in `D` with its `K₁`-localization. -/
def localize₃ObjIsoLocalize₁Obj {ι₁ ι₂ ι₃ : Type w}
    {K₁ : ι₁ → D} {K₂ : ι₂ → D} {K₃ : ι₃ → D}
    [∀ i, IsCompactObject.{w} (K₁ i)] [∀ i, IsCompactObject.{w} (K₂ i)]
    [∀ i, IsCompactObject.{w} (K₃ i)]
    (h₁ : ∀ Y, localObjects K₁ Y → localObjects K₃ Y)
    (h₂ : ∀ Y, localObjects K₂ Y → localObjects K₃ Y)
    (hker : ∀ N, localObjects K₃ N → IsZero ((localize K₂).obj N) → localObjects K₁ N)
    (Z : D) (hZ₂ : IsZero ((localize K₂).obj Z)) :
    ((localize K₃).obj Z).obj ≅ ((localize K₁).obj Z).obj := by
  let h3 : (localize K₃).obj Z ≅ (localize K₃).obj ((localize K₃).obj Z).obj :=
    (localObjects K₃).fullyFaithfulι.preimageIso
      (localizeLocalIso K₃ ((localize K₃).obj Z).property).symm
  have hZ₂' : IsZero ((localize K₂).obj ((localize K₃).obj Z).obj) :=
    (localizeIsoOfLe h₂ h3).isZero_iff.mp hZ₂
  have hZ₁ : localObjects K₁ ((localize K₃).obj Z).obj :=
    hker _ ((localize K₃).obj Z).property hZ₂'
  exact (localizeLocalIso K₁ hZ₁).symm ≪≫ (localObjects K₁).ι.mapIso (localizeIsoOfLe h₁ h3).symm

/-- When both `X` and `Y` are killed by `localize K₂`, an isomorphism of their `K₁`-localizations
already induces an isomorphism of their `K₃`-localizations. -/
def localize₃IsoOfLeft {ι₁ ι₂ ι₃ : Type w}
    {K₁ : ι₁ → D} {K₂ : ι₂ → D} {K₃ : ι₃ → D}
    [∀ i, IsCompactObject.{w} (K₁ i)] [∀ i, IsCompactObject.{w} (K₂ i)]
    [∀ i, IsCompactObject.{w} (K₃ i)]
    (h₁ : ∀ Y, localObjects K₁ Y → localObjects K₃ Y)
    (h₂ : ∀ Y, localObjects K₂ Y → localObjects K₃ Y)
    (hker : ∀ N, localObjects K₃ N → IsZero ((localize K₂).obj N) → localObjects K₁ N)
    {X Y : D} (hX₂ : IsZero ((localize K₂).obj X)) (hY₂ : IsZero ((localize K₂).obj Y))
    (e₁ : (localize K₁).obj X ≅ (localize K₁).obj Y) :
    (localize K₃).obj X ≅ (localize K₃).obj Y :=
  (localObjects K₃).fullyFaithfulι.preimageIso
    (localize₃ObjIsoLocalize₁Obj h₁ h₂ hker X hX₂ ≪≫
      (localObjects K₁).ι.mapIso e₁ ≪≫
      (localize₃ObjIsoLocalize₁Obj h₁ h₂ hker Y hY₂).symm)

/-- Symmetric counterpart of `localize₃IsoOfLeft`: when `X` and `Y` are killed by `localize K₁`,
an isomorphism of their `K₂`-localizations induces an isomorphism of their `K₃`-localizations. -/
def localize₃IsoOfRight {ι₁ ι₂ ι₃ : Type w}
    {K₁ : ι₁ → D} {K₂ : ι₂ → D} {K₃ : ι₃ → D}
    [∀ i, IsCompactObject.{w} (K₁ i)] [∀ i, IsCompactObject.{w} (K₂ i)]
    [∀ i, IsCompactObject.{w} (K₃ i)]
    (h₁ : ∀ Y, localObjects K₁ Y → localObjects K₃ Y)
    (h₂ : ∀ Y, localObjects K₂ Y → localObjects K₃ Y)
    (hker_symm : ∀ N, localObjects K₃ N → IsZero ((localize K₁).obj N) → localObjects K₂ N)
    {X Y : D} (hX₁ : IsZero ((localize K₁).obj X)) (hY₁ : IsZero ((localize K₁).obj Y))
    (e₂ : (localize K₂).obj X ≅ (localize K₂).obj Y) :
    (localize K₃).obj X ≅ (localize K₃).obj Y :=
  localize₃IsoOfLeft h₂ h₁ hker_symm hX₁ hY₁ e₂

variable {𝒜 : Type u'} [Category.{v'} 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜] [HasShift 𝒜 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒜 n).Additive] [Pretriangulated 𝒜] [HasBinaryBiproducts 𝒜]

/-- **The stabilized two-sided compact lift.** Transports two triangles `τ, σ` along an exact
functor `Ψ : 𝒜 ⥤ D` and applies `exists_compact_two_sided`. -/
theorem exists_compact_stabilized {ι₁ ι₂ ι₃ : Type w} (K₁ : ι₁ → D) (K₂ : ι₂ → D) (K₃ : ι₃ → D)
    [∀ i, IsCompactObject.{w} (K₁ i)] [∀ i, IsCompactObject.{w} (K₂ i)]
    [∀ i, IsCompactObject.{w} (K₃ i)]
    (h₁ : ∀ Y, localObjects K₁ Y → localObjects K₃ Y)
    (h₂ : ∀ Y, localObjects K₂ Y → localObjects K₃ Y)
    (hker : ∀ N, localObjects K₃ N → IsZero ((localize K₂).obj N) → localObjects K₁ N)
    {κ : Type w} [Nonempty κ] (gen : κ → D) (hc : ∀ j, IsCompactObject.{w} (gen j))
    (hg : (ofObj gen).IsWeakTriangulatedGenerator)
    (Ψ : 𝒜 ⥤ D) [Ψ.CommShift ℤ] [Ψ.IsTriangulated]
    (τ σ : Triangle 𝒜) (hτ : τ ∈ distTriang 𝒜) (hσ : σ ∈ distTriang 𝒜) {N C₁ C₂ : 𝒜}
    (eτ : τ.obj₁ ≅ N ⊞ N⟦(-2 : ℤ)⟧) (eσ : σ.obj₁ ≅ N ⊞ N) (e : τ.obj₂ ≅ σ.obj₂)
    (eC : σ.obj₃ ≅ C₁ ⊞ C₂)
    (hN₁ : IsCompactObject.{w} ((localize K₁).obj (Ψ.obj N)))
    (hN₂ : IsCompactObject.{w} ((localize K₂).obj (Ψ.obj N)))
    (hy₁ : IsCompactObject.{w} ((localize K₁).obj (Ψ.obj σ.obj₂)))
    (hy₂ : IsCompactObject.{w} ((localize K₂).obj (Ψ.obj σ.obj₂)))
    {U V : D} (hu : IsCompactObject.{w} U) (hv : IsCompactObject.{w} V)
    (eU : (localize K₃).obj U ≅ (localize K₃).obj (Ψ.obj C₁))
    (eV : (localize K₃).obj V ≅ (localize K₃).obj (Ψ.obj C₂)) :
    ∃ W : D, IsCompactObject.{w} W ∧
      Nonempty ((localize K₁).obj W ≅ (localize K₁).obj (Ψ.obj τ.obj₃)) ∧
      Nonempty ((localize K₂).obj W ≅ (localize K₂).obj (Ψ.obj τ.obj₃)) := by
  have : PreservesBinaryBiproducts Ψ := preservesBinaryBiproducts_of_preservesBinaryCoproducts Ψ
  let T := Ψ.mapTriangle.obj τ
  let S := Ψ.mapTriangle.obj σ
  let et : T.obj₁ ≅ Ψ.obj N ⊞ (Ψ.obj N)⟦(-2 : ℤ)⟧ :=
    Ψ.mapIso eτ ≪≫ Ψ.mapBiprod _ _ ≪≫ biprod.mapIso (Iso.refl _) ((Ψ.commShiftIso (-2 : ℤ)).app N)
  let es : S.obj₁ ≅ Ψ.obj N ⊞ Ψ.obj N := Ψ.mapIso eσ ≪≫ Ψ.mapBiprod _ _
  let corr : (localize K₃).obj U ⊞ (localize K₃).obj V ≅ (localize K₃).obj S.obj₃ :=
    biprod.mapIso eU eV ≪≫ (localizeBiprodIso K₃ _ _).symm ≪≫
      (localize K₃).mapIso (Ψ.mapBiprod _ _).symm ≪≫ (localize K₃).mapIso (Ψ.mapIso eC.symm)
  exact exists_compact_two_sided K₁ K₂ K₃ h₁ h₂ hker gen hc hg T S
    (Ψ.map_distinguished _ hτ) (Ψ.map_distinguished _ hσ) hN₁ hN₂ et es (Ψ.mapIso e) hy₁ hy₂ hu hv
    corr

end StabilizedHelpers

end IntegralARC.WindowLift

/-! ## Section 2: Strict and Derived Hom-Dual Isomorphism for `HasFiniteVertexCell` -/

namespace IntegralARC.Lift

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open scoped TensorProduct DirectSum GradedTensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

universe u v w

local instance (priority := high) dgModModuleHigh₂ {R : Type u} [CommRing R]
    {A : DifferentialGradedAlgebra.{u, v} R} (M : DifferentialGradedModule.{u, v, w} A) :
    Module R M.M := M.module

local instance (priority := high) dgaModuleHigh₂ {R : Type u} [CommRing R]
    (A : DifferentialGradedAlgebra.{u, v} R) :
    Module R A.A := A.isAlg.toModule

section HomDualIso

variable {R : Type 0} [CommRing R]

/-- Explicit finite dual-basis data for a DG `(A, B)`-bimodule `T` whose underlying right
`B`-module satisfies `B.HasFiniteVertexCell T.rightModule`. -/
structure FiniteVertexDualBasis {A : DifferentialGradedAlgebra.{0, 0} R}
    (B : FiniteDirectedDGA R) (T : Bimodule A B.toDGA) where
  m : ℕ
  v : Fin m → Fin B.numVertices
  sh : Fin m → ℤ
  δ : Fin m → T.rightModule.M
  δ_mem : ∀ s, δ s ∈ T.rightModule.grading (-sh s)
  δ_idem : ∀ s, rightMulLin T.rightModule (B.idem (v s)) (δ s) = δ s
  φ : ∀ s, HomogeneousMap B.toDGA T.rightModule (regularModule B.toDGA) (sh s)
  φ_δ : ∀ s r, (φ s).val (δ r) = if s = r then B.idem (v s) else 0
  recon : ∀ t : T.rightModule.M,
    t = ∑ s : Fin m, rightMulLin T.rightModule ((φ s).val t) (δ s)

lemma mkFiniteVertexDualBasis {A : DifferentialGradedAlgebra.{0, 0} R}
    (B : FiniteDirectedDGA R) (T : Bimodule A B.toDGA)
    (hT : B.HasFiniteVertexCell T.rightModule) :
    Nonempty (FiniteVertexDualBasis B T) := by
  let _ := T.rightModule.rmodule
  obtain ⟨m, v, sh, e, hdeg⟩ := hT.gradedBasis
  let _ : ∀ k : Fin m, Module (MulOpposite B.toDGA.A) (B.vertexProj (v k)).M :=
    fun k ↦ (B.vertexProj (v k)).rmodule
  let idemVec (s : Fin m) : (k : Fin m) → (B.vertexProj (v k)).M :=
    Pi.single (M := fun k : Fin m ↦ (B.vertexProj (v k)).M) s ⟨B.idem (v s), by simp [B.idem_self]⟩
  have hidemVec_same : ∀ s : Fin m, idemVec s s = ⟨B.idem (v s), by simp [B.idem_self]⟩ := fun s ↦
    Pi.single_eq_same (M := fun k : Fin m ↦ (B.vertexProj (v k)).M) s _
  have hidemVec_ne : ∀ {s k : Fin m}, k ≠ s → idemVec s k = 0 := fun hks ↦
    Pi.single_eq_of_ne (M := fun k : Fin m ↦ (B.vertexProj (v k)).M) hks _
  let δ (s : Fin m) : T.rightModule.M := e.symm (idemVec s)
  have hδ_mem : ∀ s, δ s ∈ T.rightModule.grading (-sh s) := fun s ↦ by
    rw [hdeg (-sh s) (δ s)]
    intro k
    change (e (e.symm (idemVec s)) k).1 ∈ B.toDGA.grading (-sh s + sh k)
    rw [e.apply_symm_apply]
    by_cases hks : k = s
    · subst hks
      rw [hidemVec_same k, neg_add_cancel]
      exact B.idem_deg0 (v k)
    · rw [hidemVec_ne hks]
      exact zero_mem _
  have hδ_idem : ∀ s, rightMulLin T.rightModule (B.idem (v s)) (δ s) = δ s := fun s ↦ by
    apply e.injective
    change e (MulOpposite.op (B.idem (v s)) • e.symm (idemVec s)) = e (e.symm (idemVec s))
    rw [e.map_smul, e.apply_symm_apply]
    funext k
    change MulOpposite.op (B.idem (v s)) • idemVec s k = idemVec s k
    by_cases hks : k = s
    · subst hks
      rw [hidemVec_same k]
      apply Subtype.ext
      exact B.idem_self (v k)
    · rw [hidemVec_ne hks, smul_zero]
  let φ (s : Fin m) : HomogeneousMap B.toDGA T.rightModule (regularModule B.toDGA) (sh s) :=
    ⟨{ toFun := fun t ↦ (e t s).1
       map_add' := fun x y ↦ by rw [map_add]; rfl
       map_smul' := fun r x ↦ by
         have h1 : r • x = MulOpposite.op (algebraMap R B.toDGA.A r) • x := by
           rw [Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, MulOpposite.op_one,
             T.rightModule.isScalarTower.smul_assoc, one_smul]
         change (e (r • x) s).1 = r • (e x s).1
         rw [h1, e.map_smul]
         change (e x s).1 * algebraMap R B.toDGA.A r = r • (e x s).1
         rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] },
     fun i t ht ↦ (hdeg i t).mp ht s,
     fun b t ↦ by
       change (e (MulOpposite.op b • t) s).1 = (e t s).1 * b
       rw [e.map_smul]; rfl⟩
  have hφ_δ : ∀ s r, (φ s).val (δ r) = if s = r then B.idem (v s) else 0 := fun s r ↦ by
    change (e (e.symm (idemVec r)) s).1 = _
    rw [e.apply_symm_apply]
    by_cases hsr : s = r
    · subst hsr; rw [hidemVec_same s]; simp
    · rw [hidemVec_ne hsr]; simp [hsr]; rfl
  have hrecon : ∀ t : T.rightModule.M,
      t = ∑ s : Fin m, rightMulLin T.rightModule ((φ s).val t) (δ s) := fun t ↦ by
    apply e.injective
    rw [map_sum]
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · change e t k = e (MulOpposite.op ((e t k).1) • e.symm (idemVec k)) k
      rw [e.map_smul, e.apply_symm_apply]
      change e t k = MulOpposite.op ((e t k).1) • idemVec k k
      rw [hidemVec_same k]
      apply Subtype.ext
      exact (e t k).2.symm
    · intro s _ hsk
      change e (MulOpposite.op ((e t s).1) • e.symm (idemVec s)) k = 0
      rw [e.map_smul, e.apply_symm_apply]
      change MulOpposite.op ((e t s).1) • idemVec s k = 0
      rw [hidemVec_ne (Ne.symm hsk), smul_zero]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  exact ⟨⟨m, v, sh, δ, hδ_mem, hδ_idem, φ, hφ_δ, hrecon⟩⟩

/-- Forget the vertex labels, retaining the reconstruction formula. -/
def FiniteVertexDualBasis.graded {A : DifferentialGradedAlgebra.{0, 0} R}
    {B : FiniteDirectedDGA R} {T : Bimodule A B.toDGA} (db : FiniteVertexDualBasis B T) :
    GradedDualBasis T := ⟨db.m, db.sh, db.δ, db.δ_mem, db.φ, db.recon⟩

/-- Every homogeneous element `f ∈ Hom_B(T, B)^p` expands along the finite dual basis `φ_s`. -/
lemma homDual_expand_of_dualBasis {A : DifferentialGradedAlgebra.{0, 0} R}
    {B : FiniteDirectedDGA R} {T : Bimodule A B.toDGA}
    (db : FiniteVertexDualBasis B T) {p : ℤ} (f : (homDualModule T).grading p) :
    (f : (homDualModule T).M) =
      ∑ s : Fin db.m,
        (homDualSmul T
          (⟨((homDualPresentation T).homogeneousEquiv p f).val (db.δ s),
            by simpa only [add_comm (-db.sh s) p] using
              ((homDualPresentation T).homogeneousEquiv p f).property.1 (-db.sh s) (db.δ s)
                (db.δ_mem s)⟩ : B.toDGA.grading (p + (-db.sh s)))
          (((homDualPresentation T).homogeneousEquiv (db.sh s)).symm (db.φ s)) :
          (homDualModule T).M) := by
  exact db.graded.expand f

/-- **Strict Hom-dual isomorphism**: for `B : FiniteDirectedDGA R` and `T : Bimodule A B.toDGA`
with `B.HasFiniteVertexCell T.rightModule`, the canonical evaluation map
`evalHom T N : N ⊗_B Hom_B(T, B) ⟶ Hom_B(T, N)` is a strict isomorphism of right DG `A`-modules
for every `N : DifferentialGradedModule B.toDGA`. -/
@[no_expose] def evalHomIso_of_hasFiniteVertexCell {A : DifferentialGradedAlgebra.{0, 0} R}
    (B : FiniteDirectedDGA R) (T : Bimodule A B.toDGA)
    (hT : B.HasFiniteVertexCell T.rightModule)
    (N : DifferentialGradedModule.{0, 0, 0} B.toDGA) :
    tensorObj (homDualBimodule T) N ≅ (homPresentation T N).module := by
  exact (mkFiniteVertexDualBasis B T hT).some.graded.evalIso N

lemma evalHomIso_of_hasFiniteVertexCell_hom {A : DifferentialGradedAlgebra.{0, 0} R}
    (B : FiniteDirectedDGA R) (T : Bimodule A B.toDGA)
    (hT : B.HasFiniteVertexCell T.rightModule) (N : DifferentialGradedModule B.toDGA) :
    (evalHomIso_of_hasFiniteVertexCell B T hT N).hom = (evalModuleNatTrans T).app N := by
  exact (mkFiniteVertexDualBasis B T hT).some.graded.evalIso_hom N

/-- **Derived Hom-dual isomorphism**: for `B : FiniteDirectedDGA R` and `T : Bimodule A B.toDGA`
with `B.HasFiniteVertexCell T.rightModule`, we have a natural isomorphism of functors
`- ⊗_B^L Hom_B(T, B) ≅ RHom_B(T, -) : D(B) ⥤ D(A)`. -/
def derivedTensor_homDualBimodule_iso_derivedHom {A : DifferentialGradedAlgebra.{0, 0} R}
    (B : FiniteDirectedDGA R) (T : Bimodule A B.toDGA)
    (hT : B.HasFiniteVertexCell T.rightModule) :
    derivedTensorFunctor (homDualBimodule T) ≅
      (derivedHomData A B.toDGA T.rightModule T.leftAction).functor := by
  exact (mkFiniteVertexDualBasis B T hT).some.graded.derivedIso hT.leftOrthogonal_acyclic

/-- `homDualModule T` is finitely generated and free over `R` whenever `B.HasFiniteVertexCell T.rightModule`. -/
theorem homDualModule_free_finite {A : DifferentialGradedAlgebra.{0, 0} R}
    (B : FiniteDirectedDGA R) (T : Bimodule A B.toDGA)
    (hT : B.HasFiniteVertexCell T.rightModule) :
    Module.Free R (homDualModule T).M ∧ Module.Finite R (homDualModule T).M := by
  obtain ⟨db⟩ := mkFiniteVertexDualBasis B T hT
  -- Left vertex projective submodules `B e_i := {a : B.A | a * e_i = a}`.
  let Lsub (i : Fin B.numVertices) : Submodule R B.toDGA.A :=
    { carrier := {a | a * B.idem i = a}
      add_mem' := fun ha hb ↦ by show ( _ + _ ) * _ = _; rw [add_mul, ha, hb]
      zero_mem' := by show 0 * _ = 0; rw [zero_mul]
      smul_mem' := fun r a ha ↦ by show (r • a) * _ = _; rw [smul_mul_assoc, ha] }
  let φmod (s : Fin db.m) : (homDualModule T).grading (db.sh s) :=
    ((homDualPresentation T).homogeneousEquiv (db.sh s)).symm (db.φ s)
  -- `R`-linear equivalence `(homDualModule T).M ≃ₗ[R] (s : Fin db.m) → Lsub (db.v s)`
  let toCoordPiece (p : ℤ) :
      (homDualModule T).grading p →ₗ[R] ((s : Fin db.m) → Lsub (db.v s)) :=
    { toFun := fun f s ↦
        ⟨((homDualPresentation T).homogeneousEquiv p f).val (db.δ s), by
          show ((homDualPresentation T).homogeneousEquiv p f).val (db.δ s) * B.idem (db.v s) = _
          have h := ((homDualPresentation T).homogeneousEquiv p f).property.2 (B.idem (db.v s)) (db.δ s)
          change ((homDualPresentation T).homogeneousEquiv p f).val
            (rightMulLin T.rightModule (B.idem (db.v s)) (db.δ s)) = _ at h
          rw [db.δ_idem s] at h
          exact h.symm⟩
      map_add' := fun f₁ f₂ ↦ funext fun s ↦ Subtype.ext (congrArg
        (fun z : HomogeneousMap B.toDGA T.rightModule (regularModule B.toDGA) p ↦ z.val (db.δ s))
        (((homDualPresentation T).homogeneousEquiv p).map_add f₁ f₂))
      map_smul' := fun r f ↦ funext fun s ↦ Subtype.ext (congrArg
        (fun z : HomogeneousMap B.toDGA T.rightModule (regularModule B.toDGA) p ↦ z.val (db.δ s))
        (((homDualPresentation T).homogeneousEquiv p).map_smul r f)) }
  let toCoord : (homDualModule T).M →ₗ[R] ((s : Fin db.m) → Lsub (db.v s)) :=
    (DirectSum.toModule R ℤ _ toCoordPiece).comp
      (DirectSum.decomposeLinearEquiv (homDualModule T).grading).toLinearMap
  have htoCoord_hom : ∀ (p : ℤ) (f : (homDualModule T).grading p) (s : Fin db.m),
      (toCoord f.1 s).1 = ((homDualPresentation T).homogeneousEquiv p f).val (db.δ s) := fun p f s ↦ by
    change ((DirectSum.toModule R ℤ _ toCoordPiece)
      ((DirectSum.decomposeLinearEquiv (homDualModule T).grading) f.1) s).1 = _
    rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]; rfl
  let fromCoord : ((s : Fin db.m) → Lsub (db.v s)) →ₗ[R] (homDualModule T).M :=
    { toFun := fun α ↦ ∑ s : Fin db.m,
        leftActionTotal B.toDGA A (homDualModule T) (homDualLeftAction T) (α s).1 (φmod s).1
      map_add' := fun α β ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        change leftActionTotal B.toDGA A (homDualModule T) (homDualLeftAction T) ((α s).1 + (β s).1) _ = _
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun r α ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        change leftActionTotal B.toDGA A (homDualModule T) (homDualLeftAction T) (r • (α s).1) _ = _
        rw [map_smul, LinearMap.smul_apply] }
  have hleft_inv : ∀ z : (homDualModule T).M, fromCoord (toCoord z) = z := by
    intro z
    induction z using DirectSum.Decomposition.inductionOn (homDualModule T).grading with
    | zero => rw [map_zero, map_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | @homogeneous p f =>
      change ∑ s : Fin db.m,
          leftActionTotal B.toDGA A (homDualModule T) (homDualLeftAction T) (toCoord f.1 s).1 (φmod s).1 = f.1
      conv_rhs => rw [homDual_expand_of_dualBasis db f]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [htoCoord_hom p f s]
      let bs : B.toDGA.grading (p + (-db.sh s)) :=
        ⟨((homDualPresentation T).homogeneousEquiv p f).val (db.δ s),
          by simpa only [add_comm (-db.sh s) p] using
            ((homDualPresentation T).homogeneousEquiv p f).property.1 (-db.sh s) (db.δ s)
              (db.δ_mem s)⟩
      exact (leftAction_val B.toDGA A (homDualBimodule T) (p + -db.sh s) (db.sh s) bs (φmod s)).symm
  have hright_inv : ∀ α : (s : Fin db.m) → Lsub (db.v s), toCoord (fromCoord α) = α := by
    intro α
    funext r
    apply Subtype.ext
    change (toCoord (∑ s : Fin db.m,
      leftActionTotal B.toDGA A (homDualModule T) (homDualLeftAction T) (α s).1 (φmod s).1) r).1 = (α r).1
    rw [map_sum, Finset.sum_apply, Submodule.coe_sum]
    have hterm : ∀ s : Fin db.m, ∀ a : B.toDGA.A,
        (toCoord (leftActionTotal B.toDGA A (homDualModule T) (homDualLeftAction T) a (φmod s).1) r).1 =
          a * (db.φ s).val (db.δ r) := fun s a ↦ by
      induction a using DirectSum.Decomposition.inductionOn B.toDGA.grading with
      | zero => simp
      | add a₁ a₂ h₁ h₂ =>
        simp only [map_add, LinearMap.add_apply, add_mul]
        change (toCoord _ r).1 + (toCoord _ r).1 = _
        rw [h₁, h₂]
      | @homogeneous q a =>
        have hlv : (homDualSmul T a (φmod s) : (homDualModule T).M) =
            leftActionTotal B.toDGA A (homDualModule T) (homDualLeftAction T) a.1 (φmod s).1 :=
          leftAction_val B.toDGA A (homDualBimodule T) q (db.sh s) a (φmod s)
        rw [← hlv, htoCoord_hom (db.sh s + q) (homDualSmul T a (φmod s)) r]
        have hact := homDualBimodule_action_apply T q (db.sh s) (-db.sh r) a (φmod s) ⟨db.δ r, db.δ_mem r⟩
        refine hact.trans ?_
        congr 1
        exact congrArg (fun g : HomogeneousMap B.toDGA T.rightModule (regularModule B.toDGA) (db.sh s) ↦
          g.val (db.δ r)) (((homDualPresentation T).homogeneousEquiv (db.sh s)).apply_symm_apply (db.φ s))
    simp_rw [hterm, db.φ_δ]
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte]; exact (α r).2
    · intro s _ hsr; simp [hsr]
    · intro hnot; exact absurd (Finset.mem_univ r) hnot
  let eqv : (homDualModule T).M ≃ₗ[R] ((s : Fin db.m) → Lsub (db.v s)) :=
    LinearEquiv.ofLinearMap toCoord fromCoord (LinearMap.ext hright_inv) (LinearMap.ext hleft_inv)
  -- Each `Lsub i` has a finite `R`-basis indexed by `{β : Fin B.dim // B.basisTgt β = i}`.
  have hLsub_basis : ∀ i : Fin B.numVertices,
      Nonempty (Module.Basis {β : Fin B.dim // B.basisTgt β = i} R (Lsub i)) := fun i ↦ by
    let idx := {β : Fin B.dim // B.basisTgt β = i}
    let toF : Lsub i →ₗ[R] (idx → R) :=
      { toFun := fun a β ↦ B.basis.repr a.1 β.1
        map_add' := fun a b ↦ funext fun β ↦ by simp
        map_smul' := fun r a ↦ funext fun β ↦ by simp }
    let fromF : (idx → R) →ₗ[R] Lsub i :=
      { toFun := fun c ↦
          ⟨∑ β : idx, c β • B.basis β.1, by
            show (∑ β : idx, c β • B.basis β.1) * B.idem i = _
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [smul_mul_assoc]
            congr 1
            rcases β with ⟨β0, hβ0⟩
            have hbi := B.basis_idem β0
            have hbi' : B.idem (B.basisSrc β0) * B.basis β0 * B.idem i = B.basis β0 := by
              rw [← hβ0]; exact hbi
            calc B.basis β0 * B.idem i
                = (B.idem (B.basisSrc β0) * B.basis β0 * B.idem i) * B.idem i := by rw [hbi']
              _ = B.idem (B.basisSrc β0) * B.basis β0 * (B.idem i * B.idem i) := by rw [mul_assoc]
              _ = B.basis β0 := by rw [B.idem_self i, hbi']⟩
        map_add' := fun c₁ c₂ ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
        map_smul' := fun r c ↦ Subtype.ext (by simp [Finset.smul_sum, smul_smul]) }
    have hl : ∀ a : Lsub i, fromF (toF a) = a := fun a ↦ by
      apply Subtype.ext
      have hrepr : a.1 = ∑ β : Fin B.dim, B.basis.repr a.1 β • B.basis β :=
        (B.basis.sum_repr a.1).symm
      have hmul : a.1 = ∑ β : Fin B.dim, B.basis.repr a.1 β • (B.basis β * B.idem i) := by
        calc a.1 = a.1 * B.idem i := a.2.symm
          _ = (∑ β : Fin B.dim, B.basis.repr a.1 β • B.basis β) * B.idem i := by rw [← hrepr]
          _ = ∑ β : Fin B.dim, B.basis.repr a.1 β • (B.basis β * B.idem i) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun β _ ↦ smul_mul_assoc _ _ _
      have hkill : ∀ β : Fin B.dim, B.basis β * B.idem i = if B.basisTgt β = i then B.basis β else 0 := fun β ↦ by
        have hbi := B.basis_idem β
        calc B.basis β * B.idem i
            = (B.idem (B.basisSrc β) * B.basis β * B.idem (B.basisTgt β)) * B.idem i := by rw [hbi]
          _ = B.idem (B.basisSrc β) * B.basis β * (B.idem (B.basisTgt β) * B.idem i) := by simp [mul_assoc]
          _ = if B.basisTgt β = i then B.basis β else 0 := by
                rw [B.idem_mul]
                split_ifs with h
                · exact hbi
                · simp
      change ∑ β : idx, B.basis.repr a.1 β.1 • B.basis β.1 = a.1
      conv_rhs => rw [hmul]
      simp_rw [hkill]
      rw [← Finset.sum_subtype (Finset.univ.filter (fun β : Fin B.dim ↦ B.basisTgt β = i))
        (by intro β; simp) (fun β ↦ B.basis.repr a.1 β • B.basis β), Finset.sum_filter]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      split_ifs <;> simp
    have hr : ∀ c : idx → R, toF (fromF c) = c := fun c ↦ by
      funext β
      change B.basis.repr (∑ γ : idx, c γ • B.basis γ.1) β.1 = c β
      rw [map_sum]
      have hfs : (∑ γ : idx, B.basis.repr (c γ • B.basis γ.1)) β.1 =
          ∑ γ : idx, B.basis.repr (c γ • B.basis γ.1) β.1 := by
        have haux : ∀ s : Finset idx,
            (∑ γ ∈ s, B.basis.repr (c γ • B.basis γ.1)) β.1 =
            ∑ γ ∈ s, B.basis.repr (c γ • B.basis γ.1) β.1 := fun s ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        exact haux Finset.univ
      rw [hfs, Finset.sum_eq_single β]
      · simp [Module.Basis.repr_self]
      · intro γ _ hγβ
        have hne : γ.1 ≠ β.1 := fun h ↦ hγβ (Subtype.ext h)
        rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ β) hnot
    let eL : Lsub i ≃ₗ[R] (idx → R) :=
      LinearEquiv.ofLinearMap toF fromF (LinearMap.ext hr) (LinearMap.ext hl)
    exact ⟨Module.Basis.ofEquivFun eL⟩
  haveI : ∀ s : Fin db.m, Module.Free R (Lsub (db.v s)) := fun s ↦
    Module.Free.of_basis (hLsub_basis (db.v s)).some
  haveI : ∀ s : Fin db.m, Module.Finite R (Lsub (db.v s)) := fun s ↦
    Module.Finite.of_basis (hLsub_basis (db.v s)).some
  exact ⟨Module.Free.of_equiv eqv.symm, Module.Finite.equiv eqv.symm⟩

/-- `homDualModule T` has bounded degree support whenever `B.HasFiniteVertexCell T.rightModule`. -/
theorem homDualModule_bounded {A : DifferentialGradedAlgebra.{0, 0} R}
    (B : FiniteDirectedDGA R) (T : Bimodule A B.toDGA)
    (hT : B.HasFiniteVertexCell T.rightModule) :
    ∃ lo hi : ℤ, ∀ n : ℤ, (n < lo ∨ hi < n) → (homDualModule T).grading n = ⊥ := by
  obtain ⟨db⟩ := mkFiniteVertexDualBasis B T hT
  have finset_int_bounds : ∀ s : Finset ℤ, ∃ lo hi : ℤ, ∀ x ∈ s, lo ≤ x ∧ x ≤ hi := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, 0, fun _ h ↦ by simp at h⟩
    | cons a s' ha ih =>
      obtain ⟨lo, hi, h⟩ := ih
      refine ⟨min a lo, max a hi, fun x hx ↦ ?_⟩
      rcases Finset.mem_cons.mp hx with rfl | hx'
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
      · exact ⟨(min_le_right _ _).trans (h x hx').1, (h x hx').2.trans (le_max_right _ _)⟩
  obtain ⟨bLo, bHi, hbRange⟩ := finset_int_bounds (Finset.univ.image B.basisDeg)
  have hbBd : ∀ k : ℤ, (k < bLo ∨ bHi < k) → B.toDGA.grading k = ⊥ := fun k hk ↦ by
    rw [Submodule.eq_bot_iff]
    intro a ha
    have hrepr : a = ∑ β : Fin B.dim, B.basis.repr a β • B.basis β := (B.basis.sum_repr a).symm
    have ha_self : (DirectSum.decomposeLinearEquiv B.toDGA.grading a k : B.toDGA.A) = a := by
      change (DirectSum.decomposeLinearEquiv B.toDGA.grading (⟨a, ha⟩ : B.toDGA.grading k).1 k : B.toDGA.A) = a
      rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.lof_eq_of, DirectSum.of_eq_same]
    rw [← ha_self, hrepr, map_sum, DirectSum.sum_apply, Submodule.coe_sum]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    have hmem : B.basis.repr a β • B.basis β ∈ B.toDGA.grading (B.basisDeg β) :=
      Submodule.smul_mem _ _ (B.basis_mem β)
    have hbd := hbRange (B.basisDeg β) (Finset.mem_image_of_mem _ (Finset.mem_univ β))
    have hne : B.basisDeg β ≠ k := by omega
    change (DirectSum.decomposeLinearEquiv B.toDGA.grading
      (⟨B.basis.repr a β • B.basis β, hmem⟩ : B.toDGA.grading (B.basisDeg β)).1 k : B.toDGA.A) = 0
    rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne)]
    rfl
  obtain ⟨shLo, shHi, hshRange⟩ := finset_int_bounds (Finset.univ.image db.sh)
  refine ⟨bLo + shLo, bHi + shHi, fun n hn ↦ ?_⟩
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hexp := homDual_expand_of_dualBasis db ⟨x, hx⟩
  change x = _ at hexp
  rw [hexp]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hsh := hshRange (db.sh s) (Finset.mem_image_of_mem _ (Finset.mem_univ s))
  have hdeg_out : (n + -db.sh s < bLo) ∨ (bHi < n + -db.sh s) := by omega
  have hbot := hbBd (n + -db.sh s) hdeg_out
  have hval_mem : ((homDualPresentation T).homogeneousEquiv n ⟨x, hx⟩).val (db.δ s) ∈
      B.toDGA.grading (n + -db.sh s) := by
    simpa only [add_comm (-db.sh s) n] using
      ((homDualPresentation T).homogeneousEquiv n ⟨x, hx⟩).property.1 (-db.sh s) (db.δ s) (db.δ_mem s)
  have hval_zero : ((homDualPresentation T).homogeneousEquiv n ⟨x, hx⟩).val (db.δ s) = 0 := by
    have hmem_bot : ((homDualPresentation T).homogeneousEquiv n ⟨x, hx⟩).val (db.δ s) ∈ (⊥ : Submodule R B.toDGA.A) :=
      hbot ▸ hval_mem
    exact hmem_bot
  have hzero_b : (⟨((homDualPresentation T).homogeneousEquiv n ⟨x, hx⟩).val (db.δ s), hval_mem⟩ :
      B.toDGA.grading (n + -db.sh s)) = 0 := Subtype.ext hval_zero
  have hsm0 : (homDualSmul T
      (⟨((homDualPresentation T).homogeneousEquiv n ⟨x, hx⟩).val (db.δ s), hval_mem⟩ :
        B.toDGA.grading (n + -db.sh s))
      (((homDualPresentation T).homogeneousEquiv (db.sh s)).symm (db.φ s)) : (homDualModule T).M) = 0 := by
    have hsub : homDualSmul T
        (⟨((homDualPresentation T).homogeneousEquiv n ⟨x, hx⟩).val (db.δ s), hval_mem⟩ :
          B.toDGA.grading (n + -db.sh s))
        (((homDualPresentation T).homogeneousEquiv (db.sh s)).symm (db.φ s)) = 0 := by
      rw [hzero_b]
      change (((homDualLeftAction T).action (n + -db.sh s) 0).v _ _ _ _) = 0
      rw [map_zero]
      rfl
    rw [hsub]; rfl
  exact hsm0

end HomDualIso

/-! ## Section 3: Bimodule Kernel Conditions in `D(A₁ ⊗_R A₂)` -/

section BimoduleKernelConditions

variable {R : Type 0} [CommRing R]

private lemma rightMulLin_zero {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (x : M.M) :
    rightMulLin M 0 x = 0 := by
  let _ := M.rmodule
  change (MulOpposite.op (0 : A.A)) • x = 0
  rw [MulOpposite.op_zero, zero_smul]

private lemma rightMulLin_add {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (a b : A.A) (x : M.M) :
    rightMulLin M (a + b) x = rightMulLin M a x + rightMulLin M b x := by
  let _ := M.rmodule
  change (MulOpposite.op (a + b)) • x = (MulOpposite.op a) • x + (MulOpposite.op b) • x
  rw [MulOpposite.op_add, add_smul]

private lemma gradedSign_eq_negOnePow (n : ℤ) :
    gradedSign R n = ((n.negOnePow : ℤ) : R) := by
  unfold gradedSign
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hnat : Even (k + k).natAbs := by
      have : (k + k).natAbs = 2 * k.natAbs := by omega
      rw [this]; exact even_two_mul _
    rw [hnat.neg_one_pow, Int.negOnePow_even _ ⟨k, rfl⟩]; simp
  · have hnat : Odd (2 * k + 1).natAbs := by
      obtain hk | hk := le_or_gt (0 : ℤ) (2 * k + 1)
      · exact ⟨k.natAbs, by omega⟩
      · exact ⟨(-k - 1).natAbs, by omega⟩
    rw [hnat.neg_one_pow, Int.negOnePow_odd _ ⟨k, rfl⟩]; simp

/-- Coordinate projection `directSumObj F ⟶ F i` of a direct sum of DG modules. -/
private def directSumProj {A : DifferentialGradedAlgebra.{0, 0} R}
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

private lemma directSumInj_comp_proj {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type 0} [DecidableEq ι] (F : ι → DifferentialGradedModule.{0, 0, 0} A) (i : ι) :
    directSumInj F i ≫ directSumProj F i = 𝟙 (F i) := by
  apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
  change (DirectSum.of (fun l ↦ (F l).M) i x) i = x
  exact @DirectSum.of_eq_same ι (fun l ↦ (F l).M) _ _ i x

private lemma dgHom_finset_sum_toFun {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} {ι : Type*}
    (s : Finset ι) (f : ι → (M ⟶ N)) (x : M.M) :
    (∑ i ∈ s, f i).toFun x = ∑ i ∈ s, (f i).toFun x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact congrArg (fun u ↦ (f i).toFun x + u) ih

private lemma directSum_sum_proj_comp_inj {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type 0} [DecidableEq ι] [Fintype ι] (F : ι → DifferentialGradedModule.{0, 0, 0} A) :
    ∑ s : ι, (directSumProj F s ≫ directSumInj F s) = 𝟙 (directSumObj F) := by
  apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
  rw [dgHom_finset_sum_toFun]
  let y : ⨁ j, (F j).M := x
  change (∑ s : ι, DirectSum.of (fun l ↦ (F l).M) s (y s)) = y
  apply DirectSum.ext; intro l
  rw [DirectSum.sum_apply, Finset.sum_eq_single l]
  · exact @DirectSum.of_eq_same ι (fun j ↦ (F j).M) _ _ l (y l)
  · intro s _ hsl; exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hsl)
  · intro hnot; exact absurd (Finset.mem_univ l) hnot

/-- Strict isomorphism `regularModule A.toDGA ≅ directSumObj (fun i ↦ A.vertexProj i)`. -/
def regularModule_iso_directSum_vertexProj (A : FiniteDirectedDGA R) :
    regularModule A.toDGA ≅ directSumObj (fun i : Fin A.numVertices ↦ A.vertexProj i) := by
  let P := fun i : Fin A.numVertices ↦ A.vertexProj i
  let fwdLin : (regularModule A.toDGA).M →ₗ[R] (directSumObj P).M :=
    ∑ i : Fin A.numVertices, (DirectSum.lof R (Fin A.numVertices) (fun j ↦ (P j).M) i).comp
      (A.vertexProjProj i).toFun
  have hfwdLin : ∀ a : A.toDGA.A,
      fwdLin a = ∑ i : Fin A.numVertices,
        DirectSum.of (fun j ↦ (P j).M) i ((A.vertexProjProj i).toFun a) := fun a ↦ by
    simp only [fwdLin, LinearMap.sum_apply, LinearMap.comp_apply, DirectSum.lof_eq_of]
  let fwd : regularModule A.toDGA ⟶ directSumObj P :=
    { toFun := fwdLin
      map_smul := fun a b ↦ by
        let _ := (regularModule A.toDGA).rmodule
        let _ := (directSumObj P).rmodule
        rw [hfwdLin, hfwdLin, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        apply DirectSum.ext; intro j
        rw [DirectSum.smul_apply]
        by_cases hji : j = i
        · subst hji
          rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
          exact (A.vertexProjProj j).map_smul a b
        · rw [DirectSum.of_eq_of_ne _ _ _ hji, DirectSum.of_eq_of_ne _ _ _ hji, smul_zero]
      map_grading := fun n a ha ↦ by
        intro j
        rw [hfwdLin, DirectSum.sum_apply, Finset.sum_eq_single j]
        · rw [DirectSum.of_eq_same]
          exact (A.vertexProjProj j).map_grading n a ha
        · intro i _ hij; rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij)]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      map_d := LinearMap.ext fun a ↦ by
        change fwdLin (A.toDGA.d a) = directSumD P (fwdLin a)
        rw [hfwdLin, hfwdLin, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [directSumD_of]
        congr 1
        exact LinearMap.congr_fun (A.vertexProjProj i).map_d a }
  let bwd : directSumObj P ⟶ regularModule A.toDGA :=
    directSumDesc P (fun i ↦ A.vertexProjIncl i)
  have hfb : fwd ≫ bwd = 𝟙 (regularModule A.toDGA) := by
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro a
    change bwd.toFun (fwdLin a) = a
    rw [hfwdLin, map_sum]
    have hterm : ∀ i : Fin A.numVertices,
        bwd.toFun (DirectSum.of (fun l ↦ (P l).M) i ((A.vertexProjProj i).toFun a)) =
          A.idem i * a := fun i ↦ by
      have h := congrArg (fun u : P i ⟶ regularModule A.toDGA ↦
        u.toFun ((A.vertexProjProj i).toFun a)) (directSumInj_comp_directSumDesc P (fun j ↦ A.vertexProjIncl j) i)
      exact h
    simp_rw [hterm]
    rw [← Finset.sum_mul, A.sum_idem, one_mul]
  have hbf : bwd ≫ fwd = 𝟙 (directSumObj P) := by
    apply DifferentialGradedModule.Hom.ext
    refine DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun x ↦ ?_
    change fwdLin (bwd.toFun (DirectSum.of (fun l ↦ (P l).M) j x)) =
      DirectSum.of (fun l ↦ (P l).M) j x
    have hbj : bwd.toFun (DirectSum.of (fun l ↦ (P l).M) j x) = x.1 :=
      congrArg (fun u : P j ⟶ regularModule A.toDGA ↦ u.toFun x)
        (directSumInj_comp_directSumDesc P (fun l ↦ A.vertexProjIncl l) j)
    rw [hbj, hfwdLin, Finset.sum_eq_single j]
    · congr 1; apply Subtype.ext; exact x.2
    · intro i _ hij
      have h0 : (A.vertexProjProj i).toFun x.1 = 0 := by
        apply Subtype.ext
        change A.idem i * x.1 = 0
        calc A.idem i * x.1 = A.idem i * (A.idem j * x.1) := by rw [x.2]
          _ = (A.idem i * A.idem j) * x.1 := by rw [mul_assoc]
          _ = 0 := by rw [A.idem_mul, if_neg hij, zero_mul]
      rw [h0, map_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  exact ⟨fwd, bwd, hfb, hbf⟩

/-- Every finite directed DG algebra's regular module satisfies `HasFiniteVertexCell`. -/
lemma hasFiniteVertexCell_regularModule (A : FiniteDirectedDGA R) :
    A.HasFiniteVertexCell (regularModule A.toDGA) :=
  FiniteDirectedDGA.HasFiniteVertexCell.iso (regularModule_iso_directSum_vertexProj A).symm
    (FiniteDirectedDGA.HasFiniteVertexCell.directSumFin fun i ↦
      FiniteDirectedDGA.HasFiniteVertexCell.vertexProj i)

/-- The underlying right `(A₁ ⊗_R A₂)`-module of `dgExtRightBimodule M₁ A₂` is isomorphic to
`dgExtModule M₁ (regularModule A₂)`. -/
def dgExtRightBimodule_rightModule_iso {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) :
    (dgExtRightBimodule M₁ A₂).rightModule ≅ dgExtModule M₁ (regularModule A₂) :=
  (tensorRegularIso (dgExtRightBimodule M₁ A₂)).val.symm ≪≫
    tensorObj_dgExtRightBimodule_iso M₁ (regularModule A₂)

/-- If `M₁` has `A₁.HasFiniteVertexCell`, then `(dgExtRightBimodule M₁ A₂.toDGA).rightModule`
has `(A₁.tensorFD A₂).HasFiniteVertexCell`. -/
lemma hasFiniteVertexCell_dgExtRightBimodule_rightModule (A₁ A₂ : FiniteDirectedDGA R)
    {M₁ : DifferentialGradedModule.{0, 0, 0} A₁.toDGA} (h₁ : A₁.HasFiniteVertexCell M₁) :
    (A₁.tensorFD A₂).HasFiniteVertexCell (dgExtRightBimodule M₁ A₂.toDGA).rightModule :=
  FiniteDirectedDGA.HasFiniteVertexCell.iso (dgExtRightBimodule_rightModule_iso M₁).symm
    (hasFiniteVertexCell_dgExtModule A₁ A₂ h₁ (hasFiniteVertexCell_regularModule A₂))

/-- Canonical right DGA inclusion `A₂ ⟶ A₁ ⊗_R A₂`, `a₂ ↦ 1 ⊗ a₂`. -/
def inclRightDGA (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R) :
    A₂.Hom (tensorProduct A₁ A₂) where
  toAlgebraHom := GradedTensorProduct.includeRight A₁.grading A₂.grading
  map_grading n a ha := by
    change GradedTensorProduct.of R A₁.grading A₂.grading ((1 : A₁.A) ⊗ₜ[R] a) ∈
      (tensorProduct A₁ A₂).grading n
    simpa [zero_add, GradedTensorProduct.tmul] using
      tmul_mem_grading A₁ A₂ 0 n 1 a SetLike.GradedOne.one_mem ha
  map_d := fun a ↦ by
    change GradedTensorProduct.of R A₁.grading A₂.grading ((1 : A₁.A) ⊗ₜ[R] A₂.d a) =
      (tensorProduct A₁ A₂).d (GradedTensorProduct.of R A₁.grading A₂.grading ((1 : A₁.A) ⊗ₜ[R] a))
    have hd1 : A₁.d 1 = 0 := dga_d_one A₁
    have h := tensorProductDifferential_tmul A₁ A₂ 0 ⟨1, SetLike.GradedOne.one_mem⟩ a
    simpa [GradedTensorProduct.tmul, hd1, Int.negOnePow_zero, TensorProduct.zero_tmul] using h.symm

/-- Functoriality of `ofTensorModule` on DG module morphisms over `tensorAlgebra A B`. -/
def ofTensorMap {A B : DifferentialGradedAlgebra.{0, 0} R}
    {K L : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A B)} (f : K ⟶ L) :
    ofTensorModule A B K ⟶ ofTensorModule A B L :=
  let rHom : (ofTensorModule A B K).rightModule ⟶ (ofTensorModule A B L).rightModule :=
    { toFun := f.toFun
      map_smul := fun x b ↦ f.map_smul x
        (GradedTensorProduct.of R (oppAlgebra A).grading B.grading ((1 : (oppAlgebra A).A) ⊗ₜ[R] b))
      map_grading := f.map_grading
      map_d := f.map_d }
  { rightHom := rHom
    map_left := fun m p a x ↦ by
      let _ := K.rmodule
      let _ := L.rmodule
      have hK := ofTensorModule_leftAction_apply A B K a x
      have hL := ofTensorModule_leftAction_apply A B L a (rHom.gradedMap p x)
      rw [leftAction_val A B (ofTensorModule A B K) m p a x,
        leftAction_val A B (ofTensorModule A B L) m p a (rHom.gradedMap p x)]
      change f.toFun _ = _
      rw [hK, hL, Units.smul_def, Units.smul_def, map_zsmul]
      congr 1
      exact f.map_smul x.1 _ }

/-- Functoriality of `dgExtRightBimodule - A₂` on morphisms `f : M₁ ⟶ N₁`. -/
def dgExtRightBimoduleMap {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    {M₁ N₁ : DifferentialGradedModule.{0, 0, 0} A₁} (f : M₁ ⟶ N₁) :
    dgExtRightBimodule M₁ A₂ ⟶ dgExtRightBimodule N₁ A₂ :=
  ofTensorMap ((restrictScalarsFunctor (leftOppSwapHom A₁ A₂)).map
    (dgExtMap f (𝟙 (toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)))))

lemma dgExtRightBimoduleMap_id {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁) :
    dgExtRightBimoduleMap (A₂ := A₂) (𝟙 M₁) = 𝟙 (dgExtRightBimodule M₁ A₂) := by
  apply Bimodule.Hom.ext
  apply DifferentialGradedModule.Hom.ext
  let Δ₂ := toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)
  change TensorProduct.map (LinearMap.id : M₁.M →ₗ[R] M₁.M) (LinearMap.id : Δ₂.M →ₗ[R] Δ₂.M) = LinearMap.id
  exact TensorProduct.ext' fun _ _ ↦ rfl

lemma dgExtRightBimoduleMap_comp {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    {M₁ N₁ P₁ : DifferentialGradedModule.{0, 0, 0} A₁} (f : M₁ ⟶ N₁) (g : N₁ ⟶ P₁) :
    dgExtRightBimoduleMap (A₂ := A₂) (f ≫ g) =
      dgExtRightBimoduleMap (A₂ := A₂) f ≫ dgExtRightBimoduleMap (A₂ := A₂) g := by
  apply Bimodule.Hom.ext
  apply DifferentialGradedModule.Hom.ext
  let Δ₂ := toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)
  change TensorProduct.map (g.toFun.comp f.toFun) (LinearMap.id : Δ₂.M →ₗ[R] Δ₂.M) =
    (TensorProduct.map g.toFun (LinearMap.id : Δ₂.M →ₗ[R] Δ₂.M)).comp
      (TensorProduct.map f.toFun (LinearMap.id : Δ₂.M →ₗ[R] Δ₂.M))
  exact TensorProduct.ext' fun _ _ ↦ rfl

def dgExtRightBimoduleIso {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    {M₁ N₁ : DifferentialGradedModule.{0, 0, 0} A₁} (e : M₁ ≅ N₁) :
    dgExtRightBimodule M₁ A₂ ≅ dgExtRightBimodule N₁ A₂ where
  hom := dgExtRightBimoduleMap e.hom
  inv := dgExtRightBimoduleMap e.inv
  hom_inv_id := by rw [← dgExtRightBimoduleMap_comp, e.hom_inv_id, dgExtRightBimoduleMap_id]
  inv_hom_id := by rw [← dgExtRightBimoduleMap_comp, e.inv_hom_id, dgExtRightBimoduleMap_id]

/-- Underlying `R`-linear equivalence `(A₁ ⊗ Δ₂) ≃ₗ[R] (A₁ ⊗ A₂)`. -/
private def dgExtRegEquiv (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R) :
    (A₁.A ⊗[R] (toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)).M) ≃ₗ[R]
      (tensorProduct A₁ A₂).A :=
  (TensorProduct.congr (LinearEquiv.refl R A₁.A) (regToTensorEquiv A₂)).trans
    (GradedTensorProduct.of R A₁.grading A₂.grading)

private lemma dgExtRegEquiv_tmul (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R)
    (a₁ : A₁.A) (b : (toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)).M) :
    dgExtRegEquiv A₁ A₂ (a₁ ⊗ₜ[R] b) =
      GradedTensorProduct.of R A₁.grading A₂.grading (a₁ ⊗ₜ[R] regToTensorEquiv A₂ b) := rfl

set_option maxRecDepth 2000 in
/-- Bimodule isomorphism `dgExtRightBimodule (regularModule A₁) A₂ ≅ Bimodule.regular (inclRightDGA A₁ A₂)`. -/
@[no_expose] def dgExtRightBimodule_regular_iso (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R) :
    dgExtRightBimodule (regularModule A₁) A₂ ≅ Bimodule.regular (inclRightDGA A₁ A₂) := by
  let Δ₂ := toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)
  let eA₂ : Δ₂.M ≃ₗ[R] A₂.A := regToTensorEquiv A₂
  let eqv := dgExtRegEquiv A₁ A₂
  let M_ext := (dgExtRightBimodule (regularModule A₁) A₂).rightModule
  let eqvM : M_ext.M →ₗ[R] (tensorProduct A₁ A₂).A := eqv.toLinearMap
  have hfwd_smul : ∀ (z : M_ext.M) (c : (tensorProduct A₁ A₂).A),
      eqvM (rightMulLin M_ext c z) = eqvM z * c := fun z c ↦ by
    induction c using dgaTensor_induction A₁ A₂ with
    | hzero => rw [rightMulLin_zero M_ext z, map_zero, mul_zero]
    | hadd c₁ c₂ h₁ h₂ => rw [rightMulLin_add M_ext c₁ c₂ z, map_add, h₁, h₂, mul_add]
    | htmul r s c₁ c₂ =>
      let cc : (tensorProduct A₁ A₂).A := GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1)
      let lhsLin : (A₁.A ⊗[R] Δ₂.M) →ₗ[R] (tensorProduct A₁ A₂).A := eqvM.comp (rightMulLin M_ext cc)
      let rhsLin : (A₁.A ⊗[R] Δ₂.M) →ₗ[R] (tensorProduct A₁ A₂).A :=
        (LinearMap.mulRight R cc).comp eqvM
      have hlin : lhsLin = rhsLin := by
        refine TensorProduct.ext' fun a₁ b ↦ ?_
        induction b using DirectSum.Decomposition.inductionOn Δ₂.grading with
        | zero =>
          change lhsLin (a₁ ⊗ₜ[R] 0) = rhsLin (a₁ ⊗ₜ[R] 0)
          rw [TensorProduct.tmul_zero, map_zero, map_zero]
        | add u v hu hv =>
          change lhsLin (a₁ ⊗ₜ[R] (u + v)) = rhsLin (a₁ ⊗ₜ[R] (u + v))
          rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
        | @homogeneous q b =>
          change eqvM (rightMulLin M_ext cc (a₁ ⊗ₜ[R] b.1)) = eqvM (a₁ ⊗ₜ[R] b.1) * cc
          have hact := dgExtRightBimodule_right_act (regularModule A₁) r c₁ c₂.1 a₁ b
          have hact' : rightMulLin M_ext cc (a₁ ⊗ₜ[R] b.1) =
              ((r * q).negOnePow : ℤ) • ((a₁ * c₁.1) ⊗ₜ[R] eA₂.symm (eA₂ b.1 * c₂.1) : A₁.A ⊗[R] Δ₂.M) := hact
          rw [hact']
          change eqv (((r * q).negOnePow : ℤ) • ((a₁ * c₁.1) ⊗ₜ[R] eA₂.symm (eA₂ b.1 * c₂.1))) =
            eqv (a₁ ⊗ₜ[R] b.1) * cc
          rw [map_zsmul, dgExtRegEquiv_tmul, dgExtRegEquiv_tmul, eA₂.apply_symm_apply]
          have hbA : eA₂ b.1 ∈ A₂.grading q := (regToTensorEquiv_mem A₂).mp b.2
          have hm := GradedTensorProduct.tmul_coe_mul_coe_tmul A₁.grading A₂.grading a₁ ⟨eA₂ b.1, hbA⟩ c₁ c₂.1
          simpa only [cc, GradedTensorProduct.tmul, ← Int.negOnePow_def, Units.smul_def,
            mul_comm q r] using hm.symm
      exact LinearMap.congr_fun hlin z
  have hfwd_gr : ∀ (n : ℤ) (z : M_ext.M), z ∈ M_ext.grading n → eqvM z ∈ (tensorProduct A₁ A₂).grading n :=
    fun n z hz ↦ by
      refine Submodule.span_induction (p := fun w _ ↦ eqv w ∈ (tensorProduct A₁ A₂).grading n)
        ?_ (by rw [map_zero]; exact zero_mem _)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
        (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hz
      rintro _ ⟨p, q, a₁, b, ha₁, hb, hpq, rfl⟩
      rw [dgExtRegEquiv_tmul, ← hpq]
      exact tmul_mem_grading A₁ A₂ p q a₁ (eA₂ b) ha₁ ((regToTensorEquiv_mem A₂).mp hb)
  have hfwd_d : ∀ w : A₁.A ⊗[R] Δ₂.M,
      eqv (dgExtDifferential (regularModule A₁) Δ₂ w) = (tensorProduct A₁ A₂).d (eqv w) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
    | tmul a₁ b =>
      induction a₁ using DirectSum.Decomposition.inductionOn A₁.grading with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hu, hv]
      | @homogeneous p a₁ =>
        rw [dgExtDifferential_tmul (regularModule A₁) Δ₂ p a₁ b, map_add, map_zsmul,
          dgExtRegEquiv_tmul, dgExtRegEquiv_tmul, dgExtRegEquiv_tmul, regToTensorEquiv_d A₂ b]
        have hd := tensorProductDifferential_tmul A₁ A₂ p a₁ (eA₂ b)
        simpa only [GradedTensorProduct.tmul] using hd.symm
  have hfwd_left : ∀ (m p : ℤ) (a : A₂.grading m) (x : M_ext.grading p),
      eqv (leftActionTotal A₂ (tensorProduct A₁ A₂) M_ext
        (dgExtRightBimodule (regularModule A₁) A₂).leftAction.val a.1 x.1) =
      (inclRightDGA A₁ A₂).toAlgebraHom a.1 * eqv x.1 := fun m p a x ↦ by
    let act : (A₁.A ⊗[R] Δ₂.M) →ₗ[R] (A₁.A ⊗[R] Δ₂.M) :=
      leftActionTotal A₂ (tensorProduct A₁ A₂) M_ext
        (dgExtRightBimodule (regularModule A₁) A₂).leftAction.val a.1
    have hx : (x.1 : A₁.A ⊗[R] Δ₂.M) ∈ dgExtGrading (regularModule A₁) Δ₂ p := x.2
    refine Submodule.span_induction
      (p := fun (w : A₁.A ⊗[R] Δ₂.M) _ ↦ eqv (act w) = (inclRightDGA A₁ A₂).toAlgebraHom a.1 * eqv w)
      ?_ (by rw [map_zero, map_zero, mul_zero])
      (fun u v _ _ hu hv ↦ by rw [map_add, map_add, map_add, mul_add, hu, hv])
      (fun c u _ hu ↦ by rw [map_smul, map_smul, map_smul, mul_smul_comm, hu]) hx
    rintro _ ⟨q₁, q₂, a₁, b, ha₁, hb, _, rfl⟩
    change eqv (leftActionTotal A₂ (tensorProduct A₁ A₂) M_ext
      (dgExtRightBimodule (regularModule A₁) A₂).leftAction.val a.1 (a₁ ⊗ₜ[R] b)) = _
    rw [dgExtRightBimodule_left_act (regularModule A₁) a ⟨a₁, ha₁⟩ ⟨b, hb⟩,
      map_zsmul, dgExtRegEquiv_tmul, dgExtRegEquiv_tmul, eA₂.apply_symm_apply]
    have hmul := GradedTensorProduct.tmul_coe_mul_coe_tmul A₁.grading A₂.grading
      (1 : A₁.A) a ⟨a₁, ha₁⟩ (eA₂ b)
    have hinc : (inclRightDGA A₁ A₂).toAlgebraHom a.1 =
        GradedTensorProduct.of R A₁.grading A₂.grading ((1 : A₁.A) ⊗ₜ[R] a.1) := rfl
    rw [hinc]
    simpa only [GradedTensorProduct.tmul, one_mul, ← Int.negOnePow_def, Units.smul_def] using hmul.symm
  have hbwd_gr : ∀ (n : ℤ) (y : (tensorProduct A₁ A₂).A),
      y ∈ (tensorProduct A₁ A₂).grading n → eqv.symm y ∈ M_ext.grading n := fun n y hy ↦ by
    refine Submodule.span_induction (p := fun w _ ↦ eqv.symm w ∈ dgExtGrading (regularModule A₁) Δ₂ n)
      ?_ (by rw [map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hy
    rintro _ ⟨p, q, a₁, a₂, ha₁, ha₂, hpq, rfl⟩
    have hsymm : eqv.symm (GradedTensorProduct.of R A₁.grading A₂.grading (a₁ ⊗ₜ[R] a₂)) =
        a₁ ⊗ₜ[R] eA₂.symm a₂ := by
      apply eqv.injective; rw [eqv.apply_symm_apply, dgExtRegEquiv_tmul, eA₂.apply_symm_apply]
    rw [hsymm, ← hpq]
    exact dgExtTmul_mem (regularModule A₁) Δ₂ ha₁ (regToTensorEquiv_symm_mem A₂ ha₂)
  let fwdRight : M_ext ⟶ (Bimodule.regular (inclRightDGA A₁ A₂)).rightModule :=
    { toFun := eqvM
      map_smul := hfwd_smul
      map_grading := hfwd_gr
      map_d := LinearMap.ext hfwd_d }
  let bwdRight : (Bimodule.regular (inclRightDGA A₁ A₂)).rightModule ⟶ M_ext :=
    { toFun := eqv.symm.toLinearMap
      map_smul := fun y c ↦ by
        let yA : (tensorProduct A₁ A₂).A := y
        let w : M_ext.M := eqv.symm yA
        apply eqv.injective
        symm
        have h1 : eqvM (rightMulLin M_ext c w) = eqvM w * c := hfwd_smul w c
        have h2 : eqvM w = yA := eqv.apply_symm_apply yA
        have h3 : eqv (eqv.symm (yA * c)) = yA * c := eqv.apply_symm_apply (yA * c)
        exact (h1.trans (by rw [h2])).trans h3.symm
      map_grading := hbwd_gr
      map_d := LinearMap.ext fun y ↦ by
        let yA : (tensorProduct A₁ A₂).A := y
        apply eqv.injective
        symm
        change eqv (dgExtDifferential (regularModule A₁) Δ₂ (eqv.symm yA)) = eqv (eqv.symm ((tensorProduct A₁ A₂).d yA))
        rw [hfwd_d, eqv.apply_symm_apply, eqv.apply_symm_apply] }
  let fwdBim : dgExtRightBimodule (regularModule A₁) A₂ ⟶ Bimodule.regular (inclRightDGA A₁ A₂) :=
    { rightHom := fwdRight
      map_left := fun m p a x ↦ by
        rw [leftAction_val A₂ (tensorProduct A₁ A₂) (dgExtRightBimodule (regularModule A₁) A₂) m p a x]
        have hreg := regularBimoduleStructure_action (inclRightDGA A₁ A₂) m p a (fwdRight.gradedMap p x)
        exact (hfwd_left m p a x).trans hreg.symm }
  let invBim : Bimodule.regular (inclRightDGA A₁ A₂) ⟶ dgExtRightBimodule (regularModule A₁) A₂ :=
    { rightHom := bwdRight
      map_left := fun m p a y ↦ by
        apply eqv.injective
        have hml := fwdBim.map_left m p a (bwdRight.gradedMap p y)
        have hinv_id : fwdRight.gradedMap p (bwdRight.gradedMap p y) = y :=
          Subtype.ext (eqv.apply_symm_apply y.1)
        rw [hinv_id] at hml
        exact (eqv.apply_symm_apply _).trans hml.symm }
  exact
    { hom := fwdBim
      inv := invBim
      hom_inv_id := Bimodule.Hom.ext (DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ eqv.symm_apply_apply x))
      inv_hom_id := Bimodule.Hom.ext (DifferentialGradedModule.Hom.ext (LinearMap.ext fun y ↦ eqv.apply_symm_apply y)) }

private def dgExtRightBimoduleShiftRightIso {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} A₁) (k : ℤ) :
    (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂).rightModule ≅
      DifferentialGradedModule.shift (dgExtRightBimodule K A₂).rightModule k :=
  let Δ₂ := toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)
  let σ := dgExtModule_shift_left_iso K Δ₂ k
  let e1 := (restrictScalarsFunctor (leftOppSwapHom A₁ A₂)).mapIso σ
  { hom := (ofTensorMap e1.hom).rightHom
    inv := (ofTensorMap e1.inv).rightHom
    hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
      congrArg (fun u : (restrictScalarsFunctor (leftOppSwapHom A₁ A₂)).obj
          (dgExtModule (DifferentialGradedModule.shift K k) Δ₂) ⟶ _ ↦ u.toFun z) e1.hom_inv_id)
    inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
      congrArg (fun u : (restrictScalarsFunctor (leftOppSwapHom A₁ A₂)).obj
          (DifferentialGradedModule.shift (dgExtModule K Δ₂) k) ⟶ _ ↦ u.toFun z) e1.inv_hom_id) }

private def dgExtShiftHomEquiv {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} A₁)
    (W : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ A₂)) (k d : ℤ) :
    HomogeneousMap (tensorProduct A₁ A₂) (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂).rightModule W d ≃ₗ[R]
      HomogeneousMap (tensorProduct A₁ A₂) (dgExtRightBimodule K A₂).rightModule W (d + -k) :=
  let σR := dgExtRightBimoduleShiftRightIso (A₂ := A₂) K k
  { toFun := fun g ↦
      ⟨((d * k).negOnePow : ℤ) • (g.val.comp σR.inv.toFun),
       fun i z hz ↦ by
         have hz' : σR.inv.toFun z ∈ (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂).rightModule.grading (i - k) := by
           have hz1 : z ∈ (DifferentialGradedModule.shift (dgExtRightBimodule K A₂).rightModule k).grading (i - k) := by
             change z ∈ (dgExtRightBimodule K A₂).rightModule.grading (i - k + k)
             rwa [sub_add_cancel]
           exact σR.inv.map_grading (i - k) z hz1
         have hg := g.property.1 (i - k) (σR.inv.toFun z) hz'
         rw [show i - k + d = i + (d + -k) by omega] at hg
         exact zsmul_mem hg _,
       fun c z ↦ by
         let _ := W.rmodule
         let _ := (dgExtRightBimodule K A₂).rightModule.rmodule
         let _ := (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂).rightModule.rmodule
         change ((d * k).negOnePow : ℤ) • g.val (σR.inv.toFun (MulOpposite.op c • z)) =
           MulOpposite.op c • (((d * k).negOnePow : ℤ) • g.val (σR.inv.toFun z))
         have hsm : σR.inv.toFun (MulOpposite.op c • z) = MulOpposite.op c • σR.inv.toFun z :=
           σR.inv.map_smul z c
         rw [hsm, g.property.2 c (σR.inv.toFun z), smul_comm]⟩
    invFun := fun g ↦
      ⟨((d * k).negOnePow : ℤ) • (g.val.comp σR.hom.toFun),
       fun i z hz ↦ by
         have hz' : σR.hom.toFun z ∈ (dgExtRightBimodule K A₂).rightModule.grading (i + k) :=
           σR.hom.map_grading i z hz
         have hg := g.property.1 (i + k) (σR.hom.toFun z) hz'
         rw [show i + k + (d + -k) = i + d by omega] at hg
         exact zsmul_mem hg _,
       fun c z ↦ by
         let _ := W.rmodule
         let _ := (dgExtRightBimodule K A₂).rightModule.rmodule
         let _ := (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂).rightModule.rmodule
         change ((d * k).negOnePow : ℤ) • g.val (σR.hom.toFun (MulOpposite.op c • z)) =
           MulOpposite.op c • (((d * k).negOnePow : ℤ) • g.val (σR.hom.toFun z))
         have hsm : σR.hom.toFun (MulOpposite.op c • z) = MulOpposite.op c • σR.hom.toFun z :=
           σR.hom.map_smul z c
         rw [hsm, g.property.2 c (σR.hom.toFun z), smul_comm]⟩
    map_add' := fun g₁ g₂ ↦ Subtype.ext (LinearMap.ext fun z ↦ by
      change ((d * k).negOnePow : ℤ) • (g₁.val (σR.inv.toFun z) + g₂.val (σR.inv.toFun z)) =
        ((d * k).negOnePow : ℤ) • g₁.val (σR.inv.toFun z) + ((d * k).negOnePow : ℤ) • g₂.val (σR.inv.toFun z)
      exact smul_add _ _ _)
    map_smul' := fun r g ↦ Subtype.ext (LinearMap.ext fun z ↦ by
      change ((d * k).negOnePow : ℤ) • (r • g.val (σR.inv.toFun z)) = r • (((d * k).negOnePow : ℤ) • g.val (σR.inv.toFun z))
      exact smul_comm _ _ _)
    left_inv := fun g ↦ Subtype.ext (LinearMap.ext fun z ↦ by
      change ((d * k).negOnePow : ℤ) • (((d * k).negOnePow : ℤ) • g.val (σR.inv.toFun (σR.hom.toFun z))) = g.val z
      have hid : σR.inv.toFun (σR.hom.toFun z) = z :=
        congrArg (fun u : (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂).rightModule ⟶ _ ↦ u.toFun z)
          σR.hom_inv_id
      rw [hid, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
        Int.negOnePow_even _ (Even.add_self _), Units.val_one, one_zsmul])
    right_inv := fun g ↦ Subtype.ext (LinearMap.ext fun z ↦ by
      change ((d * k).negOnePow : ℤ) • (((d * k).negOnePow : ℤ) • g.val (σR.hom.toFun (σR.inv.toFun z))) = g.val z
      have hid : σR.hom.toFun (σR.inv.toFun z) = z :=
        congrArg (fun u : DifferentialGradedModule.shift (dgExtRightBimodule K A₂).rightModule k ⟶ _ ↦ u.toFun z)
          σR.inv_hom_id
      rw [hid, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
        Int.negOnePow_even _ (Even.add_self _), Units.val_one, one_zsmul]) }

private lemma dgExtShiftHomEquiv_val {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} A₁)
    (W : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ A₂)) (k d : ℤ)
    (g : HomogeneousMap (tensorProduct A₁ A₂) (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂).rightModule W d) :
    (dgExtShiftHomEquiv K W k d g).val =
      ((d * k).negOnePow : ℤ) • (g.val.comp (dgExtRightBimoduleShiftRightIso (A₂ := A₂) K k).inv.toFun) := rfl

private lemma dgExtShiftHomEquiv_val_apply {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} A₁)
    (W : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ A₂)) (k d : ℤ)
    (g : HomogeneousMap (tensorProduct A₁ A₂) (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂).rightModule W d)
    (z : (dgExtRightBimodule K A₂).rightModule.M) :
    (dgExtShiftHomEquiv K W k d g).val z =
      ((d * k).negOnePow : ℤ) • g.val ((dgExtRightBimoduleShiftRightIso (A₂ := A₂) K k).inv.toFun z) := rfl

private def dgExtShiftPiece {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} A₁)
    (W : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ A₂)) (k d : ℤ) :
    (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂) W).module.grading d ≃ₗ[R]
      (DifferentialGradedModule.shift (homPresentation (dgExtRightBimodule K A₂) W).module (-k)).grading d :=
  ((homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂) W).homogeneousEquiv d).trans
    ((dgExtShiftHomEquiv K W k d).trans
      ((homPresentation (dgExtRightBimodule K A₂) W).homogeneousEquiv (d + -k)).symm)

private def dgExtShiftFwdLin {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} A₁)
    (W : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ A₂)) (k : ℤ) :
    (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂) W).module.M →ₗ[R]
      (DifferentialGradedModule.shift (homPresentation (dgExtRightBimodule K A₂) W).module (-k)).M :=
  (DirectSum.toModule R ℤ _ fun d ↦ (Submodule.subtype _).comp (dgExtShiftPiece K W k d).toLinearMap).comp
    (DirectSum.decomposeLinearEquiv (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂) W).module.grading).toLinearMap

private def dgExtShiftInvLin {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} A₁)
    (W : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ A₂)) (k : ℤ) :
    (DifferentialGradedModule.shift (homPresentation (dgExtRightBimodule K A₂) W).module (-k)).M →ₗ[R]
      (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂) W).module.M :=
  (DirectSum.toModule R ℤ _ fun d ↦ (Submodule.subtype _).comp (dgExtShiftPiece K W k d).symm.toLinearMap).comp
    (DirectSum.decomposeLinearEquiv (DifferentialGradedModule.shift (homPresentation (dgExtRightBimodule K A₂) W).module (-k)).grading).toLinearMap

private lemma dgExtShiftFwdLin_hom {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} A₁)
    (W : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ A₂)) (k d : ℤ)
    (x : (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂) W).module.grading d) :
    dgExtShiftFwdLin K W k x.1 = (dgExtShiftPiece K W k d x : (DifferentialGradedModule.shift (homPresentation (dgExtRightBimodule K A₂) W).module (-k)).M) := by
  change (DirectSum.toModule R ℤ _ _) ((DirectSum.decomposeLinearEquiv _) x.1) = _
  rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]; rfl

private lemma dgExtShiftInvLin_hom {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} A₁)
    (W : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ A₂)) (k d : ℤ)
    (y : (DifferentialGradedModule.shift (homPresentation (dgExtRightBimodule K A₂) W).module (-k)).grading d) :
    dgExtShiftInvLin K W k y.1 = ((dgExtShiftPiece K W k d).symm y : (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂) W).module.M) := by
  change (DirectSum.toModule R ℤ _ _) ((DirectSum.decomposeLinearEquiv _) y.1) = _
  rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]; rfl

private lemma dgExtShiftFwdLin_smul {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} A₁)
    (W : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ A₂)) (k : ℤ)
    (x : (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂) W).module.M)
    (a : A₂.A) :
    let _ := (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂) W).module.rmodule
    let _ := (DifferentialGradedModule.shift (homPresentation (dgExtRightBimodule K A₂) W).module (-k)).rmodule
    dgExtShiftFwdLin K W k (MulOpposite.op a • x) = MulOpposite.op a • dgExtShiftFwdLin K W k x := by
  let Δ₂ := toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)
  let H₁ := homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂) W
  let H₂ := homPresentation (dgExtRightBimodule K A₂) W
  let σ := dgExtModule_shift_left_iso K Δ₂ k
  have hgr_eq : ∀ p : ℤ,
      (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂).rightModule.grading p =
        (dgExtRightBimodule K A₂).rightModule.grading (p + k) := fun p ↦ by
    ext z; exact ⟨fun hz ↦ σ.hom.map_grading p z hz, fun hz ↦ σ.inv.map_grading p z hz⟩
  let _ := H₁.module.rmodule
  let _ := (DifferentialGradedModule.shift H₂.module (-k)).rmodule
  induction x using DirectSum.Decomposition.inductionOn H₁.module.grading with
  | zero => simp
  | add u v hu hv => simp only [smul_add, map_add, hu, hv]
  | @homogeneous d x =>
    induction a using DirectSum.Decomposition.inductionOn A₂.grading with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => simp only [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
    | @homogeneous n a =>
      have hxa : MulOpposite.op a.1 • x.1 ∈ H₁.module.grading (d + n) := H₁.module.smul_mem d n x.1 a.1 x.2 a.2
      have hpa : MulOpposite.op a.1 • (dgExtShiftPiece K W k d x : (DifferentialGradedModule.shift H₂.module (-k)).M) ∈
          (DifferentialGradedModule.shift H₂.module (-k)).grading (d + n) :=
        (DifferentialGradedModule.shift H₂.module (-k)).smul_mem d n _ a.1 (dgExtShiftPiece K W k d x).2 a.2
      dsimp only
      rw [dgExtShiftFwdLin_hom K W k (d + n) ⟨_, hxa⟩, dgExtShiftFwdLin_hom K W k d x]
      have hdeg : (d + n) + -k = (d + -k) + n := by omega
      refine homModule_val_ext (dgExtRightBimodule K A₂) W hdeg
        (dgExtShiftPiece K W k (d + n) ⟨_, hxa⟩)
        (⟨MulOpposite.op a.1 • (dgExtShiftPiece K W k d x : (DifferentialGradedModule.shift H₂.module (-k)).M),
          mem_grading_congr hdeg hpa⟩ : H₂.module.grading ((d + -k) + n)) ?_
      intro p z
      let zSh : (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂).rightModule.M :=
        (dgExtRightBimoduleShiftRightIso (A₂ := A₂) K k).inv.toFun z.1
      have hL1 : (H₂.homogeneousEquiv ((d + n) + -k) (dgExtShiftPiece K W k (d + n) ⟨_, hxa⟩)).val z.1 =
          (((d + n) * k).negOnePow : ℤ) • (H₁.homogeneousEquiv (d + n) ⟨_, hxa⟩).val zSh := by
        change (H₂.homogeneousEquiv _ ((H₂.homogeneousEquiv _).symm _)).val z.1 = _
        rw [LinearEquiv.apply_symm_apply]
        exact dgExtShiftHomEquiv_val_apply K W k (d + n) (H₁.homogeneousEquiv (d + n) ⟨_, hxa⟩) z.1
      have hz1 : zSh ∈ (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂).rightModule.grading (p - k) := by
        have hz_sh : z.1 ∈ (DifferentialGradedModule.shift (dgExtRightBimodule K A₂).rightModule k).grading (p - k) := by
          change z.1 ∈ (dgExtRightBimodule K A₂).rightModule.grading (p - k + k)
          rw [sub_add_cancel]; exact z.2
        exact (dgExtRightBimoduleShiftRightIso (A₂ := A₂) K k).inv.map_grading (p - k) z.1 hz_sh
      have hL2 := H₁.map_smul d n (p - k) x a ⟨zSh, hz1⟩
      have hR1 := H₂.map_smul (d + -k) n p (dgExtShiftPiece K W k d x) a z
      have hR2 : (H₂.homogeneousEquiv (d + -k) (dgExtShiftPiece K W k d x)).val
          (((dgExtRightBimodule K A₂).leftAction.val.action n a).v p (p + n) (by omega) z).1 =
          ((d * k).negOnePow : ℤ) • (H₁.homogeneousEquiv d x).val
            ((dgExtRightBimoduleShiftRightIso (A₂ := A₂) K k).inv.toFun
              (((dgExtRightBimodule K A₂).leftAction.val.action n a).v p (p + n) (by omega) z).1) := by
        change (H₂.homogeneousEquiv _ ((H₂.homogeneousEquiv _).symm _)).val _ = _
        rw [LinearEquiv.apply_symm_apply]
        exact dgExtShiftHomEquiv_val_apply K W k d (H₁.homogeneousEquiv d x) _
      rw [hL1, hL2, hR1, hR2]
      rw [leftAction_val A₂ (tensorProduct A₁ A₂) (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂) n (p - k) a ⟨zSh, hz1⟩,
        leftAction_val A₂ (tensorProduct A₁ A₂) (dgExtRightBimodule K A₂) n p a z]
      let actSh : (K.M ⊗[R] Δ₂.M) →ₗ[R] (K.M ⊗[R] Δ₂.M) :=
        leftActionTotal A₂ (tensorProduct A₁ A₂)
          (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂).rightModule
          (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂).leftAction.val a.1
      let act0 : (K.M ⊗[R] Δ₂.M) →ₗ[R] (K.M ⊗[R] Δ₂.M) :=
        leftActionTotal A₂ (tensorProduct A₁ A₂)
          (dgExtRightBimodule K A₂).rightModule
          (dgExtRightBimodule K A₂).leftAction.val a.1
      have hact_diff : actSh z.1 = ((n * k).negOnePow : ℤ) • act0 z.1 := by
        have hz_span : (z.1 : K.M ⊗[R] Δ₂.M) ∈ dgExtGrading K Δ₂ p := z.2
        refine Submodule.span_induction
          (p := fun (w : K.M ⊗[R] Δ₂.M) _ ↦ actSh w = ((n * k).negOnePow : ℤ) • act0 w)
          ?_ (by rw [map_zero, map_zero, smul_zero])
          (fun u v _ _ hu hv ↦ by rw [map_add, map_add, smul_add, hu, hv])
          (fun c u _ hu ↦ by rw [map_smul, map_smul, hu, smul_comm c]) hz_span
        rintro _ ⟨q₁, q₂, m₁, b, hm₁, hb, _, rfl⟩
        have hm₁' : m₁ ∈ (DifferentialGradedModule.shift K k).grading (q₁ - k) := by
          change m₁ ∈ K.grading (q₁ - k + k); rwa [sub_add_cancel]
        have h1 : actSh (m₁ ⊗ₜ[R] b) =
            ((n * (q₁ - k)).negOnePow : ℤ) • (m₁ ⊗ₜ[R] (regToTensorEquiv A₂).symm (a.1 * regToTensorEquiv A₂ b) : K.M ⊗[R] Δ₂.M) :=
          dgExtRightBimodule_left_act (DifferentialGradedModule.shift K k) a ⟨m₁, hm₁'⟩ ⟨b, hb⟩
        have h2 : act0 (m₁ ⊗ₜ[R] b) =
            ((n * q₁).negOnePow : ℤ) • (m₁ ⊗ₜ[R] (regToTensorEquiv A₂).symm (a.1 * regToTensorEquiv A₂ b) : K.M ⊗[R] Δ₂.M) :=
          dgExtRightBimodule_left_act K a ⟨m₁, hm₁⟩ ⟨b, hb⟩
        rw [h1, h2, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
        have heq : (n * (q₁ - k)).negOnePow = (n * k + n * q₁).negOnePow := by
          rw [show n * k + n * q₁ = n * (q₁ - k) + 2 * (n * k) by ring,
            Int.negOnePow_add, Int.negOnePow_even (2 * (n * k)) ⟨n * k, by ring⟩, mul_one]
        rw [heq]
      have hact_g : (H₁.homogeneousEquiv d x).val (actSh z.1) =
          ((n * k).negOnePow : ℤ) • (H₁.homogeneousEquiv d x).val (act0 z.1) := by
        have hg1 : (H₁.homogeneousEquiv d x).val (actSh z.1) =
            (H₁.homogeneousEquiv d x).val (((n * k).negOnePow : ℤ) • act0 z.1) :=
          congrArg (H₁.homogeneousEquiv d x).val hact_diff
        exact hg1.trans (map_zsmul (H₁.homogeneousEquiv d x).val _ _)
      change (((d + n) * k).negOnePow : ℤ) • (H₁.homogeneousEquiv d x).val (actSh z.1) =
        ((d * k).negOnePow : ℤ) • (H₁.homogeneousEquiv d x).val (act0 z.1)
      rw [hact_g, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
      have hsign : ((d + n) * k + n * k).negOnePow = (d * k).negOnePow := by
        rw [show (d + n) * k + n * k = d * k + 2 * (n * k) by ring,
          Int.negOnePow_add, Int.negOnePow_even (2 * (n * k)) ⟨n * k, by ring⟩, mul_one]
      rw [hsign]

private lemma dgExtShiftFwdLin_d {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} A₁)
    (W : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ A₂)) (k : ℤ)
    (x : (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂) W).module.M) :
    dgExtShiftFwdLin K W k ((homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂) W).module.d x) =
      (DifferentialGradedModule.shift (homPresentation (dgExtRightBimodule K A₂) W).module (-k)).d (dgExtShiftFwdLin K W k x) := by
  let Δ₂ := toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)
  let H₁ := homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂) W
  let H₂ := homPresentation (dgExtRightBimodule K A₂) W
  let σ := dgExtModule_shift_left_iso K Δ₂ k
  induction x using DirectSum.Decomposition.inductionOn H₁.module.grading with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | @homogeneous d x =>
    have hdx : H₁.module.d x.1 ∈ H₁.module.grading (d + 1) := H₁.module.d_mem d x.1 x.2
    have hdp : (DifferentialGradedModule.shift H₂.module (-k)).d (dgExtShiftPiece K W k d x : (DifferentialGradedModule.shift H₂.module (-k)).M) ∈
        (DifferentialGradedModule.shift H₂.module (-k)).grading (d + 1) :=
      (DifferentialGradedModule.shift H₂.module (-k)).d_mem d _ (dgExtShiftPiece K W k d x).2
    rw [dgExtShiftFwdLin_hom K W k (d + 1) ⟨_, hdx⟩, dgExtShiftFwdLin_hom K W k d x]
    have hdeg : (d + 1) + -k = (d + -k) + 1 := by omega
    refine homModule_val_ext (dgExtRightBimodule K A₂) W hdeg
      (dgExtShiftPiece K W k (d + 1) ⟨_, hdx⟩)
      (⟨(DifferentialGradedModule.shift H₂.module (-k)).d (dgExtShiftPiece K W k d x : (DifferentialGradedModule.shift H₂.module (-k)).M),
        mem_grading_congr hdeg hdp⟩ : H₂.module.grading ((d + -k) + 1)) ?_
    intro p z
    let zSh : (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂).rightModule.M :=
      (dgExtRightBimoduleShiftRightIso (A₂ := A₂) K k).inv.toFun z.1
    have hL1 : (H₂.homogeneousEquiv ((d + 1) + -k) (dgExtShiftPiece K W k (d + 1) ⟨_, hdx⟩)).val z.1 =
        (((d + 1) * k).negOnePow : ℤ) • (H₁.homogeneousEquiv (d + 1) ⟨_, hdx⟩).val zSh := by
      change (H₂.homogeneousEquiv _ ((H₂.homogeneousEquiv _).symm _)).val z.1 = _
      rw [LinearEquiv.apply_symm_apply]
      exact dgExtShiftHomEquiv_val_apply K W k (d + 1) (H₁.homogeneousEquiv (d + 1) ⟨_, hdx⟩) z.1
    have hL2 := congrArg (fun u : HomogeneousMap (tensorProduct A₁ A₂) _ W (d + 1) ↦ u.val zSh)
      (H₁.map_d d x)
    have hR_shift : (⟨(DifferentialGradedModule.shift H₂.module (-k)).d (dgExtShiftPiece K W k d x).1,
        mem_grading_congr hdeg hdp⟩ : H₂.module.grading ((d + -k) + 1)) =
        ((-k).negOnePow : ℤ) • (⟨H₂.module.d (dgExtShiftPiece K W k d x).1,
          H₂.module.d_mem (d + -k) _ (dgExtShiftPiece K W k d x).2⟩ : H₂.module.grading ((d + -k) + 1)) := by
      apply Subtype.ext; rfl
    rw [hR_shift, map_zsmul]
    have hR2 := congrArg (fun u : HomogeneousMap (tensorProduct A₁ A₂) _ W ((d + -k) + 1) ↦ u.val z.1)
      (H₂.map_d (d + -k) (dgExtShiftPiece K W k d x))
    have hR3 : ∀ w : (dgExtRightBimodule K A₂).rightModule.M,
        (H₂.homogeneousEquiv (d + -k) (dgExtShiftPiece K W k d x)).val w =
          ((d * k).negOnePow : ℤ) • (H₁.homogeneousEquiv d x).val
            ((dgExtRightBimoduleShiftRightIso (A₂ := A₂) K k).inv.toFun w) := fun w ↦ by
      change (H₂.homogeneousEquiv _ ((H₂.homogeneousEquiv _).symm _)).val w = _
      rw [LinearEquiv.apply_symm_apply]
      exact dgExtShiftHomEquiv_val_apply K W k d (H₁.homogeneousEquiv d x) w
    have hd_diff : (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂).rightModule.d zSh =
        (k.negOnePow : ℤ) • (dgExtRightBimoduleShiftRightIso (A₂ := A₂) K k).inv.toFun
          ((dgExtRightBimodule K A₂).rightModule.d z.1) := by
      have hinv_d := LinearMap.congr_fun (dgExtRightBimoduleShiftRightIso (A₂ := A₂) K k).inv.map_d z.1
      change (dgExtRightBimoduleShiftRightIso (A₂ := A₂) K k).inv.toFun
          ((k.negOnePow : ℤ) • (dgExtRightBimodule K A₂).rightModule.d z.1) =
        (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂).rightModule.d zSh at hinv_d
      rw [map_zsmul] at hinv_d
      exact hinv_d.symm
    change (((H₂.homogeneousEquiv ((d + 1) + -k) (dgExtShiftPiece K W k (d + 1) ⟨_, hdx⟩)).val z.1) : W.M) =
      ((-k).negOnePow : ℤ) • (H₂.homogeneousEquiv ((d + -k) + 1) ⟨H₂.module.d (dgExtShiftPiece K W k d x).1, _⟩).val z.1
    rw [hL1]
    change (((d + 1) * k).negOnePow : ℤ) •
        (H₁.homogeneousEquiv (d + 1) (H₁.module.gradedDifferential d x)).val zSh =
      ((-k).negOnePow : ℤ) •
        (H₂.homogeneousEquiv ((d + -k) + 1)
          (H₂.module.gradedDifferential (d + -k) (dgExtShiftPiece K W k d x))).val z.1
    rw [hL2, hR2]
    change (((d + 1) * k).negOnePow : ℤ) •
        (W.d ((H₁.homogeneousEquiv d x).val zSh) -
          gradedSign R d • (H₁.homogeneousEquiv d x).val
            ((dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂).rightModule.d zSh)) =
      ((-k).negOnePow : ℤ) •
        (W.d ((H₂.homogeneousEquiv (d + -k) (dgExtShiftPiece K W k d x)).val z.1) -
          gradedSign R (d + -k) • (H₂.homogeneousEquiv (d + -k) (dgExtShiftPiece K W k d x)).val
            ((dgExtRightBimodule K A₂).rightModule.d z.1))
    rw [hR3 z.1, hR3 ((dgExtRightBimodule K A₂).rightModule.d z.1), hd_diff]
    have hgs : ∀ (n : ℤ) (w : W.M), gradedSign R n • w = (n.negOnePow : ℤ) • w := fun n w ↦ by
      rw [gradedSign_eq_negOnePow n, Int.cast_smul_eq_zsmul]
    simp only [LinearMap.smul_apply, map_zsmul, hgs, smul_sub, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    have h1 : ((d + 1) * k).negOnePow = (-k + d * k).negOnePow := by
      rw [show (d + 1) * k = (-k + d * k) + 2 * k by ring, Int.negOnePow_add,
        Int.negOnePow_even (2 * k) ⟨k, by ring⟩, mul_one]
    have h2 : ((d + 1) * k + (d + k)).negOnePow = (-k + (d + -k + d * k)).negOnePow := by
      rw [show (d + 1) * k + (d + k) = (-k + (d + -k + d * k)) + 2 * (2 * k) by ring,
        Int.negOnePow_add, Int.negOnePow_even (2 * (2 * k)) ⟨2 * k, by ring⟩, mul_one]
    rw [h1, h2]

/-- Degree-shift comparison on `homPresentation (dgExtRightBimodule (shift K k) A₂) W`:
`Hom(K[k] ⊠ Δ₂, W) ≅ Hom(K ⊠ Δ₂, W)[-k]` as right DG `A₂`-modules. -/
@[no_expose] def homPresentation_dgExtRightBimodule_shift_iso {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    (K : DifferentialGradedModule.{0, 0, 0} A₁)
    (W : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ A₂)) (k : ℤ) :
    (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂) W).module ≅
      DifferentialGradedModule.shift (homPresentation (dgExtRightBimodule K A₂) W).module (-k) := by
  have hleft : ∀ x, dgExtShiftInvLin K W k (dgExtShiftFwdLin K W k x) = x := fun x ↦ by
    induction x using DirectSum.Decomposition.inductionOn
        (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂) W).module.grading with
    | zero => rw [map_zero, map_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | @homogeneous d x =>
      rw [dgExtShiftFwdLin_hom K W k d x, dgExtShiftInvLin_hom K W k d (dgExtShiftPiece K W k d x),
        LinearEquiv.symm_apply_apply]
  have hright : ∀ y, dgExtShiftFwdLin K W k (dgExtShiftInvLin K W k y) = y := fun y ↦ by
    induction y using DirectSum.Decomposition.inductionOn
        (DifferentialGradedModule.shift (homPresentation (dgExtRightBimodule K A₂) W).module (-k)).grading with
    | zero => rw [map_zero, map_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | @homogeneous d y =>
      rw [dgExtShiftInvLin_hom K W k d y, dgExtShiftFwdLin_hom K W k d ((dgExtShiftPiece K W k d).symm y),
        LinearEquiv.apply_symm_apply]
  exact
    { hom :=
        { toFun := dgExtShiftFwdLin K W k
          map_grading := fun d x hx ↦ by
            rw [dgExtShiftFwdLin_hom K W k d ⟨x, hx⟩]; exact (dgExtShiftPiece K W k d ⟨x, hx⟩).2
          map_smul := dgExtShiftFwdLin_smul K W k
          map_d := LinearMap.ext (dgExtShiftFwdLin_d K W k) }
      inv :=
        { toFun := dgExtShiftInvLin K W k
          map_grading := fun d y hy ↦ by
            rw [dgExtShiftInvLin_hom K W k d ⟨y, hy⟩]; exact ((dgExtShiftPiece K W k d).symm ⟨y, hy⟩).2
          map_smul := fun y a ↦ by
            let _ := (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂) W).module.rmodule
            let _ := (DifferentialGradedModule.shift (homPresentation (dgExtRightBimodule K A₂) W).module (-k)).rmodule
            have h1 := dgExtShiftFwdLin_smul K W k (dgExtShiftInvLin K W k y) a
            rw [hright y] at h1
            exact (congrArg (dgExtShiftInvLin K W k) h1).symm.trans (hleft _)
          map_d := LinearMap.ext fun y ↦ by
            have h1 := dgExtShiftFwdLin_d K W k (dgExtShiftInvLin K W k y)
            rw [hright y] at h1
            exact (congrArg (dgExtShiftInvLin K W k) h1).symm.trans (hleft _) }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hleft)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hright) }

/-- Finite direct sum on the left of `homPresentation (dgExtRightBimodule - A₂) W`:
`Hom((⨁_s F s) ⊠ Δ₂, W) ≅ ⨁_s Hom(F s ⊠ Δ₂, W)` for finite `Fin m`. -/
@[no_expose] def homPresentation_dgExtRightBimodule_directSum_iso {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    {m : ℕ} (F : Fin m → DifferentialGradedModule.{0, 0, 0} A₁)
    (W : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ A₂)) :
    (homPresentation (dgExtRightBimodule (directSumObj F) A₂) W).module ≅
      directSumObj (fun s : Fin m ↦ (homPresentation (dgExtRightBimodule (F s) A₂) W).module) := by
  let H := fun s : Fin m ↦ (homPresentation (dgExtRightBimodule (F s) A₂) W).module
  let injB (s : Fin m) : dgExtRightBimodule (F s) A₂ ⟶ dgExtRightBimodule (directSumObj F) A₂ :=
    dgExtRightBimoduleMap (directSumInj F s)
  let projB (s : Fin m) : dgExtRightBimodule (directSumObj F) A₂ ⟶ dgExtRightBimodule (F s) A₂ :=
    dgExtRightBimoduleMap (directSumProj F s)
  let fwdLin : (homPresentation (dgExtRightBimodule (directSumObj F) A₂) W).module.M →ₗ[R] (directSumObj H).M :=
    ∑ s : Fin m, (DirectSum.lof R (Fin m) (fun l ↦ (H l).M) s).comp (precompModuleHom (injB s) W).toFun
  have hfwdLin : ∀ x, fwdLin x =
      ∑ s : Fin m, DirectSum.of (fun l ↦ (H l).M) s ((precompModuleHom (injB s) W).toFun x) := fun x ↦ by
    simp only [fwdLin, LinearMap.sum_apply, LinearMap.comp_apply, DirectSum.lof_eq_of]
  let fwd : (homPresentation (dgExtRightBimodule (directSumObj F) A₂) W).module ⟶ directSumObj H :=
    { toFun := fwdLin
      map_smul := fun x a ↦ by
        let _ := (homPresentation (dgExtRightBimodule (directSumObj F) A₂) W).module.rmodule
        let _ := (directSumObj H).rmodule
        rw [hfwdLin, hfwdLin, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        apply DirectSum.ext; intro l
        rw [DirectSum.smul_apply]
        by_cases hls : l = s
        · subst hls
          rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
          exact (precompModuleHom (injB l) W).map_smul x a
        · rw [DirectSum.of_eq_of_ne _ _ _ hls, DirectSum.of_eq_of_ne _ _ _ hls, smul_zero]
      map_grading := fun n x hx ↦ by
        intro l
        rw [hfwdLin, DirectSum.sum_apply, Finset.sum_eq_single l]
        · rw [DirectSum.of_eq_same]; exact (precompModuleHom (injB l) W).map_grading n x hx
        · intro s _ hsl; rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hsl)]
        · intro hnot; exact absurd (Finset.mem_univ l) hnot
      map_d := LinearMap.ext fun x ↦ by
        change fwdLin _ = directSumD H (fwdLin x)
        rw [hfwdLin, hfwdLin, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [directSumD_of]; congr 1
        exact LinearMap.congr_fun (precompModuleHom (injB s) W).map_d x }
  let bwd : directSumObj H ⟶ (homPresentation (dgExtRightBimodule (directSumObj F) A₂) W).module :=
    directSumDesc H (fun s ↦ precompModuleHom (projB s) W)
  have hsum_id : ∑ s : Fin m, (directSumProj F s ≫ directSumInj F s) = 𝟙 (directSumObj F) :=
    directSum_sum_proj_comp_inj F
  have hfb : fwd ≫ bwd = 𝟙 _ := by
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
    induction x using DirectSum.Decomposition.inductionOn
        (homPresentation (dgExtRightBimodule (directSumObj F) A₂) W).module.grading with
    | zero => rw [map_zero, map_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | @homogeneous p g =>
      have hterm : ∀ s : Fin m,
          bwd.toFun (DirectSum.of (fun l ↦ (H l).M) s ((precompModuleHom (injB s) W).toFun g.1)) =
            (precompModuleHom (projB s ≫ injB s) W).toFun g.1 := fun s ↦ by
        have h1 := congrArg (fun u : H s ⟶ _ ↦ u.toFun ((precompModuleHom (injB s) W).toFun g.1))
          (directSumInj_comp_directSumDesc H (fun t ↦ precompModuleHom (projB t) W) s)
        rw [precompModuleHom_comp]
        exact h1
      change bwd.toFun (fwdLin g.1) = g.1
      rw [hfwdLin, map_sum]
      simp_rw [hterm]
      let gs (s : Fin m) : (homPresentation (dgExtRightBimodule (directSumObj F) A₂) W).module.grading p :=
        (precompModuleHom (projB s ≫ injB s) W).gradedMap p g
      have hsum : ∑ s : Fin m, (precompModuleHom (projB s ≫ injB s) W).toFun g.1 =
          ((∑ s : Fin m, gs s : (homPresentation (dgExtRightBimodule (directSumObj F) A₂) W).module.grading p) :
            (homPresentation (dgExtRightBimodule (directSumObj F) A₂) W).module.M) := by
        rw [Submodule.coe_sum]; rfl
      rw [hsum]
      refine homModule_val_ext (dgExtRightBimodule (directSumObj F) A₂) W (rfl : p = p)
        (∑ s : Fin m, gs s) g fun k z ↦ ?_
      rw [map_sum, Submodule.coe_sum, LinearMap.sum_apply]
      have hz_sum : (z.1 : (directSumObj F).M ⊗[R] (toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)).M) =
          ∑ s : Fin m, (projB s ≫ injB s).rightHom.toFun z.1 := by
        let Δ₂ := toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)
        let f_s (s : Fin m) : ((directSumObj F).M ⊗[R] Δ₂.M) →ₗ[R] ((directSumObj F).M ⊗[R] Δ₂.M) :=
          (projB s ≫ injB s).rightHom.toFun
        let fsum : ((directSumObj F).M ⊗[R] Δ₂.M) →ₗ[R] ((directSumObj F).M ⊗[R] Δ₂.M) :=
          ∑ s : Fin m, f_s s
        have hfsum_apply : ∀ w : (directSumObj F).M ⊗[R] Δ₂.M, fsum w = ∑ s : Fin m, f_s s w :=
          fun w ↦ LinearMap.sum_apply Finset.univ f_s w
        have hlin : fsum = LinearMap.id := by
          refine TensorProduct.ext' fun a b ↦ ?_
          rw [hfsum_apply, LinearMap.id_apply]
          have h1 : ∀ s : Fin m, f_s s (a ⊗ₜ[R] b) =
              ((directSumProj F s ≫ directSumInj F s).toFun a) ⊗ₜ[R] b := fun _ ↦ rfl
          simp_rw [h1, ← TensorProduct.sum_tmul]
          have ha' : (∑ s : Fin m, (directSumProj F s ≫ directSumInj F s).toFun a) = a := by
            have := congrArg (fun u : directSumObj F ⟶ directSumObj F ↦ u.toFun a) hsum_id
            rwa [dgHom_finset_sum_toFun] at this
          rw [ha']
        have hval : (z.1 : (directSumObj F).M ⊗[R] Δ₂.M) = fsum z.1 :=
          (LinearMap.congr_fun hlin z.1).symm
        exact hval.trans (hfsum_apply z.1)
      have hterm_val : ∀ s : Fin m,
          (((homPresentation (dgExtRightBimodule (directSumObj F) A₂) W).homogeneousEquiv p (gs s)).val z.1 : W.M) =
            ((homPresentation (dgExtRightBimodule (directSumObj F) A₂) W).homogeneousEquiv p g).val
              ((projB s ≫ injB s).rightHom.toFun z.1) := fun s ↦ by
        have hpre := precompModuleHom_apply_grading (projB s ≫ injB s) W p g
        have hgs_eq : gs s = precompGraded (projB s ≫ injB s) _ _ p g := Subtype.ext hpre
        rw [hgs_eq]
        exact congrArg (fun u : HomogeneousMap _ _ W p ↦ u.val z.1)
          (((homPresentation _ W).homogeneousEquiv p).apply_symm_apply _)
      simp_rw [hterm_val, ← map_sum, ← hz_sum]
  have hbf : bwd ≫ fwd = 𝟙 (directSumObj H) := by
    apply DifferentialGradedModule.Hom.ext
    refine DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun x ↦ ?_
    have hbj : bwd.toFun (DirectSum.of (fun l ↦ (H l).M) j x) = (precompModuleHom (projB j) W).toFun x :=
      congrArg (fun u : H j ⟶ _ ↦ u.toFun x)
        (directSumInj_comp_directSumDesc H (fun l ↦ precompModuleHom (projB l) W) j)
    change fwdLin (bwd.toFun (DirectSum.of (fun l ↦ (H l).M) j x)) =
      DirectSum.of (fun l ↦ (H l).M) j x
    rw [hbj, hfwdLin, Finset.sum_eq_single j]
    · congr 1
      change (precompModuleHom (projB j) W ≫ precompModuleHom (injB j) W).toFun x = x
      rw [← precompModuleHom_comp]
      have hji : injB j ≫ projB j = 𝟙 (dgExtRightBimodule (F j) A₂) := by
        rw [← dgExtRightBimoduleMap_comp, directSumInj_comp_proj, dgExtRightBimoduleMap_id]
      rw [hji, precompModuleHom_id]; rfl
    · intro s _ hsj
      change DirectSum.of (fun l ↦ (H l).M) s
        ((precompModuleHom (projB j) W ≫ precompModuleHom (injB s) W).toFun x) = 0
      rw [← precompModuleHom_comp]
      have h0_toFun : ∀ z : (dgExtRightBimodule (F s) A₂).rightModule.M,
          (injB s ≫ projB j).rightHom.toFun z = 0 := by
        let Δ₂ := toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)
        let f : ((F s).M ⊗[R] Δ₂.M) →ₗ[R] ((F j).M ⊗[R] Δ₂.M) := (injB s ≫ projB j).rightHom.toFun
        have hlin : f = 0 := by
          refine TensorProduct.ext' fun a b ↦ ?_
          change ((directSumProj F j).toFun ((directSumInj F s).toFun a)) ⊗ₜ[R] b = 0
          have h0' : (directSumProj F j).toFun ((directSumInj F s).toFun a) = 0 := by
            change (DirectSum.of (fun l ↦ (F l).M) s a) j = 0
            exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hsj)
          rw [h0', TensorProduct.zero_tmul]
        exact fun z ↦ LinearMap.congr_fun hlin z
      have hp0 : (precompModuleHom (injB s ≫ projB j) W).toFun x = 0 := by
        clear hbj
        induction x using DirectSum.Decomposition.inductionOn (H j).grading with
        | zero => rw [map_zero]
        | add u v hu hv => rw [map_add, hu, hv, add_zero]
        | @homogeneous p g =>
          rw [precompModuleHom_apply_grading]
          refine homModule_val_ext (dgExtRightBimodule (F s) A₂) W (rfl : p = p)
            _ 0 fun _ z ↦ ?_
          have hval : (((homPresentation (dgExtRightBimodule (F s) A₂) W).homogeneousEquiv p
              (precompGraded (injB s ≫ projB j) _ _ p g)).val z.1 : W.M) =
            ((homPresentation (dgExtRightBimodule (F j) A₂) W).homogeneousEquiv p g).val
              ((injB s ≫ projB j).rightHom.toFun z.1) :=
            congrArg (fun u : HomogeneousMap _ _ W p ↦ u.val z.1)
              (((homPresentation _ W).homogeneousEquiv p).apply_symm_apply _)
          rw [hval, h0_toFun, map_zero, map_zero]; rfl
      rw [hp0, map_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  exact ⟨fwd, bwd, hfb, hbf⟩

set_option maxRecDepth 2000 in
private def dgExtHomMap0 {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    {M₁ N₁ : DifferentialGradedModule.{0, 0, 0} A₁}
    (φ : M₁.M →ₗ[R] N₁.M)
    (hgr : ∀ (n : ℤ) (x : M₁.M), x ∈ M₁.grading n → φ x ∈ N₁.grading n)
    (hsmul : ∀ (a : A₁.A) (x : M₁.M), φ (rightMulLin M₁ a x) = rightMulLin N₁ a (φ x)) :
    HomogeneousMap (tensorProduct A₁ A₂)
      (dgExtRightBimodule M₁ A₂).rightModule (dgExtRightBimodule N₁ A₂).rightModule 0 :=
  let Δ₂ := toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)
  ⟨TensorProduct.map φ LinearMap.id,
   fun i z hz ↦ by
     rw [add_zero]
     refine Submodule.span_induction (p := fun w _ ↦ TensorProduct.map φ LinearMap.id w ∈ dgExtGrading N₁ Δ₂ i)
       ?_ (by rw [map_zero]; exact zero_mem _)
       (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
       (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hz
     rintro _ ⟨p, q, x, b, hx, hb, hpq, rfl⟩
     rw [TensorProduct.map_tmul, ← hpq]
     exact dgExtTmul_mem N₁ Δ₂ (hgr p x hx) hb,
   fun c z ↦ by
     let M1 := (dgExtRightBimodule M₁ A₂).rightModule
     let M2 := (dgExtRightBimodule N₁ A₂).rightModule
     let fLin : M1.M →ₗ[R] M2.M := TensorProduct.map φ LinearMap.id
     change fLin (rightMulLin M1 c z) = rightMulLin M2 c (fLin z)
     induction c using dgaTensor_induction A₁ A₂ with
     | hzero =>
       rw [rightMulLin_zero M1 z, rightMulLin_zero M2 (fLin z), map_zero]
     | hadd c₁ c₂ h₁ h₂ =>
       rw [rightMulLin_add M1 c₁ c₂ z, rightMulLin_add M2 c₁ c₂ (fLin z), map_add, h₁, h₂]
     | htmul r s c₁ c₂ =>
       let cc : (tensorProduct A₁ A₂).A := GradedTensorProduct.of R A₁.grading A₂.grading (c₁.1 ⊗ₜ[R] c₂.1)
       let lhsLin : (M₁.M ⊗[R] Δ₂.M) →ₗ[R] M2.M := fLin.comp (rightMulLin M1 cc)
       let rhsLin : (M₁.M ⊗[R] Δ₂.M) →ₗ[R] M2.M := (rightMulLin M2 cc).comp fLin
       have hlin : lhsLin = rhsLin := by
         refine TensorProduct.ext' fun x b ↦ ?_
         induction b using DirectSum.Decomposition.inductionOn Δ₂.grading with
         | zero =>
           change lhsLin (x ⊗ₜ[R] 0) = rhsLin (x ⊗ₜ[R] 0)
           rw [TensorProduct.tmul_zero, map_zero, map_zero]
         | add u v hu hv =>
           change lhsLin (x ⊗ₜ[R] (u + v)) = rhsLin (x ⊗ₜ[R] (u + v))
           rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
         | @homogeneous q b =>
           change fLin (rightMulLin M1 cc (x ⊗ₜ[R] b.1)) = rightMulLin M2 cc (fLin (x ⊗ₜ[R] b.1))
           have h1 := dgExtRightBimodule_right_act M₁ r c₁ c₂.1 x b
           have h2 := dgExtRightBimodule_right_act N₁ r c₁ c₂.1 (φ x) b
           have hf : fLin (x ⊗ₜ[R] b.1) = φ x ⊗ₜ[R] b.1 := rfl
           rw [hf, h1, h2]
           change TensorProduct.map φ LinearMap.id (((r * q).negOnePow : ℤ) • _) = _
           rw [map_zsmul]
           congr 1
           change φ (rightMulLin M₁ c₁.1 x) ⊗ₜ[R] _ = (rightMulLin N₁ c₁.1 (φ x)) ⊗ₜ[R] _
           rw [hsmul]; rfl
       exact LinearMap.congr_fun hlin z⟩

/-- Short exact sequence of right DG `A₂`-modules obtained by applying `homPresentation (- ⊠ Δ₂) W`
to a mapping cone `coneModule f` of a morphism `f : K ⟶ L` in `Mod^{dg}_{A₁}`. -/
theorem exists_distTriang_homPresentation_dgExtRightBimodule_cone
    {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    {K L : DifferentialGradedModule.{0, 0, 0} A₁} (f : K ⟶ L)
    (W : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ A₂)) :
    let H_K1 := (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W).module
    let H_C := (homPresentation (dgExtRightBimodule (coneModule f) A₂) W).module
    let H_L := (homPresentation (dgExtRightBimodule L A₂) W).module
    ∃ (α : H_K1 ⟶ H_C) (β : H_C ⟶ H_L) (δ : (toD' A₂).obj H_L ⟶ ((toD' A₂).obj H_K1)⟦(1 : ℤ)⟧),
      Triangle.mk ((toD' A₂).map α) ((toD' A₂).map β) δ ∈ distTriang (derivedCategory' A₂) := by
  let cF := DifferentialGradedModule.cone f
  let ι : L ⟶ coneModule f := cF.inclusion
  let π : coneModule f ⟶ DifferentialGradedModule.shift K 1 := cF.projection
  let ιB : dgExtRightBimodule L A₂ ⟶ dgExtRightBimodule (coneModule f) A₂ :=
    dgExtRightBimoduleMap ι
  let πB : dgExtRightBimodule (coneModule f) A₂ ⟶ dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂ :=
    dgExtRightBimoduleMap π
  let α := precompModuleHom πB W
  let β := precompModuleHom ιB W
  have hαβ : α ≫ β = 0 := by
    have hcomp_toFun : ∀ z : (dgExtRightBimodule L A₂).rightModule.M,
        (ιB ≫ πB).rightHom.toFun z = 0 := by
      let Δ₂ := toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)
      let fcomp : (L.M ⊗[R] Δ₂.M) →ₗ[R] ((DifferentialGradedModule.shift K 1).M ⊗[R] Δ₂.M) :=
        (ιB ≫ πB).rightHom.toFun
      have hlin : fcomp = 0 := by
        refine TensorProduct.ext' fun x y ↦ ?_
        change (π.toFun (ι.toFun x)) ⊗ₜ[R] y = 0
        have h0 : π.toFun (ι.toFun x) = 0 := by
          change (cF.coordinates (cF.coordinates.symm (x, 0))).2 = 0
          rw [LinearEquiv.apply_symm_apply]
        rw [h0, TensorProduct.zero_tmul]
      exact fun z ↦ LinearMap.congr_fun hlin z
    change precompModuleHom πB W ≫ precompModuleHom ιB W = 0
    rw [← precompModuleHom_comp]
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
    change (precompModuleHom (ιB ≫ πB) W).toFun x = 0
    induction x using DirectSum.Decomposition.inductionOn
        (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W).module.grading with
    | zero => rw [map_zero]
    | add u v hu hv => rw [map_add, hu, hv, add_zero]
    | @homogeneous p g =>
      rw [precompModuleHom_apply_grading]
      refine homModule_val_ext (dgExtRightBimodule L A₂) W (rfl : p = p) _ 0 fun _ z ↦ ?_
      have hval : (((homPresentation (dgExtRightBimodule L A₂) W).homogeneousEquiv p
          (precompGraded (ιB ≫ πB) _ _ p g)).val z.1 : W.M) =
        ((homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W).homogeneousEquiv p g).val
          ((ιB ≫ πB).rightHom.toFun z.1) :=
        congrArg (fun u : HomogeneousMap _ _ W p ↦ u.val z.1)
          (((homPresentation _ W).homogeneousEquiv p).apply_symm_apply _)
      rw [hval, hcomp_toFun, map_zero, map_zero]; rfl
  -- Graded right-`(A₁ ⊗ A₂)`-linear splittings `sec_K : K[1] ⊠ Δ₂ → cone f ⊠ Δ₂` and `ret_L : cone f ⊠ Δ₂ → L ⊠ Δ₂`!
  let Δ₂ := toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)
  let sK_lin : (DifferentialGradedModule.shift K 1).M →ₗ[R] (coneModule f).M :=
    { toFun := fun x ↦ cF.coordinates.symm (0, x)
      map_add' := fun x₁ x₂ ↦ by
        rw [show ((0 : L.M), x₁ + x₂) = (0, x₁) + (0, x₂) from by ext <;> simp, map_add]
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, show ((0 : L.M), r • x) = r • (0, x) from by ext <;> simp, map_smul] }
  let rL_lin : (coneModule f).M →ₗ[R] L.M :=
    { toFun := fun z ↦ (cF.coordinates z).1
      map_add' := fun z₁ z₂ ↦ by rw [map_add]; rfl
      map_smul' := fun r z ↦ by rw [map_smul]; rfl }
  have hsK_smul : ∀ (a : A₁.A) (x : (DifferentialGradedModule.shift K 1).M),
      sK_lin (rightMulLin (DifferentialGradedModule.shift K 1) a x) =
        rightMulLin (coneModule f) a (sK_lin x) := fun a x ↦ by
    apply cF.coordinates.injective
    simp only [sK_lin, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
    change (0, rightMulLin (DifferentialGradedModule.shift K 1) a x) =
      (rightMulLin L a (cF.coordinates (cF.coordinates.symm (0, x))).1,
       rightMulLin (DifferentialGradedModule.shift K 1) a (cF.coordinates (cF.coordinates.symm (0, x))).2)
    rw [LinearEquiv.apply_symm_apply, map_zero]
  have hrL_smul : ∀ (a : A₁.A) (z : (coneModule f).M),
      rL_lin (rightMulLin (coneModule f) a z) = rightMulLin L a (rL_lin z) := fun _ _ ↦ rfl
  have hsK_gr : ∀ (n : ℤ) (x : (DifferentialGradedModule.shift K 1).M),
      x ∈ (DifferentialGradedModule.shift K 1).grading n → sK_lin x ∈ (coneModule f).grading n := fun n x hx ↦ by
    rw [cF.grading_iff]; simp only [sK_lin, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
    exact ⟨zero_mem _, hx⟩
  have hrL_gr : ∀ (n : ℤ) (z : (coneModule f).M),
      z ∈ (coneModule f).grading n → rL_lin z ∈ L.grading n := fun n z hz ↦ (cF.grading_iff n z).mp hz |>.1
  have hπ_sK : ∀ x, π.toFun (sK_lin x) = x := fun x ↦ by
    change (cF.coordinates (cF.coordinates.symm (0, x))).2 = x
    rw [LinearEquiv.apply_symm_apply]
  have hrL_ι : ∀ y, rL_lin (ι.toFun y) = y := fun y ↦ by
    change (cF.coordinates (cF.coordinates.symm (y, 0))).1 = y
    rw [LinearEquiv.apply_symm_apply]
  have hsplit_cone : ∀ z : (coneModule f).M, z = ι.toFun (rL_lin z) + sK_lin (π.toFun z) := fun z ↦ by
    apply cF.coordinates.injective
    rw [map_add]
    change cF.coordinates z =
      cF.coordinates (cF.coordinates.symm ((cF.coordinates z).1, 0)) +
      cF.coordinates (cF.coordinates.symm (0, (cF.coordinates z).2))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    ext <;> simp
  let sK_ext : HomogeneousMap (tensorProduct A₁ A₂)
      (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂).rightModule
      (dgExtRightBimodule (coneModule f) A₂).rightModule 0 :=
    dgExtHomMap0 sK_lin hsK_gr hsK_smul
  let rL_ext : HomogeneousMap (tensorProduct A₁ A₂)
      (dgExtRightBimodule (coneModule f) A₂).rightModule
      (dgExtRightBimodule L A₂).rightModule 0 :=
    dgExtHomMap0 rL_lin hrL_gr hrL_smul
  have hπB_sK : ∀ z, πB.rightHom.toFun (sK_ext.val z) = z := by
    let fcomp : ((DifferentialGradedModule.shift K 1).M ⊗[R] Δ₂.M) →ₗ[R] ((DifferentialGradedModule.shift K 1).M ⊗[R] Δ₂.M) :=
      πB.rightHom.toFun.comp sK_ext.val
    have hlin : fcomp = LinearMap.id := by
      refine TensorProduct.ext' fun x b ↦ ?_
      simp only [fcomp, LinearMap.comp_apply, LinearMap.id_apply, sK_ext, dgExtHomMap0]
      change (π.toFun (sK_lin x)) ⊗ₜ[R] b = x ⊗ₜ[R] b
      rw [hπ_sK]
    exact fun z ↦ LinearMap.congr_fun hlin z
  have hrL_ιB : ∀ z, rL_ext.val (ιB.rightHom.toFun z) = z := by
    let fcomp : (L.M ⊗[R] Δ₂.M) →ₗ[R] (L.M ⊗[R] Δ₂.M) := rL_ext.val.comp ιB.rightHom.toFun
    have hlin : fcomp = LinearMap.id := by
      refine TensorProduct.ext' fun y b ↦ ?_
      simp only [fcomp, LinearMap.comp_apply, LinearMap.id_apply, rL_ext, dgExtHomMap0]
      change (rL_lin (ι.toFun y)) ⊗ₜ[R] b = y ⊗ₜ[R] b
      rw [hrL_ι]
    exact fun z ↦ LinearMap.congr_fun hlin z
  have hsplit_ext : ∀ z : (dgExtRightBimodule (coneModule f) A₂).rightModule.M,
      z = ιB.rightHom.toFun (rL_ext.val z) + sK_ext.val (πB.rightHom.toFun z) := by
    let fsum : ((coneModule f).M ⊗[R] Δ₂.M) →ₗ[R] ((coneModule f).M ⊗[R] Δ₂.M) :=
      (ιB.rightHom.toFun.comp rL_ext.val) + (sK_ext.val.comp πB.rightHom.toFun)
    have hlin : LinearMap.id = fsum := by
      refine TensorProduct.ext' fun z b ↦ ?_
      simp only [fsum, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
        rL_ext, sK_ext, dgExtHomMap0]
      change z ⊗ₜ[R] b = (ι.toFun (rL_lin z)) ⊗ₜ[R] b + (sK_lin (π.toFun z)) ⊗ₜ[R] b
      rw [← TensorProduct.add_tmul, ← hsplit_cone z]
    exact fun z ↦ LinearMap.congr_fun hlin z
  -- Check exactness of `0 → H_K1 →[α] H_C →[β] H_L → 0`!
  have hα_inj : Function.Injective α.toFun := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hcomp : ∀ n : ℤ,
        DirectSum.decomposeLinearEquiv
          (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W).module.grading x n = 0 := by
      intro n
      let xn := DirectSum.decomposeLinearEquiv
        (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W).module.grading x n
      have hα_xn : α.toFun xn.1 = 0 := by
        have hdecomp : DirectSum.decomposeLinearEquiv
            (homPresentation (dgExtRightBimodule (coneModule f) A₂) W).module.grading (α.toFun x) n =
            ⟨α.toFun xn.1, α.map_grading n xn.1 xn.2⟩ := by
          classical
          have hx_sum := (DirectSum.sum_support_decompose
            (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W).module.grading x).symm
          conv_lhs => rw [hx_sum, map_sum, map_sum, DirectSum.sum_apply]
          by_cases hn : n ∈ (DirectSum.decomposeLinearEquiv
              (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W).module.grading x).support
          · rw [Finset.sum_eq_single n]
            · change DirectSum.decomposeLinearEquiv _
                (⟨α.toFun xn.1, α.map_grading n xn.1 xn.2⟩ :
                  (homPresentation (dgExtRightBimodule (coneModule f) A₂) W).module.grading n).1 n = _
              rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.lof_eq_of, DirectSum.of_eq_same]
            · intro j _ hjn
              let xj := DirectSum.decomposeLinearEquiv
                (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W).module.grading x j
              change DirectSum.decomposeLinearEquiv _
                (⟨α.toFun xj.1, α.map_grading j xj.1 xj.2⟩ :
                  (homPresentation (dgExtRightBimodule (coneModule f) A₂) W).module.grading j).1 n = 0
              rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hjn)]
            · intro hnot; exact absurd hn hnot
          · have hxn0 : xn = 0 := DFinsupp.notMem_support_iff.mp hn
            rw [Finset.sum_eq_zero]
            · apply Subtype.ext; change 0 = α.toFun xn.1; rw [hxn0]; exact (map_zero α.toFun).symm
            · intro j hj
              have hjn : j ≠ n := fun h ↦ hn (h ▸ hj)
              let xj := DirectSum.decomposeLinearEquiv
                (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W).module.grading x j
              change DirectSum.decomposeLinearEquiv _
                (⟨α.toFun xj.1, α.map_grading j xj.1 xj.2⟩ :
                  (homPresentation (dgExtRightBimodule (coneModule f) A₂) W).module.grading j).1 n = 0
              rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hjn)]
        rw [hx, map_zero] at hdecomp
        exact (congrArg Subtype.val hdecomp).symm
      apply Subtype.ext
      refine homModule_val_ext (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W (rfl : n = n)
        xn 0 fun p z ↦ ?_
      have hα_zero : precompGraded πB
          (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W)
          (homPresentation (dgExtRightBimodule (coneModule f) A₂) W) n xn = 0 := by
        apply Subtype.ext; rw [← precompModuleHom_apply_grading πB W n xn]; exact hα_xn
      have hval := congrArg (fun u : (homPresentation (dgExtRightBimodule (coneModule f) A₂) W).module.grading n ↦
        ((homPresentation (dgExtRightBimodule (coneModule f) A₂) W).homogeneousEquiv n u).val (sK_ext.val z.1)) hα_zero
      have hpre : ((homPresentation (dgExtRightBimodule (coneModule f) A₂) W).homogeneousEquiv n
          (precompGraded πB
            (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W)
            (homPresentation (dgExtRightBimodule (coneModule f) A₂) W) n xn)).val (sK_ext.val z.1) =
          ((homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W).homogeneousEquiv n xn).val
            (πB.rightHom.toFun (sK_ext.val z.1)) :=
        congrArg (fun u : HomogeneousMap _ _ W n ↦ u.val (sK_ext.val z.1))
          (((homPresentation (dgExtRightBimodule (coneModule f) A₂) W).homogeneousEquiv n).apply_symm_apply _)
      have h0r : ((homPresentation (dgExtRightBimodule (coneModule f) A₂) W).homogeneousEquiv n 0).val
          (sK_ext.val z.1) = 0 := by rw [map_zero]; rfl
      rw [hpre, h0r, hπB_sK] at hval
      exact hval.trans (by rw [map_zero]; rfl)
    have h0 : DirectSum.decomposeLinearEquiv
        (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W).module.grading x = 0 :=
      DirectSum.ext hcomp
    exact (DirectSum.decomposeLinearEquiv
      (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W).module.grading).injective
      (h0.trans (map_zero _).symm)
  have hβ_surj : ∀ (n : ℤ) (y : (homPresentation (dgExtRightBimodule L A₂) W).module.M),
      y ∈ (homPresentation (dgExtRightBimodule L A₂) W).module.grading n →
      ∃ z ∈ (homPresentation (dgExtRightBimodule (coneModule f) A₂) W).module.grading n, β.toFun z = y := by
    intro n y hy
    let gMap := (homPresentation (dgExtRightBimodule L A₂) W).homogeneousEquiv n ⟨y, hy⟩
    let liftMap : HomogeneousMap (tensorProduct A₁ A₂) (dgExtRightBimodule (coneModule f) A₂).rightModule W n :=
      homogeneousMapComp (tensorProduct A₁ A₂) (add_zero n) gMap rL_ext
    let z : (homPresentation (dgExtRightBimodule (coneModule f) A₂) W).module.grading n :=
      ((homPresentation (dgExtRightBimodule (coneModule f) A₂) W).homogeneousEquiv n).symm liftMap
    refine ⟨z.1, z.2, ?_⟩
    rw [precompModuleHom_apply_grading ιB W n z]
    refine homModule_val_ext (dgExtRightBimodule L A₂) W (rfl : n = n)
      (precompGraded ιB _ _ n z) ⟨y, hy⟩ fun _ w ↦ ?_
    have hval : (((homPresentation (dgExtRightBimodule L A₂) W).homogeneousEquiv n
        (precompGraded ιB _ _ n z)).val w.1 : W.M) =
      ((homPresentation (dgExtRightBimodule (coneModule f) A₂) W).homogeneousEquiv n z).val
        (ιB.rightHom.toFun w.1) :=
      congrArg (fun u : HomogeneousMap _ _ W n ↦ u.val w.1)
        (((homPresentation _ W).homogeneousEquiv n).apply_symm_apply _)
    have hz_val : ((homPresentation (dgExtRightBimodule (coneModule f) A₂) W).homogeneousEquiv n z).val =
        liftMap.val :=
      congrArg Subtype.val (((homPresentation _ W).homogeneousEquiv n).apply_symm_apply liftMap)
    rw [hval, hz_val]
    change gMap.val (rL_ext.val (ιB.rightHom.toFun w.1)) = gMap.val w.1
    rw [hrL_ιB]
  have hexact : ∀ (n : ℤ) (z : (homPresentation (dgExtRightBimodule (coneModule f) A₂) W).module.M),
      z ∈ (homPresentation (dgExtRightBimodule (coneModule f) A₂) W).module.grading n →
      β.toFun z = 0 →
      ∃ x ∈ (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W).module.grading n,
        α.toFun x = z := by
    intro n z hz hβz
    let gMap := (homPresentation (dgExtRightBimodule (coneModule f) A₂) W).homogeneousEquiv n ⟨z, hz⟩
    let xMap : HomogeneousMap (tensorProduct A₁ A₂) (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂).rightModule W n :=
      homogeneousMapComp (tensorProduct A₁ A₂) (add_zero n) gMap sK_ext
    let x : (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W).module.grading n :=
      ((homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W).homogeneousEquiv n).symm xMap
    refine ⟨x.1, x.2, ?_⟩
    rw [precompModuleHom_apply_grading πB W n x]
    have hβ_zero : precompGraded ιB
        (homPresentation (dgExtRightBimodule (coneModule f) A₂) W)
        (homPresentation (dgExtRightBimodule L A₂) W) n ⟨z, hz⟩ = 0 := by
      apply Subtype.ext; rw [← precompModuleHom_apply_grading ιB W n ⟨z, hz⟩]; exact hβz
    refine homModule_val_ext (dgExtRightBimodule (coneModule f) A₂) W (rfl : n = n)
      (precompGraded πB _ _ n x) ⟨z, hz⟩ fun _ w ↦ ?_
    have hι0 : gMap.val (ιB.rightHom.toFun (rL_ext.val w.1)) = 0 := by
      have hv := congrArg (fun u : (homPresentation (dgExtRightBimodule L A₂) W).module.grading n ↦
        ((homPresentation (dgExtRightBimodule L A₂) W).homogeneousEquiv n u).val (rL_ext.val w.1)) hβ_zero
      have hpre : ((homPresentation (dgExtRightBimodule L A₂) W).homogeneousEquiv n
          (precompGraded ιB
            (homPresentation (dgExtRightBimodule (coneModule f) A₂) W)
            (homPresentation (dgExtRightBimodule L A₂) W) n ⟨z, hz⟩)).val (rL_ext.val w.1) =
          gMap.val (ιB.rightHom.toFun (rL_ext.val w.1)) :=
        congrArg (fun u : HomogeneousMap _ _ W n ↦ u.val (rL_ext.val w.1))
          (((homPresentation (dgExtRightBimodule L A₂) W).homogeneousEquiv n).apply_symm_apply _)
      have h0r : ((homPresentation (dgExtRightBimodule L A₂) W).homogeneousEquiv n 0).val
          (rL_ext.val w.1) = 0 := by rw [map_zero]; rfl
      rw [hpre, h0r] at hv
      exact hv
    have hval : (((homPresentation (dgExtRightBimodule (coneModule f) A₂) W).homogeneousEquiv n
        (precompGraded πB _ _ n x)).val w.1 : W.M) =
      ((homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W).homogeneousEquiv n x).val
        (πB.rightHom.toFun w.1) :=
      congrArg (fun u : HomogeneousMap _ _ W n ↦ u.val w.1)
        (((homPresentation _ W).homogeneousEquiv n).apply_symm_apply _)
    have hx_val : ((homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W).homogeneousEquiv n x).val =
        xMap.val :=
      congrArg Subtype.val (((homPresentation _ W).homogeneousEquiv n).apply_symm_apply xMap)
    rw [hval, hx_val]
    change gMap.val (sK_ext.val (πB.rightHom.toFun w.1)) = gMap.val w.1
    conv_rhs => rw [hsplit_ext w.1, map_add, hι0, zero_add]
  obtain ⟨δ, hTri⟩ := exists_distTriang_of_shortExact α β hαβ hα_inj hβ_surj hexact
  exact ⟨α, β, δ, hTri⟩

/-- Hom-vanishing against `Z` along a distinguished triangle `X → Y → W → X[1]`:
if `Hom(X[n], Z) = 0` and `Hom(Y[n], Z) = 0` for all `n`, then `Hom(W[n], Z) = 0` for all `n`. -/
private lemma hom_vanish_of_distTriang {D : Type*} [Category D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    {T : Triangle D} (hT : T ∈ distTriang D) {Z : D}
    (h₁ : ∀ (n : ℤ) (φ : T.obj₁⟦n⟧ ⟶ Z), φ = 0)
    (h₂ : ∀ (n : ℤ) (φ : T.obj₂⟦n⟧ ⟶ Z), φ = 0) :
    ∀ (n : ℤ) (φ : T.obj₃⟦n⟧ ⟶ Z), φ = 0 := by
  intro n φ
  have hcomp : T.mor₂⟦n⟧' ≫ φ = 0 := h₂ n _
  have hTn : (Triangle.shiftFunctor D n).obj T ∈ distTriang D :=
    Triangle.shift_distinguished T hT n
  have hrot := Pretriangulated.rot_of_distTriang _ hTn
  have hzero : ((Triangle.shiftFunctor D n).obj T).mor₂ ≫ φ = 0 := by
    simp [Triangle.shiftFunctor, hcomp]
  obtain ⟨ψ, hψ⟩ := Triangle.yoneda_exact₂ _ hrot φ hzero
  -- `ψ : (T.obj₁⟦n⟧)⟦1⟧ ⟶ Z`
  let e1 : T.obj₁⟦n + 1⟧ ≅ (T.obj₁⟦n⟧)⟦(1 : ℤ)⟧ :=
    (shiftFunctorAdd' D n (1 : ℤ) (n + 1) rfl).app T.obj₁
  have hψ0 : e1.hom ≫ ψ = 0 := h₁ (n + 1) _
  have hψ_eq : ψ = 0 := (cancel_epi e1.hom).mp (hψ0.trans (comp_zero).symm)
  rw [hψ, hψ_eq, comp_zero]

/-- Hom-vanishing out of `F.obj (QD M)` is closed under `HasFiniteVertexCell M` for any
triangulated functor `F : D(A) ⥤ D`. -/
theorem hom_vanish_of_hasFiniteVertexCell {D : Type*} [Category D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    (A : FiniteDirectedDGA R) (F : derivedCategory' A.toDGA ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {Z : D}
    (hreg : ∀ (n : ℤ) (φ : (F.obj ((toDerivedCategory' A.toDGA).obj (regularModule A.toDGA)))⟦n⟧ ⟶ Z), φ = 0)
    {M : DifferentialGradedModule.{0, 0, 0} A.toDGA} (hM : A.HasFiniteVertexCell M) :
    ∀ (n : ℤ) (φ : (F.obj ((toDerivedCategory' A.toDGA).obj M))⟦n⟧ ⟶ Z), φ = 0 := by
  let QD := toDerivedCategory' A.toDGA
  induction hM with
  | @of_subsingleton K hsub =>
    intro n φ
    haveI := hsub
    have hK0 : IsZero (QD.obj K) := by
      have hzK : IsZero K := by
        rw [IsZero.iff_id_eq_zero]; apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext
        intro x; exact Subsingleton.elim _ _
      exact QD.map_isZero hzK
    have hFK0 : IsZero ((F.obj (QD.obj K))⟦n⟧) :=
      (shiftFunctor D n).map_isZero (F.map_isZero hK0)
    exact hFK0.eq_of_src φ 0
  | vertexProj i =>
    intro n φ
    have hsec : A.vertexProjIncl i ≫ A.vertexProjProj i = 𝟙 (A.vertexProj i) :=
      A.vertexProjIncl_comp_proj i
    have hsecF : (F.map (QD.map (A.vertexProjIncl i)))⟦n⟧' ≫ (F.map (QD.map (A.vertexProjProj i)))⟦n⟧' = 𝟙 _ := by
      rw [← (shiftFunctor D n).map_comp, ← F.map_comp, ← QD.map_comp, hsec,
        QD.map_id, F.map_id, (shiftFunctor D n).map_id]
    calc φ = 𝟙 _ ≫ φ := (Category.id_comp φ).symm
      _ = ((F.map (QD.map (A.vertexProjIncl i)))⟦n⟧' ≫ (F.map (QD.map (A.vertexProjProj i)))⟦n⟧') ≫ φ := by rw [hsecF]
      _ = (F.map (QD.map (A.vertexProjIncl i)))⟦n⟧' ≫ ((F.map (QD.map (A.vertexProjProj i)))⟦n⟧' ≫ φ) := Category.assoc _ _ _
      _ = 0 := by rw [hreg n ((F.map (QD.map (A.vertexProjProj i)))⟦n⟧' ≫ φ), comp_zero]
  | @iso K L e _ ih =>
    intro n φ
    let eF : (F.obj (QD.obj K))⟦n⟧ ≅ (F.obj (QD.obj L))⟦n⟧ :=
      (shiftFunctor D n).mapIso (F.mapIso (QD.mapIso e))
    exact (cancel_epi eF.hom).mp ((ih n (eF.hom ≫ φ)).trans comp_zero.symm)
  | @shift K _ k ih =>
    intro n φ
    let Q := (quasiIsomorphisms' A.toDGA).Q
    let eShift : (F.obj (QD.obj (DifferentialGradedModule.shift K k)))⟦n⟧ ≅
        (F.obj (QD.obj K))⟦k + n⟧ :=
      (shiftFunctor D n).mapIso
        (F.mapIso (Q.mapIso (eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A.toDGA) ℤ K k).symm) ≪≫
          (Q.commShiftIso k).app ((toHomotopyCategory A.toDGA).obj K)) ≪≫
          (F.commShiftIso k).app (QD.obj K)) ≪≫
      ((shiftFunctorAdd' D k n (k + n) rfl).app (F.obj (QD.obj K))).symm
    exact (cancel_epi eShift.inv).mp ((ih (k + n) (eShift.inv ≫ φ)).trans comp_zero.symm)
  | @directSumFin m G _ ih =>
    intro n φ
    have hsum : ∑ s : Fin m, (directSumProj G s ≫ directSumInj G s) = 𝟙 (directSumObj G) :=
      directSum_sum_proj_comp_inj G
    have hsumF : ∑ s : Fin m,
        (F.map (QD.map (directSumProj G s)))⟦n⟧' ≫ (F.map (QD.map (directSumInj G s)))⟦n⟧' = 𝟙 _ := by
      have h1 : ∀ s : Fin m,
          (F.map (QD.map (directSumProj G s)))⟦n⟧' ≫ (F.map (QD.map (directSumInj G s)))⟦n⟧' =
          (F.map (QD.map (directSumProj G s ≫ directSumInj G s)))⟦n⟧' := fun s ↦ by
        rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
      simp_rw [h1]
      rw [← Functor.map_sum, ← Functor.map_sum, ← Functor.map_sum, hsum,
        QD.map_id, F.map_id, (CategoryTheory.shiftFunctor D n).map_id]
    calc φ = 𝟙 _ ≫ φ := (Category.id_comp φ).symm
      _ = (∑ s : Fin m, (F.map (QD.map (directSumProj G s)))⟦n⟧' ≫ (F.map (QD.map (directSumInj G s)))⟦n⟧') ≫ φ := by
            rw [hsumF]
      _ = ∑ s : Fin m, (F.map (QD.map (directSumProj G s)))⟦n⟧' ≫ ((F.map (QD.map (directSumInj G s)))⟦n⟧' ≫ φ) := by
            rw [Preadditive.sum_comp]; refine Finset.sum_congr rfl fun _ _ ↦ Category.assoc _ _ _
      _ = 0 := Finset.sum_eq_zero fun s _ ↦ by
            rw [ih s n ((F.map (QD.map (directSumInj G s)))⟦n⟧' ≫ φ), comp_zero]
  | @cone K L f _ _ ihK ihL =>
    let Q := (quasiIsomorphisms' A.toDGA).Q
    let T := F.mapTriangle.obj (Q.mapTriangle.obj (mappingConeTriangle f))
    have hT : T ∈ distTriang D :=
      F.map_distinguished _ (Q.map_distinguished _ (mappingConeTriangle_mem_distTriang f))
    exact hom_vanish_of_distTriang hT ihK ihL

/-- **Finite degree filtration vanishing**: for a finite directed DG `R`-algebra `A₁`, any DG
`R`-algebra `A₂`, a right DG `A₂`-module `M`, and `Z : D(A₂)`, if `Hom_{D(A₂)}(M[n], Z) = 0` for
all `n`, then `Hom_{D(A₂)}((A₁ ⊠_R M)|_{A₂}[n], Z) = 0` for all `n`. -/
theorem hom_vanish_restrictScalars_inclRight (A₁ : FiniteDirectedDGA R)
    (A₂ : DifferentialGradedAlgebra.{0, 0} R) (M : DifferentialGradedModule.{0, 0, 0} A₂)
    {Z : derivedCategory' A₂}
    (hM : ∀ (n : ℤ) (φ : ((toDerivedCategory' A₂).obj M)⟦n⟧ ⟶ Z), φ = 0) :
    ∀ (n : ℤ) (φ : ((toDerivedCategory' A₂).obj
      (restrictScalars (inclRightDGA A₁.toDGA A₂) (dgExtModule (regularModule A₁.toDGA) M)))⟦n⟧ ⟶ Z),
      φ = 0 := by
  let W := restrictScalars (inclRightDGA A₁.toDGA A₂) (dgExtModule (regularModule A₁.toDGA) M)
  let tmulW (a : A₁.toDGA.A) (m : M.M) : W.M := a ⊗ₜ[R] m
  -- Coordinate maps `coord α : W.M →ₗ[R] M.M` sending `a ⊗ m ↦ repr a α • m`.
  let coord (α : Fin A₁.dim) : W.M →ₗ[R] M.M :=
    TensorProduct.lift
      { toFun := fun a ↦ (A₁.basis.repr a α) • LinearMap.id
        map_add' := fun a₁ a₂ ↦ by ext m; simp [add_smul]
        map_smul' := fun r a ↦ by ext m; simp [smul_smul] }
  have hcoord_tmul : ∀ (α : Fin A₁.dim) (a : A₁.toDGA.A) (m : M.M),
      coord α (tmulW a m) = A₁.basis.repr a α • m := fun _ _ _ ↦ rfl
  have htmulW_zero : ∀ a : A₁.toDGA.A, tmulW a 0 = 0 := fun a ↦ TensorProduct.tmul_zero _ a
  have htmulW_add : ∀ (a : A₁.toDGA.A) (m₁ m₂ : M.M), tmulW a (m₁ + m₂) = tmulW a m₁ + tmulW a m₂ :=
    fun a m₁ m₂ ↦ TensorProduct.tmul_add a m₁ m₂
  have htmulW_smul : ∀ (r : R) (a : A₁.toDGA.A) (m : M.M), tmulW a (r • m) = r • tmulW a m :=
    fun r a m ↦ TensorProduct.tmul_smul r a m
  have hrecon : ∀ w : W.M, w = ∑ α : Fin A₁.dim, tmulW (A₁.basis α) (coord α w) := by
    let coordT (α : Fin A₁.dim) : (A₁.toDGA.A ⊗[R] M.M) →ₗ[R] M.M := coord α
    let termL (α : Fin A₁.dim) : (A₁.toDGA.A ⊗[R] M.M) →ₗ[R] (A₁.toDGA.A ⊗[R] M.M) :=
      (TensorProduct.mk R A₁.toDGA.A M.M (A₁.basis α)).comp (coordT α)
    let reconLin : (A₁.toDGA.A ⊗[R] M.M) →ₗ[R] (A₁.toDGA.A ⊗[R] M.M) := ∑ α : Fin A₁.dim, termL α
    have hreconLin_apply : ∀ w : A₁.toDGA.A ⊗[R] M.M, reconLin w = ∑ α : Fin A₁.dim, termL α w :=
      fun w ↦ LinearMap.sum_apply Finset.univ termL w
    have hlin : LinearMap.id = reconLin := by
      refine TensorProduct.ext' fun a m ↦ ?_
      rw [LinearMap.id_apply, hreconLin_apply]
      have hterm : ∀ α : Fin A₁.dim, termL α (a ⊗ₜ[R] m) =
          (A₁.basis.repr a α • A₁.basis α) ⊗ₜ[R] m := fun α ↦ by
        change A₁.basis α ⊗ₜ[R] (coord α (tmulW a m)) = _
        rw [hcoord_tmul α a m, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      simp_rw [hterm, ← TensorProduct.sum_tmul, A₁.basis.sum_repr]
    intro w
    have hv : (w : A₁.toDGA.A ⊗[R] M.M) = reconLin w := LinearMap.congr_fun hlin w
    exact hv.trans (hreconLin_apply w)
  have hcoord_smul : ∀ (α : Fin A₁.dim) (b : A₂.A) (w : W.M),
      coord α (rightMulLin W b w) = rightMulLin M b (coord α w) := by
    intro α b
    let lhsLin : (A₁.toDGA.A ⊗[R] M.M) →ₗ[R] M.M := (coord α).comp (rightMulLin W b)
    let rhsLin : (A₁.toDGA.A ⊗[R] M.M) →ₗ[R] M.M := (rightMulLin M b).comp (coord α)
    have hlin : lhsLin = rhsLin := by
      refine TensorProduct.ext' fun a m ↦ ?_
      induction m using DirectSum.Decomposition.inductionOn M.grading with
      | zero =>
        change lhsLin (a ⊗ₜ[R] 0) = rhsLin (a ⊗ₜ[R] 0)
        rw [TensorProduct.tmul_zero, map_zero, map_zero]
      | add m₁ m₂ h₁ h₂ =>
        change lhsLin (a ⊗ₜ[R] (m₁ + m₂)) = rhsLin (a ⊗ₜ[R] (m₁ + m₂))
        rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]
      | @homogeneous q m =>
        change coord α (rightMulLin W b (tmulW a m.1)) = rightMulLin M b (coord α (tmulW a m.1))
        have hact : rightMulLin W b (tmulW a m.1) = tmulW a (rightMulLin M b m.1) := by
          have h := dgExtAct_tmul (regularModule A₁.toDGA) M ⟨1, SetLike.GradedOne.one_mem⟩ b a m
          have h1 : rightMulLin W b (tmulW a m.1) =
              dgExtAct (regularModule A₁.toDGA) M
                (GradedTensorProduct.of R A₁.toDGA.grading A₂.grading ((1 : A₁.toDGA.A) ⊗ₜ[R] b))
                (a ⊗ₜ[R] m.1) := rfl
          rw [h1, h]
          simp [tmulW, rightMulLin]; rfl
        rw [hact, hcoord_tmul, hcoord_tmul, (rightMulLin M b).map_smul]
    exact fun w ↦ LinearMap.congr_fun hlin w
  have hcoord_gr : ∀ (α : Fin A₁.dim) (n : ℤ) (w : W.M),
      w ∈ W.grading n → coord α w ∈ M.grading (n - A₁.basisDeg α) := by
    intro α n w hw
    refine Submodule.span_induction (p := fun z _ ↦ coord α z ∈ M.grading (n - A₁.basisDeg α))
      ?_ (by rw [map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hw
    rintro _ ⟨p, q, a, m, ha, hm, hpq, rfl⟩
    rw [hcoord_tmul]
    by_cases hdeg : A₁.basisDeg α = p
    · rw [show n - A₁.basisDeg α = q by omega]
      exact Submodule.smul_mem _ _ hm
    · -- `A₁.basis.repr a α = 0` since `a ∈ A₁.grading p` and `basisDeg α ≠ p`!
      have hrepr0 : A₁.basis.repr a α = 0 := by
        have ha_self : (DirectSum.decomposeLinearEquiv A₁.toDGA.grading a p : A₁.toDGA.A) = a := by
          change (DirectSum.decomposeLinearEquiv A₁.toDGA.grading (⟨a, ha⟩ : A₁.toDGA.grading p).1 p : A₁.toDGA.A) = a
          rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.lof_eq_of, DirectSum.of_eq_same]
        have hcomp : a = ∑ β : Fin A₁.dim, if A₁.basisDeg β = p then A₁.basis.repr a β • A₁.basis β else 0 := by
          conv_lhs => rw [← ha_self, ← A₁.basis.sum_repr a]
          rw [map_sum, DirectSum.sum_apply, Submodule.coe_sum]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          have hmem : A₁.basis.repr a β • A₁.basis β ∈ A₁.toDGA.grading (A₁.basisDeg β) :=
            Submodule.smul_mem _ _ (A₁.basis_mem β)
          change (DirectSum.decomposeLinearEquiv A₁.toDGA.grading
            (⟨A₁.basis.repr a β • A₁.basis β, hmem⟩ : A₁.toDGA.grading (A₁.basisDeg β)).1 p : A₁.toDGA.A) = _
          rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.lof_eq_of]
          split_ifs with h
          · subst h; rw [DirectSum.of_eq_same]
          · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]; rfl
        have hrepr_eq := congrArg (fun x ↦ A₁.basis.repr x α) hcomp
        rw [map_sum] at hrepr_eq
        have hsum_apply : (∑ β : Fin A₁.dim, A₁.basis.repr (if A₁.basisDeg β = p then A₁.basis.repr a β • A₁.basis β else 0)) α =
            ∑ β : Fin A₁.dim, A₁.basis.repr (if A₁.basisDeg β = p then A₁.basis.repr a β • A₁.basis β else 0) α := by
          have haux : ∀ s : Finset (Fin A₁.dim),
              (∑ β ∈ s, A₁.basis.repr (if A₁.basisDeg β = p then A₁.basis.repr a β • A₁.basis β else 0)) α =
              ∑ β ∈ s, A₁.basis.repr (if A₁.basisDeg β = p then A₁.basis.repr a β • A₁.basis β else 0) α := fun s ↦ by
            classical
            induction s using Finset.induction_on with
            | empty => simp
            | insert β s hβ ih => simp [Finset.sum_insert hβ, ih]
          exact haux Finset.univ
        rw [hsum_apply] at hrepr_eq
        rw [hrepr_eq]
        refine Finset.sum_eq_zero fun β _ ↦ ?_
        split_ifs with hβp
        · have hne : β ≠ α := fun h ↦ hdeg (h ▸ hβp)
          rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
        · simp
      rw [hrepr0, zero_smul]
      exact zero_mem _
  have hcoord_d_tmul : ∀ (β α : Fin A₁.dim) (m : M.M),
      coord α (W.d (tmulW (A₁.basis β) m)) =
        A₁.basis.repr (A₁.toDGA.d (A₁.basis β)) α • m +
          (if α = β then ((A₁.basisDeg β).negOnePow : ℤ) • M.d m else 0) := by
    intro β α m
    change coord α (dgExtDifferential (regularModule A₁.toDGA) M (A₁.basis β ⊗ₜ[R] m)) = _
    rw [dgExtDifferential_tmul (regularModule A₁.toDGA) M (A₁.basisDeg β) ⟨A₁.basis β, A₁.basis_mem β⟩ m]
    change coord α (tmulW (A₁.toDGA.d (A₁.basis β)) m +
        ((A₁.basisDeg β).negOnePow : ℤ) • tmulW (A₁.basis β) (M.d m)) = _
    rw [map_add, map_zsmul, hcoord_tmul, hcoord_tmul]
    congr 1
    rw [Module.Basis.repr_self]
    by_cases hαβ : α = β
    · subst hαβ; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm hαβ), hαβ]
  have hd_repr_deg : ∀ (β α : Fin A₁.dim),
      A₁.basisDeg α ≠ A₁.basisDeg β + 1 → A₁.basis.repr (A₁.toDGA.d (A₁.basis β)) α = 0 := by
    intro β α hne
    have hmem : A₁.toDGA.d (A₁.basis β) ∈ A₁.toDGA.grading (A₁.basisDeg β + 1) :=
      A₁.toDGA.d_mem _ _ (A₁.basis_mem β)
    have hself : (DirectSum.decomposeLinearEquiv A₁.toDGA.grading (A₁.toDGA.d (A₁.basis β)) (A₁.basisDeg β + 1) : A₁.toDGA.A) =
        A₁.toDGA.d (A₁.basis β) := by
      change (DirectSum.decomposeLinearEquiv A₁.toDGA.grading
        (⟨A₁.toDGA.d (A₁.basis β), hmem⟩ : A₁.toDGA.grading _).1 _ : A₁.toDGA.A) = _
      rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.lof_eq_of, DirectSum.of_eq_same]
    have hcomp : A₁.toDGA.d (A₁.basis β) =
        ∑ γ : Fin A₁.dim, if A₁.basisDeg γ = A₁.basisDeg β + 1 then
          A₁.basis.repr (A₁.toDGA.d (A₁.basis β)) γ • A₁.basis γ else 0 := by
      conv_lhs => rw [← hself, ← A₁.basis.sum_repr (A₁.toDGA.d (A₁.basis β))]
      rw [map_sum, DirectSum.sum_apply, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have hmγ : A₁.basis.repr (A₁.toDGA.d (A₁.basis β)) γ • A₁.basis γ ∈ A₁.toDGA.grading (A₁.basisDeg γ) :=
        Submodule.smul_mem _ _ (A₁.basis_mem γ)
      change (DirectSum.decomposeLinearEquiv A₁.toDGA.grading
        (⟨_, hmγ⟩ : A₁.toDGA.grading (A₁.basisDeg γ)).1 _ : A₁.toDGA.A) = _
      rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.lof_eq_of]
      split_ifs with h
      · have hof : ∀ (a b : ℤ) (hab : a = b) (x : A₁.toDGA.grading a),
            (DirectSum.of (fun i ↦ A₁.toDGA.grading i) a x b : A₁.toDGA.A) = x.1 := by
          rintro a _ rfl x; rw [DirectSum.of_eq_same]
        exact hof _ _ h _
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]; rfl
    have heq := congrArg (fun x ↦ A₁.basis.repr x α) hcomp
    rw [map_sum] at heq
    have hsum_apply : ∀ s : Finset (Fin A₁.dim),
        (∑ γ ∈ s, A₁.basis.repr (if A₁.basisDeg γ = A₁.basisDeg β + 1 then
          A₁.basis.repr (A₁.toDGA.d (A₁.basis β)) γ • A₁.basis γ else 0)) α =
        ∑ γ ∈ s, A₁.basis.repr (if A₁.basisDeg γ = A₁.basisDeg β + 1 then
          A₁.basis.repr (A₁.toDGA.d (A₁.basis β)) γ • A₁.basis γ else 0) α := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert γ s hγ ih => simp [Finset.sum_insert hγ, ih]
    rw [hsum_apply Finset.univ] at heq
    rw [heq]
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    split_ifs with hγ
    · have hne' : γ ≠ α := fun h ↦ hne (h ▸ hγ)
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne'.symm, smul_zero]
    · simp
  -- Define truncation submodules `truncMod k ⊆ W` (`coord α w = 0` for all `basisDeg α < k`).
  let truncSub (k : ℤ) : Submodule R W.M :=
    { carrier := {w | ∀ α : Fin A₁.dim, A₁.basisDeg α < k → coord α w = 0}
      add_mem' := fun hu hv α hα ↦ by rw [map_add, hu α hα, hv α hα, add_zero]
      zero_mem' := fun α _ ↦ map_zero _
      smul_mem' := fun r w hw α hα ↦ by rw [map_smul, hw α hα, smul_zero] }
  let truncRMod (k : ℤ) : Module (MulOpposite A₂.A) (truncSub k) :=
    { smul := fun b w ↦ ⟨rightMulLin W b.unop w.1, fun α hα ↦ by
        rw [hcoord_smul, w.2 α hα, map_zero]⟩
      one_smul := fun w ↦ Subtype.ext (by
        let _ := W.rmodule; change (MulOpposite.op (1 : A₂.A)) • w.1 = w.1
        rw [MulOpposite.op_one, one_smul])
      mul_smul := fun b₁ b₂ w ↦ Subtype.ext (by
        let _ := W.rmodule
        change MulOpposite.op (b₂.unop * b₁.unop) • w.1 =
          MulOpposite.op b₁.unop • (MulOpposite.op b₂.unop • w.1)
        rw [MulOpposite.op_mul, mul_smul])
      smul_zero := fun b ↦ Subtype.ext (map_zero (rightMulLin W b.unop))
      smul_add := fun b u v ↦ Subtype.ext ((rightMulLin W b.unop).map_add u.1 v.1)
      add_smul := fun b₁ b₂ w ↦ Subtype.ext (by
        let _ := W.rmodule
        change MulOpposite.op (b₁.unop + b₂.unop) • w.1 =
          MulOpposite.op b₁.unop • w.1 + MulOpposite.op b₂.unop • w.1
        rw [MulOpposite.op_add, add_smul])
      zero_smul := fun w ↦ Subtype.ext (by
        let _ := W.rmodule; change (MulOpposite.op (0 : A₂.A)) • w.1 = 0
        rw [MulOpposite.op_zero, zero_smul]) }
  let truncMod (k : ℤ) : DifferentialGradedModule.{0, 0, 0} A₂ :=
    letI : Module (MulOpposite A₂.A) (truncSub k) := truncRMod k
    let termMap (α : Fin A₁.dim) :
        M.M →ₗ[R] (⨁ n : ℤ, ((W.grading n).comap (truncSub k).subtype)) :=
      (DirectSum.toModule R ℤ (⨁ n : ℤ, ((W.grading n).comap (truncSub k).subtype)) fun q ↦
        { toFun := fun m ↦
            DirectSum.lof R ℤ (fun n : ℤ ↦ ((W.grading n).comap (truncSub k).subtype)) (A₁.basisDeg α + q)
              ⟨⟨if A₁.basisDeg α < k then (0 : W.M) else tmulW (A₁.basis α) m.1, fun β hβ ↦ by
                  by_cases hα : A₁.basisDeg α < k
                  · rw [if_pos hα]; exact map_zero _
                  · rw [if_neg hα, hcoord_tmul, Module.Basis.repr_self]
                    have hne : β ≠ α := fun h ↦ hα (h ▸ hβ)
                    rw [Finsupp.single_eq_of_ne hne, zero_smul]⟩,
               by
                 change (if A₁.basisDeg α < k then (0 : W.M) else tmulW (A₁.basis α) m.1) ∈
                   W.grading (A₁.basisDeg α + q)
                 by_cases hα : A₁.basisDeg α < k
                 · rw [if_pos hα]; exact zero_mem _
                 · rw [if_neg hα]; exact dgExtTmul_mem (regularModule A₁.toDGA) M (A₁.basis_mem α) m.2⟩
          map_add' := fun m₁ m₂ ↦ by
            rw [← map_add]; congr 1; apply Subtype.ext; apply Subtype.ext
            change (if A₁.basisDeg α < k then (0 : W.M) else tmulW (A₁.basis α) (m₁.1 + m₂.1)) =
              (if A₁.basisDeg α < k then (0 : W.M) else tmulW (A₁.basis α) m₁.1) +
              (if A₁.basisDeg α < k then (0 : W.M) else tmulW (A₁.basis α) m₂.1)
            by_cases hα : A₁.basisDeg α < k
            · rw [if_pos hα, if_pos hα, if_pos hα, add_zero]
            · rw [if_neg hα, if_neg hα, if_neg hα]; exact htmulW_add _ _ _
          map_smul' := fun r m ↦ by
            rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext; apply Subtype.ext
            change (if A₁.basisDeg α < k then (0 : W.M) else tmulW (A₁.basis α) (r • m.1)) =
              r • (if A₁.basisDeg α < k then (0 : W.M) else tmulW (A₁.basis α) m.1)
            by_cases hα : A₁.basisDeg α < k
            · rw [if_pos hα, if_pos hα, smul_zero]
            · rw [if_neg hα, if_neg hα]; exact htmulW_smul _ _ _ }).comp
        (DirectSum.decomposeLinearEquiv M.grading).toLinearMap
    { M := truncSub k
      addCommGroup := inferInstance
      module := inferInstance
      rmodule := truncRMod k
      isScalarTower :=
        { smul_assoc := fun r b w ↦ Subtype.ext (by
            let _ := W.rmodule
            change MulOpposite.op (r • b.unop) • w.1 = r • (MulOpposite.op b.unop • w.1)
            rw [MulOpposite.op_smul, W.isScalarTower.smul_assoc]) }
      grading := fun n ↦ (W.grading n).comap (truncSub k).subtype
      decomposition :=
        { decompose' := fun w ↦ ∑ α : Fin A₁.dim, termMap α (coord α w.1)
          left_inv := fun w ↦ by
            apply Subtype.ext
            change ((DirectSum.coeAddMonoidHom (fun n : ℤ ↦ ((W.grading n).comap (truncSub k).subtype)))
              (∑ α : Fin A₁.dim, termMap α (coord α w.1)) : W.M) = w.1
            rw [map_sum, Submodule.coe_sum]
            conv_rhs => rw [hrecon w.1]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            have hstep : ∀ x : M.M,
                ((DirectSum.coeAddMonoidHom (fun n : ℤ ↦ ((W.grading n).comap (truncSub k).subtype)))
                  (termMap α x) : W.M) =
                  (if A₁.basisDeg α < k then (0 : W.M) else tmulW (A₁.basis α) x) := fun x ↦ by
              induction x using DirectSum.Decomposition.inductionOn M.grading with
              | zero =>
                rw [map_zero, map_zero, Submodule.coe_zero]
                by_cases hα : A₁.basisDeg α < k
                · rw [if_pos hα]
                · rw [if_neg hα, htmulW_zero]
              | add u v hu hv =>
                rw [map_add, map_add, Submodule.coe_add, hu, hv]
                by_cases hα : A₁.basisDeg α < k
                · rw [if_pos hα, if_pos hα, if_pos hα, add_zero]
                · rw [if_neg hα, if_neg hα, if_neg hα]; exact (htmulW_add _ _ _).symm
              | @homogeneous q x =>
                change ((DirectSum.coeAddMonoidHom (fun n : ℤ ↦ ((W.grading n).comap (truncSub k).subtype)))
                  ((DirectSum.toModule R ℤ _ _) (DirectSum.decomposeLinearEquiv M.grading x.1)) : W.M) = _
                rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]
                simp only [LinearMap.coe_mk, AddHom.coe_mk, DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of]
            refine (hstep (coord α w.1)).trans ?_
            by_cases hα : A₁.basisDeg α < k
            · rw [if_pos hα, w.2 α hα, htmulW_zero]
            · rw [if_neg hα]
          right_inv := fun z ↦ by
            induction z using DirectSum.induction_on with
            | zero =>
              change ∑ α : Fin A₁.dim, termMap α (coord α 0) = 0
              simp only [map_zero, Finset.sum_const_zero]
            | add u v hu hv =>
              change ∑ α : Fin A₁.dim, termMap α (coord α ((DirectSum.coeAddMonoidHom _ (u + v) : truncSub k).1)) = u + v
              rw [map_add, Submodule.coe_add]
              simp only [map_add, Finset.sum_add_distrib]
              exact congrArg₂ (· + ·) hu hv
            | of n w =>
              have hval : DirectSum.coeAddMonoidHom (fun j : ℤ ↦ ((W.grading j).comap (truncSub k).subtype))
                  (DirectSum.of (fun j : ℤ ↦ ((W.grading j).comap (truncSub k).subtype)) n w) = w.1 :=
                DirectSum.coeAddMonoidHom_of (fun j : ℤ ↦ ((W.grading j).comap (truncSub k).subtype)) n w
              change ∑ α : Fin A₁.dim, termMap α (coord α _) = _
              rw [hval]
              have hterm : ∀ α : Fin A₁.dim,
                  termMap α (coord α w.1.1) =
                  DirectSum.of (fun j : ℤ ↦ ((W.grading j).comap (truncSub k).subtype)) n
                    ⟨⟨if A₁.basisDeg α < k then (0 : W.M) else tmulW (A₁.basis α) (coord α w.1.1), fun β hβ ↦ by
                        by_cases hα : A₁.basisDeg α < k
                        · rw [if_pos hα]; exact map_zero _
                        · rw [if_neg hα, hcoord_tmul, Module.Basis.repr_self]
                          have hne : β ≠ α := fun h ↦ hα (h ▸ hβ)
                          rw [Finsupp.single_eq_of_ne hne, zero_smul]⟩,
                     by
                       change (if A₁.basisDeg α < k then (0 : W.M) else tmulW (A₁.basis α) (coord α w.1.1)) ∈ W.grading n
                       by_cases hα : A₁.basisDeg α < k
                       · rw [if_pos hα]; exact zero_mem _
                       · rw [if_neg hα]
                         have hmem : tmulW (A₁.basis α) (coord α w.1.1) ∈ W.grading (A₁.basisDeg α + (n - A₁.basisDeg α)) :=
                           dgExtTmul_mem (regularModule A₁.toDGA) M (A₁.basis_mem α) (hcoord_gr α n w.1.1 w.2)
                         rwa [add_sub_cancel] at hmem⟩ := fun α ↦ by
                have hgrα := hcoord_gr α n w.1.1 w.2
                change (DirectSum.toModule R ℤ _ _)
                  (DirectSum.decomposeLinearEquiv M.grading (⟨coord α w.1.1, hgrα⟩ : M.grading (n - A₁.basisDeg α)).1) = _
                rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]
                simp only [LinearMap.coe_mk, AddHom.coe_mk, DirectSum.lof_eq_of]
                apply DirectSum.ext; intro j
                by_cases hjn : j = n
                · subst hjn
                  have h1 : A₁.basisDeg α + (j - A₁.basisDeg α) = j := by omega
                  rw [DirectSum.of_eq_same]
                  have hof : ∀ (a b : ℤ) (hab : a = b) (x : ((W.grading a).comap (truncSub k).subtype))
                      (y : ((W.grading b).comap (truncSub k).subtype)) (hxy : x.1 = y.1),
                      DirectSum.of (fun l : ℤ ↦ ((W.grading l).comap (truncSub k).subtype)) a x b = y := by
                    rintro a _ rfl x y hxy; rw [DirectSum.of_eq_same]; exact Subtype.ext hxy
                  exact hof _ _ h1 _ _ rfl
                · rw [DirectSum.of_eq_of_ne _ _ _ hjn,
                    DirectSum.of_eq_of_ne _ _ _ (by omega : j ≠ A₁.basisDeg α + (n - A₁.basisDeg α))]
              simp_rw [hterm]
              rw [← map_sum]
              congr 1; apply Subtype.ext; apply Subtype.ext
              rw [Submodule.coe_sum, Submodule.coe_sum]
              conv_rhs => rw [hrecon w.1.1]
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              dsimp only
              by_cases hα : A₁.basisDeg α < k
              · rw [if_pos hα, w.1.2 α hα, htmulW_zero]
              · rw [if_neg hα] }
      smul_mem := fun n m w b hw hb ↦ W.smul_mem n m w.1 b hw hb
      d :=
        { toFun := fun w ↦ ⟨W.d w.1, fun α hα ↦ by
            conv_lhs => rw [hrecon w.1]
            rw [map_sum, map_sum]
            refine Finset.sum_eq_zero fun β _ ↦ ?_
            rw [hcoord_d_tmul]
            by_cases hβ : A₁.basisDeg β < k
            · rw [w.2 β hβ, smul_zero, map_zero, smul_zero, ite_self, add_zero]
            · have hne1 : A₁.basisDeg α ≠ A₁.basisDeg β + 1 := by omega
              have hne2 : α ≠ β := fun h ↦ hβ (h ▸ hα)
              rw [hd_repr_deg β α hne1, zero_smul, if_neg hne2, add_zero]⟩
          map_add' := fun u v ↦ Subtype.ext (map_add W.d u.1 v.1)
          map_smul' := fun r w ↦ Subtype.ext (map_smul W.d r w.1) }
      d_comp_d := LinearMap.ext fun w ↦ Subtype.ext (LinearMap.congr_fun W.d_comp_d w.1)
      d_mem := fun n w hw ↦ W.d_mem n w.1 hw
      leibniz := fun n m w b hw hb ↦ Subtype.ext (W.leibniz n m w.1 b hw hb) }
  -- Step 1: For every `k : ℤ`, `0 → truncMod (k+1) → truncMod k → ⨁_{basisDeg α = k} shift M (-k) → 0` is exact!
  have hstep : ∀ k : ℤ,
      (∀ (n : ℤ) (φ : ((toDerivedCategory' A₂).obj (truncMod (k + 1)))⟦n⟧ ⟶ Z), φ = 0) →
      (∀ (n : ℤ) (φ : ((toDerivedCategory' A₂).obj (truncMod k))⟦n⟧ ⟶ Z), φ = 0) := by
    intro k ih
    let idx := {α : Fin A₁.dim // A₁.basisDeg α = k}
    let Q := directSumObj (fun _ : idx ↦ DifferentialGradedModule.shift M (-k))
    let ι : truncMod (k + 1) ⟶ truncMod k :=
      { toFun :=
          { toFun := fun w ↦ ⟨w.1, fun α hα ↦ w.2 α (by omega)⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        map_smul := fun _ _ ↦ rfl
        map_grading := fun _ _ hw ↦ hw
        map_d := rfl }
    let π : truncMod k ⟶ Q :=
      { toFun :=
          { toFun := fun w ↦ ∑ α : idx, DirectSum.of (fun _ : idx ↦ (DifferentialGradedModule.shift M (-k)).M) α (coord α.1 w.1)
            map_add' := fun u v ↦ by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun α _ ↦ by
                rw [Submodule.coe_add, map_add, map_add]
            map_smul' := fun r w ↦ by
              rw [RingHom.id_apply, Finset.smul_sum]
              refine Finset.sum_congr rfl fun α _ ↦ by
                rw [Submodule.coe_smul, map_smul]
                exact (DirectSum.lof R idx (fun _ : idx ↦ (DifferentialGradedModule.shift M (-k)).M) α).map_smul r (coord α.1 w.1) }
        map_smul := fun w b ↦ by
          let _ := (truncMod k).rmodule
          let _ := Q.rmodule
          change ∑ α : idx, DirectSum.of (fun _ : idx ↦ (DifferentialGradedModule.shift M (-k)).M) α
              (coord α.1 (rightMulLin W b w.1)) =
            MulOpposite.op b • (∑ α : idx, DirectSum.of (fun _ : idx ↦ (DifferentialGradedModule.shift M (-k)).M) α
              (coord α.1 w.1))
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          apply DirectSum.ext; intro β
          rw [DirectSum.smul_apply]
          by_cases hβα : β = α
          · subst hβα; rw [DirectSum.of_eq_same, DirectSum.of_eq_same, hcoord_smul]; rfl
          · rw [DirectSum.of_eq_of_ne _ _ _ hβα, DirectSum.of_eq_of_ne _ _ _ hβα, smul_zero]
        map_grading := fun n w hw ↦ by
          intro β
          change (∑ α : idx, DirectSum.of (fun _ : idx ↦ (DifferentialGradedModule.shift M (-k)).M) α
            (coord α.1 w.1)) β ∈ M.grading (n + -k)
          rw [DirectSum.sum_apply, Finset.sum_eq_single β]
          · rw [DirectSum.of_eq_same]
            have h := hcoord_gr β.1 n w.1 hw
            rwa [β.2, sub_eq_add_neg] at h
          · intro α _ hαβ; rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hαβ)]
          · intro hnot; exact absurd (Finset.mem_univ β) hnot
        map_d := LinearMap.ext fun w ↦ by
          change ∑ α : idx, DirectSum.of (fun _ : idx ↦ (DifferentialGradedModule.shift M (-k)).M) α
              (coord α.1 (W.d w.1)) =
            directSumD (fun _ : idx ↦ DifferentialGradedModule.shift M (-k))
              (∑ α : idx, DirectSum.of (fun _ : idx ↦ (DifferentialGradedModule.shift M (-k)).M) α
                (coord α.1 w.1))
          rw [map_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [directSumD_of]; congr 1
          conv_lhs => rw [hrecon w.1]
          rw [map_sum, map_sum]
          rw [Finset.sum_eq_single α.1]
          · rw [hcoord_d_tmul, if_pos rfl, hd_repr_deg α.1 α.1 (by omega), zero_smul, zero_add]
            change ((A₁.basisDeg α.1).negOnePow : ℤ) • M.d (coord α.1 w.1) =
              ((-k).negOnePow : ℤ) • M.d (coord α.1 w.1)
            rw [α.2, Int.negOnePow_neg]
          · intro β _ hβα
            rw [hcoord_d_tmul, if_neg (Ne.symm hβα), add_zero]
            by_cases hβk : A₁.basisDeg β < k
            · rw [w.2 β hβk, smul_zero]
            · rw [hd_repr_deg β α.1 (by omega), zero_smul]
          · intro hnot; exact absurd (Finset.mem_univ α.1) hnot }
    have hιπ : ι ≫ π = 0 := by
      apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro w
      change ∑ α : idx, DirectSum.of (fun _ : idx ↦ (DifferentialGradedModule.shift M (-k)).M) α (coord α.1 w.1) = 0
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [w.2 α.1 (by omega), map_zero]
    have hι_inj : Function.Injective ι.toFun := fun u v h ↦
      Subtype.ext (congrArg (fun z : truncSub k ↦ z.1) h)
    have hπ_surj : ∀ (n : ℤ) (y : Q.M), y ∈ Q.grading n →
        ∃ w ∈ (truncMod k).grading n, π.toFun w = y := by
      intro n y hy
      let yDS : ⨁ _ : idx, (DifferentialGradedModule.shift M (-k)).M := y
      let w0 : W.M := ∑ α : idx, tmulW (A₁.basis α.1) (yDS α)
      have hw0_mem : w0 ∈ truncSub k := fun β hβ ↦ by
        change coord β (∑ α : idx, tmulW (A₁.basis α.1) (yDS α)) = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        rw [hcoord_tmul, Module.Basis.repr_self]
        have hne : β ≠ α.1 := fun h ↦ by have hα : A₁.basisDeg α.1 = k := α.2; rw [h] at hβ; omega
        rw [Finsupp.single_eq_of_ne hne, zero_smul]
      have hw0_gr : (⟨w0, hw0_mem⟩ : (truncMod k).M) ∈ (truncMod k).grading n := by
        change w0 ∈ W.grading n
        refine Submodule.sum_mem _ fun α _ ↦ ?_
        rw [show n = A₁.basisDeg α.1 + (n + -k) by omega]
        exact dgExtTmul_mem (regularModule A₁.toDGA) M (A₁.basis_mem α.1) (hy α)
      refine ⟨⟨w0, hw0_mem⟩, hw0_gr, ?_⟩
      apply DirectSum.ext; intro β
      change (∑ α : idx, DirectSum.of (fun _ : idx ↦ (DifferentialGradedModule.shift M (-k)).M) α (coord α.1 w0)) β = yDS β
      rw [DirectSum.sum_apply, Finset.sum_eq_single β]
      · rw [DirectSum.of_eq_same]
        change coord β.1 (∑ α : idx, tmulW (A₁.basis α.1) (yDS α)) = yDS β
        rw [map_sum, Finset.sum_eq_single β]
        · rw [hcoord_tmul, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
        · intro α _ hαβ
          rw [hcoord_tmul, Module.Basis.repr_self]
          have hne : β.1 ≠ α.1 := fun h ↦ hαβ (Subtype.ext h.symm)
          rw [Finsupp.single_eq_of_ne hne, zero_smul]
        · intro hnot; exact absurd (Finset.mem_univ β) hnot
      · intro α _ hαβ; rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hαβ)]
      · intro hnot; exact absurd (Finset.mem_univ β) hnot
    have hexact : ∀ (n : ℤ) (w : (truncMod k).M), w ∈ (truncMod k).grading n → π.toFun w = 0 →
        ∃ u ∈ (truncMod (k + 1)).grading n, ι.toFun u = w := by
      intro n w hw hπw
      have hu_mem : w.1 ∈ truncSub (k + 1) := fun α hα ↦ by
        by_cases hlt : A₁.basisDeg α < k
        · exact w.2 α hlt
        · have heq : A₁.basisDeg α = k := by omega
          have hβ := congrArg (fun z : Q.M ↦
            DirectSum.component R idx (fun _ : idx ↦ (DifferentialGradedModule.shift M (-k)).M) ⟨α, heq⟩ z) hπw
          change (∑ γ : idx, DirectSum.of (fun _ : idx ↦ (DifferentialGradedModule.shift M (-k)).M) γ
            (coord γ.1 w.1)) ⟨α, heq⟩ = 0 at hβ
          rw [DirectSum.sum_apply, Finset.sum_eq_single ⟨α, heq⟩, DirectSum.of_eq_same] at hβ
          · exact hβ
          · intro γ _ hγ; rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hγ)]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
      exact ⟨⟨w.1, hu_mem⟩, hw, Subtype.ext rfl⟩
    -- Vanishing on `Q = ⨁_{idx} shift M (-k)`!
    have hQ : ∀ (n : ℤ) (φ : ((toDerivedCategory' A₂).obj Q)⟦n⟧ ⟶ Z), φ = 0 := by
      intro n φ
      have hsumQ : ∑ α : idx,
          (directSumProj (fun _ : idx ↦ DifferentialGradedModule.shift M (-k)) α ≫
            directSumInj (fun _ : idx ↦ DifferentialGradedModule.shift M (-k)) α) = 𝟙 Q :=
        directSum_sum_proj_comp_inj (fun _ : idx ↦ DifferentialGradedModule.shift M (-k))
      have hsumD : ∑ α : idx,
          ((toDerivedCategory' A₂).map (directSumProj _ α))⟦n⟧' ≫
            ((toDerivedCategory' A₂).map (directSumInj _ α))⟦n⟧' = 𝟙 (((toDerivedCategory' A₂).obj Q)⟦n⟧) := by
        have h1 : ∀ α : idx,
            ((toDerivedCategory' A₂).map (directSumProj (fun _ : idx ↦ DifferentialGradedModule.shift M (-k)) α))⟦n⟧' ≫
              ((toDerivedCategory' A₂).map (directSumInj (fun _ : idx ↦ DifferentialGradedModule.shift M (-k)) α))⟦n⟧' =
            ((toDerivedCategory' A₂).map (directSumProj _ α ≫ directSumInj _ α))⟦n⟧' := fun α ↦ by
          rw [Functor.map_comp, Functor.map_comp]
        simp_rw [h1]
        rw [← Functor.map_sum, ← Functor.map_sum, hsumQ,
          (toDerivedCategory' A₂).map_id, (CategoryTheory.shiftFunctor (derivedCategory' A₂) n).map_id]
      have hcomp0 : ∀ α : idx,
          ((toDerivedCategory' A₂).map (directSumInj (fun _ : idx ↦ DifferentialGradedModule.shift M (-k)) α))⟦n⟧' ≫ φ = 0 := by
        intro α
        let Qloc := (quasiIsomorphisms' A₂).Q
        let eS : ((toDerivedCategory' A₂).obj (DifferentialGradedModule.shift M (-k)))⟦n⟧ ≅
            ((toDerivedCategory' A₂).obj M)⟦(-k) + n⟧ :=
          (shiftFunctor (derivedCategory' A₂) n).mapIso
            (Qloc.mapIso (eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A₂) ℤ M (-k)).symm) ≪≫
              (Qloc.commShiftIso (-k)).app ((toHomotopyCategory A₂).obj M)) ≪≫
          ((shiftFunctorAdd' (derivedCategory' A₂) (-k) n ((-k) + n) rfl).app ((toDerivedCategory' A₂).obj M)).symm
        exact (cancel_epi eS.inv).mp ((hM ((-k) + n) (eS.inv ≫ _)).trans comp_zero.symm)
      calc φ = 𝟙 _ ≫ φ := (Category.id_comp φ).symm
        _ = (∑ α : idx, ((toDerivedCategory' A₂).map (directSumProj _ α))⟦n⟧' ≫
              ((toDerivedCategory' A₂).map (directSumInj _ α))⟦n⟧') ≫ φ := by rw [hsumD]
        _ = ∑ α : idx, ((toDerivedCategory' A₂).map (directSumProj _ α))⟦n⟧' ≫
              (((toDerivedCategory' A₂).map (directSumInj _ α))⟦n⟧' ≫ φ) := by
            rw [Preadditive.sum_comp]; refine Finset.sum_congr rfl fun _ _ ↦ Category.assoc _ _ _
        _ = 0 := Finset.sum_eq_zero fun α _ ↦ by rw [hcomp0 α, comp_zero]
    obtain ⟨δ, hTri⟩ := exists_distTriang_of_shortExact ι π hιπ hι_inj hπ_surj hexact
    -- Rotate `truncMod (k+1) → truncMod k → Q → truncMod (k+1)[1]` to put `truncMod k` in slot 3!
    have hrot := Pretriangulated.inv_rot_of_distTriang _ hTri
    refine hom_vanish_of_distTriang hrot (fun n φ ↦ ?_) ih
    -- Slot 1 of `inv_rot` is `Q⟦-1⟧`!
    let eQ : ((toDerivedCategory' A₂).obj Q)⟦(-1) + n⟧ ≅ (((toDerivedCategory' A₂).obj Q)⟦(-1 : ℤ)⟧)⟦n⟧ :=
      (shiftFunctorAdd' (derivedCategory' A₂) (-1 : ℤ) n ((-1) + n) rfl).app _
    exact (cancel_epi eQ.hom).mp ((hQ ((-1) + n) (eQ.hom ≫ φ)).trans comp_zero.symm)
  -- Step 2: Bounds `[lo, hi]` for `A₁.basisDeg`.
  have finset_int_bounds : ∀ s : Finset ℤ, ∃ lo hi : ℤ, lo ≤ hi + 1 ∧ ∀ x ∈ s, lo ≤ x ∧ x ≤ hi := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, 0, by omega, fun _ h ↦ by simp at h⟩
    | cons a s' ha ih =>
      obtain ⟨lo, hi, hle, h⟩ := ih
      refine ⟨min a lo, max a hi, by omega, fun x hx ↦ ?_⟩
      rcases Finset.mem_cons.mp hx with rfl | hx'
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
      · exact ⟨(min_le_right _ _).trans (h x hx').1, (h x hx').2.trans (le_max_right _ _)⟩
  obtain ⟨lo, hi, hlo_le, hRange⟩ := finset_int_bounds (Finset.univ.image A₁.basisDeg)
  have htop : ∀ (n : ℤ) (φ : ((toDerivedCategory' A₂).obj (truncMod (hi + 1)))⟦n⟧ ⟶ Z), φ = 0 := by
    intro n φ
    have hsub : Subsingleton (truncMod (hi + 1)).M := ⟨fun u v ↦ Subtype.ext (by
      rw [hrecon u.1, hrecon v.1]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have h := hRange (A₁.basisDeg α) (Finset.mem_image_of_mem _ (Finset.mem_univ α))
      rw [u.2 α (by omega), v.2 α (by omega)])⟩
    have hz : IsZero (truncMod (hi + 1)) := by
      rw [IsZero.iff_id_eq_zero]; apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext
      intro x; exact @Subsingleton.elim _ hsub _ _
    exact ((CategoryTheory.shiftFunctor (derivedCategory' A₂) n).map_isZero ((toDerivedCategory' A₂).map_isZero hz)).eq_of_src φ 0
  -- Downward induction from `hi + 1` to `lo`!
  have hdown : ∀ m : ℕ, ∀ (n : ℤ) (φ : ((toDerivedCategory' A₂).obj (truncMod (hi + 1 - m)))⟦n⟧ ⟶ Z), φ = 0 := by
    intro m
    induction m with
    | zero =>
      have h0 : hi + 1 - ((0 : ℕ) : ℤ) = hi + 1 := by omega
      rw [h0]; exact htop
    | succ m ih =>
      have hEq : hi + 1 - (m + 1 : ℕ) + 1 = hi + 1 - (m : ℕ) := by push_cast; omega
      have ih' : ∀ (n : ℤ) (φ : ((toDerivedCategory' A₂).obj (truncMod (hi + 1 - (m + 1 : ℕ) + 1)))⟦n⟧ ⟶ Z), φ = 0 := by
        rw [hEq]; exact ih
      exact hstep (hi + 1 - (m + 1 : ℕ)) ih'
  have hlo : ∀ (n : ℤ) (φ : ((toDerivedCategory' A₂).obj (truncMod lo))⟦n⟧ ⟶ Z), φ = 0 := by
    have hEq : hi + 1 - ((hi + 1 - lo).toNat : ℤ) = lo := by omega
    have h := hdown (hi + 1 - lo).toNat
    rwa [hEq] at h
  -- `truncMod lo ≅ W`!
  let eW : truncMod lo ≅ W :=
    dgModIsoOfBijective
      { toFun := (truncSub lo).subtype
        map_smul := fun _ _ ↦ rfl
        map_grading := fun _ _ hw ↦ hw
        map_d := rfl }
      ⟨fun _ _ h ↦ Subtype.ext h, fun w ↦ ⟨⟨w, fun α hα ↦ by
        have h := hRange (A₁.basisDeg α) (Finset.mem_image_of_mem _ (Finset.mem_univ α))
        omega⟩, rfl⟩⟩
  intro n φ
  let eD : ((toDerivedCategory' A₂).obj (truncMod lo))⟦n⟧ ≅ ((toDerivedCategory' A₂).obj W)⟦n⟧ :=
    (shiftFunctor (derivedCategory' A₂) n).mapIso ((toDerivedCategory' A₂).mapIso eW)
  exact (cancel_epi eD.hom).mp ((hlo n (eD.hom ≫ φ)).trans comp_zero.symm)

/-- For any `X` with `A₁.HasFiniteVertexCell X`, `Hom_{D(A₂)}(Hom_{A₁⊗A₂}(X ⊠ Δ₂, A₁ ⊠ M)[n], Z) = 0`
whenever `Hom_{D(A₂)}(M[n], Z) = 0` for all `n`. -/
theorem hom_vanish_homPresentation_dgExtRightBimodule (A₁ : FiniteDirectedDGA R)
    (A₂ : DifferentialGradedAlgebra.{0, 0} R) (M : DifferentialGradedModule.{0, 0, 0} A₂)
    {Z : derivedCategory' A₂}
    (hM : ∀ (n : ℤ) (φ : ((toDerivedCategory' A₂).obj M)⟦n⟧ ⟶ Z), φ = 0)
    {X : DifferentialGradedModule.{0, 0, 0} A₁.toDGA} (hX : A₁.HasFiniteVertexCell X) :
    ∀ (n : ℤ) (φ : ((toDerivedCategory' A₂).obj
      (homPresentation (dgExtRightBimodule X A₂)
        (dgExtModule (regularModule A₁.toDGA) M)).module)⟦n⟧ ⟶ Z), φ = 0 := by
  let W := dgExtModule (regularModule A₁.toDGA) M
  let QD := toDerivedCategory' A₂
  induction hX with
  | @of_subsingleton K hsub =>
    intro n φ
    haveI := hsub
    have hK0 : Subsingleton (dgExtRightBimodule K A₂).rightModule.M := ⟨fun x y ↦ by
      have hz : ∀ w : K.M ⊗[R] (toTensorModule A₂ A₂ (Bimodule.regular A₂.idHom)).M, w = 0 := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | add u v hu hv => rw [hu, hv, add_zero]
        | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
      exact (hz x).trans (hz y).symm⟩
    have hH0 : Subsingleton (homPresentation (dgExtRightBimodule K A₂) W).module.M := ⟨fun x y ↦ by
      have hz : ∀ u : (homPresentation (dgExtRightBimodule K A₂) W).module.M, u = 0 := fun u ↦ by
        induction u using DirectSum.Decomposition.inductionOn (homPresentation (dgExtRightBimodule K A₂) W).module.grading with
        | zero => rfl
        | add a b ha hb => rw [ha, hb, add_zero]
        | @homogeneous p g =>
          refine homModule_val_ext (dgExtRightBimodule K A₂) W (rfl : p = p) g 0 fun _ z ↦ ?_
          rw [@Subsingleton.elim _ hK0 z.1 0, map_zero, map_zero]
      exact (hz x).trans (hz y).symm⟩
    have hzero : IsZero (homPresentation (dgExtRightBimodule K A₂) W).module := by
      rw [IsZero.iff_id_eq_zero]; apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext
      intro x; exact @Subsingleton.elim _ hH0 _ _
    exact ((shiftFunctor (derivedCategory' A₂) n).map_isZero (QD.map_isZero hzero)).eq_of_src φ 0
  | vertexProj i =>
    intro n φ
    have hreg_vanish : ∀ (k : ℤ) (ψ : (QD.obj (homPresentation (dgExtRightBimodule (regularModule A₁.toDGA) A₂) W).module)⟦k⟧ ⟶ Z),
        ψ = 0 := by
      let eB := dgExtRightBimodule_regular_iso A₁.toDGA A₂
      let eH : (homPresentation (dgExtRightBimodule (regularModule A₁.toDGA) A₂) W).module ≅
          restrictScalars (inclRightDGA A₁.toDGA A₂) W :=
        { hom := precompModuleHom eB.inv W
          inv := precompModuleHom eB.hom W
          hom_inv_id := by rw [← precompModuleHom_comp, eB.hom_inv_id, precompModuleHom_id]
          inv_hom_id := by rw [← precompModuleHom_comp, eB.inv_hom_id, precompModuleHom_id] } ≪≫
        homModuleRegularIso (inclRightDGA A₁.toDGA A₂) W
      intro k ψ
      let eD : (QD.obj (homPresentation (dgExtRightBimodule (regularModule A₁.toDGA) A₂) W).module)⟦k⟧ ≅
          (QD.obj (restrictScalars (inclRightDGA A₁.toDGA A₂) W))⟦k⟧ :=
        (shiftFunctor (derivedCategory' A₂) k).mapIso (QD.mapIso eH)
      exact (cancel_epi eD.inv).mp ((hom_vanish_restrictScalars_inclRight A₁ A₂ M hM k (eD.inv ≫ ψ)).trans comp_zero.symm)
    -- `vertexProj i` is a retract of `regularModule A₁.toDGA`!
    let pH := precompModuleHom (dgExtRightBimoduleMap (A₂ := A₂) (A₁.vertexProjProj i)) W
    let iH := precompModuleHom (dgExtRightBimoduleMap (A₂ := A₂) (A₁.vertexProjIncl i)) W
    have hret : pH ≫ iH = 𝟙 _ := by
      rw [← precompModuleHom_comp, ← dgExtRightBimoduleMap_comp, A₁.vertexProjIncl_comp_proj i,
        dgExtRightBimoduleMap_id, precompModuleHom_id]
    have hretD : (QD.map pH)⟦n⟧' ≫ (QD.map iH)⟦n⟧' = 𝟙 _ := by
      rw [← (CategoryTheory.shiftFunctor (derivedCategory' A₂) n).map_comp, ← QD.map_comp, hret,
        QD.map_id, (CategoryTheory.shiftFunctor (derivedCategory' A₂) n).map_id]
    calc φ = 𝟙 _ ≫ φ := (Category.id_comp φ).symm
      _ = ((QD.map pH)⟦n⟧' ≫ (QD.map iH)⟦n⟧') ≫ φ := by rw [hretD]
      _ = (QD.map pH)⟦n⟧' ≫ ((QD.map iH)⟦n⟧' ≫ φ) := Category.assoc _ _ _
      _ = 0 := by rw [hreg_vanish n ((QD.map iH)⟦n⟧' ≫ φ), comp_zero]
  | @iso K L e _ ih =>
    intro n φ
    let eB := dgExtRightBimoduleIso (A₂ := A₂) e
    let eH : (homPresentation (dgExtRightBimodule L A₂) W).module ≅
        (homPresentation (dgExtRightBimodule K A₂) W).module :=
      { hom := precompModuleHom eB.hom W
        inv := precompModuleHom eB.inv W
        hom_inv_id := by rw [← precompModuleHom_comp, eB.inv_hom_id, precompModuleHom_id]
        inv_hom_id := by rw [← precompModuleHom_comp, eB.hom_inv_id, precompModuleHom_id] }
    let eD : (QD.obj (homPresentation (dgExtRightBimodule L A₂) W).module)⟦n⟧ ≅
        (QD.obj (homPresentation (dgExtRightBimodule K A₂) W).module)⟦n⟧ :=
      (shiftFunctor (derivedCategory' A₂) n).mapIso (QD.mapIso eH)
    exact (cancel_epi eD.inv).mp ((ih n (eD.inv ≫ φ)).trans comp_zero.symm)
  | @shift K _ k ih =>
    intro n φ
    let Qloc := (quasiIsomorphisms' A₂).Q
    let eS := homPresentation_dgExtRightBimodule_shift_iso K W k
    let eD : (QD.obj (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K k) A₂) W).module)⟦n⟧ ≅
        (QD.obj (homPresentation (dgExtRightBimodule K A₂) W).module)⟦(-k) + n⟧ :=
      (shiftFunctor (derivedCategory' A₂) n).mapIso
        (QD.mapIso eS ≪≫
          Qloc.mapIso (eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A₂) ℤ _ (-k)).symm) ≪≫
          (Qloc.commShiftIso (-k)).app _) ≪≫
      ((shiftFunctorAdd' (derivedCategory' A₂) (-k) n ((-k) + n) rfl).app _).symm
    exact (cancel_epi eD.inv).mp ((ih ((-k) + n) (eD.inv ≫ φ)).trans comp_zero.symm)
  | @directSumFin m G _ ih =>
    intro n φ
    let H := fun s : Fin m ↦ (homPresentation (dgExtRightBimodule (G s) A₂) W).module
    let eDS := homPresentation_dgExtRightBimodule_directSum_iso G W
    let eD : (QD.obj (homPresentation (dgExtRightBimodule (directSumObj G) A₂) W).module)⟦n⟧ ≅
        (QD.obj (directSumObj H))⟦n⟧ :=
      (shiftFunctor (derivedCategory' A₂) n).mapIso (QD.mapIso eDS)
    have hsumH : ∑ s : Fin m, (directSumProj H s ≫ directSumInj H s) = 𝟙 (directSumObj H) :=
      directSum_sum_proj_comp_inj H
    have hsumD : ∑ s : Fin m, (QD.map (directSumProj H s))⟦n⟧' ≫ (QD.map (directSumInj H s))⟦n⟧' =
        𝟙 ((QD.obj (directSumObj H))⟦n⟧) := by
      have h1 : ∀ s : Fin m, (QD.map (directSumProj H s))⟦n⟧' ≫ (QD.map (directSumInj H s))⟦n⟧' =
          (QD.map (directSumProj H s ≫ directSumInj H s))⟦n⟧' := fun _ ↦ by
        rw [Functor.map_comp, Functor.map_comp]
      simp_rw [h1]
      rw [← Functor.map_sum, ← Functor.map_sum, hsumH,
        QD.map_id, (CategoryTheory.shiftFunctor (derivedCategory' A₂) n).map_id]
    refine (cancel_epi eD.inv).mp ?_
    rw [comp_zero]
    calc eD.inv ≫ φ = 𝟙 _ ≫ (eD.inv ≫ φ) := (Category.id_comp _).symm
      _ = (∑ s : Fin m, (QD.map (directSumProj H s))⟦n⟧' ≫ (QD.map (directSumInj H s))⟦n⟧') ≫ (eD.inv ≫ φ) := by
            rw [hsumD]
      _ = ∑ s : Fin m, (QD.map (directSumProj H s))⟦n⟧' ≫ ((QD.map (directSumInj H s))⟦n⟧' ≫ (eD.inv ≫ φ)) := by
            rw [Preadditive.sum_comp]; refine Finset.sum_congr rfl fun _ _ ↦ Category.assoc _ _ _
      _ = 0 := Finset.sum_eq_zero fun s _ ↦ by
            rw [ih s n ((QD.map (directSumInj H s))⟦n⟧' ≫ (eD.inv ≫ φ)), comp_zero]
  | @cone K L f _ _ ihK ihL =>
    obtain ⟨α, β, δ, hTri⟩ := exists_distTriang_homPresentation_dgExtRightBimodule_cone f W
    have hrot := Pretriangulated.inv_rot_of_distTriang _ hTri
    have ihK1 : ∀ (n : ℤ) (φ : (QD.obj (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W).module)⟦n⟧ ⟶ Z),
        φ = 0 := by
      intro n φ
      let Qloc := (quasiIsomorphisms' A₂).Q
      let eS := homPresentation_dgExtRightBimodule_shift_iso K W 1
      let eD : (QD.obj (homPresentation (dgExtRightBimodule (DifferentialGradedModule.shift K 1) A₂) W).module)⟦n⟧ ≅
          (QD.obj (homPresentation (dgExtRightBimodule K A₂) W).module)⟦(-1) + n⟧ :=
        (shiftFunctor (derivedCategory' A₂) n).mapIso
          (QD.mapIso eS ≪≫
            Qloc.mapIso (eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A₂) ℤ _ (-1)).symm) ≪≫
            (Qloc.commShiftIso (-1)).app _) ≪≫
        ((shiftFunctorAdd' (derivedCategory' A₂) (-1) n ((-1) + n) rfl).app _).symm
      exact (cancel_epi eD.inv).mp ((ihK ((-1) + n) (eD.inv ≫ φ)).trans comp_zero.symm)
    refine hom_vanish_of_distTriang hrot (fun n φ ↦ ?_) ihK1
    let eL : (QD.obj (homPresentation (dgExtRightBimodule L A₂) W).module)⟦(-1) + n⟧ ≅
        ((QD.obj (homPresentation (dgExtRightBimodule L A₂) W).module)⟦(-1 : ℤ)⟧)⟦n⟧ :=
      (shiftFunctorAdd' (derivedCategory' A₂) (-1 : ℤ) n ((-1) + n) rfl).app _
    exact (cancel_epi eL.hom).mp ((ihL ((-1) + n) (eL.hom ≫ φ)).trans comp_zero.symm)

/-! ### The three bimodule test families and their kernel conditions -/

section KernelConditionsMain

variable (A₁ A₂ : FiniteDirectedDGA R)
variable {ιL ιR : Type 0}
variable (L_tests : ιL → DifferentialGradedModule.{0, 0, 0} A₁.toDGA)
variable (R_tests : ιR → DifferentialGradedModule.{0, 0, 0} A₂.toDGA)

/-- Left bimodule tests `L_i ⊠_R A₂` in `D(A₁ ⊗_R A₂)`. -/
def bimodK1 : ιL → derivedCategory' (A₁.tensorFD A₂).toDGA :=
  fun i ↦ (toDerivedCategory' (A₁.tensorFD A₂).toDGA).obj
    (dgExtModule (L_tests i) (regularModule A₂.toDGA))

/-- Right bimodule tests `A₁ ⊠_R R_j` in `D(A₁ ⊗_R A₂)`. -/
def bimodK2 : ιR → derivedCategory' (A₁.tensorFD A₂).toDGA :=
  fun j ↦ (toDerivedCategory' (A₁.tensorFD A₂).toDGA).obj
    (dgExtModule (regularModule A₁.toDGA) (R_tests j))

/-- Joint bimodule tests `L_i ⊠_R R_j` in `D(A₁ ⊗_R A₂)`. -/
def bimodK3 : (ιL × ιR) → derivedCategory' (A₁.tensorFD A₂).toDGA :=
  fun p ↦ (toDerivedCategory' (A₁.tensorFD A₂).toDGA).obj
    (dgExtModule (L_tests p.1) (R_tests p.2))

lemma bimodK1_isCompact (hL : ∀ i, A₁.HasFiniteVertexCell (L_tests i)) (i : ιL) :
    IsCompactObject.{0} (bimodK1 A₁ A₂ L_tests i) :=
  (hasFiniteVertexCell_dgExtModule A₁ A₂ (hL i) (hasFiniteVertexCell_regularModule A₂)).isCompactObject

lemma bimodK2_isCompact (hR : ∀ j, A₂.HasFiniteVertexCell (R_tests j)) (j : ιR) :
    IsCompactObject.{0} (bimodK2 A₁ A₂ R_tests j) :=
  (hasFiniteVertexCell_dgExtModule A₁ A₂ (hasFiniteVertexCell_regularModule A₁) (hR j)).isCompactObject

lemma bimodK3_isCompact (hL : ∀ i, A₁.HasFiniteVertexCell (L_tests i))
    (hR : ∀ j, A₂.HasFiniteVertexCell (R_tests j)) (p : ιL × ιR) :
    IsCompactObject.{0} (bimodK3 A₁ A₂ L_tests R_tests p) :=
  (hasFiniteVertexCell_dgExtModule A₁ A₂ (hL p.1) (hR p.2)).isCompactObject

/-- **Kernel condition `h₁`**: every `K₁`-local object of `D(A₁ ⊗ A₂)` is `K₃`-local. -/
theorem bimod_h1 (hL : ∀ i, A₁.HasFiniteVertexCell (L_tests i))
    (hR : ∀ j, A₂.HasFiniteVertexCell (R_tests j)) :
    letI : ∀ i, IsCompactObject.{0} (bimodK1 A₁ A₂ L_tests i) := bimodK1_isCompact A₁ A₂ L_tests hL
    letI : ∀ p, IsCompactObject.{0} (bimodK3 A₁ A₂ L_tests R_tests p) := bimodK3_isCompact A₁ A₂ L_tests R_tests hL hR
    ∀ Y, IntegralARC.WindowLift.localObjects (bimodK1 A₁ A₂ L_tests) Y →
      IntegralARC.WindowLift.localObjects (bimodK3 A₁ A₂ L_tests R_tests) Y := by
  letI : ∀ i, IsCompactObject.{0} (bimodK1 A₁ A₂ L_tests i) := bimodK1_isCompact A₁ A₂ L_tests hL
  letI : ∀ p, IsCompactObject.{0} (bimodK3 A₁ A₂ L_tests R_tests p) := bimodK3_isCompact A₁ A₂ L_tests R_tests hL hR
  intro Y hY
  rw [IntegralARC.WindowLift.localObjects_iff]
  rintro ⟨i, j⟩ n f
  have hY1 := (IntegralARC.WindowLift.localObjects_iff _ Y).mp hY
  let F := dgExtRightFunctor (L_tests i) A₂.toDGA
  let Y' : derivedCategory' (A₁.toDGA.tensorProduct A₂.toDGA) := Y
  have hreg : ∀ (k : ℤ) (φ : (F.obj ((toDerivedCategory' A₂.toDGA).obj (regularModule A₂.toDGA)))⟦k⟧ ⟶ Y'),
      φ = 0 := by
    intro k φ
    let eReg : F.obj ((toDerivedCategory' A₂.toDGA).obj (regularModule A₂.toDGA)) ≅
        bimodK1 A₁ A₂ L_tests i :=
      derivedTensor_dgExtRightBimodule_iso (L_tests i)
        (hasFiniteVertexCell_regularModule A₂).leftOrthogonal_acyclic
    let eS : (F.obj ((toDerivedCategory' A₂.toDGA).obj (regularModule A₂.toDGA)))⟦k⟧ ≅
        (bimodK1 A₁ A₂ L_tests i)⟦k⟧ :=
      (CategoryTheory.shiftFunctor (derivedCategory' (A₁.toDGA.tensorProduct A₂.toDGA)) k).mapIso eReg
    exact (cancel_epi eS.inv).mp ((hY1 i k (eS.inv ≫ φ)).trans comp_zero.symm)
  have hRj := hom_vanish_of_hasFiniteVertexCell A₂ F hreg (hR j)
  let eRj : F.obj ((toDerivedCategory' A₂.toDGA).obj (R_tests j)) ≅
      bimodK3 A₁ A₂ L_tests R_tests (i, j) :=
    derivedTensor_dgExtRightBimodule_iso (L_tests i) (hR j).leftOrthogonal_acyclic
  let eS : (F.obj ((toDerivedCategory' A₂.toDGA).obj (R_tests j)))⟦n⟧ ≅
      (bimodK3 A₁ A₂ L_tests R_tests (i, j))⟦n⟧ :=
    (CategoryTheory.shiftFunctor (derivedCategory' (A₁.toDGA.tensorProduct A₂.toDGA)) n).mapIso eRj
  exact (cancel_epi eS.hom).mp ((hRj n (eS.hom ≫ f)).trans comp_zero.symm)

/-- **Kernel condition `h₂`**: every `K₂`-local object of `D(A₁ ⊗ A₂)` is `K₃`-local. -/
theorem bimod_h2 (hL : ∀ i, A₁.HasFiniteVertexCell (L_tests i))
    (hR : ∀ j, A₂.HasFiniteVertexCell (R_tests j)) :
    letI : ∀ j, IsCompactObject.{0} (bimodK2 A₁ A₂ R_tests j) := bimodK2_isCompact A₁ A₂ R_tests hR
    letI : ∀ p, IsCompactObject.{0} (bimodK3 A₁ A₂ L_tests R_tests p) := bimodK3_isCompact A₁ A₂ L_tests R_tests hL hR
    ∀ Y, IntegralARC.WindowLift.localObjects (bimodK2 A₁ A₂ R_tests) Y →
      IntegralARC.WindowLift.localObjects (bimodK3 A₁ A₂ L_tests R_tests) Y := by
  let : ∀ j, IsCompactObject.{0} (bimodK2 A₁ A₂ R_tests j) := bimodK2_isCompact A₁ A₂ R_tests hR
  let : ∀ p, IsCompactObject.{0} (bimodK3 A₁ A₂ L_tests R_tests p) := bimodK3_isCompact A₁ A₂ L_tests R_tests hL hR
  intro Y hY
  rw [IntegralARC.WindowLift.localObjects_iff]
  rintro ⟨i, j⟩ n f
  have hY2 := (IntegralARC.WindowLift.localObjects_iff _ Y).mp hY
  let F := dgExtLeftFunctor A₁.toDGA (R_tests j)
  let Y' : derivedCategory' (A₁.toDGA.tensorProduct A₂.toDGA) := Y
  have hreg : ∀ (k : ℤ) (φ : (F.obj ((toDerivedCategory' A₁.toDGA).obj (regularModule A₁.toDGA)))⟦k⟧ ⟶ Y'),
      φ = 0 := by
    intro k φ
    let eReg : F.obj ((toDerivedCategory' A₁.toDGA).obj (regularModule A₁.toDGA)) ≅
        bimodK2 A₁ A₂ R_tests j :=
      derivedTensor_dgExtLeftBimodule_iso
        (hasFiniteVertexCell_regularModule A₁).leftOrthogonal_acyclic (R_tests j)
    let eS : (F.obj ((toDerivedCategory' A₁.toDGA).obj (regularModule A₁.toDGA)))⟦k⟧ ≅
        (bimodK2 A₁ A₂ R_tests j)⟦k⟧ :=
      (CategoryTheory.shiftFunctor (derivedCategory' (A₁.toDGA.tensorProduct A₂.toDGA)) k).mapIso eReg
    exact (cancel_epi eS.inv).mp ((hY2 j k (eS.inv ≫ φ)).trans comp_zero.symm)
  have hLi := hom_vanish_of_hasFiniteVertexCell A₁ F hreg (hL i)
  let eLi : F.obj ((toDerivedCategory' A₁.toDGA).obj (L_tests i)) ≅
      bimodK3 A₁ A₂ L_tests R_tests (i, j) :=
    derivedTensor_dgExtLeftBimodule_iso (hL i).leftOrthogonal_acyclic (R_tests j)
  let eS : (F.obj ((toDerivedCategory' A₁.toDGA).obj (L_tests i)))⟦n⟧ ≅
      (bimodK3 A₁ A₂ L_tests R_tests (i, j))⟦n⟧ :=
    (CategoryTheory.shiftFunctor (derivedCategory' (A₁.toDGA.tensorProduct A₂.toDGA)) n).mapIso eLi
  exact (cancel_epi eS.hom).mp ((hLi n (eS.hom ≫ f)).trans comp_zero.symm)

/-- **Kernel condition `hker`**: any `K₃`-local object of `D(A₁ ⊗ A₂)` killed by `localize K₂`
is already `K₁`-local. -/
theorem bimod_hker (hL : ∀ i, A₁.HasFiniteVertexCell (L_tests i))
    (hR : ∀ j, A₂.HasFiniteVertexCell (R_tests j)) :
    letI : ∀ i, IsCompactObject.{0} (bimodK1 A₁ A₂ L_tests i) := bimodK1_isCompact A₁ A₂ L_tests hL
    letI : ∀ j, IsCompactObject.{0} (bimodK2 A₁ A₂ R_tests j) := bimodK2_isCompact A₁ A₂ R_tests hR
    letI : ∀ p, IsCompactObject.{0} (bimodK3 A₁ A₂ L_tests R_tests p) := bimodK3_isCompact A₁ A₂ L_tests R_tests hL hR
    ∀ N, IntegralARC.WindowLift.localObjects (bimodK3 A₁ A₂ L_tests R_tests) N →
      IsZero ((IntegralARC.WindowLift.localize (bimodK2 A₁ A₂ R_tests)).obj N) →
      IntegralARC.WindowLift.localObjects (bimodK1 A₁ A₂ L_tests) N := by
  let : ∀ i, IsCompactObject.{0} (bimodK1 A₁ A₂ L_tests i) := bimodK1_isCompact A₁ A₂ L_tests hL
  let : ∀ j, IsCompactObject.{0} (bimodK2 A₁ A₂ R_tests j) := bimodK2_isCompact A₁ A₂ R_tests hR
  let : ∀ p, IsCompactObject.{0} (bimodK3 A₁ A₂ L_tests R_tests p) := bimodK3_isCompact A₁ A₂ L_tests R_tests hL hR
  intro N hN3 hN2
  rw [IntegralARC.WindowLift.localObjects_iff]
  intro i n φ
  let E : Bimodule A₂.toDGA (A₁.tensorFD A₂).toDGA := dgExtRightBimodule (L_tests i) A₂.toDGA
  have hE_cell : (A₁.tensorFD A₂).HasFiniteVertexCell E.rightModule :=
    hasFiniteVertexCell_dgExtRightBimodule_rightModule A₁ A₂ (hL i)
  let F : derivedCategory' A₂.toDGA ⥤ derivedCategory' (A₁.tensorFD A₂).toDGA :=
    derivedTensorFunctor E
  let G : derivedCategory' (A₁.tensorFD A₂).toDGA ⥤ derivedCategory' A₂.toDGA :=
    (derivedHomData A₂.toDGA (A₁.tensorFD A₂).toDGA E.rightModule E.leftAction).functor
  let adjFG : F ⊣ G := derivedTensorFunctor_adj_derivedHomFunctor E
  let eG : derivedTensorFunctor (homDualBimodule E) ≅ G :=
    derivedTensor_homDualBimodule_iso_derivedHom (A₁.tensorFD A₂) E hE_cell
  let H : derivedCategory' A₂.toDGA ⥤ derivedCategory' (A₁.tensorFD A₂).toDGA :=
    (derivedHomData (A₁.tensorFD A₂).toDGA A₂.toDGA
      (homDualBimodule E).rightModule (homDualBimodule E).leftAction).functor
  let adjGH : G ⊣ H :=
    (derivedTensorFunctor_adj_derivedHomFunctor (homDualBimodule E)).ofNatIsoLeft eG
  let Z : derivedCategory' A₂.toDGA := G.obj N
  -- Step 1: `Z` is `R_tests`-local!
  have hZ_R : ∀ (j : ιR) (k : ℤ) (ψ : ((toDerivedCategory' A₂.toDGA).obj (R_tests j))⟦k⟧ ⟶ Z), ψ = 0 := by
    intro j k ψ
    have hN3' := (IntegralARC.WindowLift.localObjects_iff _ N).mp hN3
    let eRj : F.obj ((toDerivedCategory' A₂.toDGA).obj (R_tests j)) ≅
        bimodK3 A₁ A₂ L_tests R_tests (i, j) :=
      derivedTensor_dgExtRightBimodule_iso (L_tests i) (hR j).leftOrthogonal_acyclic
    let eFshift : F.obj (((toDerivedCategory' A₂.toDGA).obj (R_tests j))⟦k⟧) ≅
        (bimodK3 A₁ A₂ L_tests R_tests (i, j))⟦k⟧ :=
      (F.commShiftIso k).app _ ≪≫
        (CategoryTheory.shiftFunctor (derivedCategory' (A₁.tensorFD A₂).toDGA) k).mapIso eRj
    have h0 : eFshift.inv ≫ (adjFG.homEquiv _ N).symm ψ = 0 := hN3' (i, j) k _
    have h1 : (adjFG.homEquiv _ N).symm ψ = 0 := (cancel_epi eFshift.inv).mp (h0.trans comp_zero.symm)
    have hz : (adjFG.homEquiv _ N).symm (0 : ((toDerivedCategory' A₂.toDGA).obj (R_tests j))⟦k⟧ ⟶ Z) = 0 := by
      rw [Adjunction.homEquiv_counit, F.map_zero, zero_comp]
    exact (adjFG.homEquiv _ N).symm.injective (h1.trans hz.symm)
  -- Step 2: `H.obj Z` is `K₂`-local!
  have hHZ : IntegralARC.WindowLift.localObjects (bimodK2 A₁ A₂ R_tests) (H.obj Z) := by
    rw [IntegralARC.WindowLift.localObjects_iff]
    intro j k ψ
    let η : G.obj ((bimodK2 A₁ A₂ R_tests j)⟦k⟧) ⟶ Z := (adjGH.homEquiv _ Z).symm ψ
    have hQbij : ∀ P : HomotopyCategory (A₁.tensorFD A₂).toDGA,
        Function.Bijective ((quasiIsomorphisms' (A₁.tensorFD A₂).toDGA).Q.map :
          ((toHomotopyCategory (A₁.tensorFD A₂).toDGA).obj E.rightModule ⟶ P) → _) :=
      fun P ↦ bijective_q_map_of_leftOrthogonal hE_cell.leftOrthogonal_acyclic P
    haveI : IsIso (derivedHomData A₂.toDGA (A₁.tensorFD A₂).toDGA E.rightModule E.leftAction).comparison :=
      DerivedHomData.isIso_comparison_of_bijective_q_map A₂.toDGA (A₁.tensorFD A₂).toDGA
        E.rightModule E.leftAction (derivedHomData A₂.toDGA (A₁.tensorFD A₂).toDGA E.rightModule E.leftAction) hQbij
    let Wj := dgExtModule (regularModule A₁.toDGA) (R_tests j)
    let eG_shift : G.obj ((bimodK2 A₁ A₂ R_tests j)⟦k⟧) ≅
        ((toDerivedCategory' A₂.toDGA).obj (homPresentation E Wj).module)⟦k⟧ :=
      (eG.symm.app _) ≪≫
      ((derivedTensorFunctor (homDualBimodule E)).commShiftIso k).app _ ≪≫
      (CategoryTheory.shiftFunctor (derivedCategory' A₂.toDGA) k).mapIso (eG.app _) ≪≫
      (CategoryTheory.shiftFunctor (derivedCategory' A₂.toDGA) k).mapIso
        ((asIso ((derivedHomData A₂.toDGA (A₁.tensorFD A₂).toDGA E.rightModule E.leftAction).comparison.app
          ((toHomotopyCategory (A₁.tensorFD A₂).toDGA).obj Wj))).symm ≪≫
        (quasiIsomorphisms' A₂.toDGA).Q.mapIso ((homHomotopyDescent E.rightModule E.leftAction).app Wj))
    have hη0 : eG_shift.inv ≫ η = 0 :=
      hom_vanish_homPresentation_dgExtRightBimodule A₁ A₂.toDGA (R_tests j) (hZ_R j) (hL i) k _
    have hη_eq : η = 0 := (cancel_epi eG_shift.inv).mp (hη0.trans comp_zero.symm)
    have hz : (adjGH.homEquiv _ Z).symm (0 : (bimodK2 A₁ A₂ R_tests j)⟦k⟧ ⟶ H.obj Z) = 0 := by
      rw [Adjunction.homEquiv_counit]
      have hGz : G.map (0 : (bimodK2 A₁ A₂ R_tests j)⟦k⟧ ⟶ H.obj Z) = 0 := by
        have h := eG.hom.naturality (0 : (bimodK2 A₁ A₂ R_tests j)⟦k⟧ ⟶ H.obj Z)
        rw [(derivedTensorFunctor (homDualBimodule E)).map_zero, zero_comp] at h
        exact (cancel_epi (eG.hom.app _)).mp (h.symm.trans comp_zero.symm)
      rw [hGz, zero_comp]
    exact (adjGH.homEquiv _ Z).symm.injective (hη_eq.trans hz.symm)
  -- Step 3: Since `IsZero ((localize K₂).obj N)` and `H.obj Z ∈ localObjects K₂`, `Hom(N, H.obj Z) = 0`,
  -- hence `Hom(Z, Z) = Hom(G.obj N, Z) = 0`, so `IsZero Z`!
  have hZ0 : IsZero Z := by
    rw [IsZero.iff_id_eq_zero]
    let adjLoc := Adjunction.ofIsRightAdjoint (IntegralARC.WindowLift.localObjects (bimodK2 A₁ A₂ R_tests)).ι
    have hNH0 : (adjGH.homEquiv N Z) (𝟙 Z) = 0 := by
      let u : (IntegralARC.WindowLift.localize (bimodK2 A₁ A₂ R_tests)).obj N ⟶ ⟨H.obj Z, hHZ⟩ :=
        (adjLoc.homEquiv N ⟨H.obj Z, hHZ⟩).symm ((adjGH.homEquiv N Z) (𝟙 Z))
      have hu0 : u = 0 := hN2.eq_of_src u 0
      calc (adjGH.homEquiv N Z) (𝟙 Z)
          = adjLoc.homEquiv N ⟨H.obj Z, hHZ⟩ u := ((adjLoc.homEquiv N ⟨H.obj Z, hHZ⟩).apply_symm_apply _).symm
        _ = adjLoc.homEquiv N ⟨H.obj Z, hHZ⟩ 0 := by rw [hu0]
        _ = 0 := by
          rw [Adjunction.homEquiv_unit]
          have hι0 : (IntegralARC.WindowLift.localObjects (bimodK2 A₁ A₂ R_tests)).ι.map
              (0 : (IntegralARC.WindowLift.localize (bimodK2 A₁ A₂ R_tests)).obj N ⟶ ⟨H.obj Z, hHZ⟩) = 0 := rfl
          rw [hι0, comp_zero]
    have hz : (adjGH.homEquiv N Z) (0 : G.obj N ⟶ Z) = 0 := by
      apply (adjGH.homEquiv N Z).symm.injective
      rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
      have hGz : G.map (0 : N ⟶ H.obj Z) = 0 := by
        have h := eG.hom.naturality (0 : N ⟶ H.obj Z)
        rw [(derivedTensorFunctor (homDualBimodule E)).map_zero, zero_comp] at h
        exact (cancel_epi (eG.hom.app _)).mp (h.symm.trans comp_zero.symm)
      rw [hGz, zero_comp]
    exact (adjGH.homEquiv N Z).injective (hNH0.trans hz.symm)
  -- Step 4: By `adjFG : F ⊣ G`, `Hom((K₁ i)⟦n⟧, N) ≃ Hom((QD A₂)⟦n⟧, Z) = 0`!
  let eReg : F.obj ((toDerivedCategory' A₂.toDGA).obj (regularModule A₂.toDGA)) ≅
      bimodK1 A₁ A₂ L_tests i :=
    derivedTensor_dgExtRightBimodule_iso (L_tests i)
      (hasFiniteVertexCell_regularModule A₂).leftOrthogonal_acyclic
  let eFreg : F.obj (((toDerivedCategory' A₂.toDGA).obj (regularModule A₂.toDGA))⟦n⟧) ≅
      (bimodK1 A₁ A₂ L_tests i)⟦n⟧ :=
    (F.commShiftIso n).app _ ≪≫
      (CategoryTheory.shiftFunctor (derivedCategory' (A₁.tensorFD A₂).toDGA) n).mapIso eReg
  have h0 : (adjFG.homEquiv _ N) (eFreg.hom ≫ φ) = 0 := hZ0.eq_of_tgt _ 0
  have hz : (adjFG.homEquiv _ N) (0 : F.obj (((toDerivedCategory' A₂.toDGA).obj (regularModule A₂.toDGA))⟦n⟧) ⟶ N) = 0 := by
    apply (adjFG.homEquiv _ N).symm.injective
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, F.map_zero, zero_comp]
  have h1 : eFreg.hom ≫ φ = 0 := (adjFG.homEquiv _ N).injective (h0.trans hz.symm)
  exact (cancel_epi eFreg.hom).mp (h1.trans comp_zero.symm)

/-- Derived equivalence `D(A₂ ⊗ A₁) ≌ D(A₁ ⊗ A₂)` induced by `tensorSwap A₁ A₂`. -/
def derivedSwapEquiv (A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R) :
    derivedCategory' (tensorProduct A₂ A₁) ≌ derivedCategory' (tensorProduct A₁ A₂) :=
  let F := derivedRestriction (tensorSwap A₁ A₂)
  let G := derivedRestriction (tensorSwap A₂ A₁)
  let hunit : 𝟭 (derivedCategory' (tensorProduct A₂ A₁)) ≅ F ⋙ G :=
    (derivedRestrictionIdIso (A := tensorProduct A₂ A₁)).symm ≪≫
      eqToIso (congrArg derivedRestriction (tensorSwap_comp_self A₂ A₁).symm) ≪≫
      (derivedRestrictionComp (tensorSwap A₂ A₁) (tensorSwap A₁ A₂)).symm
  let hcounit : G ⋙ F ≅ 𝟭 (derivedCategory' (tensorProduct A₁ A₂)) :=
    derivedRestrictionComp (tensorSwap A₁ A₂) (tensorSwap A₂ A₁) ≪≫
      eqToIso (congrArg derivedRestriction (tensorSwap_comp_self A₁ A₂)) ≪≫
      derivedRestrictionIdIso (A := tensorProduct A₁ A₂)
  CategoryTheory.Equivalence.mk F G hunit hcounit

/-- **Symmetric kernel condition `hker_symm`**: any `K₃`-local object of `D(A₁ ⊗ A₂)` killed by
`localize K₁` is already `K₂`-local. Obtained by transporting `bimod_hker A₂ A₁` across
`derivedSwapEquiv`. -/
theorem bimod_hker_symm (hL : ∀ i, A₁.HasFiniteVertexCell (L_tests i))
    (hR : ∀ j, A₂.HasFiniteVertexCell (R_tests j)) :
    letI : ∀ i, IsCompactObject.{0} (bimodK1 A₁ A₂ L_tests i) := bimodK1_isCompact A₁ A₂ L_tests hL
    letI : ∀ j, IsCompactObject.{0} (bimodK2 A₁ A₂ R_tests j) := bimodK2_isCompact A₁ A₂ R_tests hR
    letI : ∀ p, IsCompactObject.{0} (bimodK3 A₁ A₂ L_tests R_tests p) := bimodK3_isCompact A₁ A₂ L_tests R_tests hL hR
    ∀ N, IntegralARC.WindowLift.localObjects (bimodK3 A₁ A₂ L_tests R_tests) N →
      IsZero ((IntegralARC.WindowLift.localize (bimodK1 A₁ A₂ L_tests)).obj N) →
      IntegralARC.WindowLift.localObjects (bimodK2 A₁ A₂ R_tests) N := by
  let : ∀ i, IsCompactObject.{0} (bimodK1 A₁ A₂ L_tests i) := bimodK1_isCompact A₁ A₂ L_tests hL
  let : ∀ j, IsCompactObject.{0} (bimodK2 A₁ A₂ R_tests j) := bimodK2_isCompact A₁ A₂ R_tests hR
  let : ∀ p, IsCompactObject.{0} (bimodK3 A₁ A₂ L_tests R_tests p) := bimodK3_isCompact A₁ A₂ L_tests R_tests hL hR
  let : ∀ j, IsCompactObject.{0} (bimodK1 A₂ A₁ R_tests j) := bimodK1_isCompact A₂ A₁ R_tests hR
  let : ∀ i, IsCompactObject.{0} (bimodK2 A₂ A₁ L_tests i) := bimodK2_isCompact A₂ A₁ L_tests hL
  let : ∀ p, IsCompactObject.{0} (bimodK3 A₂ A₁ R_tests L_tests p) := bimodK3_isCompact A₂ A₁ R_tests L_tests hR hL
  intro N hN3 hN1
  let eSw : derivedCategory' (A₂.tensorFD A₁).toDGA ≌ derivedCategory' (A₁.tensorFD A₂).toDGA :=
    derivedSwapEquiv A₁.toDGA A₂.toDGA
  let N' : derivedCategory' (A₂.tensorFD A₁).toDGA := eSw.inverse.obj N
  -- Helper: `eSw.functor.obj (QD (M₂ ⊠ M₁)) ≅ QD (M₁ ⊠ M₂)`!
  have hSw_ext : ∀ (M₁ : DifferentialGradedModule.{0, 0, 0} A₁.toDGA)
      (M₂ : DifferentialGradedModule.{0, 0, 0} A₂.toDGA),
      Nonempty (eSw.functor.obj ((toDerivedCategory' (A₂.tensorFD A₁).toDGA).obj (dgExtModule M₂ M₁)) ≅
        (toDerivedCategory' (A₁.tensorFD A₂).toDGA).obj (dgExtModule M₁ M₂)) := fun M₁ M₂ ↦
    ⟨((derivedRestrictionFactorization (tensorSwap A₁.toDGA A₂.toDGA)).app
        ((toHomotopyCategory (A₂.tensorFD A₁).toDGA).obj (dgExtModule M₂ M₁))) ≪≫
      (quasiIsomorphisms' (A₁.tensorFD A₂).toDGA).Q.mapIso
        ((restrictScalarsHomotopyFunctorIso (tensorSwap A₁.toDGA A₂.toDGA)).app (dgExtModule M₂ M₁)) ≪≫
      (toDerivedCategory' (A₁.tensorFD A₂).toDGA).mapIso (dgExtModule_swap_iso M₁ M₂).symm⟩
  -- Transfer `N` being `K₃`-local to `N'` being swapped-`K₃`-local!
  have hN'3 : IntegralARC.WindowLift.localObjects (bimodK3 A₂ A₁ R_tests L_tests) N' := by
    rw [IntegralARC.WindowLift.localObjects_iff]
    rintro ⟨j, i⟩ n f
    have hN3' := (IntegralARC.WindowLift.localObjects_iff _ N).mp hN3
    obtain ⟨eObj⟩ := hSw_ext (L_tests i) (R_tests j)
    let eSh : eSw.functor.obj ((bimodK3 A₂ A₁ R_tests L_tests (j, i))⟦n⟧) ≅
        (bimodK3 A₁ A₂ L_tests R_tests (i, j))⟦n⟧ :=
      (derivedRestrictionShiftIso (tensorSwap A₁.toDGA A₂.toDGA) n).app _ ≪≫
      (CategoryTheory.shiftFunctor (derivedCategory' (A₁.tensorFD A₂).toDGA) n).mapIso eObj
    have h0 : eSh.inv ≫ eSw.functor.map f ≫ eSw.counitIso.hom.app N = 0 := hN3' (i, j) n _
    have h1 : eSw.functor.map f ≫ eSw.counitIso.hom.app N = 0 := (cancel_epi eSh.inv).mp (h0.trans comp_zero.symm)
    have h2 : eSw.functor.map f = 0 := (cancel_mono (eSw.counitIso.hom.app N)).mp (h1.trans zero_comp.symm)
    exact eSw.functor.map_injective (h2.trans (eSw.functor.map_zero _ _).symm)
  -- Transfer `IsZero ((localize K₁).obj N)` to `IsZero ((localize swapped-K₂).obj N')`!
  have hN'2 : IsZero ((IntegralARC.WindowLift.localize (bimodK2 A₂ A₁ L_tests)).obj N') := by
    let adj2 := Adjunction.ofIsRightAdjoint (IntegralARC.WindowLift.localObjects (bimodK2 A₂ A₁ L_tests)).ι
    let adj1 := Adjunction.ofIsRightAdjoint (IntegralARC.WindowLift.localObjects (bimodK1 A₁ A₂ L_tests)).ι
    rw [IsZero.iff_id_eq_zero]
    apply (adj2.homEquiv N' _).injective
    have hL_loc : IntegralARC.WindowLift.localObjects (bimodK1 A₁ A₂ L_tests)
        (eSw.functor.obj ((IntegralARC.WindowLift.localize (bimodK2 A₂ A₁ L_tests)).obj N').obj) := by
      rw [IntegralARC.WindowLift.localObjects_iff]
      intro i n g
      have hprop := (IntegralARC.WindowLift.localObjects_iff _ _).mp
        ((IntegralARC.WindowLift.localize (bimodK2 A₂ A₁ L_tests)).obj N').property
      obtain ⟨eObj⟩ := hSw_ext (L_tests i) (regularModule A₂.toDGA)
      let eSh : eSw.functor.obj ((bimodK2 A₂ A₁ L_tests i)⟦n⟧) ≅ (bimodK1 A₁ A₂ L_tests i)⟦n⟧ :=
        (derivedRestrictionShiftIso (tensorSwap A₁.toDGA A₂.toDGA) n).app _ ≪≫
        (CategoryTheory.shiftFunctor (derivedCategory' (A₁.tensorFD A₂).toDGA) n).mapIso eObj
      have hpre := hprop i n (eSw.functor.preimage (eSh.hom ≫ g))
      have hmap : eSh.hom ≫ g = 0 := by
        rw [← eSw.functor.map_preimage (eSh.hom ≫ g), hpre, eSw.functor.map_zero]
      exact (cancel_epi eSh.hom).mp (hmap.trans comp_zero.symm)
    let target : (IntegralARC.WindowLift.localObjects (bimodK1 A₁ A₂ L_tests)).FullSubcategory :=
      ⟨eSw.functor.obj ((IntegralARC.WindowLift.localize (bimodK2 A₂ A₁ L_tests)).obj N').obj, hL_loc⟩
    let v : N ⟶ target.obj := eSw.counitIso.inv.app N ≫ eSw.functor.map ((adj2.homEquiv N' _) (𝟙 _))
    have hv0 : v = 0 := by
      let u := (adj1.homEquiv N target).symm v
      have hu0 : u = 0 := hN1.eq_of_src u 0
      calc v = adj1.homEquiv N target u := ((adj1.homEquiv N target).apply_symm_apply v).symm
        _ = adj1.homEquiv N target 0 := by rw [hu0]
        _ = 0 := by
          rw [Adjunction.homEquiv_unit]
          have hι0 : (IntegralARC.WindowLift.localObjects (bimodK1 A₁ A₂ L_tests)).ι.map
              (0 : (IntegralARC.WindowLift.localize (bimodK1 A₁ A₂ L_tests)).obj N ⟶ target) = 0 := rfl
          rw [hι0, comp_zero]
    have hmap0 : eSw.functor.map ((adj2.homEquiv N' _) (𝟙 _)) = 0 :=
      (cancel_epi (eSw.counitIso.inv.app N)).mp (hv0.trans comp_zero.symm)
    have h0 : (adj2.homEquiv N' _) (𝟙 _) = 0 :=
      eSw.functor.map_injective (hmap0.trans (eSw.functor.map_zero _ _).symm)
    have h0' : (adj2.homEquiv N' ((IntegralARC.WindowLift.localize (bimodK2 A₂ A₁ L_tests)).obj N'))
        (0 : (IntegralARC.WindowLift.localize (bimodK2 A₂ A₁ L_tests)).obj N' ⟶
          (IntegralARC.WindowLift.localize (bimodK2 A₂ A₁ L_tests)).obj N') = 0 := by
      rw [Adjunction.homEquiv_unit]
      have hι0 : (IntegralARC.WindowLift.localObjects (bimodK2 A₂ A₁ L_tests)).ι.map
          (0 : (IntegralARC.WindowLift.localize (bimodK2 A₂ A₁ L_tests)).obj N' ⟶
            (IntegralARC.WindowLift.localize (bimodK2 A₂ A₁ L_tests)).obj N') = 0 := rfl
      rw [hι0, comp_zero]
    exact h0.trans h0'.symm
  have hN'1 := bimod_hker A₂ A₁ R_tests L_tests hR hL N' hN'3 hN'2
  -- Transfer `N'` being swapped-`K₁`-local back to `N` being `K₂`-local!
  rw [IntegralARC.WindowLift.localObjects_iff]
  intro j n g
  have hN'1' := (IntegralARC.WindowLift.localObjects_iff _ N').mp hN'1
  obtain ⟨eObj⟩ := hSw_ext (regularModule A₁.toDGA) (R_tests j)
  let eSh : eSw.functor.obj ((bimodK1 A₂ A₁ R_tests j)⟦n⟧) ≅ (bimodK2 A₁ A₂ R_tests j)⟦n⟧ :=
    (derivedRestrictionShiftIso (tensorSwap A₁.toDGA A₂.toDGA) n).app _ ≪≫
    (CategoryTheory.shiftFunctor (derivedCategory' (A₁.tensorFD A₂).toDGA) n).mapIso eObj
  have h0 := hN'1' j n (eSw.functor.preimage (eSh.hom ≫ g ≫ eSw.counitIso.inv.app N))
  have h1 : eSh.hom ≫ g ≫ eSw.counitIso.inv.app N = 0 := by
    rw [← eSw.functor.map_preimage (eSh.hom ≫ g ≫ eSw.counitIso.inv.app N), h0, eSw.functor.map_zero]
  have h2 : g ≫ eSw.counitIso.inv.app N = 0 := (cancel_epi eSh.hom).mp (h1.trans comp_zero.symm)
  exact (cancel_mono (eSw.counitIso.inv.app N)).mp (h2.trans zero_comp.symm)

end KernelConditionsMain

end BimoduleKernelConditions

end IntegralARC.Lift
