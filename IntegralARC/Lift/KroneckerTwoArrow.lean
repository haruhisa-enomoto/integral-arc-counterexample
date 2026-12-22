module

public import IntegralARC.Lift.FiniteDirectedResolution
public import StacksFrontier.Algebra.DifferentialGraded.Module.MappingConeTriangle
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleHom
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The Nonpositive Two-Arrow Kronecker DG Algebra `W_R`

For any commutative ring `R : Type 0`, we construct the 4-dimensional **nonpositive** finite
directed DG `R`-algebra `kroneckerDGA R` (`W_R`):
* Two vertices `0, 1` with orthogonal degree-0 idempotents `e₀, e₁`.
* Two parallel arrows `z : 0 → 1` (degree `0`) and `ℓ : 0 → 1` (degree `-2`).
* Zero differential `d = 0`.

Because `W_R` is already nonpositive (supported in `{-2, 0} ⊆ [-2, 0]`) and concentrated in even
degrees:
1. For any nonpositive `A : FiniteDirectedDGA R`, `A.tensorFD (kroneckerDGA R)` is ALREADY
   nonpositive — no post-lift regrading is required.
2. Every Koszul sign `(-1)^{|a||b|}` in `W_R` and `(W_R)ᵉ = W_Rᵒᵖ ⊗ W_R` is `+1`.
3. On `(W_R)ᵉ`, the diagonal bimodule `Δ_W` fits into a distinguished triangle `τ`:
   `X ⊞ X⟦-2⟧ ⟶ P₀₀ ⊞ P₁₁ ⟶ Δ_W`
   where `X := shift (Wᵉ.vertexProj v01) 2` (deg `-2`), `P₀₀ = Wᵉ.vertexProj v00`,
   `P₁₁ = Wᵉ.vertexProj v11`, and the correction triangle `σ` is the block-diagonal cone triangle
   `X ⊞ X ⟶ P₀₀ ⊞ P₁₁ ⟶ C₁ ⊞ C₂`,
   where `C₁ = cone(i₁ : X ⟶ P₀₀)` and `C₂ = cone(i₂ : X ⟶ P₁₁)`.
4. The auxiliary right `W_R`-module `kroneckerMark R` (`Z_W`, rank 2 with `v₀` in deg `0`, `v₁`
   in deg `-2`, `v₀ · ℓ = v₁`, `v₀ · z = 0`) is nonpositive, `ℤ`-free of rank 2, `K_W`-local
   (`K_W = cone(ℓ : P₁[2] ⟶ P₀)`), and has `Hom_{D(W_R)}(Z_W, Z_W[n]) = 0` for all `n ∉ {0, -1}`.
-/

@[expose] public section

namespace IntegralARC.Lift

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open scoped TensorProduct DirectSum GradedTensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

local instance (priority := high) dgModModuleHighK {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) dgaModuleHighK {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) :
    Module R A.A := A.isAlg.toModule

local instance (priority := high) dgaGradedAlgHighK {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) :
    GradedAlgebra A.grading := A.gradedAlg

/-! ## Section 1: General helper — zero-differential exact sequence yields cone quasi-isomorphism -/

section ZeroDiffCone

variable {R : Type 0} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}

/-- Given `f : K ⟶ L` and `g : L ⟶ M` with `g ∘ f = 0` and zero differential on `K`, the
canonical DG morphism `coneModule f ⟶ M` sending `(l, k) ↦ g l`. -/
noncomputable def coneToCoker {K L M : DifferentialGradedModule.{0, 0, 0} A}
    (f : K ⟶ L) (g : L ⟶ M) (hgf : ∀ x : K.M, g.toFun (f.toFun x) = 0) :
    coneModule f ⟶ M :=
  letI := K.rmodule
  letI := L.rmodule
  letI := M.rmodule
  letI := (coneModule f).rmodule
  { toFun :=
      { toFun := fun z ↦ g.toFun ((DifferentialGradedModule.cone f).coordinates z).1
        map_add' := fun z₁ z₂ ↦ by
          change g.toFun (((DifferentialGradedModule.cone f).coordinates z₁).1 +
            ((DifferentialGradedModule.cone f).coordinates z₂).1) = _
          exact map_add g.toFun _ _
        map_smul' := fun r z ↦ by
          change g.toFun (r • ((DifferentialGradedModule.cone f).coordinates z).1) = _
          exact map_smul g.toFun r _ }
    map_smul := fun z a ↦ by
      have hcoord : ((DifferentialGradedModule.cone f).coordinates (MulOpposite.op a • z)).1 =
          MulOpposite.op a • ((DifferentialGradedModule.cone f).coordinates z).1 := rfl
      change g.toFun ((DifferentialGradedModule.cone f).coordinates (MulOpposite.op a • z)).1 =
        MulOpposite.op a • g.toFun ((DifferentialGradedModule.cone f).coordinates z).1
      rw [hcoord, g.map_smul]
    map_grading := fun n z hz ↦
      g.map_grading n _ (((DifferentialGradedModule.cone f).grading_iff n z).mp hz).1
    map_d := LinearMap.ext fun z ↦ by
      change g.toFun ((DifferentialGradedModule.cone f).coordinates ((coneModule f).d z)).1 =
        M.d (g.toFun ((DifferentialGradedModule.cone f).coordinates z).1)
      have hd : ((DifferentialGradedModule.cone f).coordinates ((coneModule f).d z)).1 =
          L.d ((DifferentialGradedModule.cone f).coordinates z).1 +
            f.toFun ((DifferentialGradedModule.cone f).coordinates z).2 := rfl
      rw [hd, map_add, hgf, add_zero]
      exact LinearMap.congr_fun g.map_d _ }

/-- If `K, L, M` have zero differential and `0 → K →[f] L →[g] M → 0` is exact, then
`coneToCoker f g hgf : coneModule f ⟶ M` is a quasi-isomorphism. -/
lemma quasiIso_coneToCoker_of_d_zero {K L M : DifferentialGradedModule.{0, 0, 0} A}
    (f : K ⟶ L) (g : L ⟶ M)
    (hK : ∀ x : K.M, K.d x = 0) (hL : ∀ y : L.M, L.d y = 0) (hM : ∀ z : M.M, M.d z = 0)
    (hf_inj : Function.Injective f.toFun)
    (hg_surj : Function.Surjective g.toFun)
    (hgf : ∀ x : K.M, g.toFun (f.toFun x) = 0)
    (hexact : ∀ y : L.M, g.toFun y = 0 → ∃ x : K.M, f.toFun x = y) :
    QuasiIso ((forgetToCochainComplex A).map (coneToCoker f g hgf)) := by
  classical
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let q := coneToCoker f g hgf
  let C1 := (forgetToCochainComplex A).obj (coneModule f)
  let C2 := (forgetToCochainComplex A).obj M
  let φ := (forgetToCochainComplex A).map q
  have hbij : Function.Bijective
      (ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ n).map φ)).hom := by
    let S1 := C1.sc n
    let S2 := C2.sc n
    let e1 := ShortComplex.moduleCatHomologyIso S1
    let e2 := ShortComplex.moduleCatHomologyIso S2
    have hS1_d : ∀ (a : ℤ) (b : ℤ) (hab : a + 1 = b) (z : (coneModule f).grading a),
        ((C1.d a b) z : (coneModule f).grading b).1 = (coneModule f).d z.1 := by
      rintro a _ rfl z
      have hd := toCochainComplex_d (coneModule f) a
      change ((coneModule f).toCochainComplex.d a (a + 1) z : (coneModule f).grading (a + 1)).1 = _
      rw [hd]; rfl
    have hS2_d : ∀ (a : ℤ) (b : ℤ) (hab : a + 1 = b) (w : M.grading a),
        ((C2.d a b) w : M.grading b).1 = 0 := by
      rintro a _ rfl w
      have hd := toCochainComplex_d M a
      change (M.toCochainComplex.d a (a + 1) w : M.grading (a + 1)).1 = 0
      rw [hd]; exact hM w.1
    have hker1 : ∀ z : (coneModule f).grading n,
        z ∈ LinearMap.ker S1.g.hom ↔ ((DifferentialGradedModule.cone f).coordinates z.1).2 = 0 := by
      intro z
      change S1.g.hom z = 0 ↔ _
      have hnext : n + 1 = (ComplexShape.up ℤ).next n := by simp
      have hval : (S1.g.hom z : (coneModule f).grading ((ComplexShape.up ℤ).next n)).1 =
          (coneModule f).d z.1 := hS1_d n _ hnext z
      constructor
      · intro hz
        have h0 : (coneModule f).d z.1 = 0 := by rw [← hval, hz]; rfl
        have h1 : f.toFun ((DifferentialGradedModule.cone f).coordinates z.1).2 = 0 := by
          have hc := congrArg (fun u ↦ ((DifferentialGradedModule.cone f).coordinates u).1) h0
          change L.d ((DifferentialGradedModule.cone f).coordinates z.1).1 +
            f.toFun ((DifferentialGradedModule.cone f).coordinates z.1).2 = 0 at hc
          rwa [hL, zero_add] at hc
        exact hf_inj (h1.trans (map_zero f.toFun).symm)
      · intro h2
        apply Subtype.ext
        rw [hval]
        apply (DifferentialGradedModule.cone f).coordinates.injective
        apply Prod.ext
        · change L.d ((DifferentialGradedModule.cone f).coordinates z.1).1 +
            f.toFun ((DifferentialGradedModule.cone f).coordinates z.1).2 = 0
          rw [hL, h2, map_zero, add_zero]
        · change -(K.d ((DifferentialGradedModule.cone f).coordinates z.1).2) = 0
          rw [hK, neg_zero]
    have hker2 : ∀ w : M.grading n, w ∈ LinearMap.ker S2.g.hom := fun w ↦ by
      change S2.g.hom w = 0
      apply Subtype.ext
      exact hS2_d n _ (by simp) w
    have hprev : (ComplexShape.up ℤ).prev n + 1 = n := by simp
    have him2 : ∀ w : LinearMap.ker S2.g.hom,
        w ∈ LinearMap.range (S2.f.hom.codRestrict (LinearMap.ker S2.g.hom) fun y ↦ by
          change S2.g.hom (S2.f.hom y) = 0
          exact congrArg (fun h ↦ h y) (congrArg ModuleCat.Hom.hom S2.zero)) →
        w = 0 := by
      rintro w ⟨y, hy⟩
      apply Subtype.ext; apply Subtype.ext
      have h1 := congrArg (fun u : LinearMap.ker S2.g.hom ↦ u.1.1) hy
      rw [← h1]
      exact hS2_d _ n hprev y
    suffices hq : Function.Bijective (e1.inv ≫ ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor _ _ n).map φ) ≫ e2.hom).hom by
      have hcomp : ShortComplex.homologyMap
          ((HomologicalComplex.shortComplexFunctor _ _ n).map φ) =
          e1.hom ≫ (e1.inv ≫ ShortComplex.homologyMap
            ((HomologicalComplex.shortComplexFunctor _ _ n).map φ) ≫ e2.hom) ≫ e2.inv := by
        simp [Category.assoc]
      rw [hcomp]
      have h1 := (ModuleCat.mono_iff_injective e1.hom).mp inferInstance
      have h1s := (ModuleCat.epi_iff_surjective e1.hom).mp inferInstance
      have h2 := (ModuleCat.mono_iff_injective e2.inv).mp inferInstance
      have h2s := (ModuleCat.epi_iff_surjective e2.inv).mp inferInstance
      exact ⟨h2.comp (hq.1.comp h1), h2s.comp (hq.2.comp h1s)⟩
    have hmap_apply : ∀ z : LinearMap.ker S1.g.hom,
        (e1.inv ≫ ShortComplex.homologyMap
          ((HomologicalComplex.shortComplexFunctor _ _ n).map φ) ≫ e2.hom).hom
          (Submodule.Quotient.mk z) =
        Submodule.Quotient.mk
          ⟨(φ.f n) z.1, hker2 ((φ.f n) z.1)⟩ := by
      intro z
      let ψ := (HomologicalComplex.shortComplexFunctor _ _ n).map φ
      have hπ : S1.moduleCatLeftHomologyData.π ≫
          (e1.inv ≫ ShortComplex.homologyMap ψ ≫ e2.hom) =
          (S1.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap ψ ≫ S2.moduleCatCyclesIso.hom) ≫
            S2.moduleCatLeftHomologyData.π := by
        rw [← Category.assoc, ← S1.moduleCatCyclesIso_inv_π, Category.assoc, Category.assoc,
          ShortComplex.homologyπ_naturality_assoc, S2.π_moduleCatCyclesIso_hom, Category.assoc]
      have hval := congrArg (fun f : _ ⟶ S2.moduleCatLeftHomologyData.H ↦ f.hom z) hπ
      change (e1.inv ≫ ShortComplex.homologyMap ψ ≫ e2.hom).hom (Submodule.Quotient.mk z) =
        Submodule.Quotient.mk ((S1.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap ψ ≫
          S2.moduleCatCyclesIso.hom).hom z) at hval
      rw [hval]
      congr 1; apply Subtype.ext
      have hcycle : (S1.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap ψ ≫
          S2.moduleCatCyclesIso.hom) ≫ S2.moduleCatLeftHomologyData.i =
          S1.moduleCatLeftHomologyData.i ≫ ψ.τ₂ := by
        rw [Category.assoc, Category.assoc]
        have h2 : S2.moduleCatCyclesIso.hom ≫ S2.moduleCatLeftHomologyData.i = S2.iCycles :=
          S2.moduleCatLeftHomologyData.cyclesIso_hom_comp_i
        have h1 : S1.moduleCatCyclesIso.inv ≫ S1.iCycles = S1.moduleCatLeftHomologyData.i :=
          S1.moduleCatLeftHomologyData.cyclesIso_inv_comp_iCycles
        rw [h2, ShortComplex.cyclesMap_i, ← Category.assoc, h1]
      have hi := congrArg (fun f : S1.moduleCatLeftHomologyData.K ⟶ S2.X₂ ↦ f.hom z) hcycle
      exact hi
    constructor
    · -- Injective
      intro c₁ c₂ heq
      obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ c₁
      obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ c₂
      rw [hmap_apply, hmap_apply, Submodule.Quotient.eq] at heq
      have hdiff0 := him2 _ heq
      have hg0 : g.toFun (((DifferentialGradedModule.cone f).coordinates z₁.1.1).1 -
          ((DifferentialGradedModule.cone f).coordinates z₂.1.1).1) = 0 := by
        have h1 : (φ.f n z₁.1 : M.grading n).1 - (φ.f n z₂.1 : M.grading n).1 = 0 :=
          congrArg (fun u : LinearMap.ker S2.g.hom ↦ u.1.1) hdiff0
        rw [map_sub]; exact h1
      obtain ⟨x, hx⟩ := hexact _ hg0
      have hx_deg : x ∈ K.grading (n - 1 + 1) := by
        have hmem : f.toFun x ∈ L.grading n := by
          rw [hx]
          exact Submodule.sub_mem _
            (((DifferentialGradedModule.cone f).grading_iff n z₁.1.1).mp z₁.1.2).1
            (((DifferentialGradedModule.cone f).grading_iff n z₂.1.1).mp z₂.1.2).1
        -- Since `f` is injective and preserves grading, `x` is homogeneous of degree `n`!
        have hx_hom : x = (DirectSum.decompose K.grading x n : K.M) := by
          apply hf_inj
          have hfx := DirectSum.decompose_of_mem_same L.grading hmem
          have hdec : f.toFun ((DirectSum.decompose K.grading x n : K.M)) =
              (DirectSum.decompose L.grading (f.toFun x) n : L.M) := by
            have hsum : f.toFun x = ∑ p ∈ (DirectSum.decompose K.grading x).support,
                f.toFun (DirectSum.decompose K.grading x p : K.M) := by
              rw [← map_sum, DirectSum.sum_support_decompose K.grading]
            symm
            change (L.grading n).subtype (DirectSum.decomposeAddEquiv L.grading (f.toFun x) n) = _
            rw [hsum, map_sum (DirectSum.decomposeAddEquiv L.grading), DirectSum.sum_apply, map_sum]
            by_cases hn : n ∈ (DirectSum.decompose K.grading x).support
            · rw [Finset.sum_eq_single n]
              · exact DirectSum.decompose_of_mem_same L.grading
                  (f.map_grading n _ (DirectSum.decompose K.grading x n).2)
              · intro p _ hp
                exact DirectSum.decompose_of_mem_ne L.grading
                  (f.map_grading p _ (DirectSum.decompose K.grading x p).2) hp
              · intro hnot; exact absurd hn hnot
            · have hx0 : (DirectSum.decompose K.grading x n : K.M) = 0 :=
                congrArg Subtype.val
                  ((DFinsupp.notMem_support_iff (f := DirectSum.decompose K.grading x)).mp hn)
              rw [hx0, map_zero]
              refine Finset.sum_eq_zero fun p hp ↦ ?_
              exact DirectSum.decompose_of_mem_ne L.grading
                (f.map_grading p _ (DirectSum.decompose K.grading x p).2) (fun h ↦ hn (h ▸ hp))
          rw [hdec, hfx]
        rw [hx_hom, sub_add_cancel]
        exact (DirectSum.decompose K.grading x n).2
      rw [Submodule.Quotient.eq]
      let y : (coneModule f).grading ((ComplexShape.up ℤ).prev n) :=
        ⟨(DifferentialGradedModule.cone f).coordinates.symm (0, x), by
          rw [(DifferentialGradedModule.cone f).grading_iff,
            (DifferentialGradedModule.cone f).coordinates.apply_symm_apply]
          refine ⟨Submodule.zero_mem _, ?_⟩
          have hidx : (ComplexShape.up ℤ).prev n + 1 = n - 1 + 1 := by simp
          rwa [hidx]⟩
      refine ⟨y, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      change (C1.d ((ComplexShape.up ℤ).prev n) n y : (coneModule f).grading n).1 = z₁.1.1 - z₂.1.1
      rw [hS1_d _ n hprev y]
      apply (DifferentialGradedModule.cone f).coordinates.injective
      have h12 : ((DifferentialGradedModule.cone f).coordinates z₁.1.1).2 = 0 := (hker1 z₁.1).mp z₁.2
      have h22 : ((DifferentialGradedModule.cone f).coordinates z₂.1.1).2 = 0 := (hker1 z₂.1).mp z₂.2
      apply Prod.ext
      · change L.d 0 + f.toFun x = ((DifferentialGradedModule.cone f).coordinates z₁.1.1).1 -
          ((DifferentialGradedModule.cone f).coordinates z₂.1.1).1
        rw [map_zero, zero_add, hx]
      · change -(K.d x) = ((DifferentialGradedModule.cone f).coordinates z₁.1.1).2 -
          ((DifferentialGradedModule.cone f).coordinates z₂.1.1).2
        rw [hK, neg_zero, h12, h22, sub_self]
    · -- Surjective
      intro c
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨l0, hl0⟩ := hg_surj w.1.1
      let l : L.M := (DirectSum.decompose L.grading l0 n : L.M)
      have hl_mem : l ∈ L.grading n := (DirectSum.decompose L.grading l0 n).2
      have hl_eq : g.toFun l = w.1.1 := by
        have hsum : g.toFun l0 = ∑ p ∈ (DirectSum.decompose L.grading l0).support,
            g.toFun (DirectSum.decompose L.grading l0 p : L.M) := by
          rw [← map_sum, DirectSum.sum_support_decompose L.grading]
        have hdec : (DirectSum.decompose M.grading (g.toFun l0) n : M.M) = g.toFun l := by
          change (M.grading n).subtype (DirectSum.decomposeAddEquiv M.grading (g.toFun l0) n) = _
          rw [hsum, map_sum (DirectSum.decomposeAddEquiv M.grading), DirectSum.sum_apply, map_sum]
          by_cases hn : n ∈ (DirectSum.decompose L.grading l0).support
          · rw [Finset.sum_eq_single n]
            · exact DirectSum.decompose_of_mem_same M.grading
                (g.map_grading n _ (DirectSum.decompose L.grading l0 n).2)
            · intro p _ hp
              exact DirectSum.decompose_of_mem_ne M.grading
                (g.map_grading p _ (DirectSum.decompose L.grading l0 p).2) hp
            · intro hnot; exact absurd hn hnot
          · have hl00 : l = 0 :=
              congrArg Subtype.val
                ((DFinsupp.notMem_support_iff (f := DirectSum.decompose L.grading l0)).mp hn)
            rw [hl00, map_zero]
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            exact DirectSum.decompose_of_mem_ne M.grading
              (g.map_grading p _ (DirectSum.decompose L.grading l0 p).2) (fun h ↦ hn (h ▸ hp))
        rw [← hdec, hl0]
        exact DirectSum.decompose_of_mem_same M.grading w.1.2
      let z0 : (coneModule f).grading n :=
        ⟨(DifferentialGradedModule.cone f).coordinates.symm (l, 0), by
          rw [(DifferentialGradedModule.cone f).grading_iff,
            (DifferentialGradedModule.cone f).coordinates.apply_symm_apply]
          exact ⟨hl_mem, Submodule.zero_mem _⟩⟩
      let z : LinearMap.ker S1.g.hom := ⟨z0, (hker1 z0).mpr (by
        change ((DifferentialGradedModule.cone f).coordinates
          ((DifferentialGradedModule.cone f).coordinates.symm (l, 0))).2 = 0
        rw [(DifferentialGradedModule.cone f).coordinates.apply_symm_apply])⟩
      refine ⟨Submodule.Quotient.mk z, ?_⟩
      rw [hmap_apply]
      congr 1; apply Subtype.ext; apply Subtype.ext
      change g.toFun ((DifferentialGradedModule.cone f).coordinates
        ((DifferentialGradedModule.cone f).coordinates.symm (l, 0))).1 = w.1.1
      rw [(DifferentialGradedModule.cone f).coordinates.apply_symm_apply]
      exact hl_eq
  exact (ConcreteCategory.isIso_iff_bijective
    (ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ n).map φ))).mpr hbij

end ZeroDiffCone

/-! ## Section 2: The nonpositive 4-dimensional Kronecker DG algebra `W_R` -/

section KroneckerDGA

/-- Underlying carrier of the 4-dimensional Kronecker DG algebra `W_R`:
`⟨c0, c1, cz, cl⟩` represents `c0 · e₀ + c1 · e₁ + cz · z + cl · ℓ`. -/
@[ext]
structure KroneckerCarrier (R : Type 0) : Type 0 where
  c0 : R
  c1 : R
  cz : R
  cl : R

namespace KroneckerCarrier

variable {R : Type 0} [CommRing R]

instance : Zero (KroneckerCarrier R) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (KroneckerCarrier R) := ⟨⟨1, 1, 0, 0⟩⟩
instance : Add (KroneckerCarrier R) :=
  ⟨fun a b ↦ ⟨a.c0 + b.c0, a.c1 + b.c1, a.cz + b.cz, a.cl + b.cl⟩⟩
instance : Neg (KroneckerCarrier R) :=
  ⟨fun a ↦ ⟨-a.c0, -a.c1, -a.cz, -a.cl⟩⟩
instance : Sub (KroneckerCarrier R) :=
  ⟨fun a b ↦ ⟨a.c0 - b.c0, a.c1 - b.c1, a.cz - b.cz, a.cl - b.cl⟩⟩
instance : Mul (KroneckerCarrier R) :=
  ⟨fun a b ↦ ⟨a.c0 * b.c0, a.c1 * b.c1, a.c0 * b.cz + a.cz * b.c1, a.c0 * b.cl + a.cl * b.c1⟩⟩
instance : SMul R (KroneckerCarrier R) :=
  ⟨fun r a ↦ ⟨r * a.c0, r * a.c1, r * a.cz, r * a.cl⟩⟩

@[simp] lemma zero_c0 : (0 : KroneckerCarrier R).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : KroneckerCarrier R).c1 = 0 := rfl
@[simp] lemma zero_cz : (0 : KroneckerCarrier R).cz = 0 := rfl
@[simp] lemma zero_cl : (0 : KroneckerCarrier R).cl = 0 := rfl
@[simp] lemma one_c0 : (1 : KroneckerCarrier R).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : KroneckerCarrier R).c1 = 1 := rfl
@[simp] lemma one_cz : (1 : KroneckerCarrier R).cz = 0 := rfl
@[simp] lemma one_cl : (1 : KroneckerCarrier R).cl = 0 := rfl
@[simp] lemma add_c0 (a b : KroneckerCarrier R) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma add_c1 (a b : KroneckerCarrier R) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma add_cz (a b : KroneckerCarrier R) : (a + b).cz = a.cz + b.cz := rfl
@[simp] lemma add_cl (a b : KroneckerCarrier R) : (a + b).cl = a.cl + b.cl := rfl
@[simp] lemma neg_c0 (a : KroneckerCarrier R) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_c1 (a : KroneckerCarrier R) : (-a).c1 = -a.c1 := rfl
@[simp] lemma neg_cz (a : KroneckerCarrier R) : (-a).cz = -a.cz := rfl
@[simp] lemma neg_cl (a : KroneckerCarrier R) : (-a).cl = -a.cl := rfl
@[simp] lemma sub_c0 (a b : KroneckerCarrier R) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_c1 (a b : KroneckerCarrier R) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma sub_cz (a b : KroneckerCarrier R) : (a - b).cz = a.cz - b.cz := rfl
@[simp] lemma sub_cl (a b : KroneckerCarrier R) : (a - b).cl = a.cl - b.cl := rfl
@[simp] lemma mul_c0 (a b : KroneckerCarrier R) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] lemma mul_c1 (a b : KroneckerCarrier R) : (a * b).c1 = a.c1 * b.c1 := rfl
@[simp] lemma mul_cz (a b : KroneckerCarrier R) : (a * b).cz = a.c0 * b.cz + a.cz * b.c1 := rfl
@[simp] lemma mul_cl (a b : KroneckerCarrier R) : (a * b).cl = a.c0 * b.cl + a.cl * b.c1 := rfl
@[simp] lemma smul_c0 (r : R) (a : KroneckerCarrier R) : (r • a).c0 = r * a.c0 := rfl
@[simp] lemma smul_c1 (r : R) (a : KroneckerCarrier R) : (r • a).c1 = r * a.c1 := rfl
@[simp] lemma smul_cz (r : R) (a : KroneckerCarrier R) : (r • a).cz = r * a.cz := rfl
@[simp] lemma smul_cl (r : R) (a : KroneckerCarrier R) : (r • a).cl = r * a.cl := rfl

instance : Ring (KroneckerCarrier R) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  add_comm a b := by ext <;> simp [add_comm]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp

instance : Algebra R (KroneckerCarrier R) where
  algebraMap :=
    { toFun := fun r ↦ ⟨r, r, 0, 0⟩
      map_one' := rfl
      map_mul' := fun r s ↦ by ext <;> simp
      map_zero' := rfl
      map_add' := fun r s ↦ by ext <;> simp }
  commutes' r a := by ext <;> simp [mul_comm]
  smul_def' r a := by ext <;> simp

def e0 (R : Type 0) [CommRing R] : KroneckerCarrier R := ⟨1, 0, 0, 0⟩
def e1 (R : Type 0) [CommRing R] : KroneckerCarrier R := ⟨0, 1, 0, 0⟩
def z (R : Type 0) [CommRing R] : KroneckerCarrier R := ⟨0, 0, 1, 0⟩
def ell (R : Type 0) [CommRing R] : KroneckerCarrier R := ⟨0, 0, 0, 1⟩

/-- The `ℤ`-grading of `KroneckerCarrier R`: `{e₀, e₁, z}` in degree `0`, `{ℓ}` in degree `-2`. -/
def grading (R : Type 0) [CommRing R] : ℤ → Submodule R (KroneckerCarrier R)
  | 0 =>
    { carrier := { a | a.cl = 0 }
      add_mem' := fun ha hb ↦ by change _ + _ = 0; rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun r _ ha ↦ by change r * _ = 0; rw [ha, mul_zero] }
  | -2 =>
    { carrier := { a | a.c0 = 0 ∧ a.c1 = 0 ∧ a.cz = 0 }
      add_mem' := fun ha hb ↦ ⟨by change _ + _ = 0; rw [ha.1, hb.1, add_zero],
        by change _ + _ = 0; rw [ha.2.1, hb.2.1, add_zero],
        by change _ + _ = 0; rw [ha.2.2, hb.2.2, add_zero]⟩
      zero_mem' := ⟨rfl, rfl, rfl⟩
      smul_mem' := fun r _ ha ↦ ⟨by change r * _ = 0; rw [ha.1, mul_zero],
        by change r * _ = 0; rw [ha.2.1, mul_zero],
        by change r * _ = 0; rw [ha.2.2, mul_zero]⟩ }
  | _ => ⊥

noncomputable def gradingDecomp (R : Type 0) [CommRing R] :
    DirectSum.Decomposition (grading R) where
  decompose' a :=
    DirectSum.of (fun n : ℤ ↦ grading R n) (0 : ℤ) ⟨⟨a.c0, a.c1, a.cz, 0⟩, rfl⟩ +
    DirectSum.of (fun n : ℤ ↦ grading R n) (-2 : ℤ) ⟨⟨0, 0, 0, a.cl⟩, ⟨rfl, rfl, rfl⟩⟩
  left_inv a := by
    simp only [map_add, DirectSum.coeAddMonoidHom_of]
    ext <;> simp
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero =>
      simp only [map_zero, zero_c0, zero_c1, zero_cz, zero_cl]
      have h0 : (⟨⟨0, 0, 0, 0⟩, rfl⟩ : grading R 0) = 0 := Subtype.ext rfl
      have h2 : (⟨⟨0, 0, 0, 0⟩, ⟨rfl, rfl, rfl⟩⟩ : grading R (-2)) = 0 := Subtype.ext rfl
      rw [h0, h2, map_zero, map_zero, add_zero]
    | of n y =>
      simp only [DirectSum.coeAddMonoidHom_of]
      match n with
      | (0 : ℤ) =>
        have hcl : y.1.cl = 0 := y.2
        have h2 : (⟨⟨0, 0, 0, y.1.cl⟩, ⟨rfl, rfl, rfl⟩⟩ : grading R (-2)) = 0 := by
          apply Subtype.ext; ext <;> simp [hcl]
        have h0 : (⟨⟨y.1.c0, y.1.c1, y.1.cz, 0⟩, rfl⟩ : grading R 0) = y := by
          apply Subtype.ext; ext <;> simp [hcl]
        rw [h0, h2, map_zero, add_zero]
      | (-2 : ℤ) =>
        have hy := y.2
        have h0 : (⟨⟨y.1.c0, y.1.c1, y.1.cz, 0⟩, rfl⟩ : grading R 0) = 0 := by
          apply Subtype.ext; ext <;> simp [hy.1, hy.2.1, hy.2.2]
        have h2 : (⟨⟨0, 0, 0, y.1.cl⟩, ⟨rfl, rfl, rfl⟩⟩ : grading R (-2)) = y := by
          apply Subtype.ext; ext <;> simp [hy.1, hy.2.1, hy.2.2]
        rw [h0, h2, map_zero, zero_add]
      | Int.ofNat (k + 1) =>
        have hy0 : y.1 = 0 := y.2
        have h0 : (⟨⟨y.1.c0, y.1.c1, y.1.cz, 0⟩, rfl⟩ : grading R 0) = 0 := by
          apply Subtype.ext; ext <;> simp [hy0]
        have h2 : (⟨⟨0, 0, 0, y.1.cl⟩, ⟨rfl, rfl, rfl⟩⟩ : grading R (-2)) = 0 := by
          apply Subtype.ext; ext <;> simp [hy0]
        have hy : y = 0 := Subtype.ext hy0
        rw [h0, h2, hy, map_zero, map_zero, map_zero, add_zero]
      | Int.negSucc 0 =>
        have hy0 : y.1 = 0 := y.2
        have h0 : (⟨⟨y.1.c0, y.1.c1, y.1.cz, 0⟩, rfl⟩ : grading R 0) = 0 := by
          apply Subtype.ext; ext <;> simp [hy0]
        have h2 : (⟨⟨0, 0, 0, y.1.cl⟩, ⟨rfl, rfl, rfl⟩⟩ : grading R (-2)) = 0 := by
          apply Subtype.ext; ext <;> simp [hy0]
        have hy : y = 0 := Subtype.ext hy0
        rw [h0, h2, hy, map_zero, map_zero, map_zero, add_zero]
      | Int.negSucc (k + 2) =>
        have hy0 : y.1 = 0 := y.2
        have h0 : (⟨⟨y.1.c0, y.1.c1, y.1.cz, 0⟩, rfl⟩ : grading R 0) = 0 := by
          apply Subtype.ext; ext <;> simp [hy0]
        have h2 : (⟨⟨0, 0, 0, y.1.cl⟩, ⟨rfl, rfl, rfl⟩⟩ : grading R (-2)) = 0 := by
          apply Subtype.ext; ext <;> simp [hy0]
        have hy : y = 0 := Subtype.ext hy0
        rw [h0, h2, hy, map_zero, map_zero, map_zero, add_zero]
    | add x₁ x₂ h₁ h₂ =>
      dsimp only at h₁ h₂ ⊢
      simp only [map_add, add_c0, add_c1, add_cz, add_cl]
      have hsum0 : (⟨⟨(DirectSum.coeAddMonoidHom (grading R) x₁).c0 +
            (DirectSum.coeAddMonoidHom (grading R) x₂).c0,
            (DirectSum.coeAddMonoidHom (grading R) x₁).c1 +
            (DirectSum.coeAddMonoidHom (grading R) x₂).c1,
            (DirectSum.coeAddMonoidHom (grading R) x₁).cz +
            (DirectSum.coeAddMonoidHom (grading R) x₂).cz, 0⟩, rfl⟩ : grading R 0) =
          ⟨⟨(DirectSum.coeAddMonoidHom (grading R) x₁).c0,
            (DirectSum.coeAddMonoidHom (grading R) x₁).c1,
            (DirectSum.coeAddMonoidHom (grading R) x₁).cz, 0⟩, rfl⟩ +
          ⟨⟨(DirectSum.coeAddMonoidHom (grading R) x₂).c0,
            (DirectSum.coeAddMonoidHom (grading R) x₂).c1,
            (DirectSum.coeAddMonoidHom (grading R) x₂).cz, 0⟩, rfl⟩ := by
        apply Subtype.ext; ext <;> simp
      have hsum2 : (⟨⟨0, 0, 0, (DirectSum.coeAddMonoidHom (grading R) x₁).cl +
            (DirectSum.coeAddMonoidHom (grading R) x₂).cl⟩, ⟨rfl, rfl, rfl⟩⟩ : grading R (-2)) =
          ⟨⟨0, 0, 0, (DirectSum.coeAddMonoidHom (grading R) x₁).cl⟩, ⟨rfl, rfl, rfl⟩⟩ +
          ⟨⟨0, 0, 0, (DirectSum.coeAddMonoidHom (grading R) x₂).cl⟩, ⟨rfl, rfl, rfl⟩⟩ := by
        apply Subtype.ext; ext <;> simp
      rw [hsum0, hsum2, map_add, map_add, add_add_add_comm, h₁, h₂]

/-- Coordinate equivalence `KroneckerCarrier R ≃ₗ[R] (Fin 4 → R)`. -/
def coordEquiv (R : Type 0) [CommRing R] : KroneckerCarrier R ≃ₗ[R] (Fin 4 → R) where
  toFun a i := match i with
    | 0 => a.c0
    | 1 => a.c1
    | 2 => a.cz
    | 3 => a.cl
  invFun f := ⟨f 0, f 1, f 2, f 3⟩
  left_inv a := by ext <;> rfl
  right_inv f := funext fun i ↦ by fin_cases i <;> rfl
  map_add' a b := funext fun i ↦ by fin_cases i <;> rfl
  map_smul' r a := funext fun i ↦ by fin_cases i <;> rfl

/-- Standard `R`-basis `[e₀, e₁, z, ℓ]` of `KroneckerCarrier R`. -/
noncomputable def stdBasis (R : Type 0) [CommRing R] :
    Module.Basis (Fin 4) R (KroneckerCarrier R) :=
  Module.Basis.ofEquivFun (coordEquiv R)

lemma stdBasis_0 : stdBasis R 0 = e0 R := by
  apply (coordEquiv R).injective; funext i; fin_cases i <;> simp [stdBasis, coordEquiv, e0]

lemma stdBasis_1 : stdBasis R 1 = e1 R := by
  apply (coordEquiv R).injective; funext i; fin_cases i <;> simp [stdBasis, coordEquiv, e1]

lemma stdBasis_2 : stdBasis R 2 = z R := by
  apply (coordEquiv R).injective; funext i; fin_cases i <;> simp [stdBasis, coordEquiv, z]

lemma stdBasis_3 : stdBasis R 3 = ell R := by
  apply (coordEquiv R).injective; funext i; fin_cases i <;> simp [stdBasis, coordEquiv, ell]

noncomputable instance instGradedAlgebra (R : Type 0) [CommRing R] :
    GradedAlgebra (KroneckerCarrier.grading R) :=
  letI := KroneckerCarrier.gradingDecomp R
  { one_mem := rfl
    mul_mem := fun i j a b ha hb ↦ by
      match i, j with
      | (0 : ℤ), (0 : ℤ) =>
        change a.c0 * b.cl + a.cl * b.c1 = 0
        rw [ha, hb, mul_zero, zero_mul, add_zero]
      | (0 : ℤ), (-2 : ℤ) =>
        change (a * b).c0 = 0 ∧ (a * b).c1 = 0 ∧ (a * b).cz = 0
        refine ⟨by simp [hb.1], by simp [hb.2.1], by simp [hb.2.2, hb.2.1]⟩
      | (-2 : ℤ), (0 : ℤ) =>
        change (a * b).c0 = 0 ∧ (a * b).c1 = 0 ∧ (a * b).cz = 0
        refine ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.1, ha.2.2]⟩
      | (-2 : ℤ), (-2 : ℤ) =>
        have h0 : a * b = 0 := by ext <;> simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
        rw [h0]; exact Submodule.zero_mem _
      | Int.ofNat (_ + 1), _ =>
        have h0 : a = 0 := ha; rw [h0, zero_mul]; exact Submodule.zero_mem _
      | Int.negSucc 0, _ =>
        have h0 : a = 0 := ha; rw [h0, zero_mul]; exact Submodule.zero_mem _
      | Int.negSucc (_ + 2), _ =>
        have h0 : a = 0 := ha; rw [h0, zero_mul]; exact Submodule.zero_mem _
      | (0 : ℤ), Int.ofNat (_ + 1) =>
        have h0 : b = 0 := hb; rw [h0, mul_zero]; exact Submodule.zero_mem _
      | (0 : ℤ), Int.negSucc 0 =>
        have h0 : b = 0 := hb; rw [h0, mul_zero]; exact Submodule.zero_mem _
      | (0 : ℤ), Int.negSucc (_ + 2) =>
        have h0 : b = 0 := hb; rw [h0, mul_zero]; exact Submodule.zero_mem _
      | (-2 : ℤ), Int.ofNat (_ + 1) =>
        have h0 : b = 0 := hb; rw [h0, mul_zero]; exact Submodule.zero_mem _
      | (-2 : ℤ), Int.negSucc 0 =>
        have h0 : b = 0 := hb; rw [h0, mul_zero]; exact Submodule.zero_mem _
      | (-2 : ℤ), Int.negSucc (_ + 2) =>
        have h0 : b = 0 := hb; rw [h0, mul_zero]; exact Submodule.zero_mem _ }

end KroneckerCarrier

/-- The 4-dimensional nonpositive Kronecker DG `R`-algebra `W_R` (`|e₀|=|e₁|=|z|=0`, `|ℓ|=-2`,
`d=0`) as a `FiniteDirectedDGA R`. -/
noncomputable abbrev kroneckerDGA (R : Type 0) [CommRing R] : FiniteDirectedDGA R where
  toDGA :=
    { A := KroneckerCarrier R
      grading := KroneckerCarrier.grading R
      gradedAlg := KroneckerCarrier.instGradedAlgebra R
      d := 0
      d_mem := fun _ _ _ ↦ Submodule.zero_mem _
      d_comp_d := rfl
      leibniz := fun _ _ _ _ _ _ ↦ by simp }
  numVertices := 2
  idem := ![KroneckerCarrier.e0 R, KroneckerCarrier.e1 R]
  idem_mul := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> ext <;> simp [KroneckerCarrier.e0, KroneckerCarrier.e1]
  sum_idem := by
    rw [Fin.sum_univ_two]
    ext <;> simp [KroneckerCarrier.e0, KroneckerCarrier.e1]
  idem_deg0 := fun i ↦ by fin_cases i <;> rfl
  idem_d := fun _ ↦ rfl
  directed := fun i j h a ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only at h ⊢
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · ext <;> simp [KroneckerCarrier.e0, KroneckerCarrier.e1]
    · exact absurd h (by decide)
  diag_eq := fun i a ↦ by
    fin_cases i
    · exact ⟨a.c0, by ext <;> simp [KroneckerCarrier.e0]⟩
    · exact ⟨a.c1, by ext <;> simp [KroneckerCarrier.e1]⟩
  diag_inj := fun i r hr ↦ by
    fin_cases i
    · simpa [KroneckerCarrier.e0] using congrArg KroneckerCarrier.c0 hr
    · simpa [KroneckerCarrier.e1] using congrArg KroneckerCarrier.c1 hr
  dim := 4
  basis := KroneckerCarrier.stdBasis R
  basisDeg := ![0, 0, 0, -2]
  basis_mem := fun α ↦ by
    match α with
    | ⟨0, _⟩ => change KroneckerCarrier.stdBasis R 0 ∈ _; rw [KroneckerCarrier.stdBasis_0]; rfl
    | ⟨1, _⟩ => change KroneckerCarrier.stdBasis R 1 ∈ _; rw [KroneckerCarrier.stdBasis_1]; rfl
    | ⟨2, _⟩ => change KroneckerCarrier.stdBasis R 2 ∈ _; rw [KroneckerCarrier.stdBasis_2]; rfl
    | ⟨3, _⟩ => change KroneckerCarrier.stdBasis R 3 ∈ _; rw [KroneckerCarrier.stdBasis_3]; exact ⟨rfl, rfl, rfl⟩
  basisSrc := ![0, 1, 0, 0]
  basisTgt := ![0, 1, 1, 1]
  basis_idem := fun α ↦ by
    match α with
    | ⟨0, _⟩ =>
      change KroneckerCarrier.e0 R * KroneckerCarrier.stdBasis R 0 * KroneckerCarrier.e0 R =
        KroneckerCarrier.stdBasis R 0
      rw [KroneckerCarrier.stdBasis_0]; ext <;> simp [KroneckerCarrier.e0]
    | ⟨1, _⟩ =>
      change KroneckerCarrier.e1 R * KroneckerCarrier.stdBasis R 1 * KroneckerCarrier.e1 R =
        KroneckerCarrier.stdBasis R 1
      rw [KroneckerCarrier.stdBasis_1]; ext <;> simp [KroneckerCarrier.e1]
    | ⟨2, _⟩ =>
      change KroneckerCarrier.e0 R * KroneckerCarrier.stdBasis R 2 * KroneckerCarrier.e1 R =
        KroneckerCarrier.stdBasis R 2
      rw [KroneckerCarrier.stdBasis_2]; ext <;> simp [KroneckerCarrier.e0, KroneckerCarrier.e1, KroneckerCarrier.z]
    | ⟨3, _⟩ =>
      change KroneckerCarrier.e0 R * KroneckerCarrier.stdBasis R 3 * KroneckerCarrier.e1 R =
        KroneckerCarrier.stdBasis R 3
      rw [KroneckerCarrier.stdBasis_3]; ext <;> simp [KroneckerCarrier.e0, KroneckerCarrier.e1, KroneckerCarrier.ell]

/-- Linear equivalence `W_Rᵒᵖ ≃ₗ[R] W_R` typed directly on `(kroneckerDGA R).oppFD.toDGA.A`. -/
noncomputable abbrev kroneckerOppEquiv (R : Type 0) [CommRing R] :
    (kroneckerDGA R).oppFD.toDGA.A ≃ₗ[R] KroneckerCarrier R :=
  (DifferentialGradedAlgebra.opposite R (kroneckerDGA R).toDGA).equiv

/-- `kroneckerDGA R` is nonpositive: all strictly positive graded pieces are `⊥`. -/
lemma kroneckerDGA_nonpositive (R : Type 0) [CommRing R] :
    ∀ n : ℤ, 0 < n → (kroneckerDGA R).toDGA.grading n = ⊥ := by
  intro n hn
  match n with
  | Int.ofNat (k + 1) => rfl
  | (0 : ℤ) => omega
  | Int.negSucc _ => omega

/-- `kroneckerDGA R` is supported in `[-2, 0]`. -/
lemma kroneckerDGA_supported (R : Type 0) [CommRing R] :
    ∀ n : ℤ, (n < -2 ∨ 0 < n) → (kroneckerDGA R).toDGA.grading n = ⊥ := by
  intro n hn
  match n with
  | (0 : ℤ) => omega
  | Int.ofNat (k + 1) => rfl
  | Int.negSucc 0 => omega
  | Int.negSucc 1 => omega
  | Int.negSucc (k + 2) => rfl

/-- `kroneckerDGA R` is concentrated in even degrees (`0` and `-2`). -/
lemma kroneckerDGA_even (R : Type 0) [CommRing R] (n : ℤ) (a : (kroneckerDGA R).toDGA.A)
    (ha : a ∈ (kroneckerDGA R).toDGA.grading n) (hne : a ≠ 0) : Even n := by
  match n with
  | (0 : ℤ) => exact ⟨0, by omega⟩
  | (-2 : ℤ) => exact ⟨-1, by omega⟩
  | Int.ofNat (k + 1) => exact absurd ha hne
  | Int.negSucc 0 => exact absurd ha hne
  | Int.negSucc (k + 2) => exact absurd ha hne

/-- The graded tensor product of two nonpositive `FiniteDirectedDGA`s is nonpositive. -/
lemma FiniteDirectedDGA.tensorFD_nonpositive {R : Type 0} [CommRing R]
    (A B : FiniteDirectedDGA R)
    (hA : ∀ n : ℤ, 0 < n → A.toDGA.grading n = ⊥)
    (hB : ∀ n : ℤ, 0 < n → B.toDGA.grading n = ⊥) :
    ∀ n : ℤ, 0 < n → (A.tensorFD B).toDGA.grading n = ⊥ := by
  intro n hn
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · rw [Submodule.eq_bot_iff]
    intro x _
    have h1 : (1 : R) = 0 := Subsingleton.elim _ _
    calc x = (1 : R) • x := (one_smul R x).symm
      _ = (0 : R) • x := by rw [h1]
      _ = 0 := zero_smul R x
  · rw [Submodule.eq_bot_iff]
    intro x hx
    have hzero_basis : ∀ γ : Fin (A.tensorFD B).dim,
        (DirectSum.decompose (A.tensorFD B).toDGA.grading ((A.tensorFD B).basis γ) n :
          (A.tensorFD B).toDGA.A) = 0 := by
      intro γ
      have hdegA : A.basisDeg (finProdFinEquiv.symm γ).1 ≤ 0 := by
        by_contra h
        have hpos : 0 < A.basisDeg (finProdFinEquiv.symm γ).1 := by omega
        have hm := A.basis_mem (finProdFinEquiv.symm γ).1
        rw [hA _ hpos] at hm
        exact A.basis.ne_zero _ hm
      have hdegB : B.basisDeg (finProdFinEquiv.symm γ).2 ≤ 0 := by
        by_contra h
        have hpos : 0 < B.basisDeg (finProdFinEquiv.symm γ).2 := by omega
        have hm := B.basis_mem (finProdFinEquiv.symm γ).2
        rw [hB _ hpos] at hm
        exact B.basis.ne_zero _ hm
      have hne : (A.tensorFD B).basisDeg γ ≠ n := by
        change A.basisDeg (finProdFinEquiv.symm γ).1 + B.basisDeg (finProdFinEquiv.symm γ).2 ≠ n
        omega
      exact DirectSum.decompose_of_mem_ne (A.tensorFD B).toDGA.grading
        ((A.tensorFD B).basis_mem γ) hne
    have hdec := DirectSum.decompose_of_mem_same (A.tensorFD B).toDGA.grading hx
    rw [← hdec, ← (A.tensorFD B).basis.sum_repr x]
    change ((A.tensorFD B).toDGA.grading n).subtype
      (DirectSum.decomposeAddEquiv (A.tensorFD B).toDGA.grading
        (∑ γ, (A.tensorFD B).basis.repr x γ • (A.tensorFD B).basis γ) n) = 0
    rw [map_sum (DirectSum.decomposeAddEquiv (A.tensorFD B).toDGA.grading),
      DirectSum.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    have hsmul : (DirectSum.decompose (A.tensorFD B).toDGA.grading
        ((A.tensorFD B).basis.repr x γ • (A.tensorFD B).basis γ) n :
        (A.tensorFD B).toDGA.A) =
      (A.tensorFD B).basis.repr x γ •
        (DirectSum.decompose (A.tensorFD B).toDGA.grading ((A.tensorFD B).basis γ) n :
          (A.tensorFD B).toDGA.A) := by
      have h1 := map_smul (DirectSum.decomposeLinearEquiv (A.tensorFD B).toDGA.grading)
        ((A.tensorFD B).basis.repr x γ) ((A.tensorFD B).basis γ)
      have h2 := congrArg (fun f ↦ (f n : (A.tensorFD B).toDGA.A)) h1
      exact h2
    change (DirectSum.decompose (A.tensorFD B).toDGA.grading
      ((A.tensorFD B).basis.repr x γ • (A.tensorFD B).basis γ) n :
      (A.tensorFD B).toDGA.A) = 0
    rw [hsmul, hzero_basis γ, smul_zero]

end KroneckerDGA

/-! ## Section 3: The test modules `K_W`, `K_W_opp` and the auxiliary mark `Z_W` -/

section KroneckerMark

variable (R : Type 0) [CommRing R]

/-- Left multiplication by `ℓ : e₁ W[+2] ⟶ e₀ W` on vertex projectives of `kroneckerDGA R`. -/
noncomputable def kroneckerEllMap :
    shift ((kroneckerDGA R).vertexProj 1) 2 ⟶ (kroneckerDGA R).vertexProj 0 where
  toFun :=
    { toFun := fun a ↦
        ⟨KroneckerCarrier.ell R * a.1, by
          change KroneckerCarrier.e0 R * (KroneckerCarrier.ell R * a.1) =
            KroneckerCarrier.ell R * a.1
          ext <;> simp [KroneckerCarrier.e0, KroneckerCarrier.ell]⟩
      map_add' := fun a b ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun r a ↦ Subtype.ext (mul_smul_comm _ _ _) }
  map_smul := fun a b ↦ Subtype.ext (by
    change KroneckerCarrier.ell R * (a.1 * b) = (KroneckerCarrier.ell R * a.1) * b
    exact (mul_assoc _ _ _).symm)
  map_grading := fun n a ha ↦ by
    letI := (kroneckerDGA R).toDGA.gradedAlg
    change KroneckerCarrier.ell R * a.1 ∈ (kroneckerDGA R).toDGA.grading n
    have ha' : a.1 ∈ (kroneckerDGA R).toDGA.grading (n + 2) := ha
    have hell : KroneckerCarrier.ell R ∈ (kroneckerDGA R).toDGA.grading (-2) := ⟨rfl, rfl, rfl⟩
    have hm := SetLike.mul_mem_graded hell ha'
    have hidx : (-2 : ℤ) + (n + 2) = n := by omega
    rwa [hidx] at hm
  map_d := LinearMap.ext fun a ↦ Subtype.ext (by
    show KroneckerCarrier.ell R * ((2 : ℤ).negOnePow • (kroneckerDGA R).toDGA.d a.1) =
      (kroneckerDGA R).toDGA.d (KroneckerCarrier.ell R * a.1)
    simp [kroneckerDGA])

/-- The compact test `K_W = cone(ℓ : P₁[2] ⟶ P₀)` whose local objects have `ℓ` invertible. -/
noncomputable def kroneckerTestRight :
    DifferentialGradedModule.{0, 0, 0} (kroneckerDGA R).toDGA :=
  coneModule (kroneckerEllMap R)

lemma kroneckerTestRight_cell : (kroneckerDGA R).HasFiniteVertexCell (kroneckerTestRight R) :=
  (FiniteDirectedDGA.HasFiniteVertexCell.vertexProj 1).shift 2 |>.cone (kroneckerEllMap R)
    (FiniteDirectedDGA.HasFiniteVertexCell.vertexProj 0)

/-- Left multiplication by `z : e₁ W ⟶ e₀ W` on vertex projectives of `kroneckerDGA R`. -/
noncomputable def kroneckerZMap :
    (kroneckerDGA R).vertexProj 1 ⟶ (kroneckerDGA R).vertexProj 0 where
  toFun :=
    { toFun := fun a ↦
        ⟨KroneckerCarrier.z R * a.1, by
          change KroneckerCarrier.e0 R * (KroneckerCarrier.z R * a.1) =
            KroneckerCarrier.z R * a.1
          ext <;> simp [KroneckerCarrier.e0, KroneckerCarrier.z]⟩
      map_add' := fun a b ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun r a ↦ Subtype.ext (mul_smul_comm _ _ _) }
  map_smul := fun a b ↦ Subtype.ext (by
    change KroneckerCarrier.z R * (a.1 * b) = (KroneckerCarrier.z R * a.1) * b
    exact (mul_assoc _ _ _).symm)
  map_grading := fun n a ha ↦ by
    letI := (kroneckerDGA R).toDGA.gradedAlg
    change KroneckerCarrier.z R * a.1 ∈ (kroneckerDGA R).toDGA.grading n
    have ha' : a.1 ∈ (kroneckerDGA R).toDGA.grading n := ha
    have hz : KroneckerCarrier.z R ∈ (kroneckerDGA R).toDGA.grading 0 := rfl
    have hm := SetLike.mul_mem_graded hz ha'
    rwa [zero_add] at hm
  map_d := LinearMap.ext fun _ ↦ Subtype.ext (mul_zero _)

/-- Carrier of the auxiliary right `W_R`-module `Z_W` (`v0` in deg `0`, `v1` in deg `-2`). -/
@[ext]
structure KroneckerMarkCarrier (R : Type 0) : Type 0 where
  v0 : R
  v1 : R

namespace KroneckerMarkCarrier

variable {R : Type 0} [CommRing R]

instance : Zero (KroneckerMarkCarrier R) := ⟨⟨0, 0⟩⟩
instance : Add (KroneckerMarkCarrier R) := ⟨fun x y ↦ ⟨x.v0 + y.v0, x.v1 + y.v1⟩⟩
instance : Neg (KroneckerMarkCarrier R) := ⟨fun x ↦ ⟨-x.v0, -x.v1⟩⟩
instance : Sub (KroneckerMarkCarrier R) := ⟨fun x y ↦ ⟨x.v0 - y.v0, x.v1 - y.v1⟩⟩
instance : SMul R (KroneckerMarkCarrier R) := ⟨fun r x ↦ ⟨r * x.v0, r * x.v1⟩⟩

@[simp] lemma zero_v0 : (0 : KroneckerMarkCarrier R).v0 = 0 := rfl
@[simp] lemma zero_v1 : (0 : KroneckerMarkCarrier R).v1 = 0 := rfl
@[simp] lemma add_v0 (x y : KroneckerMarkCarrier R) : (x + y).v0 = x.v0 + y.v0 := rfl
@[simp] lemma add_v1 (x y : KroneckerMarkCarrier R) : (x + y).v1 = x.v1 + y.v1 := rfl
@[simp] lemma neg_v0 (x : KroneckerMarkCarrier R) : (-x).v0 = -x.v0 := rfl
@[simp] lemma neg_v1 (x : KroneckerMarkCarrier R) : (-x).v1 = -x.v1 := rfl
@[simp] lemma sub_v0 (x y : KroneckerMarkCarrier R) : (x - y).v0 = x.v0 - y.v0 := rfl
@[simp] lemma sub_v1 (x y : KroneckerMarkCarrier R) : (x - y).v1 = x.v1 - y.v1 := rfl
@[simp] lemma smul_v0 (r : R) (x : KroneckerMarkCarrier R) : (r • x).v0 = r * x.v0 := rfl
@[simp] lemma smul_v1 (r : R) (x : KroneckerMarkCarrier R) : (r • x).v1 = r * x.v1 := rfl

instance : AddCommGroup (KroneckerMarkCarrier R) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  add_comm a b := by ext <;> simp [add_comm]

instance : Module R (KroneckerMarkCarrier R) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [mul_add]
  add_smul r s a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

instance : Module (MulOpposite (KroneckerCarrier R)) (KroneckerMarkCarrier R) where
  smul a x := ⟨a.unop.c0 * x.v0, a.unop.c1 * x.v1 + a.unop.cl * x.v0⟩
  one_smul x := by
    ext
    · change (1 : R) * x.v0 = x.v0; rw [one_mul]
    · change (1 : R) * x.v1 + (0 : R) * x.v0 = x.v1; ring
  mul_smul a b x := by
    ext
    · change (b.unop * a.unop).c0 * x.v0 = a.unop.c0 * (b.unop.c0 * x.v0)
      simp; ring
    · change (b.unop * a.unop).c1 * x.v1 + (b.unop * a.unop).cl * x.v0 =
        a.unop.c1 * (b.unop.c1 * x.v1 + b.unop.cl * x.v0) + a.unop.cl * (b.unop.c0 * x.v0)
      simp; ring
  smul_zero a := by
    ext
    · change a.unop.c0 * 0 = 0; rw [mul_zero]
    · change a.unop.c1 * 0 + a.unop.cl * 0 = 0; ring
  smul_add a x y := by
    ext
    · change a.unop.c0 * (x.v0 + y.v0) = a.unop.c0 * x.v0 + a.unop.c0 * y.v0; ring
    · change a.unop.c1 * (x.v1 + y.v1) + a.unop.cl * (x.v0 + y.v0) =
        (a.unop.c1 * x.v1 + a.unop.cl * x.v0) + (a.unop.c1 * y.v1 + a.unop.cl * y.v0); ring
  add_smul a b x := by
    ext
    · change (a.unop.c0 + b.unop.c0) * x.v0 = a.unop.c0 * x.v0 + b.unop.c0 * x.v0; ring
    · change (a.unop.c1 + b.unop.c1) * x.v1 + (a.unop.cl + b.unop.cl) * x.v0 =
        (a.unop.c1 * x.v1 + a.unop.cl * x.v0) + (b.unop.c1 * x.v1 + b.unop.cl * x.v0); ring
  zero_smul x := by
    ext
    · change (0 : R) * x.v0 = 0; rw [zero_mul]
    · change (0 : R) * x.v1 + (0 : R) * x.v0 = 0; ring

instance : IsScalarTower R (MulOpposite (KroneckerCarrier R)) (KroneckerMarkCarrier R) where
  smul_assoc r a x := by
    ext
    · change (r * a.unop.c0) * x.v0 = r * (a.unop.c0 * x.v0); ring
    · change (r * a.unop.c1) * x.v1 + (r * a.unop.cl) * x.v0 =
        r * (a.unop.c1 * x.v1 + a.unop.cl * x.v0); ring

def grading (R : Type 0) [CommRing R] : ℤ → Submodule R (KroneckerMarkCarrier R)
  | 0 =>
    { carrier := { x | x.v1 = 0 }
      add_mem' := fun hx hy ↦ by change _ + _ = 0; rw [hx, hy, add_zero]
      zero_mem' := rfl
      smul_mem' := fun r _ hx ↦ by change r * _ = 0; rw [hx, mul_zero] }
  | -2 =>
    { carrier := { x | x.v0 = 0 }
      add_mem' := fun hx hy ↦ by change _ + _ = 0; rw [hx, hy, add_zero]
      zero_mem' := rfl
      smul_mem' := fun r _ hx ↦ by change r * _ = 0; rw [hx, mul_zero] }
  | _ => ⊥

noncomputable def gradingDecomp (R : Type 0) [CommRing R] :
    DirectSum.Decomposition (grading R) where
  decompose' x :=
    DirectSum.of (fun n : ℤ ↦ grading R n) (0 : ℤ) ⟨⟨x.v0, 0⟩, rfl⟩ +
    DirectSum.of (fun n : ℤ ↦ grading R n) (-2 : ℤ) ⟨⟨0, x.v1⟩, rfl⟩
  left_inv x := by
    simp only [map_add, DirectSum.coeAddMonoidHom_of]; ext <;> simp
  right_inv s := by
    induction s using DirectSum.induction_on with
    | zero =>
      simp only [map_zero, zero_v0, zero_v1]
      have h0 : (⟨⟨0, 0⟩, rfl⟩ : grading R 0) = 0 := Subtype.ext rfl
      have h2 : (⟨⟨0, 0⟩, rfl⟩ : grading R (-2)) = 0 := Subtype.ext rfl
      rw [h0, h2, map_zero, map_zero, add_zero]
    | of n y =>
      simp only [DirectSum.coeAddMonoidHom_of]
      match n with
      | (0 : ℤ) =>
        have hv1 : y.1.v1 = 0 := y.2
        have h2 : (⟨⟨0, y.1.v1⟩, rfl⟩ : grading R (-2)) = 0 := by
          apply Subtype.ext; ext <;> simp [hv1]
        have h0 : (⟨⟨y.1.v0, 0⟩, rfl⟩ : grading R 0) = y := by
          apply Subtype.ext; ext <;> simp [hv1]
        rw [h0, h2, map_zero, add_zero]
      | (-2 : ℤ) =>
        have hv0 : y.1.v0 = 0 := y.2
        have h0 : (⟨⟨y.1.v0, 0⟩, rfl⟩ : grading R 0) = 0 := by
          apply Subtype.ext; ext <;> simp [hv0]
        have h2 : (⟨⟨0, y.1.v1⟩, rfl⟩ : grading R (-2)) = y := by
          apply Subtype.ext; ext <;> simp [hv0]
        rw [h0, h2, map_zero, zero_add]
      | Int.ofNat (_ + 1) =>
        have hy0 : y.1 = 0 := y.2
        have h0 : (⟨⟨y.1.v0, 0⟩, rfl⟩ : grading R 0) = 0 := by apply Subtype.ext; ext <;> simp [hy0]
        have h2 : (⟨⟨0, y.1.v1⟩, rfl⟩ : grading R (-2)) = 0 := by apply Subtype.ext; ext <;> simp [hy0]
        have hy : y = 0 := Subtype.ext hy0
        rw [h0, h2, hy, map_zero, map_zero, map_zero, add_zero]
      | Int.negSucc 0 =>
        have hy0 : y.1 = 0 := y.2
        have h0 : (⟨⟨y.1.v0, 0⟩, rfl⟩ : grading R 0) = 0 := by apply Subtype.ext; ext <;> simp [hy0]
        have h2 : (⟨⟨0, y.1.v1⟩, rfl⟩ : grading R (-2)) = 0 := by apply Subtype.ext; ext <;> simp [hy0]
        have hy : y = 0 := Subtype.ext hy0
        rw [h0, h2, hy, map_zero, map_zero, map_zero, add_zero]
      | Int.negSucc (_ + 2) =>
        have hy0 : y.1 = 0 := y.2
        have h0 : (⟨⟨y.1.v0, 0⟩, rfl⟩ : grading R 0) = 0 := by apply Subtype.ext; ext <;> simp [hy0]
        have h2 : (⟨⟨0, y.1.v1⟩, rfl⟩ : grading R (-2)) = 0 := by apply Subtype.ext; ext <;> simp [hy0]
        have hy : y = 0 := Subtype.ext hy0
        rw [h0, h2, hy, map_zero, map_zero, map_zero, add_zero]
    | add s₁ s₂ h₁ h₂ =>
      dsimp only at h₁ h₂ ⊢
      simp only [map_add, add_v0, add_v1]
      have hsum0 : (⟨⟨(DirectSum.coeAddMonoidHom (grading R) s₁).v0 +
            (DirectSum.coeAddMonoidHom (grading R) s₂).v0, 0⟩, rfl⟩ : grading R 0) =
          ⟨⟨(DirectSum.coeAddMonoidHom (grading R) s₁).v0, 0⟩, rfl⟩ +
          ⟨⟨(DirectSum.coeAddMonoidHom (grading R) s₂).v0, 0⟩, rfl⟩ := by
        apply Subtype.ext; ext <;> simp
      have hsum2 : (⟨⟨0, (DirectSum.coeAddMonoidHom (grading R) s₁).v1 +
            (DirectSum.coeAddMonoidHom (grading R) s₂).v1⟩, rfl⟩ : grading R (-2)) =
          ⟨⟨0, (DirectSum.coeAddMonoidHom (grading R) s₁).v1⟩, rfl⟩ +
          ⟨⟨0, (DirectSum.coeAddMonoidHom (grading R) s₂).v1⟩, rfl⟩ := by
        apply Subtype.ext; ext <;> simp
      rw [hsum0, hsum2, map_add, map_add, add_add_add_comm, h₁, h₂]

def coordEquiv (R : Type 0) [CommRing R] : KroneckerMarkCarrier R ≃ₗ[R] (Fin 2 → R) where
  toFun x i := match i with | 0 => x.v0 | 1 => x.v1
  invFun f := ⟨f 0, f 1⟩
  left_inv x := by ext <;> rfl
  right_inv f := funext fun i ↦ by fin_cases i <;> rfl
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> rfl

end KroneckerMarkCarrier

/-- The auxiliary mark `Z_W` over `W_R` (`v0` in deg `0`, `v1` in deg `-2`, `v0 · ℓ = v1`,
`v0 · z = 0`, `d = 0`). -/
noncomputable abbrev kroneckerMark :
    DifferentialGradedModule.{0, 0, 0} (kroneckerDGA R).toDGA where
  M := KroneckerMarkCarrier R
  grading := KroneckerMarkCarrier.grading R
  decomposition := KroneckerMarkCarrier.gradingDecomp R
  smul_mem := fun i j x a hx ha ↦ by
    match i, j with
    | (0 : ℤ), (0 : ℤ) =>
      change a.c1 * x.v1 + a.cl * x.v0 = 0
      have hx' : x.v1 = 0 := hx
      have ha' : a.cl = 0 := ha
      rw [hx', ha', mul_zero, zero_mul, add_zero]
    | (0 : ℤ), (-2 : ℤ) =>
      change a.c0 * x.v0 = 0
      have ha' : a.c0 = 0 := ha.1
      rw [ha', zero_mul]
    | (-2 : ℤ), (0 : ℤ) =>
      change a.c0 * x.v0 = 0
      have hx' : x.v0 = 0 := hx
      rw [hx', mul_zero]
    | (-2 : ℤ), (-2 : ℤ) =>
      have h0 : MulOpposite.op a • x = 0 := by
        have hx' : x.v0 = 0 := hx
        have ha1 : a.c0 = 0 := ha.1
        have ha2 : a.c1 = 0 := ha.2.1
        ext
        · change a.c0 * x.v0 = 0; rw [ha1, zero_mul]
        · change a.c1 * x.v1 + a.cl * x.v0 = 0; rw [ha2, hx', zero_mul, mul_zero, add_zero]
      rw [h0]; exact Submodule.zero_mem _
    | Int.ofNat (_ + 1), _ =>
      have h0 : x = 0 := hx; rw [h0, smul_zero]; exact Submodule.zero_mem _
    | Int.negSucc 0, _ =>
      have h0 : x = 0 := hx; rw [h0, smul_zero]; exact Submodule.zero_mem _
    | Int.negSucc (_ + 2), _ =>
      have h0 : x = 0 := hx; rw [h0, smul_zero]; exact Submodule.zero_mem _
    | (0 : ℤ), Int.ofNat (_ + 1) =>
      have h0 : a = 0 := ha; rw [h0, MulOpposite.op_zero, zero_smul]; exact Submodule.zero_mem _
    | (0 : ℤ), Int.negSucc 0 =>
      have h0 : a = 0 := ha; rw [h0, MulOpposite.op_zero, zero_smul]; exact Submodule.zero_mem _
    | (0 : ℤ), Int.negSucc (_ + 2) =>
      have h0 : a = 0 := ha; rw [h0, MulOpposite.op_zero, zero_smul]; exact Submodule.zero_mem _
    | (-2 : ℤ), Int.ofNat (_ + 1) =>
      have h0 : a = 0 := ha; rw [h0, MulOpposite.op_zero, zero_smul]; exact Submodule.zero_mem _
    | (-2 : ℤ), Int.negSucc 0 =>
      have h0 : a = 0 := ha; rw [h0, MulOpposite.op_zero, zero_smul]; exact Submodule.zero_mem _
    | (-2 : ℤ), Int.negSucc (_ + 2) =>
      have h0 : a = 0 := ha; rw [h0, MulOpposite.op_zero, zero_smul]; exact Submodule.zero_mem _
  d := 0
  d_mem := fun _ _ _ ↦ Submodule.zero_mem _
  d_comp_d := rfl
  leibniz := fun i _ x a _ _ ↦ by
    simp only [LinearMap.zero_apply, smul_zero, zero_add]
    show (0 : KroneckerMarkCarrier R) = (i.negOnePow : ℤ) • (MulOpposite.op (0 : KroneckerCarrier R) • x)
    rw [MulOpposite.op_zero, zero_smul, smul_zero]

lemma kroneckerMark_nonpositive :
    ∀ n : ℤ, 0 < n → (kroneckerMark R).grading n = ⊥ := by
  intro n hn
  match n with
  | Int.ofNat (_ + 1) => rfl
  | (0 : ℤ) => omega
  | Int.negSucc _ => omega

lemma kroneckerMark_free_finite :
    Module.Free R (kroneckerMark R).M ∧ Module.Finite R (kroneckerMark R).M :=
  ⟨Module.Free.of_equiv (KroneckerMarkCarrier.coordEquiv R).symm,
    Module.Finite.equiv (KroneckerMarkCarrier.coordEquiv R).symm⟩

/-- Surjection `P₀ = e₀ W ⟶ Z_W` sending `c0 e₀ + cz z + cl ℓ ↦ ⟨c0, cl⟩`. -/
noncomputable def kroneckerMarkProj :
    (kroneckerDGA R).vertexProj 0 ⟶ kroneckerMark R where
  toFun :=
    { toFun := fun a ↦ ⟨a.1.c0, a.1.cl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_smul := fun a b ↦ by
    ext
    · change a.1.c0 * b.c0 = b.c0 * a.1.c0; ring
    · change a.1.c0 * b.cl + a.1.cl * b.c1 = b.c1 * a.1.cl + b.cl * a.1.c0; ring
  map_grading := fun n a ha ↦ by
    change a.1 ∈ (kroneckerDGA R).toDGA.grading n at ha
    match n with
    | (0 : ℤ) => exact ha
    | (-2 : ℤ) => exact ha.1
    | Int.ofNat (_ + 1) =>
      have h0 : a.1 = 0 := ha
      apply KroneckerMarkCarrier.ext <;> [show a.1.c0 = 0; show a.1.cl = 0] <;> simp [h0]
    | Int.negSucc 0 =>
      have h0 : a.1 = 0 := ha
      apply KroneckerMarkCarrier.ext <;> [show a.1.c0 = 0; show a.1.cl = 0] <;> simp [h0]
    | Int.negSucc (_ + 2) =>
      have h0 : a.1 = 0 := ha
      apply KroneckerMarkCarrier.ext <;> [show a.1.c0 = 0; show a.1.cl = 0] <;> simp [h0]
  map_d := LinearMap.ext fun _ ↦ rfl

/-- Exactness of `0 → P₁ →[z] P₀ → Z_W → 0` yields a quasi-isomorphism `cone(z) ⟶ Z_W`. -/
lemma kroneckerMark_resolution_quasiIso :
    QuasiIso ((forgetToCochainComplex (kroneckerDGA R).toDGA).map
      (coneToCoker (kroneckerZMap R) (kroneckerMarkProj R) (fun a ↦ by
        apply KroneckerMarkCarrier.ext
        · show (KroneckerCarrier.z R * a.1).c0 = 0; simp [KroneckerCarrier.z]
        · show (KroneckerCarrier.z R * a.1).cl = 0; simp [KroneckerCarrier.z]))) := by
  refine quasiIso_coneToCoker_of_d_zero (kroneckerZMap R) (kroneckerMarkProj R)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) ?_ ?_ (fun a ↦ by
      apply KroneckerMarkCarrier.ext
      · show (KroneckerCarrier.z R * a.1).c0 = 0; simp [KroneckerCarrier.z]
      · show (KroneckerCarrier.z R * a.1).cl = 0; simp [KroneckerCarrier.z]) ?_
  · -- `kroneckerZMap` injective
    intro a b hab
    apply Subtype.ext
    have hcz : a.1.c1 = b.1.c1 := by
      have h := congrArg (fun u : ((kroneckerDGA R).vertexProj 0).M ↦ u.1.cz) hab
      change (KroneckerCarrier.z R * a.1).cz = (KroneckerCarrier.z R * b.1).cz at h
      simpa [KroneckerCarrier.z] using h
    have ha : KroneckerCarrier.e1 R * a.1 = a.1 := a.2
    have hb : KroneckerCarrier.e1 R * b.1 = b.1 := b.2
    ext
    · rw [← congrArg KroneckerCarrier.c0 ha, ← congrArg KroneckerCarrier.c0 hb]
      simp [KroneckerCarrier.e1]
    · exact hcz
    · rw [← congrArg KroneckerCarrier.cz ha, ← congrArg KroneckerCarrier.cz hb]
      simp [KroneckerCarrier.e1]
    · rw [← congrArg KroneckerCarrier.cl ha, ← congrArg KroneckerCarrier.cl hb]
      simp [KroneckerCarrier.e1]
  · -- `kroneckerMarkProj` surjective
    intro x
    refine ⟨⟨⟨x.v0, 0, 0, x.v1⟩, by ext <;> simp [KroneckerCarrier.e0]⟩, rfl⟩
  · -- Exactness
    intro y hy
    have hc0 : y.1.c0 = 0 := congrArg KroneckerMarkCarrier.v0 hy
    have hcl : y.1.cl = 0 := congrArg KroneckerMarkCarrier.v1 hy
    have hy0 : KroneckerCarrier.e0 R * y.1 = y.1 := y.2
    have hc1 : y.1.c1 = 0 := by
      have h := congrArg KroneckerCarrier.c1 hy0
      simpa [KroneckerCarrier.e0] using h.symm
    refine ⟨⟨⟨0, y.1.cz, 0, 0⟩, by ext <;> simp [KroneckerCarrier.e1]⟩, ?_⟩
    apply Subtype.ext
    change KroneckerCarrier.z R * ⟨0, y.1.cz, 0, 0⟩ = y.1
    ext <;> simp [KroneckerCarrier.z, hc0, hc1, hcl]

/-- Helper: Hom in `D(W_R)` from a vertex projective `P_i` to `(kroneckerMark R)⟦n⟧`. -/
private lemma kronecker_hom_vertexProj_mark_zero (i : Fin 2) (n : ℤ)
    (hne : (i = 0 → n ≠ 0) ∧ (i = 1 → n ≠ -2)) :
    Subsingleton ((toDerivedCategory' (kroneckerDGA R).toDGA).obj ((kroneckerDGA R).vertexProj i) ⟶
      ((toDerivedCategory' (kroneckerDGA R).toDGA).obj (kroneckerMark R))⟦n⟧) := by
  let W := kroneckerDGA R
  let Q := (quasiIsomorphisms' W.toDGA).Q
  let eShift : ((toDerivedCategory' W.toDGA).obj (kroneckerMark R))⟦n⟧ ≅
      (toDerivedCategory' W.toDGA).obj (shift (kroneckerMark R) n) :=
    ((Q.commShiftIso n).symm.app ((toHomotopyCategory W.toDGA).obj (kroneckerMark R))) ≪≫
      Q.mapIso (eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel W.toDGA) ℤ
        (kroneckerMark R) n))
  refine subsingleton_of_forall_eq 0 fun φ ↦ ?_
  have hbij := bijective_q_map_of_leftOrthogonal (W.vertexProj_leftOrthogonal_acyclic i)
      ((toHomotopyCategory W.toDGA).obj (shift (kroneckerMark R) n))
  obtain ⟨fK, hfK⟩ := hbij.2 (φ ≫ eShift.hom)
  obtain ⟨f, rfl⟩ := Quot.exists_rep fK
  have hf0 : f = 0 := by
    let f' : W.vertexProj i ⟶ shift (kroneckerMark R) n := f
    letI : Module W.toDGA.Aᵐᵒᵖ (W.vertexProj i).M := (W.vertexProj i).rmodule
    letI : Module W.toDGA.Aᵐᵒᵖ (shift (kroneckerMark R) n).M := (shift (kroneckerMark R) n).rmodule
    apply DifferentialGradedModule.Hom.ext
    apply LinearMap.ext
    intro a
    let a' : (W.vertexProj i).M := a
    let gen : (W.vertexProj i).M := ⟨W.idem i, W.idem_self i⟩
    let v : KroneckerMarkCarrier R := f'.toFun gen
    have hgen : v = 0 := by
      have hmem : v ∈ (kroneckerMark R).grading n := by
        have h0 := f'.map_grading 0 gen (W.idem_deg0 i)
        change v ∈ (kroneckerMark R).grading (0 + n) at h0
        rwa [zero_add] at h0
      have hidem : MulOpposite.op (W.idem i) • v = v := by
        have hsm := f'.map_smul gen (W.idem i)
        have hself : MulOpposite.op (W.idem i) • gen = gen := Subtype.ext (W.idem_self i)
        rw [hself] at hsm
        exact hsm.symm
      match i with
      | ⟨0, _⟩ =>
        have hv1 : v.v1 = 0 := by
          have h := congrArg KroneckerMarkCarrier.v1 hidem
          change (KroneckerCarrier.e0 R).c1 * v.v1 + (KroneckerCarrier.e0 R).cl * v.v0 = v.v1 at h
          simpa [KroneckerCarrier.e0] using h.symm
        have hn0 : n ≠ 0 := hne.1 rfl
        revert hmem hn0
        match n with
        | (0 : ℤ) => intro _ hn0; exact absurd rfl hn0
        | (-2 : ℤ) =>
          intro hmem _
          have hv0 : v.v0 = 0 := hmem
          exact KroneckerMarkCarrier.ext hv0 hv1
        | Int.ofNat (_ + 1) => intro hmem _; exact hmem
        | Int.negSucc 0 => intro hmem _; exact hmem
        | Int.negSucc (_ + 2) => intro hmem _; exact hmem
      | ⟨1, _⟩ =>
        have hv0 : v.v0 = 0 := by
          have h := congrArg KroneckerMarkCarrier.v0 hidem
          change (KroneckerCarrier.e1 R).c0 * v.v0 = v.v0 at h
          simpa [KroneckerCarrier.e1] using h.symm
        have hn2 : n ≠ -2 := hne.2 rfl
        revert hmem hn2
        match n with
        | (-2 : ℤ) => intro _ hn2; exact absurd rfl hn2
        | (0 : ℤ) =>
          intro hmem _
          have hv1 : v.v1 = 0 := hmem
          exact KroneckerMarkCarrier.ext hv0 hv1
        | Int.ofNat (_ + 1) => intro hmem _; exact hmem
        | Int.negSucc 0 => intro hmem _; exact hmem
        | Int.negSucc (_ + 2) => intro hmem _; exact hmem
    have ha : a' = MulOpposite.op a'.1 • gen := Subtype.ext a'.2.symm
    change f'.toFun a' = 0
    conv_lhs => rw [ha]
    rw [f'.map_smul]
    change MulOpposite.op a'.1 • v = 0
    rw [hgen, smul_zero]
  have hcomp0 : φ ≫ eShift.hom = 0 := by
    rw [← hfK, hf0]
    change Q.map ((toHomotopyCategory W.toDGA).map 0) = 0
    simp
  calc φ = φ ≫ eShift.hom ≫ eShift.inv := by rw [eShift.hom_inv_id, Category.comp_id]
    _ = (φ ≫ eShift.hom) ≫ eShift.inv := (Category.assoc _ _ _).symm
    _ = 0 := by rw [hcomp0, zero_comp]

/-- Explicit description of `Hom_{D(W_R)}(P_0, Z_W)` and `Hom_{D(W_R)}(P_1⟦2⟧, Z_W)` showing
that precomposition with `kroneckerEllMap R` is bijective on `Hom_{D(W_R)}(-, Z_W)`. -/
private lemma kroneckerEllMap_precomp_mark_bijective :
    let W := kroneckerDGA R
    let QD := toDerivedCategory' W.toDGA
    Function.Bijective (fun φ : QD.obj (W.vertexProj 0) ⟶ QD.obj (kroneckerMark R) ↦
      QD.map (kroneckerEllMap R) ≫ φ) := by
  let W := kroneckerDGA R
  let QD := toDerivedCategory' W.toDGA
  let Q := (quasiIsomorphisms' W.toDGA).Q
  have hbij0 := bijective_q_map_of_leftOrthogonal (W.vertexProj_leftOrthogonal_acyclic 0)
    ((toHomotopyCategory W.toDGA).obj (kroneckerMark R))
  have horth1 : (acyclic' W.toDGA).leftOrthogonal
      ((toHomotopyCategory W.toDGA).obj (shift (W.vertexProj 1) 2)) := by
    have hsh : ((toHomotopyCategory W.toDGA).obj (W.vertexProj 1))⟦(2 : ℤ)⟧ =
        (toHomotopyCategory W.toDGA).obj (shift (W.vertexProj 1) 2) :=
      CategoryTheory.Quotient.functor_obj_shift (homotopyRel W.toDGA) ℤ (W.vertexProj 1) 2
    rw [← hsh]
    exact ObjectProperty.le_shift (acyclic' W.toDGA).leftOrthogonal 2 _
      (W.vertexProj_leftOrthogonal_acyclic 1)
  have hbij1 := bijective_q_map_of_leftOrthogonal horth1
    ((toHomotopyCategory W.toDGA).obj (kroneckerMark R))
  -- Every homotopy between two maps `M ⟶ Z_W` with `d_M = 0` and `d_{Z_W} = 0` is equality!
  have hhomotopy_eq : ∀ {M : DifferentialGradedModule.{0, 0, 0} W.toDGA}
      (hM : ∀ x : M.M, M.d x = 0) {f g : M ⟶ kroneckerMark R},
      (toHomotopyCategory W.toDGA).map f = (toHomotopyCategory W.toDGA).map g → f = g := by
    intro M hM f g hfg
    have hrel : (homotopyRel W.toDGA) f g :=
      (CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel W.toDGA) f g).mp hfg
    obtain ⟨H⟩ := hrel
    apply DifferentialGradedModule.Hom.ext
    apply LinearMap.ext
    intro x
    have h1 := H.homotopy_eq x
    rw [hM x, map_zero, add_zero] at h1
    change f.toFun x - g.toFun x = 0 at h1
    exact sub_eq_zero.mp h1
  -- Evaluate maps out of `P0` at `e0` and maps out of `shift P1 2` at `e1`.
  letI : Module W.toDGA.Aᵐᵒᵖ (W.vertexProj 0).M := (W.vertexProj 0).rmodule
  letI : Module W.toDGA.Aᵐᵒᵖ (W.vertexProj 1).M := (W.vertexProj 1).rmodule
  letI : Module W.toDGA.Aᵐᵒᵖ (shift (W.vertexProj 1) 2).M := (shift (W.vertexProj 1) 2).rmodule
  letI : Module W.toDGA.Aᵐᵒᵖ (kroneckerMark R).M := (kroneckerMark R).rmodule
  letI : IsScalarTower R W.toDGA.Aᵐᵒᵖ (KroneckerMarkCarrier R) := (kroneckerMark R).isScalarTower
  let mk0 (r : R) : W.vertexProj 0 ⟶ kroneckerMark R :=
    { toFun :=
        { toFun := fun a ↦ MulOpposite.op a.1 • (⟨r, 0⟩ : KroneckerMarkCarrier R)
          map_add' := fun a b ↦ by
            change MulOpposite.op (a.1 + b.1) • (⟨r, 0⟩ : KroneckerMarkCarrier R) = _
            rw [MulOpposite.op_add, add_smul]
          map_smul' := fun s a ↦ by
            change MulOpposite.op (s • a.1) • (⟨r, 0⟩ : KroneckerMarkCarrier R) =
              s • (MulOpposite.op a.1 • (⟨r, 0⟩ : KroneckerMarkCarrier R))
            rw [MulOpposite.op_smul, smul_assoc] }
      map_smul := fun a b ↦ by
        change MulOpposite.op (a.1 * b) • (⟨r, 0⟩ : KroneckerMarkCarrier R) =
          MulOpposite.op b • (MulOpposite.op a.1 • (⟨r, 0⟩ : KroneckerMarkCarrier R))
        rw [MulOpposite.op_mul, mul_smul]
      map_grading := fun n a ha ↦ by
        have h0 : (⟨r, 0⟩ : KroneckerMarkCarrier R) ∈ (kroneckerMark R).grading 0 := rfl
        have hm := (kroneckerMark R).smul_mem 0 n ⟨r, 0⟩ a.1 h0 ha
        rwa [zero_add] at hm
      map_d := LinearMap.ext fun a ↦ by
        change MulOpposite.op ((kroneckerDGA R).toDGA.d a.1) • (⟨r, 0⟩ : KroneckerMarkCarrier R) = 0
        have hd : (kroneckerDGA R).toDGA.d a.1 = 0 := rfl
        rw [hd, MulOpposite.op_zero, zero_smul] }
  let mk1 (r : R) : shift (W.vertexProj 1) 2 ⟶ kroneckerMark R :=
    W.vertexProjHom (M := kroneckerMark R) 1 (-2) (⟨0, r⟩ : KroneckerMarkCarrier R)
      (show (⟨0, r⟩ : KroneckerMarkCarrier R) ∈ (kroneckerMark R).grading (-2) from rfl) rfl
  have hcomp_mk : ∀ r : R, kroneckerEllMap R ≫ mk0 r = mk1 r := by
    intro r
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro a
    dsimp only [mk0, mk1, kroneckerEllMap, FiniteDirectedDGA.vertexProjHom]
    change MulOpposite.op (KroneckerCarrier.ell R * a.1) • (⟨r, 0⟩ : KroneckerMarkCarrier R) =
      MulOpposite.op a.1 • (⟨0, r⟩ : KroneckerMarkCarrier R)
    ext
    · change (KroneckerCarrier.ell R * a.1).c0 * r = a.1.c0 * 0; simp [KroneckerCarrier.ell]
    · change (KroneckerCarrier.ell R * a.1).c1 * 0 + (KroneckerCarrier.ell R * a.1).cl * r =
        a.1.c1 * r + a.1.cl * 0
      simp [KroneckerCarrier.ell]
  have huniq0 : ∀ f : W.vertexProj 0 ⟶ kroneckerMark R,
      f = mk0 (f.toFun ⟨W.idem 0, W.idem_self 0⟩).v0 := by
    intro f
    let gen0 : (W.vertexProj 0).M := ⟨W.idem 0, W.idem_self 0⟩
    have hv1 : (f.toFun gen0).v1 = 0 := f.map_grading 0 gen0 (W.idem_deg0 0)
    have hval : f.toFun gen0 = ⟨(f.toFun gen0).v0, 0⟩ := by ext; rfl; exact hv1
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro a
    have ha : a = MulOpposite.op a.1 • gen0 := Subtype.ext a.2.symm
    conv_lhs => rw [ha]
    rw [f.map_smul, hval]; rfl
  have huniq1 : ∀ g : shift (W.vertexProj 1) 2 ⟶ kroneckerMark R,
      g = mk1 (g.toFun ⟨W.idem 1, W.idem_self 1⟩).v1 := by
    intro g
    let gen1 : (shift (W.vertexProj 1) 2).M := ⟨W.idem 1, W.idem_self 1⟩
    have hv0 : (g.toFun gen1).v0 = 0 := by
      have hm := g.map_grading (-2) gen1 (by
        change W.idem 1 ∈ W.toDGA.grading (-2 + 2)
        simpa using W.idem_deg0 1)
      exact hm
    have hval : g.toFun gen1 = ⟨0, (g.toFun gen1).v1⟩ := by ext; exact hv0; rfl
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro a
    have ha : a = MulOpposite.op a.1 • gen1 := Subtype.ext a.2.symm
    conv_lhs => rw [ha]
    rw [g.map_smul, hval]; rfl
  constructor
  · intro φ₁ φ₂ heq
    dsimp only at heq
    obtain ⟨f₁K, hf₁K⟩ := hbij0.2 φ₁
    obtain ⟨f₂K, hf₂K⟩ := hbij0.2 φ₂
    obtain ⟨f₁, rfl⟩ := Quot.exists_rep f₁K
    obtain ⟨f₂, rfl⟩ := Quot.exists_rep f₂K
    rw [← hf₁K, ← hf₂K] at heq ⊢
    change Q.map ((toHomotopyCategory W.toDGA).map (kroneckerEllMap R)) ≫
        Q.map ((toHomotopyCategory W.toDGA).map f₁) =
      Q.map ((toHomotopyCategory W.toDGA).map (kroneckerEllMap R)) ≫
        Q.map ((toHomotopyCategory W.toDGA).map f₂) at heq
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp] at heq
    have hK := hbij1.1 heq
    have hdg := hhomotopy_eq (fun _ ↦ Subtype.ext (by
      change (2 : ℤ).negOnePow • (0 : KroneckerCarrier R) = 0; simp)) hK
    have hr : (f₁.toFun ⟨W.idem 0, W.idem_self 0⟩).v0 = (f₂.toFun ⟨W.idem 0, W.idem_self 0⟩).v0 := by
      have h1 := huniq0 f₁
      have h2 := huniq0 f₂
      rw [h1, h2, hcomp_mk, hcomp_mk] at hdg
      have hv := congrArg (fun g : shift (W.vertexProj 1) 2 ⟶ kroneckerMark R ↦
        (g.toFun ⟨W.idem 1, W.idem_self 1⟩).v1) hdg
      change (1 : R) * (f₁.toFun ⟨W.idem 0, W.idem_self 0⟩).v0 + (0 : R) * 0 =
        (1 : R) * (f₂.toFun ⟨W.idem 0, W.idem_self 0⟩).v0 + (0 : R) * 0 at hv
      simpa using hv
    have hf12 : f₁ = f₂ := by rw [huniq0 f₁, huniq0 f₂, hr]
    rw [hf12]
  · intro ψ
    obtain ⟨gK, hgK⟩ := hbij1.2 ψ
    obtain ⟨g, rfl⟩ := Quot.exists_rep gK
    let r := (g.toFun ⟨W.idem 1, W.idem_self 1⟩).v1
    refine ⟨QD.map (mk0 r), ?_⟩
    dsimp only
    rw [← Functor.map_comp, hcomp_mk r, ← huniq1 g]
    exact hgK

/-- `Z_W` is `K_W`-local: `Hom_{D(W_R)}(K_W, Z_W⟦n⟧) = 0` for all `n : ℤ`. -/
theorem kroneckerMark_local (n : ℤ) :
    Subsingleton ((toDerivedCategory' (kroneckerDGA R).toDGA).obj (kroneckerTestRight R) ⟶
      ((toDerivedCategory' (kroneckerDGA R).toDGA).obj (kroneckerMark R))⟦n⟧) := by
  let W := kroneckerDGA R
  let Q := (quasiIsomorphisms' W.toDGA).Q
  let QD := toDerivedCategory' W.toDGA
  let T := Q.mapTriangle.obj (mappingConeTriangle (kroneckerEllMap R))
  have hT : T ∈ distTriang (derivedCategory' W.toDGA) :=
    Q.map_distinguished _ (mappingConeTriangle_mem_distTriang (kroneckerEllMap R))
  have hP1 : ∀ m : ℤ, m ≠ 0 →
      Subsingleton (QD.obj (shift (W.vertexProj 1) 2) ⟶ (QD.obj (kroneckerMark R))⟦m⟧) := by
    intro m hm
    let e1 : QD.obj (shift (W.vertexProj 1) 2) ≅ (QD.obj (W.vertexProj 1))⟦(2 : ℤ)⟧ :=
      Q.mapIso (eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel W.toDGA) ℤ
        (W.vertexProj 1) 2).symm) ≪≫ (Q.commShiftIso 2).app _
    let e2Inv : ((QD.obj (W.vertexProj 1))⟦(2 : ℤ)⟧)⟦(-2 : ℤ)⟧ ≅ QD.obj (W.vertexProj 1) :=
      (shiftFunctorCompIsoId (derivedCategory' W.toDGA) (2 : ℤ) (-2 : ℤ) (by omega)).app _
    let eSh : ((QD.obj (kroneckerMark R))⟦m⟧)⟦(-2 : ℤ)⟧ ≅ (QD.obj (kroneckerMark R))⟦m - 2⟧ :=
      (shiftFunctorAdd' (derivedCategory' W.toDGA) m (-2) (m - 2) (by omega)).symm.app _
    have hsub := kronecker_hom_vertexProj_mark_zero R 1 (m - 2)
      ⟨fun h ↦ absurd h (by decide), fun _ ↦ by omega⟩
    refine subsingleton_of_forall_eq 0 fun f ↦ ?_
    have h0 : e2Inv.inv ≫ (e1.inv ≫ f)⟦(-2 : ℤ)⟧' ≫ eSh.hom = 0 := @Subsingleton.elim _ hsub _ 0
    have h0' : (e1.inv ≫ f)⟦(-2 : ℤ)⟧' = 0 :=
      (cancel_mono eSh.hom).mp ((cancel_epi e2Inv.inv).mp (by simpa [Category.assoc] using h0))
    have h0'' : e1.inv ≫ f = 0 :=
      (shiftFunctor (derivedCategory' W.toDGA) (-2 : ℤ)).map_injective (by simpa using h0')
    exact (cancel_epi e1.inv).mp (by simpa using h0'')
  -- Rotate `T` to `P0 → K_W → P1[2][1] → P0[1]` and apply `Hom(-, Z_W⟦n⟧)`.
  let Tr := T.rotate
  have hTr : Tr ∈ distTriang (derivedCategory' W.toDGA) := rot_of_distTriang T hT
  refine subsingleton_of_forall_eq 0 fun f ↦ ?_
  let f' : Tr.obj₂ ⟶ (QD.obj (kroneckerMark R))⟦n⟧ := f
  change f' = 0
  by_cases hn0 : n = 0
  · subst hn0
    have hzero : Tr.mor₁ ≫ f' = 0 := by
      have h1 := (kroneckerEllMap_precomp_mark_bijective R).1
      let eZ0 := (shiftFunctorZero (derivedCategory' W.toDGA) ℤ).app (QD.obj (kroneckerMark R))
      have hfg : QD.map (kroneckerEllMap R) ≫ (Tr.mor₁ ≫ f' ≫ eZ0.hom) =
          QD.map (kroneckerEllMap R) ≫ 0 := by
        rw [comp_zero]
        have hz12 : T.mor₁ ≫ T.mor₂ = 0 := comp_distTriang_mor_zero₁₂ T hT
        change T.mor₁ ≫ T.mor₂ ≫ f' ≫ eZ0.hom = 0
        rw [← Category.assoc, hz12, zero_comp]
      have hfe : Tr.mor₁ ≫ f' ≫ eZ0.hom = 0 := h1 hfg
      exact (cancel_mono eZ0.hom).mp (by rw [zero_comp]; exact (Category.assoc Tr.mor₁ f' eZ0.hom).trans hfe)
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ Tr hTr f' hzero
    let eSh : ((QD.obj (kroneckerMark R))⟦(0 : ℤ)⟧)⟦(-1 : ℤ)⟧ ≅ (QD.obj (kroneckerMark R))⟦(-1 : ℤ)⟧ :=
      (shiftFunctorAdd' (derivedCategory' W.toDGA) 0 (-1) (-1) (by omega)).symm.app _
    let eInv : (T.obj₁⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ ≅ T.obj₁ :=
      (shiftFunctorCompIsoId (derivedCategory' W.toDGA) (1 : ℤ) (-1 : ℤ) (by omega)).app T.obj₁
    have hg0 : g = 0 := by
      have hsub := hP1 (-1) (by omega)
      have h0 : eInv.inv ≫ g⟦(-1 : ℤ)⟧' ≫ eSh.hom = 0 := @Subsingleton.elim _ hsub _ 0
      have h0' : g⟦(-1 : ℤ)⟧' = 0 := (cancel_mono eSh.hom).mp ((cancel_epi eInv.inv).mp (by simpa [Category.assoc] using h0))
      exact (shiftFunctor (derivedCategory' W.toDGA) (-1 : ℤ)).map_injective (by simpa using h0')
    exact hg.trans (by rw [hg0, comp_zero])
  · have hsub0 := kronecker_hom_vertexProj_mark_zero R 0 n ⟨fun _ ↦ hn0, fun h ↦ absurd h (by decide)⟩
    have hzero : Tr.mor₁ ≫ f' = 0 := @Subsingleton.elim _ hsub0 _ 0
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ Tr hTr f' hzero
    by_cases hn1 : n = 1
    · subst hn1
      let eInv1 : (T.obj₁⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ ≅ T.obj₁ :=
        (shiftFunctorCompIsoId (derivedCategory' W.toDGA) (1 : ℤ) (-1 : ℤ) (by omega)).app T.obj₁
      let eZInv : ((QD.obj (kroneckerMark R))⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ ≅ QD.obj (kroneckerMark R) :=
        (shiftFunctorCompIsoId (derivedCategory' W.toDGA) (1 : ℤ) (-1 : ℤ) (by omega)).app _
      obtain ⟨h, hh⟩ := (kroneckerEllMap_precomp_mark_bijective R).2 (eInv1.inv ≫ g⟦(-1 : ℤ)⟧' ≫ eZInv.hom)
      dsimp only at hh
      let h' : T.obj₂ ⟶ QD.obj (kroneckerMark R) := h
      have hh' : T.mor₁ ≫ h' = eInv1.inv ≫ g⟦(-1 : ℤ)⟧' ≫ eZInv.hom := hh
      have hg_fac : g = T.mor₁⟦(1 : ℤ)⟧' ≫ h'⟦(1 : ℤ)⟧' := by
        apply (shiftFunctor (derivedCategory' W.toDGA) (-1 : ℤ)).map_injective
        apply (cancel_epi eInv1.inv).mp
        apply (cancel_mono eZInv.hom).mp
        rw [Category.assoc, ← hh', Functor.map_comp]
        dsimp only [eInv1, eZInv]
        have h1 : (shiftFunctorCompIsoId (derivedCategory' W.toDGA) 1 (-1) (by omega)).inv.app T.obj₁ ≫
            (T.mor₁⟦(1 : ℤ)⟧')⟦(-1 : ℤ)⟧' =
            T.mor₁ ≫ (shiftFunctorCompIsoId (derivedCategory' W.toDGA) 1 (-1) (by omega)).inv.app T.obj₂ :=
          ((shiftFunctorCompIsoId (derivedCategory' W.toDGA) 1 (-1) (by omega)).inv.naturality T.mor₁).symm
        have h2 : (shiftFunctorCompIsoId (derivedCategory' W.toDGA) 1 (-1) (by omega)).inv.app T.obj₂ ≫
            (h'⟦(1 : ℤ)⟧')⟦(-1 : ℤ)⟧' ≫
              (shiftFunctorCompIsoId (derivedCategory' W.toDGA) 1 (-1) (by omega)).hom.app (QD.obj (kroneckerMark R)) = h' := by
          have hnat : (shiftFunctorCompIsoId (derivedCategory' W.toDGA) 1 (-1) (by omega)).inv.app T.obj₂ ≫
              (h'⟦(1 : ℤ)⟧')⟦(-1 : ℤ)⟧' =
              h' ≫ (shiftFunctorCompIsoId (derivedCategory' W.toDGA) 1 (-1) (by omega)).inv.app
                (QD.obj (kroneckerMark R)) :=
            ((shiftFunctorCompIsoId (derivedCategory' W.toDGA) 1 (-1) (by omega)).inv.naturality h').symm
          rw [← Category.assoc, hnat, Category.assoc, Iso.inv_hom_id_app]
          exact Category.comp_id h'
        calc T.mor₁ ≫ h'
            = T.mor₁ ≫ ((shiftFunctorCompIsoId (derivedCategory' W.toDGA) 1 (-1) (by omega)).inv.app T.obj₂ ≫
                (h'⟦(1 : ℤ)⟧')⟦(-1 : ℤ)⟧' ≫
                  (shiftFunctorCompIsoId (derivedCategory' W.toDGA) 1 (-1) (by omega)).hom.app (QD.obj (kroneckerMark R))) := by
              rw [h2]
          _ = (T.mor₁ ≫ (shiftFunctorCompIsoId (derivedCategory' W.toDGA) 1 (-1) (by omega)).inv.app T.obj₂) ≫
                (h'⟦(1 : ℤ)⟧')⟦(-1 : ℤ)⟧' ≫
                  (shiftFunctorCompIsoId (derivedCategory' W.toDGA) 1 (-1) (by omega)).hom.app (QD.obj (kroneckerMark R)) := by
              simp [Category.assoc]
          _ = ((shiftFunctorCompIsoId (derivedCategory' W.toDGA) 1 (-1) (by omega)).inv.app T.obj₁ ≫
                (T.mor₁⟦(1 : ℤ)⟧')⟦(-1 : ℤ)⟧') ≫
                (h'⟦(1 : ℤ)⟧')⟦(-1 : ℤ)⟧' ≫
                  (shiftFunctorCompIsoId (derivedCategory' W.toDGA) 1 (-1) (by omega)).hom.app (QD.obj (kroneckerMark R)) := by
              rw [← h1]
          _ = _ := by simp [Category.assoc]
      have h23 : Tr.mor₂ ≫ T.mor₁⟦(1 : ℤ)⟧' = 0 := by
        have hz := comp_distTriang_mor_zero₂₃ Tr hTr
        change Tr.mor₂ ≫ (-T.mor₁⟦(1 : ℤ)⟧') = 0 at hz
        rwa [Preadditive.comp_neg, neg_eq_zero] at hz
      exact hg.trans (by rw [hg_fac, ← Category.assoc, h23, zero_comp])
    · let eSh : ((QD.obj (kroneckerMark R))⟦n⟧)⟦(-1 : ℤ)⟧ ≅ (QD.obj (kroneckerMark R))⟦n - 1⟧ :=
        (shiftFunctorAdd' (derivedCategory' W.toDGA) n (-1) (n - 1) (by omega)).symm.app _
      let eInv : (T.obj₁⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ ≅ T.obj₁ :=
        (shiftFunctorCompIsoId (derivedCategory' W.toDGA) (1 : ℤ) (-1 : ℤ) (by omega)).app T.obj₁
      have hsub := hP1 (n - 1) (by omega)
      have hg0 : g = 0 := by
        have h0 : eInv.inv ≫ g⟦(-1 : ℤ)⟧' ≫ eSh.hom = 0 := @Subsingleton.elim _ hsub _ 0
        have h0' : g⟦(-1 : ℤ)⟧' = 0 := (cancel_mono eSh.hom).mp ((cancel_epi eInv.inv).mp (by simpa [Category.assoc] using h0))
        exact (shiftFunctor (derivedCategory' W.toDGA) (-1 : ℤ)).map_injective (by simpa using h0')
      exact hg.trans (by rw [hg0, comp_zero])

/-- `Hom_{D(W_R)}(Z_W, Z_W⟦n⟧) = 0` for all `n ∉ {0, -1}` (in particular all `n > 0`). -/
theorem kroneckerMark_selfHom_zero (n : ℤ) (hn0 : n ≠ 0) (hn1 : n ≠ -1) :
    Subsingleton ((toDerivedCategory' (kroneckerDGA R).toDGA).obj (kroneckerMark R) ⟶
      ((toDerivedCategory' (kroneckerDGA R).toDGA).obj (kroneckerMark R))⟦n⟧) := by
  let W := kroneckerDGA R
  let Q := (quasiIsomorphisms' W.toDGA).Q
  let QD := toDerivedCategory' W.toDGA
  let q := coneToCoker (kroneckerZMap R) (kroneckerMarkProj R) (fun a ↦ by
    apply KroneckerMarkCarrier.ext
    · show (KroneckerCarrier.z R * a.1).c0 = 0; simp [KroneckerCarrier.z]
    · show (KroneckerCarrier.z R * a.1).cl = 0; simp [KroneckerCarrier.z])
  have hq : IsIso (QD.map q) :=
    (isIso_q_map_toHomotopyCategory_map_iff W.toDGA q).mpr (kroneckerMark_resolution_quasiIso R)
  let eC : QD.obj (coneModule (kroneckerZMap R)) ≅ QD.obj (kroneckerMark R) := asIso (QD.map q)
  let T := Q.mapTriangle.obj (mappingConeTriangle (kroneckerZMap R))
  have hT : T ∈ distTriang (derivedCategory' W.toDGA) :=
    Q.map_distinguished _ (mappingConeTriangle_mem_distTriang (kroneckerZMap R))
  let Tr := T.rotate
  have hTr : Tr ∈ distTriang (derivedCategory' W.toDGA) := rot_of_distTriang T hT
  refine subsingleton_of_forall_eq 0 fun φ ↦ ?_
  have hsub0 := kronecker_hom_vertexProj_mark_zero R 0 n ⟨fun _ ↦ hn0, fun h ↦ absurd h (by decide)⟩
  let f' : Tr.obj₂ ⟶ (QD.obj (kroneckerMark R))⟦n⟧ := eC.hom ≫ φ
  have hzero : Tr.mor₁ ≫ f' = 0 := @Subsingleton.elim _ hsub0 _ 0
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ Tr hTr f' hzero
  let eSh : ((QD.obj (kroneckerMark R))⟦n⟧)⟦(-1 : ℤ)⟧ ≅ (QD.obj (kroneckerMark R))⟦n - 1⟧ :=
    (shiftFunctorAdd' (derivedCategory' W.toDGA) n (-1) (n - 1) (by omega)).symm.app _
  let eInv : (T.obj₁⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ ≅ T.obj₁ :=
    (shiftFunctorCompIsoId (derivedCategory' W.toDGA) (1 : ℤ) (-1 : ℤ) (by omega)).app T.obj₁
  have hsub1 := kronecker_hom_vertexProj_mark_zero R 1 (n - 1)
    ⟨fun h ↦ absurd h (by decide), fun _ ↦ by omega⟩
  have hg0 : g = 0 := by
    have h0 : eInv.inv ≫ g⟦(-1 : ℤ)⟧' ≫ eSh.hom = 0 := @Subsingleton.elim _ hsub1 _ 0
    have h0' : g⟦(-1 : ℤ)⟧' = 0 := (cancel_mono eSh.hom).mp ((cancel_epi eInv.inv).mp (by simpa [Category.assoc] using h0))
    exact (shiftFunctor (derivedCategory' W.toDGA) (-1 : ℤ)).map_injective (by simpa using h0')
  have hcomp0 : eC.hom ≫ φ = 0 := by change f' = 0; rw [hg, hg0, comp_zero]
  exact (cancel_epi eC.hom).mp (by rw [hcomp0, comp_zero])

/-- Over any nontrivial ring `R`, `H^0(Z_W) ≠ 0`, so `Hom_{D(W_R)}(W_R, Z_W)` is nontrivial. -/
theorem kroneckerMark_nontrivial [Nontrivial R] :
    ¬ Subsingleton ((toDerivedCategory' (kroneckerDGA R).toDGA).obj
        (regularModule (kroneckerDGA R).toDGA) ⟶
      (toDerivedCategory' (kroneckerDGA R).toDGA).obj (kroneckerMark R)) := by
  intro hsub
  let W := kroneckerDGA R
  let Q := (quasiIsomorphisms' W.toDGA).Q
  let QD := toDerivedCategory' W.toDGA
  let f : regularModule W.toDGA ⟶ kroneckerMark R :=
    { toFun :=
        { toFun := fun a ↦ ⟨a.c0, a.cl⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_smul := fun a b ↦ by
        ext
        · change a.c0 * b.c0 = b.c0 * a.c0; ring
        · change a.c0 * b.cl + a.cl * b.c1 = b.c1 * a.cl + b.cl * a.c0; ring
      map_grading := fun n a ha ↦ by
        match n with
        | (0 : ℤ) => exact ha
        | (-2 : ℤ) => exact ha.1
        | Int.ofNat (_ + 1) => have h0 : a = 0 := ha; apply KroneckerMarkCarrier.ext <;> simp [h0]
        | Int.negSucc 0 => have h0 : a = 0 := ha; apply KroneckerMarkCarrier.ext <;> simp [h0]
        | Int.negSucc (_ + 2) => have h0 : a = 0 := ha; apply KroneckerMarkCarrier.ext <;> simp [h0]
      map_d := LinearMap.ext fun _ ↦ rfl }
  have hf0 : QD.map f = 0 := @Subsingleton.elim _ hsub _ 0
  have hbij := bijective_q_map_of_leftOrthogonal
    (W.regularModule_leftOrthogonal_acyclic)
    ((toHomotopyCategory W.toDGA).obj (kroneckerMark R))
  have hK : (toHomotopyCategory W.toDGA).map f = (toHomotopyCategory W.toDGA).map 0 :=
    hbij.1 (by change QD.map f = QD.map 0; rw [hf0, Functor.map_zero])
  have hrel : (homotopyRel W.toDGA) f 0 :=
    (CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel W.toDGA) f 0).mp hK
  obtain ⟨H⟩ := hrel
  have h1 := H.homotopy_eq (1 : KroneckerCarrier R)
  change f.toFun 1 - 0 = (kroneckerMark R).d (H.toLinearMap 1) + H.toLinearMap ((regularModule W.toDGA).d 1) at h1
  have hv0 : (1 : R) = 0 := by
    have hv := congrArg KroneckerMarkCarrier.v0 h1
    have hd1 : (regularModule W.toDGA).d (1 : KroneckerCarrier R) = 0 := rfl
    rw [hd1, map_zero, add_zero] at h1
    have hv' := congrArg KroneckerMarkCarrier.v0 h1
    simpa [f] using hv'
  exact one_ne_zero hv0

/-- Helper: grading membership and zero differential on `(kroneckerDGA R).oppFD`. -/
private lemma kroneckerOpp_mem_grading (p : ℤ) (a : KroneckerCarrier R)
    (ha : a ∈ (kroneckerDGA R).toDGA.grading p) :
    (kroneckerOppEquiv R).symm a ∈ (kroneckerDGA R).oppFD.toDGA.grading p := by
  let O := DifferentialGradedAlgebra.opposite R (kroneckerDGA R).toDGA
  change O.equiv.symm a ∈ O.toDifferentialGradedAlgebra.grading p
  rw [O.mem_grading_iff, O.equiv.apply_symm_apply]
  exact ha

private lemma kroneckerOpp_d_zero (u : (kroneckerDGA R).oppFD.toDGA.A) :
    (kroneckerDGA R).oppFD.toDGA.d u = 0 := by
  let O := DifferentialGradedAlgebra.opposite R (kroneckerDGA R).toDGA
  let u' : O.toDifferentialGradedAlgebra.A := u
  apply O.equiv.injective
  change O.equiv (O.toDifferentialGradedAlgebra.d u') = O.equiv 0
  rw [map_zero, O.map_d]; rfl

/-- No-sign multiplication in `W_Rᵒᵖ` (since `W_R` is concentrated in even degrees). -/
lemma kronecker_opp_mul (a b : KroneckerCarrier R) :
    (kroneckerOppEquiv R).symm a * (kroneckerOppEquiv R).symm b =
      (kroneckerOppEquiv R).symm (b * a) := by
  let W := kroneckerDGA R
  let O := DifferentialGradedAlgebra.opposite R W.toDGA
  let e' : O.toDifferentialGradedAlgebra.A ≃ₗ[R] W.toDGA.A := O.equiv
  change e'.symm a * e'.symm b = e'.symm (b * a)
  apply e'.injective
  rw [e'.apply_symm_apply]
  induction a using DirectSum.Decomposition.inductionOn W.toDGA.grading with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, add_mul, mul_add, hx₁, hx₂]
  | @homogeneous p x =>
    induction b using DirectSum.Decomposition.inductionOn W.toDGA.grading with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp [map_add, add_mul, mul_add, hy₁, hy₂]
    | @homogeneous q y =>
      by_cases hx0 : x.1 = 0
      · simp [hx0]
      · by_cases hy0 : y.1 = 0
        · simp [hy0]
        · have hpq : Even (p * q) := (kroneckerDGA_even R p x.1 x.2 hx0).mul_right q
          have hm := O.map_mul_of_mem p q (e'.symm x.1) (e'.symm y.1)
            (by rw [O.mem_grading_iff, e'.apply_symm_apply]; exact x.2)
            (by rw [O.mem_grading_iff, e'.apply_symm_apply]; exact y.2)
          rw [e'.apply_symm_apply, e'.apply_symm_apply, Int.negOnePow_even _ hpq, one_smul] at hm
          exact hm

/-- Opposite arrow test `ℓᵒᵖ : (W e₀)[2] ⟶ W e₁` on `(kroneckerDGA R).oppFD`. -/
noncomputable def kroneckerEllOppMap :
    shift ((kroneckerDGA R).oppFD.vertexProj (Fin.rev (0 : Fin 2) : Fin (kroneckerDGA R).oppFD.numVertices)) 2 ⟶
      (kroneckerDGA R).oppFD.vertexProj (Fin.rev (1 : Fin 2) : Fin (kroneckerDGA R).oppFD.numVertices) := by
  let W := kroneckerDGA R
  let e := kroneckerOppEquiv R
  refine
    { toFun :=
        { toFun := fun a ↦
            ⟨e.symm (KroneckerCarrier.ell R) * a.1, by
              change e.symm (KroneckerCarrier.e1 R) * (e.symm (KroneckerCarrier.ell R) * a.1) =
                e.symm (KroneckerCarrier.ell R) * a.1
              rw [← mul_assoc, kronecker_opp_mul]
              have h1 : KroneckerCarrier.ell R * KroneckerCarrier.e1 R = KroneckerCarrier.ell R := by
                ext <;> simp [KroneckerCarrier.ell, KroneckerCarrier.e1]
              rw [h1]⟩
          map_add' := fun a b ↦ Subtype.ext (mul_add _ _ _)
          map_smul' := fun r a ↦ Subtype.ext (mul_smul_comm _ _ _) }
      map_smul := fun a b ↦ Subtype.ext (by
        change e.symm (KroneckerCarrier.ell R) * (a.1 * b) =
          (e.symm (KroneckerCarrier.ell R) * a.1) * b
        exact (mul_assoc _ _ _).symm)
      map_grading := fun n a ha ↦ by
        change e.symm (KroneckerCarrier.ell R) * a.1 ∈ W.oppFD.toDGA.grading n
        have ha' : a.1 ∈ W.oppFD.toDGA.grading (n + 2) := ha
        have hell : e.symm (KroneckerCarrier.ell R) ∈ W.oppFD.toDGA.grading (-2) :=
          kroneckerOpp_mem_grading R (-2) (KroneckerCarrier.ell R) ⟨rfl, rfl, rfl⟩
        have hm := SetLike.mul_mem_graded hell ha'
        have hidx : (-2 : ℤ) + (n + 2) = n := by omega
        rwa [hidx] at hm
      map_d := LinearMap.ext fun a ↦ Subtype.ext (by
        change e.symm (KroneckerCarrier.ell R) * ((2 : ℤ).negOnePow • W.oppFD.toDGA.d a.1) =
          W.oppFD.toDGA.d (e.symm (KroneckerCarrier.ell R) * a.1)
        rw [kroneckerOpp_d_zero, kroneckerOpp_d_zero, smul_zero, mul_zero]) }

/-- The opposite compact test `K_W^∨ = cone(ℓᵒᵖ : (W e₀)[2] ⟶ W e₁)`. -/
noncomputable def kroneckerTestOpp :
    DifferentialGradedModule.{0, 0, 0} (kroneckerDGA R).oppFD.toDGA :=
  coneModule (kroneckerEllOppMap R)

lemma kroneckerTestOpp_cell : (kroneckerDGA R).oppFD.HasFiniteVertexCell (kroneckerTestOpp R) :=
  (FiniteDirectedDGA.HasFiniteVertexCell.vertexProj (Fin.rev (0 : Fin 2) : Fin (kroneckerDGA R).oppFD.numVertices)).shift 2
    |>.cone (kroneckerEllOppMap R)
      (FiniteDirectedDGA.HasFiniteVertexCell.vertexProj (Fin.rev (1 : Fin 2) : Fin (kroneckerDGA R).oppFD.numVertices))

end KroneckerMark

/-! ## Section 4: Enveloping algebra `(W_R)ᵉ`, diagonal `Δ_W`, and triangles `τ`, `σ` -/

section KroneckerEnveloping

variable (R : Type 0) [CommRing R]

lemma kronecker_opp_one :
    (kroneckerOppEquiv R).symm (1 : KroneckerCarrier R) = 1 := by
  let e := kroneckerOppEquiv R
  obtain ⟨u, hu⟩ := e.symm.surjective 1
  calc e.symm 1 = e.symm 1 * 1 := (mul_one _).symm
    _ = e.symm 1 * e.symm u := by rw [hu]
    _ = e.symm (u * 1) := kronecker_opp_mul R 1 u
    _ = e.symm u := by rw [mul_one]
    _ = 1 := hu

/-- Pure tensor in `(kroneckerDGA R).envelopingFD.toDGA.A` typed directly on the enveloping algebra. -/
noncomputable abbrev envTmul (R : Type 0) [CommRing R] (a b : KroneckerCarrier R) :
    (kroneckerDGA R).envelopingFD.toDGA.A :=
  ((kroneckerOppEquiv R).symm a ᵍ⊗ₜ[R] b :
    (kroneckerDGA R).oppFD.toDGA.grading ᵍ⊗[R] (kroneckerDGA R).toDGA.grading)

lemma envTmul_zero_left (b : KroneckerCarrier R) : envTmul R 0 b = 0 := by
  change GradedTensorProduct.of R _ _ ((kroneckerOppEquiv R).symm 0 ⊗ₜ[R] b) = 0
  rw [map_zero, TensorProduct.zero_tmul, map_zero]; rfl

lemma envTmul_zero_right (a : KroneckerCarrier R) : envTmul R a 0 = 0 := by
  change GradedTensorProduct.of R _ _ ((kroneckerOppEquiv R).symm a ⊗ₜ[R] 0) = 0
  rw [TensorProduct.tmul_zero, map_zero]; rfl

lemma envTmul_add_left (a₁ a₂ b : KroneckerCarrier R) :
    envTmul R (a₁ + a₂) b = envTmul R a₁ b + envTmul R a₂ b := by
  change GradedTensorProduct.of R _ _ ((kroneckerOppEquiv R).symm (a₁ + a₂) ⊗ₜ[R] b) = _
  rw [map_add, TensorProduct.add_tmul, map_add]; rfl

lemma envTmul_add_right (a b₁ b₂ : KroneckerCarrier R) :
    envTmul R a (b₁ + b₂) = envTmul R a b₁ + envTmul R a b₂ := by
  change GradedTensorProduct.of R _ _ ((kroneckerOppEquiv R).symm a ⊗ₜ[R] (b₁ + b₂)) = _
  rw [TensorProduct.tmul_add, map_add]; rfl

/-- No-sign multiplication of pure tensors in `(W_R)ᵉ = W_Rᵒᵖ ⊗ W_R`. -/
lemma kronecker_enveloping_mul (a₁ a₂ b₁ b₂ : KroneckerCarrier R) :
    envTmul R a₁ b₁ * envTmul R a₂ b₂ = envTmul R (a₂ * a₁) (b₁ * b₂) := by
  let W := kroneckerDGA R
  let e := kroneckerOppEquiv R
  induction a₂ using DirectSum.Decomposition.inductionOn W.toDGA.grading with
  | zero =>
    rw [envTmul_zero_left, zero_mul, envTmul_zero_left, mul_zero]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [envTmul_add_left, mul_add, hx₁, hx₂, add_mul, envTmul_add_left]
  | @homogeneous p x =>
    induction b₁ using DirectSum.Decomposition.inductionOn W.toDGA.grading with
    | zero =>
      rw [envTmul_zero_right, zero_mul, zero_mul, envTmul_zero_right]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [envTmul_add_right, add_mul, hy₁, hy₂, add_mul, envTmul_add_right]
    | @homogeneous q y =>
      have hx_opp : e.symm x.1 ∈ W.oppFD.toDGA.grading p :=
        kroneckerOpp_mem_grading R p x.1 x.2
      have hm := GradedTensorProduct.tmul_coe_mul_coe_tmul W.oppFD.toDGA.grading W.toDGA.grading
        (e.symm a₁) y ⟨e.symm x.1, hx_opp⟩ b₂
      by_cases hx0 : x.1 = 0
      · rw [hx0, envTmul_zero_left, zero_mul, envTmul_zero_left, mul_zero]
      · by_cases hy0 : y.1 = 0
        · rw [hy0, envTmul_zero_right, zero_mul, zero_mul, envTmul_zero_right]
        · have hqp : Even (q * p) := (kroneckerDGA_even R q y.1 y.2 hy0).mul_right p
          rw [hqp.neg_one_zpow, one_smul, kronecker_opp_mul] at hm
          exact hm

/-- Zero differential on `(kroneckerDGA R).envelopingFD`. -/
lemma kronecker_enveloping_d_zero (x : (kroneckerDGA R).envelopingFD.toDGA.A) :
    (kroneckerDGA R).envelopingFD.toDGA.d x = 0 := by
  let W := kroneckerDGA R
  let eOf := GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading
  obtain ⟨t, rfl⟩ := eOf.surjective x
  change tensorProductDifferential W.oppFD.toDGA W.toDGA (eOf t) = 0
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
  | tmul u v =>
    induction u using DirectSum.Decomposition.inductionOn W.oppFD.toDGA.grading with
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
    | add u₁ u₂ hu₁ hu₂ => rw [TensorProduct.add_tmul, map_add, map_add, hu₁, hu₂, add_zero]
    | @homogeneous p u =>
      change tensorProductDifferential W.oppFD.toDGA W.toDGA
        (u.1 ᵍ⊗ₜ[R] v : W.oppFD.toDGA.grading ᵍ⊗[R] W.toDGA.grading) = 0
      rw [tensorProductDifferential_tmul_aux W.oppFD.toDGA W.toDGA p u v, kroneckerOpp_d_zero]
      change (0 ᵍ⊗ₜ[R] v : W.oppFD.toDGA.grading ᵍ⊗[R] W.toDGA.grading) +
        (p.negOnePow : ℤ) • (u.1 ᵍ⊗ₜ[R] (0 : KroneckerCarrier R) :
          W.oppFD.toDGA.grading ᵍ⊗[R] W.toDGA.grading) = 0
      simp [GradedTensorProduct.tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero]

/-- The multiplication linear map `μ : (W_R)ᵉ →ₗ[R] W_R`, `aᵒᵖ ⊗ b ↦ a * b`. -/
noncomputable def kroneckerEnvMul :
    (kroneckerDGA R).envelopingFD.toDGA.A →ₗ[R] KroneckerCarrier R :=
  let W := kroneckerDGA R
  let e := kroneckerOppEquiv R
  let eOf := GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading
  (TensorProduct.lift
    (LinearMap.mk₂ R (fun (u : W.oppFD.toDGA.A) (v : KroneckerCarrier R) ↦ e u * v)
      (fun u₁ u₂ v ↦ by rw [map_add, add_mul])
      (fun r u v ↦ by rw [map_smul, smul_mul_assoc])
      (fun u v₁ v₂ ↦ mul_add _ _ _)
      (fun r u v ↦ mul_smul_comm _ _ _))).comp eOf.symm.toLinearMap

lemma kroneckerEnvMul_tmul (a b : KroneckerCarrier R) :
    kroneckerEnvMul R (envTmul R a b) = a * b := by
  let W := kroneckerDGA R
  let e := kroneckerOppEquiv R
  let eOf := GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading
  change TensorProduct.lift _ (eOf.symm (eOf (e.symm a ⊗ₜ[R] b))) = a * b
  rw [eOf.symm_apply_apply, TensorProduct.lift.tmul]
  change e (e.symm a) * b = a * b
  rw [e.apply_symm_apply]

/-- Right `(W_R)ᵉ`-action on `KroneckerCarrier R` given by `x · (aᵒᵖ ⊗ b) = a * x * b`. -/
noncomputable def kroneckerDiagAct :
    (kroneckerDGA R).envelopingFD.toDGA.A →ₗ[R] (KroneckerCarrier R →ₗ[R] KroneckerCarrier R) :=
  let W := kroneckerDGA R
  let e := kroneckerOppEquiv R
  let eOf := GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading
  let bil : W.oppFD.toDGA.A →ₗ[R] KroneckerCarrier R →ₗ[R] (KroneckerCarrier R →ₗ[R] KroneckerCarrier R) :=
    LinearMap.mk₂ R
      (fun (u : W.oppFD.toDGA.A) (v : KroneckerCarrier R) ↦
        { toFun := fun x ↦ e u * x * v
          map_add' := fun x₁ x₂ ↦ by rw [mul_add, add_mul]
          map_smul' := fun r x ↦ by
            simp only [RingHom.id_apply]
            rw [mul_smul_comm, smul_mul_assoc] })
      (fun u₁ u₂ v ↦ LinearMap.ext fun x ↦ by
        change e (u₁ + u₂) * x * v = e u₁ * x * v + e u₂ * x * v
        rw [map_add, add_mul, add_mul])
      (fun r u v ↦ LinearMap.ext fun x ↦ by
        change e (r • u) * x * v = r • (e u * x * v)
        rw [map_smul, smul_mul_assoc, smul_mul_assoc])
      (fun u v₁ v₂ ↦ LinearMap.ext fun x ↦ by
        change e u * x * (v₁ + v₂) = e u * x * v₁ + e u * x * v₂
        rw [mul_add])
      (fun r u v ↦ LinearMap.ext fun x ↦ by
        change e u * x * (r • v) = r • (e u * x * v)
        rw [mul_smul_comm])
  (TensorProduct.lift bil).comp eOf.symm.toLinearMap

lemma kroneckerDiagAct_tmul (a b x : KroneckerCarrier R) :
    kroneckerDiagAct R (envTmul R a b) x = a * x * b := by
  let W := kroneckerDGA R
  let e := kroneckerOppEquiv R
  let eOf := GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading
  change ((TensorProduct.lift _ (eOf.symm (eOf (e.symm a ⊗ₜ[R] b))) :
      KroneckerCarrier R →ₗ[R] KroneckerCarrier R) x) = a * x * b
  rw [eOf.symm_apply_apply, TensorProduct.lift.tmul]
  change e (e.symm a) * x * b = a * x * b
  rw [e.apply_symm_apply]

/-- Wrapper carrier for the diagonal `(W_R)ᵉ`-module `Δ_W`. -/
@[ext]
structure KroneckerDiagCarrier (R : Type 0) : Type 0 where
  val : KroneckerCarrier R

namespace KroneckerDiagCarrier

variable {R : Type 0} [CommRing R]

instance : AddCommGroup (KroneckerDiagCarrier R) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  nsmul_zero x := KroneckerDiagCarrier.ext (zero_nsmul x.val)
  nsmul_succ n x := KroneckerDiagCarrier.ext (succ_nsmul x.val n)
  zsmul_zero' x := KroneckerDiagCarrier.ext (zero_zsmul x.val)
  zsmul_succ' n x := KroneckerDiagCarrier.ext (by
    change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := KroneckerDiagCarrier.ext (by
    change Int.negSucc n • x.val = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul, natCast_zsmul,
      add_nsmul, one_nsmul])
  add_assoc a b c := KroneckerDiagCarrier.ext (add_assoc _ _ _)
  zero_add a := KroneckerDiagCarrier.ext (zero_add _)
  add_zero a := KroneckerDiagCarrier.ext (add_zero _)
  neg_add_cancel a := KroneckerDiagCarrier.ext (neg_add_cancel _)
  sub_eq_add_neg a b := KroneckerDiagCarrier.ext (sub_eq_add_neg _ _)
  add_comm a b := KroneckerDiagCarrier.ext (add_comm _ _)

@[simp] lemma zero_val : (0 : KroneckerDiagCarrier R).val = 0 := rfl
@[simp] lemma add_val (x y : KroneckerDiagCarrier R) : (x + y).val = x.val + y.val := rfl
@[simp] lemma neg_val (x : KroneckerDiagCarrier R) : (-x).val = -x.val := rfl
@[simp] lemma sub_val (x y : KroneckerDiagCarrier R) : (x - y).val = x.val - y.val := rfl

instance : Module R (KroneckerDiagCarrier R) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := KroneckerDiagCarrier.ext (one_smul R _)
  mul_smul r s _ := KroneckerDiagCarrier.ext (mul_smul r s _)
  smul_zero r := KroneckerDiagCarrier.ext (smul_zero r)
  smul_add r _ _ := KroneckerDiagCarrier.ext (smul_add r _ _)
  add_smul r s _ := KroneckerDiagCarrier.ext (add_smul r s _)
  zero_smul _ := KroneckerDiagCarrier.ext (zero_smul R _)

noncomputable instance :
    Module (MulOpposite (kroneckerDGA R).envelopingFD.toDGA.A) (KroneckerDiagCarrier R) where
  smul w x := ⟨kroneckerDiagAct R w.unop x.val⟩
  one_smul x := by
    let W := kroneckerDGA R
    have h1 : (1 : W.envelopingFD.toDGA.A) = envTmul R 1 1 := by
      change (1 : W.oppFD.toDGA.grading ᵍ⊗[R] W.toDGA.grading) =
        ((kroneckerOppEquiv R).symm 1 ᵍ⊗ₜ[R] (1 : KroneckerCarrier R) : _)
      rw [kronecker_opp_one]
      exact (GradedTensorProduct.of_one W.oppFD.toDGA.grading W.toDGA.grading).symm
    apply KroneckerDiagCarrier.ext
    change kroneckerDiagAct R 1 x.val = x.val
    rw [h1, kroneckerDiagAct_tmul, one_mul, mul_one]
  mul_smul w₁ w₂ x := by
    let W := kroneckerDGA R
    let e := kroneckerOppEquiv R
    let eOf : W.oppFD.toDGA.A ⊗[R] W.toDGA.A ≃ₗ[R] W.envelopingFD.toDGA.A :=
      GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading
    apply KroneckerDiagCarrier.ext
    change kroneckerDiagAct R (w₂.unop * w₁.unop) x.val =
      kroneckerDiagAct R w₁.unop (kroneckerDiagAct R w₂.unop x.val)
    obtain ⟨t₁, ht₁⟩ := eOf.surjective w₁.unop
    obtain ⟨t₂, ht₂⟩ := eOf.surjective w₂.unop
    rw [← ht₁, ← ht₂]
    clear ht₁ ht₂
    induction t₁ using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add, mul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb]
    | tmul u₁ v₁ =>
      obtain ⟨a₁, rfl⟩ := e.symm.surjective u₁
      induction t₂ using TensorProduct.inductionOn with
      | add a b ha hb =>
        rw [map_add, add_mul, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
      | tmul u₂ v₂ =>
        obtain ⟨a₂, rfl⟩ := e.symm.surjective u₂
        change kroneckerDiagAct R (envTmul R a₂ v₂ * envTmul R a₁ v₁) x.val =
          kroneckerDiagAct R (envTmul R a₁ v₁) (kroneckerDiagAct R (envTmul R a₂ v₂) x.val)
        rw [kronecker_enveloping_mul, kroneckerDiagAct_tmul, kroneckerDiagAct_tmul,
          kroneckerDiagAct_tmul]
        simp only [mul_assoc]
  smul_zero w := KroneckerDiagCarrier.ext (map_zero (kroneckerDiagAct R w.unop))
  smul_add w x y := KroneckerDiagCarrier.ext (map_add (kroneckerDiagAct R w.unop) x.val y.val)
  add_smul w₁ w₂ x :=
    KroneckerDiagCarrier.ext (congrArg (fun f ↦ f x.val) (map_add (kroneckerDiagAct R) _ _))
  zero_smul x :=
    KroneckerDiagCarrier.ext (congrArg (fun f ↦ f x.val) (map_zero (kroneckerDiagAct R)))

noncomputable instance :
    IsScalarTower R (MulOpposite (kroneckerDGA R).envelopingFD.toDGA.A) (KroneckerDiagCarrier R) where
  smul_assoc r w x :=
    KroneckerDiagCarrier.ext (congrArg (fun f ↦ f x.val) (map_smul (kroneckerDiagAct R) r w.unop))

def valEquiv (R : Type 0) [CommRing R] : KroneckerDiagCarrier R ≃ₗ[R] KroneckerCarrier R where
  toFun := KroneckerDiagCarrier.val
  invFun := KroneckerDiagCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end KroneckerDiagCarrier

/-- Helper: every element of `W.envelopingFD.toDGA.grading j` expands in the homogeneous basis
summands of degree `j`. -/
private lemma kronecker_env_basis_apply (γ : Fin (kroneckerDGA R).envelopingFD.dim) :
    let W := kroneckerDGA R
    W.envelopingFD.basis γ =
      envTmul R (W.basis (finProdFinEquiv.symm γ).1) (W.basis (finProdFinEquiv.symm γ).2) := by
  let W := kroneckerDGA R
  let e := kroneckerOppEquiv R
  let γ' : Fin (W.oppFD.dim * W.dim) := γ
  change (((W.oppFD.basis.tensorProduct W.basis).map
    (GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading)).reindex finProdFinEquiv) γ' = _
  rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
  change GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading
      ((W.oppFD.basis.tensorProduct W.basis) (finProdFinEquiv.symm γ')) = _
  rw [Module.Basis.tensorProduct_apply]
  change (W.oppFD.basis (finProdFinEquiv.symm γ').1 ᵍ⊗ₜ[R] W.basis (finProdFinEquiv.symm γ').2 : _) = _
  congr 1

private lemma kronecker_env_mem_grading_eq_sum {j : ℤ} {w : (kroneckerDGA R).envelopingFD.toDGA.A}
    (hw : w ∈ (kroneckerDGA R).envelopingFD.toDGA.grading j) :
    let W := kroneckerDGA R
    w = ∑ γ : Fin W.envelopingFD.dim,
      if W.envelopingFD.basisDeg γ = j then
        W.envelopingFD.basis.repr w γ • W.envelopingFD.basis γ else 0 := by
  dsimp only
  let W := kroneckerDGA R
  have hdec := DirectSum.decompose_of_mem_same W.envelopingFD.toDGA.grading hw
  conv_lhs => rw [← hdec, ← W.envelopingFD.basis.sum_repr w]
  change (W.envelopingFD.toDGA.grading j).subtype
    (DirectSum.decomposeAddEquiv W.envelopingFD.toDGA.grading
      (∑ γ, W.envelopingFD.basis.repr w γ • W.envelopingFD.basis γ) j) = _
  rw [map_sum (DirectSum.decomposeAddEquiv W.envelopingFD.toDGA.grading),
    DirectSum.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  change (DirectSum.decompose W.envelopingFD.toDGA.grading
    (W.envelopingFD.basis.repr w γ • W.envelopingFD.basis γ) j : W.envelopingFD.toDGA.A) = _
  by_cases hdeg : W.envelopingFD.basisDeg γ = j
  · rw [if_pos hdeg]
    exact DirectSum.decompose_of_mem_same W.envelopingFD.toDGA.grading
      (Submodule.smul_mem _ _ (hdeg ▸ W.envelopingFD.basis_mem γ))
  · rw [if_neg hdeg]
    exact DirectSum.decompose_of_mem_ne W.envelopingFD.toDGA.grading
      (Submodule.smul_mem _ _ (W.envelopingFD.basis_mem γ)) hdeg

/-- The diagonal `(W_R)ᵉ`-module `Δ_W`. -/
noncomputable def kroneckerDiag :
    DifferentialGradedModule.{0, 0, 0} (kroneckerDGA R).envelopingFD.toDGA :=
  let g (n : ℤ) : Submodule R (KroneckerDiagCarrier R) :=
    (KroneckerCarrier.grading R n).comap (KroneckerDiagCarrier.valEquiv R).toLinearMap
  { M := KroneckerDiagCarrier R
    grading := g
    decomposition :=
      { decompose' := fun x ↦
          DirectSum.of (fun n : ℤ ↦ g n) (0 : ℤ) ⟨⟨⟨x.val.c0, x.val.c1, x.val.cz, 0⟩⟩, rfl⟩ +
          DirectSum.of (fun n : ℤ ↦ g n) (-2 : ℤ) ⟨⟨⟨0, 0, 0, x.val.cl⟩⟩, ⟨rfl, rfl, rfl⟩⟩
        left_inv := fun x ↦ by
          simp only [map_add, DirectSum.coeAddMonoidHom_of]
          apply KroneckerDiagCarrier.ext; ext <;> simp
        right_inv := fun s ↦ by
          induction s using DirectSum.induction_on with
          | zero =>
            simp only [map_zero]
            have h0 : (⟨⟨⟨(0 : KroneckerDiagCarrier R).val.c0, (0 : KroneckerDiagCarrier R).val.c1,
                (0 : KroneckerDiagCarrier R).val.cz, 0⟩⟩, rfl⟩ : g 0) = 0 :=
              Subtype.ext (KroneckerDiagCarrier.ext rfl)
            have h2 : (⟨⟨⟨0, 0, 0, (0 : KroneckerDiagCarrier R).val.cl⟩⟩, ⟨rfl, rfl, rfl⟩⟩ : g (-2)) = 0 :=
              Subtype.ext (KroneckerDiagCarrier.ext rfl)
            rw [h0, h2, map_zero, map_zero, add_zero]
          | of n y =>
            simp only [DirectSum.coeAddMonoidHom_of]
            match n with
            | (0 : ℤ) =>
              have hcl : y.1.val.cl = 0 := y.2
              have h2 : (⟨⟨⟨0, 0, 0, y.1.val.cl⟩⟩, ⟨rfl, rfl, rfl⟩⟩ : g (-2)) = 0 := by
                apply Subtype.ext; apply KroneckerDiagCarrier.ext; ext <;> simp [hcl]
              have h0 : (⟨⟨⟨y.1.val.c0, y.1.val.c1, y.1.val.cz, 0⟩⟩, rfl⟩ : g 0) = y := by
                apply Subtype.ext; apply KroneckerDiagCarrier.ext; ext <;> simp [hcl]
              rw [h0, h2, map_zero, add_zero]
            | (-2 : ℤ) =>
              have hy : y.1.val.c0 = 0 ∧ y.1.val.c1 = 0 ∧ y.1.val.cz = 0 := y.2
              have h0 : (⟨⟨⟨y.1.val.c0, y.1.val.c1, y.1.val.cz, 0⟩⟩, rfl⟩ : g 0) = 0 := by
                apply Subtype.ext; apply KroneckerDiagCarrier.ext; ext <;> simp [hy.1, hy.2.1, hy.2.2]
              have h2 : (⟨⟨⟨0, 0, 0, y.1.val.cl⟩⟩, ⟨rfl, rfl, rfl⟩⟩ : g (-2)) = y := by
                apply Subtype.ext; apply KroneckerDiagCarrier.ext; ext <;> simp [hy.1, hy.2.1, hy.2.2]
              rw [h0, h2, map_zero, zero_add]
            | Int.ofNat (_ + 1) =>
              have hy0 : y.1.val = 0 := y.2
              have h0 : (⟨⟨⟨y.1.val.c0, y.1.val.c1, y.1.val.cz, 0⟩⟩, rfl⟩ : g 0) = 0 := by
                apply Subtype.ext; apply KroneckerDiagCarrier.ext; ext <;> simp [hy0]
              have h2 : (⟨⟨⟨0, 0, 0, y.1.val.cl⟩⟩, ⟨rfl, rfl, rfl⟩⟩ : g (-2)) = 0 := by
                apply Subtype.ext; apply KroneckerDiagCarrier.ext; ext <;> simp [hy0]
              have hy : y = 0 := Subtype.ext (KroneckerDiagCarrier.ext hy0)
              rw [h0, h2, hy, map_zero, map_zero, map_zero, add_zero]
            | Int.negSucc 0 =>
              have hy0 : y.1.val = 0 := y.2
              have h0 : (⟨⟨⟨y.1.val.c0, y.1.val.c1, y.1.val.cz, 0⟩⟩, rfl⟩ : g 0) = 0 := by
                apply Subtype.ext; apply KroneckerDiagCarrier.ext; ext <;> simp [hy0]
              have h2 : (⟨⟨⟨0, 0, 0, y.1.val.cl⟩⟩, ⟨rfl, rfl, rfl⟩⟩ : g (-2)) = 0 := by
                apply Subtype.ext; apply KroneckerDiagCarrier.ext; ext <;> simp [hy0]
              have hy : y = 0 := Subtype.ext (KroneckerDiagCarrier.ext hy0)
              rw [h0, h2, hy, map_zero, map_zero, map_zero, add_zero]
            | Int.negSucc (_ + 2) =>
              have hy0 : y.1.val = 0 := y.2
              have h0 : (⟨⟨⟨y.1.val.c0, y.1.val.c1, y.1.val.cz, 0⟩⟩, rfl⟩ : g 0) = 0 := by
                apply Subtype.ext; apply KroneckerDiagCarrier.ext; ext <;> simp [hy0]
              have h2 : (⟨⟨⟨0, 0, 0, y.1.val.cl⟩⟩, ⟨rfl, rfl, rfl⟩⟩ : g (-2)) = 0 := by
                apply Subtype.ext; apply KroneckerDiagCarrier.ext; ext <;> simp [hy0]
              have hy : y = 0 := Subtype.ext (KroneckerDiagCarrier.ext hy0)
              rw [h0, h2, hy, map_zero, map_zero, map_zero, add_zero]
          | add s₁ s₂ h₁ h₂ =>
            dsimp only at h₁ h₂ ⊢
            simp only [map_add]
            have hsum0 : (⟨⟨⟨((DirectSum.coeAddMonoidHom g s₁ + DirectSum.coeAddMonoidHom g s₂).val).c0,
                ((DirectSum.coeAddMonoidHom g s₁ + DirectSum.coeAddMonoidHom g s₂).val).c1,
                ((DirectSum.coeAddMonoidHom g s₁ + DirectSum.coeAddMonoidHom g s₂).val).cz, 0⟩⟩, rfl⟩ : g 0) =
                ⟨⟨⟨(DirectSum.coeAddMonoidHom g s₁).val.c0, (DirectSum.coeAddMonoidHom g s₁).val.c1,
                  (DirectSum.coeAddMonoidHom g s₁).val.cz, 0⟩⟩, rfl⟩ +
                ⟨⟨⟨(DirectSum.coeAddMonoidHom g s₂).val.c0, (DirectSum.coeAddMonoidHom g s₂).val.c1,
                  (DirectSum.coeAddMonoidHom g s₂).val.cz, 0⟩⟩, rfl⟩ := by
              apply Subtype.ext; apply KroneckerDiagCarrier.ext; ext <;> simp
            have hsum2 : (⟨⟨⟨0, 0, 0,
                ((DirectSum.coeAddMonoidHom g s₁ + DirectSum.coeAddMonoidHom g s₂).val).cl⟩⟩,
                ⟨rfl, rfl, rfl⟩⟩ : g (-2)) =
                ⟨⟨⟨0, 0, 0, (DirectSum.coeAddMonoidHom g s₁).val.cl⟩⟩, ⟨rfl, rfl, rfl⟩⟩ +
                ⟨⟨⟨0, 0, 0, (DirectSum.coeAddMonoidHom g s₂).val.cl⟩⟩, ⟨rfl, rfl, rfl⟩⟩ := by
              apply Subtype.ext; apply KroneckerDiagCarrier.ext; ext <;> simp
            rw [hsum0, hsum2, map_add, map_add, add_add_add_comm, h₁, h₂] }
    smul_mem := fun i j x w hx hw ↦ by
      let W := kroneckerDGA R
      have hx' : x.val ∈ W.toDGA.grading i := hx
      change kroneckerDiagAct R w x.val ∈ W.toDGA.grading (i + j)
      rw [kronecker_env_mem_grading_eq_sum R hw, map_sum, LinearMap.coe_sum, Finset.sum_apply]
      refine Submodule.sum_mem _ fun γ _ ↦ ?_
      split_ifs with hdeg
      · rw [map_smul, LinearMap.smul_apply]
        refine Submodule.smul_mem _ _ ?_
        rw [kronecker_env_basis_apply, kroneckerDiagAct_tmul]
        have hm1 := SetLike.mul_mem_graded (W.basis_mem (finProdFinEquiv.symm γ).1) hx'
        have hm2 := SetLike.mul_mem_graded hm1 (W.basis_mem (finProdFinEquiv.symm γ).2)
        have hidx : W.basisDeg (finProdFinEquiv.symm γ).1 + i + W.basisDeg (finProdFinEquiv.symm γ).2 = i + j := by
          have hdj : W.basisDeg (finProdFinEquiv.symm γ).1 + W.basisDeg (finProdFinEquiv.symm γ).2 = j := hdeg
          omega
        rwa [hidx] at hm2
      · rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
    d := 0
    d_mem := fun _ _ _ ↦ Submodule.zero_mem _
    d_comp_d := rfl
    leibniz := fun i _ x w _ _ ↦ by
      simp only [LinearMap.zero_apply, smul_zero, zero_add]
      rw [kronecker_enveloping_d_zero, MulOpposite.op_zero, zero_smul, smul_zero] }

/-- The distinguished vertex indices in `(kroneckerDGA R).envelopingFD`. -/
noncomputable def kroneckerV00 : Fin (kroneckerDGA R).envelopingFD.numVertices :=
  finProdFinEquiv ((Fin.rev (0 : Fin 2) : Fin (kroneckerDGA R).oppFD.numVertices), (0 : Fin 2))
noncomputable def kroneckerV11 : Fin (kroneckerDGA R).envelopingFD.numVertices :=
  finProdFinEquiv ((Fin.rev (1 : Fin 2) : Fin (kroneckerDGA R).oppFD.numVertices), (1 : Fin 2))
noncomputable def kroneckerV01 : Fin (kroneckerDGA R).envelopingFD.numVertices :=
  finProdFinEquiv ((Fin.rev (0 : Fin 2) : Fin (kroneckerDGA R).oppFD.numVertices), (1 : Fin 2))

/-- Vertex projective `P₀₀ = (W e₀) ⊠ (e₀ W)` over `(W_R)ᵉ`. -/
noncomputable abbrev kroneckerP00 := (kroneckerDGA R).envelopingFD.vertexProj (kroneckerV00 R)
/-- Vertex projective `P₁₁ = (W e₁) ⊠ (e₁ W)` over `(W_R)ᵉ`. -/
noncomputable abbrev kroneckerP11 := (kroneckerDGA R).envelopingFD.vertexProj (kroneckerV11 R)
/-- Vertex projective `X₀ = (W e₀) ⊠ (e₁ W)` (degree `0`) over `(W_R)ᵉ`. -/
noncomputable abbrev kroneckerX0 := (kroneckerDGA R).envelopingFD.vertexProj (kroneckerV01 R)
/-- Shifted vertex projective `X = X₀[+2]` (degree `-2`) over `(W_R)ᵉ`. -/
noncomputable abbrev kroneckerX := shift (kroneckerX0 R) 2

/-- Helper: left multiplication by a homogeneous element `c ∈ e_j Wᵉ e_i` of degree `-s` gives a
DG morphism `shift (vertexProj i) s ⟶ vertexProj j`. -/
noncomputable def envLeftMulHom (i j : Fin (kroneckerDGA R).envelopingFD.numVertices)
    (s : ℤ) (c : (kroneckerDGA R).envelopingFD.toDGA.A)
    (hc_left : (kroneckerDGA R).envelopingFD.idem j * c = c)
    (hc_deg : c ∈ (kroneckerDGA R).envelopingFD.toDGA.grading (-s)) :
    shift ((kroneckerDGA R).envelopingFD.vertexProj i) s ⟶
      (kroneckerDGA R).envelopingFD.vertexProj j where
  toFun :=
    { toFun := fun a ↦ ⟨c * a.1, by
        change (kroneckerDGA R).envelopingFD.idem j * (c * a.1) = c * a.1
        rw [← mul_assoc, hc_left]⟩
      map_add' := fun a b ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun r a ↦ Subtype.ext (mul_smul_comm _ _ _) }
  map_smul := fun a b ↦ Subtype.ext (by
    change c * (a.1 * b) = (c * a.1) * b; exact (mul_assoc _ _ _).symm)
  map_grading := fun n a ha ↦ by
    letI := (kroneckerDGA R).envelopingFD.toDGA.gradedAlg
    change c * a.1 ∈ (kroneckerDGA R).envelopingFD.toDGA.grading n
    have ha' : a.1 ∈ (kroneckerDGA R).envelopingFD.toDGA.grading (n + s) := ha
    have hm := SetLike.mul_mem_graded hc_deg ha'
    have hidx : -s + (n + s) = n := by omega
    rwa [hidx] at hm
  map_d := LinearMap.ext fun a ↦ Subtype.ext (by
    change c * (s.negOnePow • (kroneckerDGA R).envelopingFD.toDGA.d a.1) =
      (kroneckerDGA R).envelopingFD.toDGA.d (c * a.1)
    rw [kronecker_enveloping_d_zero, kronecker_enveloping_d_zero, smul_zero, mul_zero])

private lemma kronecker_env_idem_00 :
    (kroneckerDGA R).envelopingFD.idem (kroneckerV00 R) =
      envTmul R (KroneckerCarrier.e0 R) (KroneckerCarrier.e0 R) := by
  let W := kroneckerDGA R
  change (W.oppFD.idem (finProdFinEquiv.symm (finProdFinEquiv
      ((Fin.rev (0 : Fin 2) : Fin W.oppFD.numVertices), (0 : Fin 2)))).1 ᵍ⊗ₜ[R]
    W.idem (finProdFinEquiv.symm (finProdFinEquiv
      ((Fin.rev (0 : Fin 2) : Fin W.oppFD.numVertices), (0 : Fin 2)))).2 : _) = _
  rw [finProdFinEquiv.symm_apply_apply]; rfl

private lemma kronecker_env_idem_11 :
    (kroneckerDGA R).envelopingFD.idem (kroneckerV11 R) =
      envTmul R (KroneckerCarrier.e1 R) (KroneckerCarrier.e1 R) := by
  let W := kroneckerDGA R
  change (W.oppFD.idem (finProdFinEquiv.symm (finProdFinEquiv
      ((Fin.rev (1 : Fin 2) : Fin W.oppFD.numVertices), (1 : Fin 2)))).1 ᵍ⊗ₜ[R]
    W.idem (finProdFinEquiv.symm (finProdFinEquiv
      ((Fin.rev (1 : Fin 2) : Fin W.oppFD.numVertices), (1 : Fin 2)))).2 : _) = _
  rw [finProdFinEquiv.symm_apply_apply]; rfl

private lemma kronecker_env_idem_01 :
    (kroneckerDGA R).envelopingFD.idem (kroneckerV01 R) =
      envTmul R (KroneckerCarrier.e0 R) (KroneckerCarrier.e1 R) := by
  let W := kroneckerDGA R
  change (W.oppFD.idem (finProdFinEquiv.symm (finProdFinEquiv
      ((Fin.rev (0 : Fin 2) : Fin W.oppFD.numVertices), (1 : Fin 2)))).1 ᵍ⊗ₜ[R]
    W.idem (finProdFinEquiv.symm (finProdFinEquiv
      ((Fin.rev (0 : Fin 2) : Fin W.oppFD.numVertices), (1 : Fin 2)))).2 : _) = _
  rw [finProdFinEquiv.symm_apply_apply]; rfl

private lemma kronecker_env_tmul_mem (p q : ℤ) (a b : KroneckerCarrier R)
    (ha : a ∈ (kroneckerDGA R).toDGA.grading p) (hb : b ∈ (kroneckerDGA R).toDGA.grading q) :
    envTmul R a b ∈ (kroneckerDGA R).envelopingFD.toDGA.grading (p + q) :=
  tmul_mem_grading (kroneckerDGA R).oppFD.toDGA (kroneckerDGA R).toDGA p q _ _
    (kroneckerOpp_mem_grading R p a ha) hb

/-- `i₁ : X ⟶ P₀₀`, left multiplication by `e₀ᵒᵖ ⊗ ℓ`. -/
noncomputable def kroneckerI1 : kroneckerX R ⟶ kroneckerP00 R :=
  envLeftMulHom R (kroneckerV01 R) (kroneckerV00 R) 2
    (envTmul R (KroneckerCarrier.e0 R) (KroneckerCarrier.ell R))
    (by
      rw [kronecker_env_idem_00, kronecker_enveloping_mul]
      have h1 : KroneckerCarrier.e0 R * KroneckerCarrier.e0 R = KroneckerCarrier.e0 R := by
        ext <;> simp [KroneckerCarrier.e0]
      have h2 : KroneckerCarrier.e0 R * KroneckerCarrier.ell R = KroneckerCarrier.ell R := by
        ext <;> simp [KroneckerCarrier.e0, KroneckerCarrier.ell]
      rw [h1, h2])
    (by
      have hell : KroneckerCarrier.ell R ∈ (kroneckerDGA R).toDGA.grading (-2) := ⟨rfl, rfl, rfl⟩
      simpa using kronecker_env_tmul_mem R 0 (-2) (KroneckerCarrier.e0 R) (KroneckerCarrier.ell R)
        rfl hell)

/-- `i₂ : X ⟶ P₁₁`, left multiplication by `ℓᵒᵖ ⊗ e₁`. -/
noncomputable def kroneckerI2 : kroneckerX R ⟶ kroneckerP11 R :=
  envLeftMulHom R (kroneckerV01 R) (kroneckerV11 R) 2
    (envTmul R (KroneckerCarrier.ell R) (KroneckerCarrier.e1 R))
    (by
      rw [kronecker_env_idem_11, kronecker_enveloping_mul]
      have h1 : KroneckerCarrier.ell R * KroneckerCarrier.e1 R = KroneckerCarrier.ell R := by
        ext <;> simp [KroneckerCarrier.ell, KroneckerCarrier.e1]
      have h2 : KroneckerCarrier.e1 R * KroneckerCarrier.e1 R = KroneckerCarrier.e1 R := by
        ext <;> simp [KroneckerCarrier.e1]
      rw [h1, h2])
    (by
      have hell : KroneckerCarrier.ell R ∈ (kroneckerDGA R).toDGA.grading (-2) := ⟨rfl, rfl, rfl⟩
      simpa using kronecker_env_tmul_mem R (-2) 0 (KroneckerCarrier.ell R) (KroneckerCarrier.e1 R)
        hell rfl)

/-- `j₁ : X₀ ⟶ P₀₀`, left multiplication by `e₀ᵒᵖ ⊗ z`. -/
noncomputable def kroneckerJ1 : kroneckerX0 R ⟶ kroneckerP00 R :=
  let W := kroneckerDGA R
  let raw := envLeftMulHom R (kroneckerV01 R) (kroneckerV00 R) 0
    (envTmul R (KroneckerCarrier.e0 R) (KroneckerCarrier.z R))
    (by
      rw [kronecker_env_idem_00, kronecker_enveloping_mul]
      have h1 : KroneckerCarrier.e0 R * KroneckerCarrier.e0 R = KroneckerCarrier.e0 R := by
        ext <;> simp [KroneckerCarrier.e0]
      have h2 : KroneckerCarrier.e0 R * KroneckerCarrier.z R = KroneckerCarrier.z R := by
        ext <;> simp [KroneckerCarrier.e0, KroneckerCarrier.z]
      rw [h1, h2])
    (by
      simpa using kronecker_env_tmul_mem R 0 0 (KroneckerCarrier.e0 R) (KroneckerCarrier.z R)
        rfl rfl)
  { toFun := raw.toFun
    map_smul := raw.map_smul
    map_grading := fun n a ha ↦ raw.map_grading n a (by
      change a.1 ∈ W.envelopingFD.toDGA.grading (n + 0); rw [add_zero]; exact ha)
    map_d := LinearMap.ext fun a ↦ Subtype.ext (by
      change envTmul R (KroneckerCarrier.e0 R) (KroneckerCarrier.z R) * W.envelopingFD.toDGA.d a.1 =
        W.envelopingFD.toDGA.d _
      rw [kronecker_enveloping_d_zero, kronecker_enveloping_d_zero, mul_zero]) }

/-- `j₂ : X₀ ⟶ P₁₁`, left multiplication by `zᵒᵖ ⊗ e₁`. -/
noncomputable def kroneckerJ2 : kroneckerX0 R ⟶ kroneckerP11 R :=
  let W := kroneckerDGA R
  let raw := envLeftMulHom R (kroneckerV01 R) (kroneckerV11 R) 0
    (envTmul R (KroneckerCarrier.z R) (KroneckerCarrier.e1 R))
    (by
      rw [kronecker_env_idem_11, kronecker_enveloping_mul]
      have h1 : KroneckerCarrier.z R * KroneckerCarrier.e1 R = KroneckerCarrier.z R := by
        ext <;> simp [KroneckerCarrier.z, KroneckerCarrier.e1]
      have h2 : KroneckerCarrier.e1 R * KroneckerCarrier.e1 R = KroneckerCarrier.e1 R := by
        ext <;> simp [KroneckerCarrier.e1]
      rw [h1, h2])
    (by
      simpa using kronecker_env_tmul_mem R 0 0 (KroneckerCarrier.z R) (KroneckerCarrier.e1 R)
        rfl rfl)
  { toFun := raw.toFun
    map_smul := raw.map_smul
    map_grading := fun n a ha ↦ raw.map_grading n a (by
      change a.1 ∈ W.envelopingFD.toDGA.grading (n + 0); rw [add_zero]; exact ha)
    map_d := LinearMap.ext fun a ↦ Subtype.ext (by
      change envTmul R (KroneckerCarrier.z R) (KroneckerCarrier.e1 R) * W.envelopingFD.toDGA.d a.1 =
        W.envelopingFD.toDGA.d _
      rw [kronecker_enveloping_d_zero, kronecker_enveloping_d_zero, mul_zero]) }

/-- The two correction cones `C₁ = cone(i₁ : X ⟶ P₀₀)` and `C₂ = cone(i₂ : X ⟶ P₁₁)`. -/
noncomputable abbrev kroneckerC1 := coneModule (kroneckerI1 R)
noncomputable abbrev kroneckerC2 := coneModule (kroneckerI2 R)

/-- Diagonal resolution differential `i_τ : X ⊕ X₀ ⟶ P₀₀ ⊕ P₁₁`,
`(x, y) ↦ (i₁(x) + j₁(y), -(i₂(x) + j₂(y)))`. -/
noncomputable def kroneckerTauMap :
    directSumObj ![kroneckerX R, kroneckerX0 R] ⟶
      directSumObj ![kroneckerP00 R, kroneckerP11 R] :=
  directSumDesc ![kroneckerX R, kroneckerX0 R] fun s ↦ match s with
    | 0 => kroneckerI1 R ≫ directSumInj ![kroneckerP00 R, kroneckerP11 R] 0 -
           kroneckerI2 R ≫ directSumInj ![kroneckerP00 R, kroneckerP11 R] 1
    | 1 => kroneckerJ1 R ≫ directSumInj ![kroneckerP00 R, kroneckerP11 R] 0 -
           kroneckerJ2 R ≫ directSumInj ![kroneckerP00 R, kroneckerP11 R] 1

/-- Block-diagonal correction map `i_σ : X ⊕ X ⟶ P₀₀ ⊕ P₁₁`, `(x₁, x₂) ↦ (i₁(x₁), i₂(x₂))`. -/
noncomputable def kroneckerSigmaMap :
    directSumObj ![kroneckerX R, kroneckerX R] ⟶
      directSumObj ![kroneckerP00 R, kroneckerP11 R] :=
  directSumDesc ![kroneckerX R, kroneckerX R] fun s ↦ match s with
    | 0 => kroneckerI1 R ≫ directSumInj ![kroneckerP00 R, kroneckerP11 R] 0
    | 1 => kroneckerI2 R ≫ directSumInj ![kroneckerP00 R, kroneckerP11 R] 1

/-- Multiplication map `π_τ : P₀₀ ⊕ P₁₁ ⟶ Δ_W`. -/
noncomputable def kroneckerTauProj :
    directSumObj ![kroneckerP00 R, kroneckerP11 R] ⟶ kroneckerDiag R :=
  let W := kroneckerDGA R
  let e := kroneckerOppEquiv R
  let eOf : W.oppFD.toDGA.A ⊗[R] W.toDGA.A ≃ₗ[R] W.envelopingFD.toDGA.A :=
    GradedTensorProduct.of R W.oppFD.toDGA.grading W.toDGA.grading
  let mkMul (v : Fin W.envelopingFD.numVertices) : W.envelopingFD.vertexProj v ⟶ kroneckerDiag R :=
    { toFun :=
        { toFun := fun a ↦ ⟨kroneckerEnvMul R a.1⟩
          map_add' := fun _ _ ↦ KroneckerDiagCarrier.ext (map_add (kroneckerEnvMul R) _ _)
          map_smul' := fun _ _ ↦ KroneckerDiagCarrier.ext (map_smul (kroneckerEnvMul R) _ _) }
      map_smul := fun a w ↦ by
        apply KroneckerDiagCarrier.ext
        change kroneckerEnvMul R (a.1 * w) = kroneckerDiagAct R w (kroneckerEnvMul R a.1)
        obtain ⟨t1, ht1⟩ := eOf.surjective a.1
        obtain ⟨t2, ht2⟩ := eOf.surjective w
        rw [← ht1, ← ht2]
        clear ht1 ht2
        induction t1 using TensorProduct.inductionOn with
        | add x y hx hy => rw [map_add, add_mul, map_add, map_add, map_add, hx, hy]
        | tmul u1 v1 =>
          obtain ⟨a1, rfl⟩ := e.symm.surjective u1
          induction t2 using TensorProduct.inductionOn with
          | add x y hx hy =>
            rw [map_add, mul_add, map_add, map_add, LinearMap.add_apply, hx, hy]
          | tmul u2 v2 =>
            obtain ⟨a2, rfl⟩ := e.symm.surjective u2
            change kroneckerEnvMul R (envTmul R a1 v1 * envTmul R a2 v2) =
              kroneckerDiagAct R (envTmul R a2 v2) (kroneckerEnvMul R (envTmul R a1 v1))
            rw [kronecker_enveloping_mul, kroneckerEnvMul_tmul, kroneckerEnvMul_tmul,
              kroneckerDiagAct_tmul]
            simp only [mul_assoc]
      map_grading := fun n a ha ↦ by
        change kroneckerEnvMul R a.1 ∈ W.toDGA.grading n
        have ha' : a.1 ∈ W.envelopingFD.toDGA.grading n := ha
        rw [kronecker_env_mem_grading_eq_sum R ha', map_sum]
        refine Submodule.sum_mem _ fun γ _ ↦ ?_
        split_ifs with hdeg
        · rw [map_smul]
          refine Submodule.smul_mem _ _ ?_
          rw [kronecker_env_basis_apply, kroneckerEnvMul_tmul]
          have hm := SetLike.mul_mem_graded (W.basis_mem (finProdFinEquiv.symm γ).1)
            (W.basis_mem (finProdFinEquiv.symm γ).2)
          have hidx : W.basisDeg (finProdFinEquiv.symm γ).1 + W.basisDeg (finProdFinEquiv.symm γ).2 = n := hdeg
          rwa [hidx] at hm
        · rw [map_zero]; exact Submodule.zero_mem _
      map_d := LinearMap.ext fun a ↦ by
        apply KroneckerDiagCarrier.ext
        change kroneckerEnvMul R (W.envelopingFD.toDGA.d a.1) = 0
        rw [kronecker_enveloping_d_zero, map_zero] }
  directSumDesc ![kroneckerP00 R, kroneckerP11 R] fun s ↦ match s with
    | 0 => mkMul (kroneckerV00 R)
    | 1 => mkMul (kroneckerV11 R)

/-- Coordinate characterization of elements of `P00`, `P11`, `X0` in `(kroneckerDGA R).envelopingFD`. -/
private lemma kronecker_env_basis_elem (u : (kroneckerDGA R).envelopingFD.toDGA.A) :
    let W := kroneckerDGA R
    (W.envelopingFD.idem (kroneckerV00 R) * u = u →
      ∃ c0 cz cl : R, u =
        c0 • envTmul R (KroneckerCarrier.e0 R) (KroneckerCarrier.e0 R) +
        cz • envTmul R (KroneckerCarrier.e0 R) (KroneckerCarrier.z R) +
        cl • envTmul R (KroneckerCarrier.e0 R) (KroneckerCarrier.ell R)) ∧
    (W.envelopingFD.idem (kroneckerV11 R) * u = u →
      ∃ d1 dz dl : R, u =
        d1 • envTmul R (KroneckerCarrier.e1 R) (KroneckerCarrier.e1 R) +
        dz • envTmul R (KroneckerCarrier.z R) (KroneckerCarrier.e1 R) +
        dl • envTmul R (KroneckerCarrier.ell R) (KroneckerCarrier.e1 R)) ∧
    (W.envelopingFD.idem (kroneckerV01 R) * u = u →
      ∃ r : R, u =
        r • envTmul R (KroneckerCarrier.e0 R) (KroneckerCarrier.e1 R)) := by
  let W := kroneckerDGA R
  have hsum : u = ∑ γ : Fin W.envelopingFD.dim,
      W.envelopingFD.basis.repr u γ • W.envelopingFD.basis γ :=
    (W.envelopingFD.basis.sum_repr u).symm
  let c (i j : Fin 4) : R := W.envelopingFD.basis.repr u (finProdFinEquiv (i, j))
  have hu_sum : u = ∑ i : Fin 4, ∑ j : Fin 4, c i j • envTmul R (W.basis i) (W.basis j) := by
    rw [hsum]
    have hcomp := (finProdFinEquiv (m := 4) (n := 4)).sum_comp
      (fun γ : Fin (4 * 4) ↦ W.envelopingFD.basis.repr u γ • W.envelopingFD.basis γ)
    change ∑ γ : Fin (4 * 4), W.envelopingFD.basis.repr u γ • W.envelopingFD.basis γ = _
    rw [← hcomp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    let γ : Fin W.envelopingFD.dim := finProdFinEquiv (i, j)
    change W.envelopingFD.basis.repr u γ • W.envelopingFD.basis γ = _
    rw [kronecker_env_basis_apply R γ]
    have hsymm : finProdFinEquiv.symm (finProdFinEquiv (i, j)) = (i, j) :=
      finProdFinEquiv.symm_apply_apply (i, j)
    change c i j • envTmul R (W.basis (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1)
        (W.basis (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) = _
    rw [hsymm]
  have hb0 : W.basis 0 = KroneckerCarrier.e0 R := KroneckerCarrier.stdBasis_0
  have hb1 : W.basis 1 = KroneckerCarrier.e1 R := KroneckerCarrier.stdBasis_1
  have hb2 : W.basis 2 = KroneckerCarrier.z R := KroneckerCarrier.stdBasis_2
  have hb3 : W.basis 3 = KroneckerCarrier.ell R := KroneckerCarrier.stdBasis_3
  refine ⟨?_, ?_, ?_⟩
  · intro hu
    refine ⟨c 0 0, c 0 2, c 0 3, ?_⟩
    rw [← hu, hu_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum, mul_smul_comm]
    rw [kronecker_env_idem_00]
    simp_rw [kronecker_enveloping_mul]
    rw [Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, hb0, hb1, hb2, hb3]
    have hm_e0e0 : KroneckerCarrier.e0 R * KroneckerCarrier.e0 R = KroneckerCarrier.e0 R := by
      ext <;> simp [KroneckerCarrier.e0]
    have hm_e1e0 : KroneckerCarrier.e1 R * KroneckerCarrier.e0 R = 0 := by
      ext <;> simp [KroneckerCarrier.e1, KroneckerCarrier.e0]
    have hm_ze0 : KroneckerCarrier.z R * KroneckerCarrier.e0 R = 0 := by
      ext <;> simp [KroneckerCarrier.z, KroneckerCarrier.e0]
    have hm_le0 : KroneckerCarrier.ell R * KroneckerCarrier.e0 R = 0 := by
      ext <;> simp [KroneckerCarrier.ell, KroneckerCarrier.e0]
    have hm_e0e1 : KroneckerCarrier.e0 R * KroneckerCarrier.e1 R = 0 := by
      ext <;> simp [KroneckerCarrier.e0, KroneckerCarrier.e1]
    have hm_e0z : KroneckerCarrier.e0 R * KroneckerCarrier.z R = KroneckerCarrier.z R := by
      ext <;> simp [KroneckerCarrier.e0, KroneckerCarrier.z]
    have hm_e0l : KroneckerCarrier.e0 R * KroneckerCarrier.ell R = KroneckerCarrier.ell R := by
      ext <;> simp [KroneckerCarrier.e0, KroneckerCarrier.ell]
    simp only [hm_e0e0, hm_e1e0, hm_ze0, hm_le0, hm_e0e1, hm_e0z, hm_e0l,
      envTmul_zero_left, envTmul_zero_right, smul_zero, add_zero, zero_add]
  · intro hu
    refine ⟨c 1 1, c 2 1, c 3 1, ?_⟩
    rw [← hu, hu_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum, mul_smul_comm]
    rw [kronecker_env_idem_11]
    simp_rw [kronecker_enveloping_mul]
    rw [Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, hb0, hb1, hb2, hb3]
    have hm_e0e1 : KroneckerCarrier.e0 R * KroneckerCarrier.e1 R = 0 := by
      ext <;> simp [KroneckerCarrier.e0, KroneckerCarrier.e1]
    have hm_e1e1 : KroneckerCarrier.e1 R * KroneckerCarrier.e1 R = KroneckerCarrier.e1 R := by
      ext <;> simp [KroneckerCarrier.e1]
    have hm_ze1 : KroneckerCarrier.z R * KroneckerCarrier.e1 R = KroneckerCarrier.z R := by
      ext <;> simp [KroneckerCarrier.z, KroneckerCarrier.e1]
    have hm_le1 : KroneckerCarrier.ell R * KroneckerCarrier.e1 R = KroneckerCarrier.ell R := by
      ext <;> simp [KroneckerCarrier.ell, KroneckerCarrier.e1]
    have hm_e1e0 : KroneckerCarrier.e1 R * KroneckerCarrier.e0 R = 0 := by
      ext <;> simp [KroneckerCarrier.e1, KroneckerCarrier.e0]
    have hm_e1z : KroneckerCarrier.e1 R * KroneckerCarrier.z R = 0 := by
      ext <;> simp [KroneckerCarrier.e1, KroneckerCarrier.z]
    have hm_e1l : KroneckerCarrier.e1 R * KroneckerCarrier.ell R = 0 := by
      ext <;> simp [KroneckerCarrier.e1, KroneckerCarrier.ell]
    simp only [hm_e0e1, hm_e1e1, hm_ze1, hm_le1, hm_e1e0, hm_e1z, hm_e1l,
      envTmul_zero_left, envTmul_zero_right, smul_zero, add_zero, zero_add]
  · intro hu
    refine ⟨c 0 1, ?_⟩
    rw [← hu, hu_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum, mul_smul_comm]
    rw [kronecker_env_idem_01]
    simp_rw [kronecker_enveloping_mul]
    rw [Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, hb0, hb1, hb2, hb3]
    have hm_e0e0 : KroneckerCarrier.e0 R * KroneckerCarrier.e0 R = KroneckerCarrier.e0 R := by
      ext <;> simp [KroneckerCarrier.e0]
    have hm_e1e0 : KroneckerCarrier.e1 R * KroneckerCarrier.e0 R = 0 := by
      ext <;> simp [KroneckerCarrier.e1, KroneckerCarrier.e0]
    have hm_ze0 : KroneckerCarrier.z R * KroneckerCarrier.e0 R = 0 := by
      ext <;> simp [KroneckerCarrier.z, KroneckerCarrier.e0]
    have hm_le0 : KroneckerCarrier.ell R * KroneckerCarrier.e0 R = 0 := by
      ext <;> simp [KroneckerCarrier.ell, KroneckerCarrier.e0]
    have hm_e1e1 : KroneckerCarrier.e1 R * KroneckerCarrier.e1 R = KroneckerCarrier.e1 R := by
      ext <;> simp [KroneckerCarrier.e1]
    have hm_e1z : KroneckerCarrier.e1 R * KroneckerCarrier.z R = 0 := by
      ext <;> simp [KroneckerCarrier.e1, KroneckerCarrier.z]
    have hm_e1l : KroneckerCarrier.e1 R * KroneckerCarrier.ell R = 0 := by
      ext <;> simp [KroneckerCarrier.e1, KroneckerCarrier.ell]
    simp only [hm_e0e0, hm_e1e0, hm_ze0, hm_le0, hm_e1e1, hm_e1z, hm_e1l,
      envTmul_zero_left, envTmul_zero_right, smul_zero, add_zero, zero_add]

/-- Helpers for 2-component `DirectSum` coordinates on `directSumObj`. -/
abbrev dsAt {A : DifferentialGradedAlgebra.{0, 0} R}
    {F : Fin 2 → DifferentialGradedModule.{0, 0, 0} A}
    (x : (directSumObj F).M) (s : Fin 2) : (F s).M :=
  @DFunLike.coe (⨁ t : Fin 2, (F t).M) (Fin 2) (fun t ↦ (F t).M) _ x s

lemma ds2_eq {α : Fin 2 → Type*} [∀ i, AddCommMonoid (α i)] (x : ⨁ i : Fin 2, α i) :
    x = DirectSum.of α 0 (x 0) + DirectSum.of α 1 (x 1) := by
  apply DirectSum.ext; intro s; match s with
  | ⟨0, _⟩ =>
    change x 0 = (DirectSum.of α 0 (x 0) + DirectSum.of α 1 (x 1)) 0
    rw [DirectSum.add_apply, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide), add_zero]
  | ⟨1, _⟩ =>
    change x 1 = (DirectSum.of α 0 (x 0) + DirectSum.of α 1 (x 1)) 1
    rw [DirectSum.add_apply, DirectSum.of_eq_of_ne _ _ _ (by decide), DirectSum.of_eq_same, zero_add]

lemma ds2_of_0 {α : Fin 2 → Type*} [∀ i, AddCommMonoid (α i)] (a : α 0) (b : α 1) :
    (DirectSum.of α 0 a + DirectSum.of α 1 b) 0 = a := by
  rw [DirectSum.add_apply, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide), add_zero]

lemma ds2_of_1 {α : Fin 2 → Type*} [∀ i, AddCommMonoid (α i)] (a : α 0) (b : α 1) :
    (DirectSum.of α 0 a + DirectSum.of α 1 b) 1 = b := by
  rw [DirectSum.add_apply, DirectSum.of_eq_of_ne _ _ _ (by decide), DirectSum.of_eq_same, zero_add]

def dsAt0 {A : DifferentialGradedAlgebra.{0, 0} R} {M N : DifferentialGradedModule.{0, 0, 0} A}
    (x : (directSumObj ![M, N]).M) : M.M :=
  @DFunLike.coe (⨁ t : Fin 2, (![M, N] t).M) (Fin 2) (fun t ↦ (![M, N] t).M) _ x 0

def dsAt1 {A : DifferentialGradedAlgebra.{0, 0} R} {M N : DifferentialGradedModule.{0, 0, 0} A}
    (x : (directSumObj ![M, N]).M) : N.M :=
  @DFunLike.coe (⨁ t : Fin 2, (![M, N] t).M) (Fin 2) (fun t ↦ (![M, N] t).M) _ x 1

def dsMk2 {A : DifferentialGradedAlgebra.{0, 0} R} {M N : DifferentialGradedModule.{0, 0, 0} A}
    (a : M.M) (b : N.M) : (directSumObj ![M, N]).M :=
  DirectSum.of (fun t : Fin 2 ↦ (![M, N] t).M) 0 a +
  DirectSum.of (fun t : Fin 2 ↦ (![M, N] t).M) 1 b

lemma dsAt0_dsMk2 {A : DifferentialGradedAlgebra.{0, 0} R} {M N : DifferentialGradedModule.{0, 0, 0} A}
    (a : M.M) (b : N.M) : dsAt0 R (dsMk2 R a b) = a :=
  ds2_of_0 (α := fun t : Fin 2 ↦ (![M, N] t).M) a b

lemma dsAt1_dsMk2 {A : DifferentialGradedAlgebra.{0, 0} R} {M N : DifferentialGradedModule.{0, 0, 0} A}
    (a : M.M) (b : N.M) : dsAt1 R (dsMk2 R a b) = b :=
  ds2_of_1 (α := fun t : Fin 2 ↦ (![M, N] t).M) a b

lemma dsMk2_eta {A : DifferentialGradedAlgebra.{0, 0} R} {M N : DifferentialGradedModule.{0, 0, 0} A}
    (x : (directSumObj ![M, N]).M) : dsMk2 R (dsAt0 R x) (dsAt1 R x) = x :=
  (ds2_eq (α := fun t : Fin 2 ↦ (![M, N] t).M) x).symm

lemma ds2_ext {A : DifferentialGradedAlgebra.{0, 0} R} {M N : DifferentialGradedModule.{0, 0, 0} A}
    {x y : (directSumObj ![M, N]).M} (h0 : dsAt0 R x = dsAt0 R y) (h1 : dsAt1 R x = dsAt1 R y) : x = y := by
  rw [← dsMk2_eta R x, ← dsMk2_eta R y, h0, h1]

lemma dsAt0_add {A : DifferentialGradedAlgebra.{0, 0} R} {M N : DifferentialGradedModule.{0, 0, 0} A}
    (x y : (directSumObj ![M, N]).M) : dsAt0 R (x + y) = dsAt0 R x + dsAt0 R y :=
  DirectSum.add_apply (β := fun t : Fin 2 ↦ (![M, N] t).M) x y 0

lemma dsAt1_add {A : DifferentialGradedAlgebra.{0, 0} R} {M N : DifferentialGradedModule.{0, 0, 0} A}
    (x y : (directSumObj ![M, N]).M) : dsAt1 R (x + y) = dsAt1 R x + dsAt1 R y :=
  DirectSum.add_apply (β := fun t : Fin 2 ↦ (![M, N] t).M) x y 1

lemma dsAt0_smul {A : DifferentialGradedAlgebra.{0, 0} R} {M N : DifferentialGradedModule.{0, 0, 0} A}
    (r : R) (x : (directSumObj ![M, N]).M) : dsAt0 R (r • x) = r • dsAt0 R x :=
  DirectSum.smul_apply (M := fun t : Fin 2 ↦ (![M, N] t).M) r x 0

lemma dsAt1_smul {A : DifferentialGradedAlgebra.{0, 0} R} {M N : DifferentialGradedModule.{0, 0, 0} A}
    (r : R) (x : (directSumObj ![M, N]).M) : dsAt1 R (r • x) = r • dsAt1 R x :=
  DirectSum.smul_apply (M := fun t : Fin 2 ↦ (![M, N] t).M) r x 1

lemma dsAt0_op_smul {A : DifferentialGradedAlgebra.{0, 0} R} {M N : DifferentialGradedModule.{0, 0, 0} A}
    (a : A.A) (x : (directSumObj ![M, N]).M) :
    letI := (directSumObj ![M, N]).rmodule
    letI := M.rmodule
    dsAt0 R (MulOpposite.op a • x) = MulOpposite.op a • dsAt0 R x :=
  DirectSum.smul_apply (M := fun t : Fin 2 ↦ (![M, N] t).M) (MulOpposite.op a) x 0

lemma dsAt1_op_smul {A : DifferentialGradedAlgebra.{0, 0} R} {M N : DifferentialGradedModule.{0, 0, 0} A}
    (a : A.A) (x : (directSumObj ![M, N]).M) :
    letI := (directSumObj ![M, N]).rmodule
    letI := N.rmodule
    dsAt1 R (MulOpposite.op a • x) = MulOpposite.op a • dsAt1 R x :=
  DirectSum.smul_apply (M := fun t : Fin 2 ↦ (![M, N] t).M) (MulOpposite.op a) x 1

lemma dsAt0_d {A : DifferentialGradedAlgebra.{0, 0} R} {M N : DifferentialGradedModule.{0, 0, 0} A}
    (x : (directSumObj ![M, N]).M) : dsAt0 R ((directSumObj ![M, N]).d x) = M.d (dsAt0 R x) := by
  have hd : (directSumObj ![M, N]).d x = dsMk2 R (M.d (dsAt0 R x)) (N.d (dsAt1 R x)) := by
    conv_lhs => rw [← dsMk2_eta R x]
    change directSumD ![M, N]
      (DirectSum.of (fun t : Fin 2 ↦ (![M, N] t).M) 0 (dsAt0 R x) +
       DirectSum.of (fun t : Fin 2 ↦ (![M, N] t).M) 1 (dsAt1 R x)) = _
    rw [map_add, directSumD_of, directSumD_of]; rfl
  rw [hd, dsAt0_dsMk2]

lemma dsAt1_d {A : DifferentialGradedAlgebra.{0, 0} R} {M N : DifferentialGradedModule.{0, 0, 0} A}
    (x : (directSumObj ![M, N]).M) : dsAt1 R ((directSumObj ![M, N]).d x) = N.d (dsAt1 R x) := by
  have hd : (directSumObj ![M, N]).d x = dsMk2 R (M.d (dsAt0 R x)) (N.d (dsAt1 R x)) := by
    conv_lhs => rw [← dsMk2_eta R x]
    change directSumD ![M, N]
      (DirectSum.of (fun t : Fin 2 ↦ (![M, N] t).M) 0 (dsAt0 R x) +
       DirectSum.of (fun t : Fin 2 ↦ (![M, N] t).M) 1 (dsAt1 R x)) = _
    rw [map_add, directSumD_of, directSumD_of]; rfl
  rw [hd, dsAt1_dsMk2]

lemma dsAt0_neg {A : DifferentialGradedAlgebra.{0, 0} R} {M N : DifferentialGradedModule.{0, 0, 0} A}
    (x : (directSumObj ![M, N]).M) : dsAt0 R (-x) = -(dsAt0 R x) :=
  eq_neg_of_add_eq_zero_left (by rw [← dsAt0_add R (-x) x, neg_add_cancel]; rfl)

lemma dsAt1_neg {A : DifferentialGradedAlgebra.{0, 0} R} {M N : DifferentialGradedModule.{0, 0, 0} A}
    (x : (directSumObj ![M, N]).M) : dsAt1 R (-x) = -(dsAt1 R x) :=
  eq_neg_of_add_eq_zero_left (by rw [← dsAt1_add R (-x) x, neg_add_cancel]; rfl)

lemma mem_grading_dsMk2 {A : DifferentialGradedAlgebra.{0, 0} R} {M N : DifferentialGradedModule.{0, 0, 0} A}
    {n : ℤ} {a : M.M} {b : N.M} (ha : a ∈ M.grading n) (hb : b ∈ N.grading n) :
    dsMk2 R a b ∈ (directSumObj ![M, N]).grading n := by
  intro s; match s with
  | ⟨0, _⟩ => change dsAt0 R (dsMk2 R a b) ∈ M.grading n; rw [dsAt0_dsMk2]; exact ha
  | ⟨1, _⟩ => change dsAt1 R (dsMk2 R a b) ∈ N.grading n; rw [dsAt1_dsMk2]; exact hb

/-- The composition `π_τ ∘ i_τ = 0`. -/
lemma kroneckerTauProj_comp_tauMap (x : (directSumObj ![kroneckerX R, kroneckerX0 R]).M) :
    (kroneckerTauProj R).toFun ((kroneckerTauMap R).toFun x) = 0 := by
  let W := kroneckerDGA R
  have hcomp : kroneckerTauMap R ≫ kroneckerTauProj R = 0 := by
    apply DifferentialGradedModule.Hom.ext
    have hcomp2 : ∀ s : Fin 2,
        directSumInj ![kroneckerX R, kroneckerX0 R] s ≫ (kroneckerTauMap R ≫ kroneckerTauProj R) = 0 := by
      intro s
      rw [← Category.assoc, kroneckerTauMap, directSumInj_comp_directSumDesc]
      fin_cases s
      · apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro a
        obtain ⟨r, hr⟩ := (kronecker_env_basis_elem R a.1).2.2 a.2
        change (kroneckerTauProj R).toFun
          ((directSumInj ![kroneckerP00 R, kroneckerP11 R] 0).toFun ((kroneckerI1 R).toFun a) -
           (directSumInj ![kroneckerP00 R, kroneckerP11 R] 1).toFun ((kroneckerI2 R).toFun a)) = 0
        rw [map_sub]
        have h0 : (kroneckerTauProj R).toFun
            ((directSumInj ![kroneckerP00 R, kroneckerP11 R] 0).toFun ((kroneckerI1 R).toFun a)) =
            ⟨kroneckerEnvMul R ((kroneckerI1 R).toFun a).1⟩ :=
          directSumDescLinear_of ![kroneckerP00 R, kroneckerP11 R] _ 0 _
        have h1 : (kroneckerTauProj R).toFun
            ((directSumInj ![kroneckerP00 R, kroneckerP11 R] 1).toFun ((kroneckerI2 R).toFun a)) =
            ⟨kroneckerEnvMul R ((kroneckerI2 R).toFun a).1⟩ :=
          directSumDescLinear_of ![kroneckerP00 R, kroneckerP11 R] _ 1 _
        rw [h0, h1]
        apply KroneckerDiagCarrier.ext
        change kroneckerEnvMul R (_ * a.1) - kroneckerEnvMul R (_ * a.1) = 0
        rw [hr, mul_smul_comm, mul_smul_comm, map_smul, map_smul,
          kronecker_enveloping_mul, kronecker_enveloping_mul,
          kroneckerEnvMul_tmul, kroneckerEnvMul_tmul]
        have hll : (KroneckerCarrier.e0 R * KroneckerCarrier.e0 R) *
            (KroneckerCarrier.ell R * KroneckerCarrier.e1 R) =
            (KroneckerCarrier.e0 R * KroneckerCarrier.ell R) *
            (KroneckerCarrier.e1 R * KroneckerCarrier.e1 R) := by
          ext <;> simp [KroneckerCarrier.e0, KroneckerCarrier.e1, KroneckerCarrier.ell]
        rw [hll, sub_self]
      · apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro a
        obtain ⟨r, hr⟩ := (kronecker_env_basis_elem R a.1).2.2 a.2
        change (kroneckerTauProj R).toFun
          ((directSumInj ![kroneckerP00 R, kroneckerP11 R] 0).toFun ((kroneckerJ1 R).toFun a) -
           (directSumInj ![kroneckerP00 R, kroneckerP11 R] 1).toFun ((kroneckerJ2 R).toFun a)) = 0
        rw [map_sub]
        have h0 : (kroneckerTauProj R).toFun
            ((directSumInj ![kroneckerP00 R, kroneckerP11 R] 0).toFun ((kroneckerJ1 R).toFun a)) =
            ⟨kroneckerEnvMul R ((kroneckerJ1 R).toFun a).1⟩ :=
          directSumDescLinear_of ![kroneckerP00 R, kroneckerP11 R] _ 0 _
        have h1 : (kroneckerTauProj R).toFun
            ((directSumInj ![kroneckerP00 R, kroneckerP11 R] 1).toFun ((kroneckerJ2 R).toFun a)) =
            ⟨kroneckerEnvMul R ((kroneckerJ2 R).toFun a).1⟩ :=
          directSumDescLinear_of ![kroneckerP00 R, kroneckerP11 R] _ 1 _
        rw [h0, h1]
        apply KroneckerDiagCarrier.ext
        change kroneckerEnvMul R (_ * a.1) - kroneckerEnvMul R (_ * a.1) = 0
        rw [hr, mul_smul_comm, mul_smul_comm, map_smul, map_smul,
          kronecker_enveloping_mul, kronecker_enveloping_mul,
          kroneckerEnvMul_tmul, kroneckerEnvMul_tmul]
        have hzz : (KroneckerCarrier.e0 R * KroneckerCarrier.e0 R) *
            (KroneckerCarrier.z R * KroneckerCarrier.e1 R) =
            (KroneckerCarrier.e0 R * KroneckerCarrier.z R) *
            (KroneckerCarrier.e1 R * KroneckerCarrier.e1 R) := by
          ext <;> simp [KroneckerCarrier.e0, KroneckerCarrier.e1, KroneckerCarrier.z]
        rw [hzz, sub_self]
    apply LinearMap.ext; intro y
    let y' : ⨁ s : Fin 2, (![kroneckerX R, kroneckerX0 R] s).M := y
    change (kroneckerTauProj R).toFun ((kroneckerTauMap R).toFun y') = 0
    rw [ds2_eq y', map_add, map_add]
    have h0 : (kroneckerTauProj R).toFun ((kroneckerTauMap R).toFun
        (DirectSum.of (fun s : Fin 2 ↦ (![kroneckerX R, kroneckerX0 R] s).M) 0 (y' 0))) = 0 :=
      congrArg (fun f : kroneckerX R ⟶ kroneckerDiag R ↦ f.toFun (y' 0)) (hcomp2 0)
    have h1 : (kroneckerTauProj R).toFun ((kroneckerTauMap R).toFun
        (DirectSum.of (fun s : Fin 2 ↦ (![kroneckerX R, kroneckerX0 R] s).M) 1 (y' 1))) = 0 :=
      congrArg (fun f : kroneckerX0 R ⟶ kroneckerDiag R ↦ f.toFun (y' 1)) (hcomp2 1)
    rw [h0, h1, add_zero]
  exact congrArg (fun f : _ ⟶ kroneckerDiag R ↦ f.toFun x) hcomp

/-- Exactness of `0 → X ⊕ X₀ →[i_τ] P₀₀ ⊕ P₁₁ →[π_τ] Δ_W → 0` yields a quasi-isomorphism
`cone(i_τ) ⟶ Δ_W`. -/
theorem kroneckerTau_quasiIso :
    QuasiIso ((forgetToCochainComplex (kroneckerDGA R).envelopingFD.toDGA).map
      (coneToCoker (kroneckerTauMap R) (kroneckerTauProj R) (kroneckerTauProj_comp_tauMap R))) := by
  let W := kroneckerDGA R
  have hds_d : ∀ {F : Fin 2 → DifferentialGradedModule.{0, 0, 0} W.envelopingFD.toDGA}
      (hF : ∀ s x, (F s).d x = 0) (y : (directSumObj F).M), (directSumObj F).d y = 0 := by
    intro F hF y
    let y' : ⨁ t : Fin 2, (F t).M := y
    change directSumD F y' = 0
    rw [ds2_eq y', map_add, directSumD_of, directSumD_of, hF 0, hF 1, map_zero, map_zero, add_zero]
  have hd_vp : ∀ (v : Fin W.envelopingFD.numVertices) (a : (W.envelopingFD.vertexProj v).M),
      (W.envelopingFD.vertexProj v).d a = 0 := fun v a ↦ Subtype.ext (kronecker_enveloping_d_zero R a.1)
  have hd_X : ∀ a : (kroneckerX R).M, (kroneckerX R).d a = 0 := fun a ↦ Subtype.ext (by
    change (2 : ℤ).negOnePow • W.envelopingFD.toDGA.d a.1 = 0
    rw [kronecker_enveloping_d_zero, smul_zero])
  have htau0 : ∀ (a : (kroneckerX R).M),
      (kroneckerTauMap R).toFun ((directSumInj ![kroneckerX R, kroneckerX0 R] 0).toFun a) =
        dsMk2 R ((kroneckerI1 R).toFun a) (-((kroneckerI2 R).toFun a)) := fun a ↦ by
    have h1 : directSumInj ![kroneckerX R, kroneckerX0 R] 0 ≫ kroneckerTauMap R =
        kroneckerI1 R ≫ directSumInj ![kroneckerP00 R, kroneckerP11 R] 0 -
        kroneckerI2 R ≫ directSumInj ![kroneckerP00 R, kroneckerP11 R] 1 :=
      directSumInj_comp_directSumDesc ![kroneckerX R, kroneckerX0 R] _ 0
    rw [sub_eq_add_neg] at h1
    have h2 := congrArg (fun f : kroneckerX R ⟶ directSumObj ![kroneckerP00 R, kroneckerP11 R] ↦ f.toFun a) h1
    change (kroneckerTauMap R).toFun ((directSumInj ![kroneckerX R, kroneckerX0 R] 0).toFun a) =
      DirectSum.of (fun s : Fin 2 ↦ (![kroneckerP00 R, kroneckerP11 R] s).M) 0 ((kroneckerI1 R).toFun a) +
      -(DirectSum.of (fun s : Fin 2 ↦ (![kroneckerP00 R, kroneckerP11 R] s).M) 1 ((kroneckerI2 R).toFun a)) at h2
    exact h2.trans (congrArg (_ + ·)
      (map_neg (DirectSum.of (fun s : Fin 2 ↦ (![kroneckerP00 R, kroneckerP11 R] s).M) 1) _).symm)
  have htau1 : ∀ (b : (kroneckerX0 R).M),
      (kroneckerTauMap R).toFun ((directSumInj ![kroneckerX R, kroneckerX0 R] 1).toFun b) =
        dsMk2 R ((kroneckerJ1 R).toFun b) (-((kroneckerJ2 R).toFun b)) := fun b ↦ by
    have h1 : directSumInj ![kroneckerX R, kroneckerX0 R] 1 ≫ kroneckerTauMap R =
        kroneckerJ1 R ≫ directSumInj ![kroneckerP00 R, kroneckerP11 R] 0 -
        kroneckerJ2 R ≫ directSumInj ![kroneckerP00 R, kroneckerP11 R] 1 :=
      directSumInj_comp_directSumDesc ![kroneckerX R, kroneckerX0 R] _ 1
    rw [sub_eq_add_neg] at h1
    have h2 := congrArg (fun f : kroneckerX0 R ⟶ directSumObj ![kroneckerP00 R, kroneckerP11 R] ↦ f.toFun b) h1
    change (kroneckerTauMap R).toFun ((directSumInj ![kroneckerX R, kroneckerX0 R] 1).toFun b) =
      DirectSum.of (fun s : Fin 2 ↦ (![kroneckerP00 R, kroneckerP11 R] s).M) 0 ((kroneckerJ1 R).toFun b) +
      -(DirectSum.of (fun s : Fin 2 ↦ (![kroneckerP00 R, kroneckerP11 R] s).M) 1 ((kroneckerJ2 R).toFun b)) at h2
    exact h2.trans (congrArg (_ + ·)
      (map_neg (DirectSum.of (fun s : Fin 2 ↦ (![kroneckerP00 R, kroneckerP11 R] s).M) 1) _).symm)
  have htau_val : ∀ (x : (directSumObj ![kroneckerX R, kroneckerX0 R]).M),
      (kroneckerTauMap R).toFun x =
        dsMk2 R ((kroneckerI1 R).toFun (dsAt0 R x)) (-((kroneckerI2 R).toFun (dsAt0 R x))) +
        dsMk2 R ((kroneckerJ1 R).toFun (dsAt1 R x)) (-((kroneckerJ2 R).toFun (dsAt1 R x))) := fun x ↦ by
    conv_lhs => rw [← dsMk2_eta R x]
    change (kroneckerTauMap R).toFun
      ((directSumInj ![kroneckerX R, kroneckerX0 R] 0).toFun (dsAt0 R x) +
       (directSumInj ![kroneckerX R, kroneckerX0 R] 1).toFun (dsAt1 R x)) = _
    rw [map_add]
    exact congrArg₂ (· + ·) (htau0 (dsAt0 R x)) (htau1 (dsAt1 R x))
  have hcomp0 : ∀ (x : (directSumObj ![kroneckerX R, kroneckerX0 R]).M),
      dsAt R ((kroneckerTauMap R).toFun x) 0 =
        (kroneckerI1 R).toFun (dsAt R x 0) + (kroneckerJ1 R).toFun (dsAt R x 1) := by
    intro x
    change dsAt0 R ((kroneckerTauMap R).toFun x) = _
    rw [htau_val x, dsAt0_add, dsAt0_dsMk2, dsAt0_dsMk2]; rfl
  have hcomp1 : ∀ (x : (directSumObj ![kroneckerX R, kroneckerX0 R]).M),
      dsAt R ((kroneckerTauMap R).toFun x) 1 =
        -((kroneckerI2 R).toFun (dsAt R x 0)) - (kroneckerJ2 R).toFun (dsAt R x 1) := by
    intro x
    change dsAt1 R ((kroneckerTauMap R).toFun x) = _
    rw [htau_val x, dsAt1_add, dsAt1_dsMk2, dsAt1_dsMk2, sub_eq_add_neg]; rfl
  refine quasiIso_coneToCoker_of_d_zero (kroneckerTauMap R) (kroneckerTauProj R)
    (hds_d fun s ↦ by fin_cases s; exact hd_X; exact hd_vp _)
    (hds_d fun s ↦ by fin_cases s <;> exact hd_vp _)
    (fun _ ↦ rfl) ?_ ?_ (kroneckerTauProj_comp_tauMap R) ?_
  · -- Injectivity of `kroneckerTauMap`
    intro x y hxy
    have hdiff : (kroneckerTauMap R).toFun (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    suffices h0 : x - y = 0 from sub_eq_zero.mp h0
    let d : (directSumObj ![kroneckerX R, kroneckerX0 R]).M := x - y
    change d = 0
    have hz0 : dsAt R ((kroneckerTauMap R).toFun d) 0 = 0 := by
      change dsAt R ((kroneckerTauMap R).toFun (x - y)) 0 = 0
      rw [hdiff]; rfl
    rw [hcomp0 d] at hz0
    obtain ⟨rl, hrl⟩ := (kronecker_env_basis_elem R (dsAt R d 0).1).2.2 (dsAt R d 0).2
    obtain ⟨rz, hrz⟩ := (kronecker_env_basis_elem R (dsAt R d 1).1).2.2 (dsAt R d 1).2
    have hval : kroneckerEnvMul R (((kroneckerI1 R).toFun (dsAt R d 0) +
        (kroneckerJ1 R).toFun (dsAt R d 1)).1) = 0 := by rw [hz0]; exact map_zero _
    change kroneckerEnvMul R (_ * (dsAt R d 0).1 + _ * (dsAt R d 1).1) = 0 at hval
    rw [map_add, hrl, hrz, mul_smul_comm, mul_smul_comm, map_smul, map_smul,
      kronecker_enveloping_mul, kronecker_enveloping_mul,
      kroneckerEnvMul_tmul, kroneckerEnvMul_tmul] at hval
    have hrl0 : rl = 0 := by
      have hv := congrArg KroneckerCarrier.cl hval
      simpa [KroneckerCarrier.e0, KroneckerCarrier.e1, KroneckerCarrier.ell, KroneckerCarrier.z] using hv
    have hrz0 : rz = 0 := by
      have hv := congrArg KroneckerCarrier.cz hval
      simpa [KroneckerCarrier.e0, KroneckerCarrier.e1, KroneckerCarrier.ell, KroneckerCarrier.z] using hv
    apply DirectSum.ext; intro s; match s with
    | ⟨0, _⟩ => apply Subtype.ext; change (dsAt R d 0).1 = 0; rw [hrl, hrl0, zero_smul]
    | ⟨1, _⟩ => apply Subtype.ext; change (dsAt R d 1).1 = 0; rw [hrz, hrz0, zero_smul]
  · -- Surjectivity of `kroneckerTauProj`
    intro w
    let a0 : (kroneckerP00 R).M :=
      ⟨w.val.c0 • envTmul R (KroneckerCarrier.e0 R) (KroneckerCarrier.e0 R) +
       w.val.cz • envTmul R (KroneckerCarrier.e0 R) (KroneckerCarrier.z R) +
       w.val.cl • envTmul R (KroneckerCarrier.e0 R) (KroneckerCarrier.ell R), by
        change W.envelopingFD.idem (kroneckerV00 R) * _ = _
        rw [kronecker_env_idem_00, mul_add, mul_add,
          mul_smul_comm, mul_smul_comm, mul_smul_comm,
          kronecker_enveloping_mul, kronecker_enveloping_mul, kronecker_enveloping_mul]
        have h1 : KroneckerCarrier.e0 R * KroneckerCarrier.e0 R = KroneckerCarrier.e0 R := by
          ext <;> simp [KroneckerCarrier.e0]
        have h2 : KroneckerCarrier.e0 R * KroneckerCarrier.z R = KroneckerCarrier.z R := by
          ext <;> simp [KroneckerCarrier.e0, KroneckerCarrier.z]
        have h3 : KroneckerCarrier.e0 R * KroneckerCarrier.ell R = KroneckerCarrier.ell R := by
          ext <;> simp [KroneckerCarrier.e0, KroneckerCarrier.ell]
        rw [h1, h2, h3]⟩
    let a1 : (kroneckerP11 R).M :=
      ⟨w.val.c1 • envTmul R (KroneckerCarrier.e1 R) (KroneckerCarrier.e1 R), by
        change W.envelopingFD.idem (kroneckerV11 R) * _ = _
        rw [kronecker_env_idem_11, mul_smul_comm, kronecker_enveloping_mul]
        have h1 : KroneckerCarrier.e1 R * KroneckerCarrier.e1 R = KroneckerCarrier.e1 R := by
          ext <;> simp [KroneckerCarrier.e1]
        rw [h1]⟩
    refine ⟨DirectSum.of (fun s : Fin 2 ↦ (![kroneckerP00 R, kroneckerP11 R] s).M) 0 a0 +
      DirectSum.of (fun s : Fin 2 ↦ (![kroneckerP00 R, kroneckerP11 R] s).M) 1 a1, ?_⟩
    rw [map_add]
    have h0 : (kroneckerTauProj R).toFun (DirectSum.of _ 0 a0) = ⟨kroneckerEnvMul R a0.1⟩ :=
      directSumDescLinear_of ![kroneckerP00 R, kroneckerP11 R] _ 0 a0
    have h1 : (kroneckerTauProj R).toFun (DirectSum.of _ 1 a1) = ⟨kroneckerEnvMul R a1.1⟩ :=
      directSumDescLinear_of ![kroneckerP00 R, kroneckerP11 R] _ 1 a1
    rw [h0, h1]
    apply KroneckerDiagCarrier.ext
    change (kroneckerEnvMul R a0.1 + kroneckerEnvMul R a1.1) = w.val
    simp only [a0, a1, map_add, map_smul, kroneckerEnvMul_tmul]
    ext <;> simp [KroneckerCarrier.e0, KroneckerCarrier.e1, KroneckerCarrier.z, KroneckerCarrier.ell]
  · -- Exactness (`ker π_τ ⊆ im i_τ`)
    intro y hy
    let y' : ⨁ s : Fin 2, (![kroneckerP00 R, kroneckerP11 R] s).M := y
    obtain ⟨c0, cz, cl, hy0⟩ := (kronecker_env_basis_elem R (y' 0).1).1 (y' 0).2
    obtain ⟨d1, dz, dl, hy1⟩ := (kronecker_env_basis_elem R (y' 1).1).2.1 (y' 1).2
    have hy' : (kroneckerTauProj R).toFun y' = 0 := hy
    rw [ds2_eq y', map_add] at hy'
    have h0 : (kroneckerTauProj R).toFun (DirectSum.of _ 0 (y' 0)) = ⟨kroneckerEnvMul R (y' 0).1⟩ :=
      directSumDescLinear_of ![kroneckerP00 R, kroneckerP11 R] _ 0 (y' 0)
    have h1 : (kroneckerTauProj R).toFun (DirectSum.of _ 1 (y' 1)) = ⟨kroneckerEnvMul R (y' 1).1⟩ :=
      directSumDescLinear_of ![kroneckerP00 R, kroneckerP11 R] _ 1 (y' 1)
    rw [h0, h1] at hy'
    have hmul0 : kroneckerEnvMul R (y' 0).1 + kroneckerEnvMul R (y' 1).1 = 0 :=
      congrArg KroneckerDiagCarrier.val hy'
    rw [hy0, hy1] at hmul0
    simp only [map_add, map_smul, kroneckerEnvMul_tmul] at hmul0
    have hc0 : c0 = 0 := by
      simpa [KroneckerCarrier.e0, KroneckerCarrier.e1, KroneckerCarrier.z, KroneckerCarrier.ell] using
        congrArg KroneckerCarrier.c0 hmul0
    have hd1 : d1 = 0 := by
      simpa [KroneckerCarrier.e0, KroneckerCarrier.e1, KroneckerCarrier.z, KroneckerCarrier.ell] using
        congrArg KroneckerCarrier.c1 hmul0
    have hdz : dz = -cz := eq_neg_of_add_eq_zero_right (by
      simpa [KroneckerCarrier.e0, KroneckerCarrier.e1, KroneckerCarrier.z, KroneckerCarrier.ell] using
        congrArg KroneckerCarrier.cz hmul0)
    have hdl : dl = -cl := eq_neg_of_add_eq_zero_right (by
      simpa [KroneckerCarrier.e0, KroneckerCarrier.e1, KroneckerCarrier.z, KroneckerCarrier.ell] using
        congrArg KroneckerCarrier.cl hmul0)
    let mkX (r : R) : (kroneckerX0 R).M :=
      ⟨r • envTmul R (KroneckerCarrier.e0 R) (KroneckerCarrier.e1 R), by
        change W.envelopingFD.idem (kroneckerV01 R) * _ = _
        rw [kronecker_env_idem_01, mul_smul_comm, kronecker_enveloping_mul]
        have h1 : KroneckerCarrier.e0 R * KroneckerCarrier.e0 R = KroneckerCarrier.e0 R := by
          ext <;> simp [KroneckerCarrier.e0]
        have h2 : KroneckerCarrier.e1 R * KroneckerCarrier.e1 R = KroneckerCarrier.e1 R := by
          ext <;> simp [KroneckerCarrier.e1]
        rw [h1, h2]⟩
    let x : (directSumObj ![kroneckerX R, kroneckerX0 R]).M :=
      DirectSum.of (fun s : Fin 2 ↦ (![kroneckerX R, kroneckerX0 R] s).M) 0 (mkX cl) +
      DirectSum.of (fun s : Fin 2 ↦ (![kroneckerX R, kroneckerX0 R] s).M) 1 (mkX cz)
    refine ⟨x, ?_⟩
    have hx0 : dsAt R x 0 = mkX cl := ds2_of_0 (α := fun s : Fin 2 ↦ (![kroneckerX R, kroneckerX0 R] s).M) _ _
    have hx1 : dsAt R x 1 = mkX cz := ds2_of_1 (α := fun s : Fin 2 ↦ (![kroneckerX R, kroneckerX0 R] s).M) _ _
    apply DirectSum.ext; intro s; match s with
    | ⟨0, _⟩ =>
      change dsAt R ((kroneckerTauMap R).toFun x) 0 = y' 0
      rw [hcomp0 x, hx0, hx1]
      apply Subtype.ext
      rw [hy0, hc0, zero_smul, zero_add]
      change (_ * (mkX cl).1 + _ * (mkX cz).1) = _
      simp only [mkX, mul_smul_comm, kronecker_enveloping_mul]
      have h1 : KroneckerCarrier.e0 R * KroneckerCarrier.e0 R = KroneckerCarrier.e0 R := by
        ext <;> simp [KroneckerCarrier.e0]
      have h2 : KroneckerCarrier.ell R * KroneckerCarrier.e1 R = KroneckerCarrier.ell R := by
        ext <;> simp [KroneckerCarrier.ell, KroneckerCarrier.e1]
      have h3 : KroneckerCarrier.z R * KroneckerCarrier.e1 R = KroneckerCarrier.z R := by
        ext <;> simp [KroneckerCarrier.z, KroneckerCarrier.e1]
      rw [h1, h2, h3, add_comm]
    | ⟨1, _⟩ =>
      change dsAt R ((kroneckerTauMap R).toFun x) 1 = y' 1
      rw [hcomp1 x, hx0, hx1]
      apply Subtype.ext
      rw [hy1, hd1, hdz, hdl, zero_smul, zero_add]
      change (-(_ * (mkX cl).1) - _ * (mkX cz).1) = _
      simp only [mkX, mul_smul_comm, kronecker_enveloping_mul, neg_smul]
      have h1 : KroneckerCarrier.e0 R * KroneckerCarrier.ell R = KroneckerCarrier.ell R := by
        ext <;> simp [KroneckerCarrier.e0, KroneckerCarrier.ell]
      have h2 : KroneckerCarrier.e0 R * KroneckerCarrier.z R = KroneckerCarrier.z R := by
        ext <;> simp [KroneckerCarrier.e0, KroneckerCarrier.z]
      have h3 : KroneckerCarrier.e1 R * KroneckerCarrier.e1 R = KroneckerCarrier.e1 R := by
        ext <;> simp [KroneckerCarrier.e1]
      rw [h1, h2, h3, sub_eq_add_neg, add_comm]

/-- Explicit DG module isomorphism `cone(i_σ) ≅ C₁ ⊕ C₂`. -/
noncomputable def kroneckerSigmaConeIso :
    coneModule (kroneckerSigmaMap R) ≅ directSumObj ![kroneckerC1 R, kroneckerC2 R] := by
  let We := (kroneckerDGA R).envelopingFD.toDGA
  letI := (coneModule (kroneckerSigmaMap R)).rmodule
  letI := (directSumObj ![kroneckerC1 R, kroneckerC2 R]).rmodule
  letI := (kroneckerC1 R).rmodule
  letI := (kroneckerC2 R).rmodule
  let fwdFun : (coneModule (kroneckerSigmaMap R)).M →ₗ[R]
      (directSumObj ![kroneckerC1 R, kroneckerC2 R]).M :=
    { toFun := fun z ↦
        let c := (DifferentialGradedModule.cone (kroneckerSigmaMap R)).coordinates z
        dsMk2 R
          ((DifferentialGradedModule.cone (kroneckerI1 R)).coordinates.symm (dsAt0 R c.1, dsAt0 R c.2))
          ((DifferentialGradedModule.cone (kroneckerI2 R)).coordinates.symm (dsAt1 R c.1, dsAt1 R c.2))
      map_add' := fun z₁ z₂ ↦ by
        apply ds2_ext R
        · rw [dsAt0_add, dsAt0_dsMk2, dsAt0_dsMk2, dsAt0_dsMk2]
          apply (DifferentialGradedModule.cone (kroneckerI1 R)).coordinates.injective
          simp only [map_add, LinearEquiv.apply_symm_apply]
          apply Prod.ext <;> exact dsAt0_add R _ _
        · rw [dsAt1_add, dsAt1_dsMk2, dsAt1_dsMk2, dsAt1_dsMk2]
          apply (DifferentialGradedModule.cone (kroneckerI2 R)).coordinates.injective
          simp only [map_add, LinearEquiv.apply_symm_apply]
          apply Prod.ext <;> exact dsAt1_add R _ _
      map_smul' := fun r z ↦ by
        apply ds2_ext R
        · change dsAt0 R (dsMk2 R _ _) = dsAt0 R (r • dsMk2 R _ _)
          rw [dsAt0_smul, dsAt0_dsMk2, dsAt0_dsMk2]
          apply (DifferentialGradedModule.cone (kroneckerI1 R)).coordinates.injective
          simp only [map_smul, LinearEquiv.apply_symm_apply]
          apply Prod.ext <;> exact dsAt0_smul R _ _
        · change dsAt1 R (dsMk2 R _ _) = dsAt1 R (r • dsMk2 R _ _)
          rw [dsAt1_smul, dsAt1_dsMk2, dsAt1_dsMk2]
          apply (DifferentialGradedModule.cone (kroneckerI2 R)).coordinates.injective
          simp only [map_smul, LinearEquiv.apply_symm_apply]
          apply Prod.ext <;> exact dsAt1_smul R _ _ }
  let bwdFun : (directSumObj ![kroneckerC1 R, kroneckerC2 R]).M →ₗ[R]
      (coneModule (kroneckerSigmaMap R)).M :=
    { toFun := fun w ↦
        let c1 := (DifferentialGradedModule.cone (kroneckerI1 R)).coordinates (dsAt0 R w)
        let c2 := (DifferentialGradedModule.cone (kroneckerI2 R)).coordinates (dsAt1 R w)
        (DifferentialGradedModule.cone (kroneckerSigmaMap R)).coordinates.symm
          (dsMk2 R c1.1 c2.1, dsMk2 R c1.2 c2.2)
      map_add' := fun w₁ w₂ ↦ by
        apply (DifferentialGradedModule.cone (kroneckerSigmaMap R)).coordinates.injective
        simp only [map_add, LinearEquiv.apply_symm_apply]
        apply Prod.ext
        · change dsMk2 R _ _ = dsMk2 R _ _ + dsMk2 R _ _
          apply ds2_ext R
          · rw [dsAt0_add, dsAt0_add, dsAt0_dsMk2, dsAt0_dsMk2, dsAt0_dsMk2, map_add]; rfl
          · rw [dsAt1_add, dsAt1_add, dsAt1_dsMk2, dsAt1_dsMk2, dsAt1_dsMk2, map_add]; rfl
        · change dsMk2 R _ _ = dsMk2 R _ _ + dsMk2 R _ _
          apply ds2_ext R
          · rw [dsAt0_add, dsAt0_add, dsAt0_dsMk2, dsAt0_dsMk2, dsAt0_dsMk2, map_add]; rfl
          · rw [dsAt1_add, dsAt1_add, dsAt1_dsMk2, dsAt1_dsMk2, dsAt1_dsMk2, map_add]; rfl
      map_smul' := fun r w ↦ by
        apply (DifferentialGradedModule.cone (kroneckerSigmaMap R)).coordinates.injective
        simp only [map_smul, LinearEquiv.apply_symm_apply, RingHom.id_apply]
        apply Prod.ext
        · change dsMk2 R _ _ = r • dsMk2 R _ _
          apply ds2_ext R
          · rw [dsAt0_smul, dsAt0_smul, dsAt0_dsMk2, dsAt0_dsMk2, map_smul]; rfl
          · rw [dsAt1_smul, dsAt1_smul, dsAt1_dsMk2, dsAt1_dsMk2, map_smul]; rfl
        · change dsMk2 R _ _ = r • dsMk2 R _ _
          apply ds2_ext R
          · rw [dsAt0_smul, dsAt0_smul, dsAt0_dsMk2, dsAt0_dsMk2, map_smul]; rfl
          · rw [dsAt1_smul, dsAt1_smul, dsAt1_dsMk2, dsAt1_dsMk2, map_smul]; rfl }
  have hsig_val : ∀ x : (directSumObj ![kroneckerX R, kroneckerX R]).M,
      (kroneckerSigmaMap R).toFun x =
        dsMk2 R ((kroneckerI1 R).toFun (dsAt0 R x)) ((kroneckerI2 R).toFun (dsAt1 R x)) := fun x ↦ by
    have h0 := congrArg (fun f : kroneckerX R ⟶ directSumObj ![kroneckerP00 R, kroneckerP11 R] ↦
        f.toFun (dsAt0 R x))
      (directSumInj_comp_directSumDesc ![kroneckerX R, kroneckerX R]
        (fun s ↦ match s with
          | 0 => kroneckerI1 R ≫ directSumInj ![kroneckerP00 R, kroneckerP11 R] 0
          | 1 => kroneckerI2 R ≫ directSumInj ![kroneckerP00 R, kroneckerP11 R] 1) 0)
    have h1 := congrArg (fun f : kroneckerX R ⟶ directSumObj ![kroneckerP00 R, kroneckerP11 R] ↦
        f.toFun (dsAt1 R x))
      (directSumInj_comp_directSumDesc ![kroneckerX R, kroneckerX R]
        (fun s ↦ match s with
          | 0 => kroneckerI1 R ≫ directSumInj ![kroneckerP00 R, kroneckerP11 R] 0
          | 1 => kroneckerI2 R ≫ directSumInj ![kroneckerP00 R, kroneckerP11 R] 1) 1)
    conv_lhs => rw [← dsMk2_eta R x]
    change (kroneckerSigmaMap R).toFun
      (DirectSum.of (fun s : Fin 2 ↦ (![kroneckerX R, kroneckerX R] s).M) 0 (dsAt0 R x) +
       DirectSum.of (fun s : Fin 2 ↦ (![kroneckerX R, kroneckerX R] s).M) 1 (dsAt1 R x)) = _
    rw [map_add]
    exact congrArg₂ (· + ·) h0 h1
  have hsig0 : ∀ x, dsAt0 R ((kroneckerSigmaMap R).toFun x) = (kroneckerI1 R).toFun (dsAt0 R x) :=
    fun x ↦ by rw [hsig_val, dsAt0_dsMk2]
  have hsig1 : ∀ x, dsAt1 R ((kroneckerSigmaMap R).toFun x) = (kroneckerI2 R).toFun (dsAt1 R x) :=
    fun x ↦ by rw [hsig_val, dsAt1_dsMk2]
  have hfwd_d : ∀ z, fwdFun ((coneModule (kroneckerSigmaMap R)).d z) =
      (directSumObj ![kroneckerC1 R, kroneckerC2 R]).d (fwdFun z) := by
    intro z
    let hy : (directSumObj ![kroneckerP00 R, kroneckerP11 R]).M :=
      ((DifferentialGradedModule.cone (kroneckerSigmaMap R)).coordinates z).1
    let hx : (directSumObj ![kroneckerX R, kroneckerX R]).M :=
      ((DifferentialGradedModule.cone (kroneckerSigmaMap R)).coordinates z).2
    apply ds2_ext R
    · rw [dsAt0_d]
      change dsAt0 R (dsMk2 R _ _) = (kroneckerC1 R).d (dsAt0 R (dsMk2 R _ _))
      rw [dsAt0_dsMk2, dsAt0_dsMk2]
      apply (DifferentialGradedModule.cone (kroneckerI1 R)).coordinates.injective
      rw [LinearEquiv.apply_symm_apply]
      apply Prod.ext
      · change dsAt0 R ((directSumObj ![kroneckerP00 R, kroneckerP11 R]).d hy + (kroneckerSigmaMap R).toFun hx) =
          (kroneckerP00 R).d (dsAt0 R hy) + (kroneckerI1 R).toFun (dsAt0 R hx)
        rw [dsAt0_add, dsAt0_d, hsig0]
      · change dsAt0 R (-((directSumObj ![kroneckerX R, kroneckerX R]).d hx)) =
          -((kroneckerX R).d (dsAt0 R hx))
        rw [dsAt0_neg, dsAt0_d]
    · rw [dsAt1_d]
      change dsAt1 R (dsMk2 R _ _) = (kroneckerC2 R).d (dsAt1 R (dsMk2 R _ _))
      rw [dsAt1_dsMk2, dsAt1_dsMk2]
      apply (DifferentialGradedModule.cone (kroneckerI2 R)).coordinates.injective
      rw [LinearEquiv.apply_symm_apply]
      apply Prod.ext
      · change dsAt1 R ((directSumObj ![kroneckerP00 R, kroneckerP11 R]).d hy + (kroneckerSigmaMap R).toFun hx) =
          (kroneckerP11 R).d (dsAt1 R hy) + (kroneckerI2 R).toFun (dsAt1 R hx)
        rw [dsAt1_add, dsAt1_d, hsig1]
      · change dsAt1 R (-((directSumObj ![kroneckerX R, kroneckerX R]).d hx)) =
          -((kroneckerX R).d (dsAt1 R hx))
        rw [dsAt1_neg, dsAt1_d]
  let fwd : coneModule (kroneckerSigmaMap R) ⟶ directSumObj ![kroneckerC1 R, kroneckerC2 R] :=
    { toFun := fwdFun
      map_smul := fun z a ↦ by
        apply ds2_ext R
        · rw [dsAt0_op_smul]
          change dsAt0 R (dsMk2 R _ _) = MulOpposite.op a • dsAt0 R (dsMk2 R _ _)
          rw [dsAt0_dsMk2, dsAt0_dsMk2]
          apply (DifferentialGradedModule.cone (kroneckerI1 R)).coordinates.injective
          rw [LinearEquiv.apply_symm_apply]
          apply Prod.ext <;> exact dsAt0_op_smul R a _
        · rw [dsAt1_op_smul]
          change dsAt1 R (dsMk2 R _ _) = MulOpposite.op a • dsAt1 R (dsMk2 R _ _)
          rw [dsAt1_dsMk2, dsAt1_dsMk2]
          apply (DifferentialGradedModule.cone (kroneckerI2 R)).coordinates.injective
          rw [LinearEquiv.apply_symm_apply]
          apply Prod.ext <;> exact dsAt1_op_smul R a _
      map_grading := fun n z hz ↦ by
        have hzg := ((DifferentialGradedModule.cone (kroneckerSigmaMap R)).grading_iff n z).mp hz
        refine mem_grading_dsMk2 R ?_ ?_
        · rw [(DifferentialGradedModule.cone (kroneckerI1 R)).grading_iff, LinearEquiv.apply_symm_apply]
          exact ⟨hzg.1 0, hzg.2 0⟩
        · rw [(DifferentialGradedModule.cone (kroneckerI2 R)).grading_iff, LinearEquiv.apply_symm_apply]
          exact ⟨hzg.1 1, hzg.2 1⟩
      map_d := LinearMap.ext hfwd_d }
  have hleft : ∀ z, bwdFun (fwdFun z) = z := fun z ↦ by
    apply (DifferentialGradedModule.cone (kroneckerSigmaMap R)).coordinates.injective
    have h0 : dsAt0 R (fwdFun z) =
        (DifferentialGradedModule.cone (kroneckerI1 R)).coordinates.symm
          (dsAt0 R ((DifferentialGradedModule.cone (kroneckerSigmaMap R)).coordinates z).1,
           dsAt0 R ((DifferentialGradedModule.cone (kroneckerSigmaMap R)).coordinates z).2) :=
      dsAt0_dsMk2 R _ _
    have h1 : dsAt1 R (fwdFun z) =
        (DifferentialGradedModule.cone (kroneckerI2 R)).coordinates.symm
          (dsAt1 R ((DifferentialGradedModule.cone (kroneckerSigmaMap R)).coordinates z).1,
           dsAt1 R ((DifferentialGradedModule.cone (kroneckerSigmaMap R)).coordinates z).2) :=
      dsAt1_dsMk2 R _ _
    change (DifferentialGradedModule.cone (kroneckerSigmaMap R)).coordinates
      ((DifferentialGradedModule.cone (kroneckerSigmaMap R)).coordinates.symm _) = _
    rw [LinearEquiv.apply_symm_apply, h0, h1, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact Prod.ext (dsMk2_eta R _) (dsMk2_eta R _)
  have hright : ∀ w, fwdFun (bwdFun w) = w := fun w ↦ by
    have hbw : (DifferentialGradedModule.cone (kroneckerSigmaMap R)).coordinates (bwdFun w) =
        (dsMk2 R ((DifferentialGradedModule.cone (kroneckerI1 R)).coordinates (dsAt0 R w)).1
           ((DifferentialGradedModule.cone (kroneckerI2 R)).coordinates (dsAt1 R w)).1,
         dsMk2 R ((DifferentialGradedModule.cone (kroneckerI1 R)).coordinates (dsAt0 R w)).2
           ((DifferentialGradedModule.cone (kroneckerI2 R)).coordinates (dsAt1 R w)).2) :=
      LinearEquiv.apply_symm_apply _ _
    apply ds2_ext R
    · change dsAt0 R (dsMk2 R _ _) = dsAt0 R w
      rw [dsAt0_dsMk2, hbw]
      apply (DifferentialGradedModule.cone (kroneckerI1 R)).coordinates.injective
      rw [LinearEquiv.apply_symm_apply]
      exact Prod.ext (dsAt0_dsMk2 R _ _) (dsAt0_dsMk2 R _ _)
    · change dsAt1 R (dsMk2 R _ _) = dsAt1 R w
      rw [dsAt1_dsMk2, hbw]
      apply (DifferentialGradedModule.cone (kroneckerI2 R)).coordinates.injective
      rw [LinearEquiv.apply_symm_apply]
      exact Prod.ext (dsAt1_dsMk2 R _ _) (dsAt1_dsMk2 R _ _)
  let bwd : directSumObj ![kroneckerC1 R, kroneckerC2 R] ⟶ coneModule (kroneckerSigmaMap R) :=
    { toFun := bwdFun
      map_smul := fun w a ↦ by
        have h1 := fwd.map_smul (bwdFun w) a
        change fwdFun (MulOpposite.op a • bwdFun w) = MulOpposite.op a • fwdFun (bwdFun w) at h1
        rw [hright w] at h1
        have h2 := congrArg bwdFun h1
        rw [hleft] at h2
        exact h2.symm
      map_grading := fun n w hw ↦ by
        rw [(DifferentialGradedModule.cone (kroneckerSigmaMap R)).grading_iff]
        have hbw : (DifferentialGradedModule.cone (kroneckerSigmaMap R)).coordinates (bwdFun w) =
            (dsMk2 R ((DifferentialGradedModule.cone (kroneckerI1 R)).coordinates (dsAt0 R w)).1
               ((DifferentialGradedModule.cone (kroneckerI2 R)).coordinates (dsAt1 R w)).1,
             dsMk2 R ((DifferentialGradedModule.cone (kroneckerI1 R)).coordinates (dsAt0 R w)).2
               ((DifferentialGradedModule.cone (kroneckerI2 R)).coordinates (dsAt1 R w)).2) :=
          LinearEquiv.apply_symm_apply _ _
        rw [hbw]
        have h0 := ((DifferentialGradedModule.cone (kroneckerI1 R)).grading_iff n (dsAt0 R w)).mp (hw 0)
        have h1 := ((DifferentialGradedModule.cone (kroneckerI2 R)).grading_iff n (dsAt1 R w)).mp (hw 1)
        exact ⟨mem_grading_dsMk2 R h0.1 h1.1, mem_grading_dsMk2 R h0.2 h1.2⟩
      map_d := LinearMap.ext fun w ↦ by
        have h1 := hfwd_d (bwdFun w)
        rw [hright w] at h1
        have h2 := congrArg bwdFun h1
        rw [hleft] at h2
        exact h2.symm }
  exact
    { hom := fwd
      inv := bwd
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hleft)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hright) }

/-- Helper: `toDerivedCategory' A` sends a 2-component `directSumObj ![M, N]` to the biproduct. -/
private noncomputable def directSumBiprodIso {A : DifferentialGradedAlgebra.{0, 0} R}
    (M N : DifferentialGradedModule.{0, 0, 0} A) :
    (toDerivedCategory' A).obj (directSumObj ![M, N]) ≅
      (toDerivedCategory' A).obj M ⊞ (toDerivedCategory' A).obj N := by
  let QD := toDerivedCategory' A
  let f : Fin 2 → DifferentialGradedModule.{0, 0, 0} A := ![M, N]
  let p0 : directSumObj f ⟶ M := directSumDesc f fun s ↦ match s with | 0 => 𝟙 M | 1 => 0
  let p1 : directSumObj f ⟶ N := directSumDesc f fun s ↦ match s with | 0 => 0 | 1 => 𝟙 N
  let i0 : M ⟶ directSumObj f := directSumInj f 0
  let i1 : N ⟶ directSumObj f := directSumInj f 1
  have h00 : i0 ≫ p0 = 𝟙 M := directSumInj_comp_directSumDesc f _ 0
  have h11 : i1 ≫ p1 = 𝟙 N := directSumInj_comp_directSumDesc f _ 1
  have h01 : i0 ≫ p1 = 0 := directSumInj_comp_directSumDesc f _ 0
  have h10 : i1 ≫ p0 = 0 := directSumInj_comp_directSumDesc f _ 1
  have hsum : p0 ≫ i0 + p1 ≫ i1 = 𝟙 (directSumObj f) := by
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
    have hp0 : p0.toFun x = dsAt0 R x := by
      have hstep : p0.toFun x = p0.toFun (i0.toFun (dsAt0 R x)) + p0.toFun (i1.toFun (dsAt1 R x)) := by
        conv_lhs => rw [← dsMk2_eta R x]
        exact map_add _ _ _
      have ha : p0.toFun (i0.toFun (dsAt0 R x)) = dsAt0 R x := congrArg (fun u : M ⟶ M ↦ u.toFun (dsAt0 R x)) h00
      have hb : p0.toFun (i1.toFun (dsAt1 R x)) = 0 := congrArg (fun u : N ⟶ M ↦ u.toFun (dsAt1 R x)) h10
      rw [hstep, ha, hb, add_zero]
    have hp1 : p1.toFun x = dsAt1 R x := by
      have hstep : p1.toFun x = p1.toFun (i0.toFun (dsAt0 R x)) + p1.toFun (i1.toFun (dsAt1 R x)) := by
        conv_lhs => rw [← dsMk2_eta R x]
        exact map_add _ _ _
      have ha : p1.toFun (i0.toFun (dsAt0 R x)) = 0 := congrArg (fun u : M ⟶ N ↦ u.toFun (dsAt0 R x)) h01
      have hb : p1.toFun (i1.toFun (dsAt1 R x)) = dsAt1 R x := congrArg (fun u : N ⟶ N ↦ u.toFun (dsAt1 R x)) h11
      rw [hstep, ha, hb, zero_add]
    change i0.toFun (p0.toFun x) + i1.toFun (p1.toFun x) = x
    rw [hp0, hp1]
    exact dsMk2_eta R x
  refine
    { hom := biprod.lift (QD.map p0) (QD.map p1)
      inv := biprod.desc (QD.map i0) (QD.map i1)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · rw [biprod.lift_desc, ← QD.map_comp, ← QD.map_comp, ← QD.map_add, hsum, QD.map_id]
  · apply biprod.hom_ext'
    · apply biprod.hom_ext
      · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, ← QD.map_comp, h00, QD.map_id,
          Category.comp_id, biprod.inl_fst]
      · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, ← QD.map_comp, h01, QD.map_zero,
          Category.comp_id, biprod.inl_snd]
    · apply biprod.hom_ext
      · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, ← QD.map_comp, h10, QD.map_zero,
          Category.comp_id, biprod.inr_fst]
      · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, ← QD.map_comp, h11, QD.map_id,
          Category.comp_id, biprod.inr_snd]

/-- Generic helper: `QD(M) ≅ (QD(shift M 2))⟦-2⟧` in `D(A)`. -/
private noncomputable def shiftTwoCancelIso {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) :
    (toDerivedCategory' A).obj M ≅
      ((toDerivedCategory' A).obj (DifferentialGradedModule.shift M 2))⟦(-2 : ℤ)⟧ :=
  let Q := (quasiIsomorphisms' A).Q
  let QD := toDerivedCategory' A
  (shiftFunctorZero (derivedCategory' A) ℤ).symm.app (QD.obj M) ≪≫
  (shiftFunctorAdd' (derivedCategory' A) (2 : ℤ) (-2 : ℤ) 0 (by omega)).app (QD.obj M) ≪≫
  (shiftFunctor (derivedCategory' A) (-2 : ℤ)).mapIso
    (((Q.commShiftIso (2 : ℤ)).symm.app ((toHomotopyCategory A).obj M)) ≪≫
      Q.mapIso (eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A) ℤ M 2)))

/-- Generic assembly of two distinguished mapping-cone triangles with prescribed biproduct endpoints. -/
private theorem twoArrow_enveloping_triangles_of_data {A : DifferentialGradedAlgebra.{0, 0} R}
    {X0 P00 P11 C1 C2 Diag : DifferentialGradedModule.{0, 0, 0} A}
    (fTau : directSumObj ![DifferentialGradedModule.shift X0 2, X0] ⟶ directSumObj ![P00, P11])
    (fSigma : directSumObj ![DifferentialGradedModule.shift X0 2, DifferentialGradedModule.shift X0 2] ⟶
      directSumObj ![P00, P11])
    (eSigma : coneModule fSigma ≅ directSumObj ![C1, C2])
    (qTau : coneModule fTau ⟶ Diag)
    (hqTau : QuasiIso ((forgetToCochainComplex A).map qTau)) :
    let QD := toDerivedCategory' A
    let X := DifferentialGradedModule.shift X0 2
    ∃ (τ σ : Triangle (derivedCategory' A)),
      τ ∈ distTriang (derivedCategory' A) ∧
      σ ∈ distTriang (derivedCategory' A) ∧
      Nonempty (τ.obj₁ ≅ QD.obj X ⊞ (QD.obj X)⟦(-2 : ℤ)⟧) ∧
      Nonempty (σ.obj₁ ≅ QD.obj X ⊞ QD.obj X) ∧
      Nonempty (τ.obj₂ ≅ σ.obj₂) ∧
      Nonempty (σ.obj₃ ≅ QD.obj C1 ⊞ QD.obj C2) ∧
      Nonempty (τ.obj₃ ≅ QD.obj Diag) := by
  let Q := (quasiIsomorphisms' A).Q
  let QD := toDerivedCategory' A
  let τ := Q.mapTriangle.obj (mappingConeTriangle fTau)
  let σ := Q.mapTriangle.obj (mappingConeTriangle fSigma)
  have hτ : τ ∈ distTriang (derivedCategory' A) :=
    Q.map_distinguished _ (mappingConeTriangle_mem_distTriang fTau)
  have hσ : σ ∈ distTriang (derivedCategory' A) :=
    Q.map_distinguished _ (mappingConeTriangle_mem_distTriang fSigma)
  have hq : IsIso (QD.map qTau) :=
    (isIso_q_map_toHomotopyCategory_map_iff A qTau).mpr hqTau
  exact ⟨τ, σ, hτ, hσ,
    ⟨directSumBiprodIso R _ _ ≪≫ biprod.mapIso (Iso.refl _) (shiftTwoCancelIso R X0)⟩,
    ⟨directSumBiprodIso R _ _⟩,
    ⟨Iso.refl _⟩,
    ⟨QD.mapIso eSigma ≪≫ directSumBiprodIso R C1 C2⟩,
    ⟨@asIso _ _ _ _ (QD.map qTau) hq⟩⟩

/-- Summary package of the two distinguished triangles `τ` and `σ` in `D((W_R)ᵉ)` ready for
`exists_compact_stabilized`. -/
theorem kronecker_enveloping_triangles :
    let We := (kroneckerDGA R).envelopingFD.toDGA
    let QD := toDerivedCategory' We
    ∃ (τ σ : Triangle (derivedCategory' We)),
      τ ∈ distTriang (derivedCategory' We) ∧
      σ ∈ distTriang (derivedCategory' We) ∧
      Nonempty (τ.obj₁ ≅ QD.obj (kroneckerX R) ⊞ (QD.obj (kroneckerX R))⟦(-2 : ℤ)⟧) ∧
      Nonempty (σ.obj₁ ≅ QD.obj (kroneckerX R) ⊞ QD.obj (kroneckerX R)) ∧
      Nonempty (τ.obj₂ ≅ σ.obj₂) ∧
      Nonempty (σ.obj₃ ≅ QD.obj (kroneckerC1 R) ⊞ QD.obj (kroneckerC2 R)) ∧
      Nonempty (τ.obj₃ ≅ QD.obj (kroneckerDiag R)) :=
  twoArrow_enveloping_triangles_of_data R (kroneckerTauMap R) (kroneckerSigmaMap R)
    (kroneckerSigmaConeIso R)
    (coneToCoker (kroneckerTauMap R) (kroneckerTauProj R) (kroneckerTauProj_comp_tauMap R))
    (kroneckerTau_quasiIso R)

end KroneckerEnveloping

end IntegralARC.Lift
