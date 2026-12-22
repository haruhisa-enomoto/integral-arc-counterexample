module

public import IntegralARC.Line.LineAlgCogenerators
public import StacksFrontier.Algebra.DifferentialGraded.Module.CanonicalDeltaFunctorStacksSign
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleRepresents

/-!
# Truncation at Degree 0 and Base Case of the Finite-Line Comparison

For a nonpositive differential graded algebra `T` (`T^{> 0} = 0`) over a commutative ring `R`,
this file constructs the canonical truncation submodule `truncLeZeroSub Z ⊆ Z` (`Z^{< 0} ⊕ d(Z^{-1})`)
and its quotient `truncGeZero Z := Z / truncLeZeroSub Z`, and proves:

1. `isZero_toDerivedCategory'_of_exactAtDeg`: element-level acyclicity implies `IsZero` in `D(T)`.
2. `hom_derivedCategory_eq_zero_of_nonpositive_of_cohomology_pos` (**Corollary A**):
   if `Y` is supported in `≤ 0` and `H^{≤ 0}(W) = 0`, then `Hom_{D(T)}(Y, W) = 0`.
3. `toDerivedCategory'_map_bijective_of_degreeZero` (**Corollary B**):
   if `Y` is supported in `≤ 0` and `S` is supported in degree `0`, then
   `(toDerivedCategory' T).map : (Y ⟶ S) → Hom_{D(T)}(Y, S)` is bijective.
4. `toDGFunctor_map_bijective_of_layerZero`:
   for `Γ := LineAlg T d` and any `Γ`-module `S` supported in layer `0` (`e_0 S = S`),
   `toDGFunctor.map : (X ⟶ S) → (toDG X ⟶ toDG S)` is bijective.
5. `toDG_regular_iso_regularModule` and `hom_derivedCategory_regular_layerZero_pos_eq_zero`:
   `toDG Γ ≅ regularModule T` in `D(T)`, and `Hom_{D(T)}(toDG Γ, (toDG S)[n + 1]) = 0` for all
   `n : ℕ` and all `S` supported in layer `0`.
-/

@[expose] public section

namespace IntegralARC.Line

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated CategoryTheory.Pretriangulated
open DifferentialGradedModule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

universe u

section Truncation

variable {R : Type u} [CommRing R] {T : DifferentialGradedAlgebra.{u, u} R}

private lemma eq_zero_of_sub_eq_bot {M : Type u} [AddCommGroup M] [Module R M]
    {p : Submodule R M} (hp : p = ⊥) {x : M} (hx : x ∈ p) : x = 0 := by
  rw [hp] at hx
  exact hx

/-- Element-level exactness of a DG `T`-module `X` at cohomological degree `n`:
every degree-`n` cocycle is the differential of a degree-`(n - 1)` element. -/
def ExactAtDeg (X : DifferentialGradedModule.{u, u, u} T) (n : ℤ) : Prop :=
  ∀ x : X.M, x ∈ X.grading n → X.d x = 0 → ∃ y ∈ X.grading (n - 1), X.d y = x

/-- `ExactAtDeg X n` is equivalent to `X.toCochainComplex.ExactAt n`. -/
lemma exactAtDeg_iff_exactAt (X : DifferentialGradedModule.{u, u, u} T) (n : ℤ) :
    ExactAtDeg X n ↔ X.toCochainComplex.ExactAt n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, m + 1 = n := ⟨n - 1, by omega⟩
  have hp : (ComplexShape.up ℤ).prev (m + 1) = m :=
    (ComplexShape.up ℤ).prev_eq' (by simp : (ComplexShape.up ℤ).Rel m (m + 1))
  have hn : (ComplexShape.up ℤ).next (m + 1) = (m + 1) + 1 :=
    (ComplexShape.up ℤ).next_eq' (by simp : (ComplexShape.up ℤ).Rel (m + 1) ((m + 1) + 1))
  rw [HomologicalComplex.exactAt_iff' X.toCochainComplex m (m + 1) ((m + 1) + 1) hp hn,
    ShortComplex.moduleCat_exact_iff]
  have hm_sub : m + 1 - 1 = m := by omega
  constructor
  · intro h x hx
    have hdx : X.d x.1 = 0 := by
      have h' : (X.toCochainComplex.d (m + 1) ((m + 1) + 1)) x = 0 := hx
      rw [toCochainComplex_d] at h'
      exact congrArg Subtype.val h'
    obtain ⟨y, hy, hdy⟩ := h x.1 x.2 hdx
    rw [hm_sub] at hy
    refine ⟨⟨y, hy⟩, ?_⟩
    change (X.toCochainComplex.d m (m + 1)) ⟨y, hy⟩ = x
    rw [toCochainComplex_d]
    exact Subtype.ext hdy
  · intro h x hx hdx
    have hker : (X.toCochainComplex.d (m + 1) ((m + 1) + 1)) ⟨x, hx⟩ = 0 := by
      rw [toCochainComplex_d]
      exact Subtype.ext hdx
    obtain ⟨y, hy⟩ := h ⟨x, hx⟩ hker
    change (X.toCochainComplex.d m (m + 1)) y = ⟨x, hx⟩ at hy
    rw [toCochainComplex_d] at hy
    refine ⟨y.1, ?_, congrArg Subtype.val hy⟩
    rw [hm_sub]
    exact y.2

/-- Element-level acyclicity at every degree implies `IsZero` in `derivedCategory' T`. -/
lemma isZero_toDerivedCategory'_of_exactAtDeg (X : DifferentialGradedModule.{u, u, u} T)
    (h : ∀ n : ℤ, ExactAtDeg X n) :
    IsZero ((toDerivedCategory' T).obj X) := by
  have hacyc : acyclic' T ((toHomotopyCategory T).obj X) := by
    change X.toCochainComplex.Acyclic
    rw [HomologicalComplex.acyclic_iff]
    intro n
    exact (exactAtDeg_iff_exactAt X n).mp (h n)
  rw [← localization_kernel_eq_acyclic' T] at hacyc
  exact hacyc

/-- If `s : W ⟶ Z` is a quasi-isomorphism of DG `T`-modules, then exactness at degree `n`
transfers between `W` and `Z`. -/
lemma exactAtDeg_iff_of_quasiIso {W Z : DifferentialGradedModule.{u, u, u} T}
    (s : W ⟶ Z) (hs : QuasiIso ((forgetToCochainComplex T).map s)) (n : ℤ) :
    ExactAtDeg W n ↔ ExactAtDeg Z n := by
  rw [exactAtDeg_iff_exactAt, exactAtDeg_iff_exactAt]
  have : QuasiIso s.toCochainMap := hs
  exact exactAt_iff_of_quasiIsoAt s.toCochainMap n

/-- If `S` is supported in degree `0` (`S.grading n = ⊥` for `n ≠ 0`) and `s : S ⟶ Z` is a
quasi-isomorphism of DG `T`-modules, then `s` induces a bijection from `S.grading 0` to
`H⁰(Z) = ker(d : Z⁰ → Z¹) / im(d : Z⁻¹ → Z⁰)`. -/
lemma quasiIso_degreeZero_data {S Z : DifferentialGradedModule.{u, u, u} T}
    (hS : ∀ n : ℤ, n ≠ 0 → S.grading n = ⊥)
    (s : S ⟶ Z) (hs : QuasiIso ((forgetToCochainComplex T).map s)) :
    (∀ x : S.M, x ∈ S.grading 0 → ∀ u : Z.M, u ∈ Z.grading (-1) → s.toFun x = Z.d u → x = 0) ∧
    (∀ z : Z.M, z ∈ Z.grading 0 → Z.d z = 0 →
      ∃ x : S.M, x ∈ S.grading 0 ∧ ∃ u : Z.M, u ∈ Z.grading (-1) ∧ z = s.toFun x + Z.d u) := by
  have : QuasiIso s.toCochainMap := hs
  have : QuasiIsoAt s.toCochainMap 0 := inferInstance
  have hiso : IsIso (HomologicalComplex.homologyMap s.toCochainMap 0) :=
    (quasiIsoAt_iff_isIso_homologyMap s.toCochainMap 0).mp inferInstance
  let scS := S.toCochainComplex.sc' (-1) 0 1
  let scZ := Z.toCochainComplex.sc' (-1) 0 1
  let φ : scS ⟶ scZ :=
    (HomologicalComplex.shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℤ) (-1) 0 1).map
      s.toCochainMap
  have hiso' : IsIso (ShortComplex.homologyMap φ) := by
    have hprev : (ComplexShape.up ℤ).prev 0 = -1 :=
      (ComplexShape.up ℤ).prev_eq' (by simp : (ComplexShape.up ℤ).Rel (-1) 0)
    have hnext : (ComplexShape.up ℤ).next 0 = 1 :=
      (ComplexShape.up ℤ).next_eq' (by simp : (ComplexShape.up ℤ).Rel 0 1)
    let eS0 := S.toCochainComplex.isoSc' (-1) 0 1 hprev hnext
    let eZ0 := Z.toCochainComplex.isoSc' (-1) 0 1 hprev hnext
    have hcomm : eS0.hom ≫ φ =
        (HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).map
          s.toCochainMap ≫ eZ0.hom := by
      ext <;> simp [eS0, eZ0, φ, HomologicalComplex.isoSc']
    have hH : ShortComplex.homologyMap φ =
        ShortComplex.homologyMap eS0.inv ≫
          ShortComplex.homologyMap
            ((HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).map
              s.toCochainMap) ≫
          ShortComplex.homologyMap eZ0.hom := by
      rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp, ← hcomm,
        Iso.inv_hom_id_assoc]
    rw [hH]
    have : IsIso (ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).map
          s.toCochainMap)) := hiso
    infer_instance
  let eS := scS.moduleCatHomologyIso
  let eZ := scZ.moduleCatHomologyIso
  let hMap : scS.moduleCatLeftHomologyData.H ⟶ scZ.moduleCatLeftHomologyData.H :=
    eS.inv ≫ ShortComplex.homologyMap φ ≫ eZ.hom
  have : IsIso hMap := inferInstance
  have hbij : Function.Bijective hMap :=
    ⟨(ModuleCat.mono_iff_injective hMap).mp inferInstance,
      (ModuleCat.epi_iff_surjective hMap).mp inferInstance⟩
  have hcomm : scS.moduleCatLeftHomologyData.π ≫ hMap =
      scS.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫
        scZ.moduleCatCyclesIso.hom ≫ scZ.moduleCatLeftHomologyData.π := by
    simp only [hMap, eS, eZ, Category.assoc]
    rw [← ShortComplex.moduleCatCyclesIso_inv_π_assoc,
      ShortComplex.homologyπ_naturality_assoc,
      ShortComplex.π_moduleCatCyclesIso_hom]
  have hmap_mk : ∀ (x : S.grading 0) (hx : x ∈ LinearMap.ker scS.g.hom),
      hMap (Submodule.Quotient.mk ⟨x, hx⟩) =
        Submodule.Quotient.mk ⟨⟨s.toFun x.1, s.map_grading 0 x.1 x.2⟩, by
          change scZ.g ⟨s.toFun x.1, s.map_grading 0 x.1 x.2⟩ = 0
          have hsq := congrArg (fun ψ : scS.X₂ ⟶ scZ.X₃ ↦ ψ x) φ.comm₂₃
          change scZ.g (φ.τ₂ x) = φ.τ₃ (scS.g x) at hsq
          have hgx : scS.g x = 0 := hx
          rw [hgx, map_zero] at hsq
          exact hsq⟩ := by
    intro x hx
    have h1 := congrArg (fun ψ : scS.moduleCatLeftHomologyData.K ⟶ scZ.moduleCatLeftHomologyData.H ↦
      ψ ⟨x, hx⟩) hcomm
    change hMap (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ((scS.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫
        scZ.moduleCatCyclesIso.hom) ⟨x, hx⟩) at h1
    rw [h1]
    congr 1
    apply Subtype.ext
    have hi := congrArg (fun ψ : scS.moduleCatLeftHomologyData.K ⟶ scZ.X₂ ↦ ψ ⟨x, hx⟩) (by
      rw [Category.assoc, Category.assoc, ShortComplex.moduleCatCyclesIso_hom_i,
        ShortComplex.cyclesMap_i, ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc] :
        (scS.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫
          scZ.moduleCatCyclesIso.hom) ≫ scZ.moduleCatLeftHomologyData.i =
        scS.moduleCatLeftHomologyData.i ≫ φ.τ₂)
    exact hi
  have hS_g_zero : ∀ x : S.grading 0, scS.g x = 0 := fun x ↦
    Subtype.ext (eq_zero_of_sub_eq_bot (hS 1 (by omega)) (scS.g x).2)
  have hS_f_zero : ∀ y : scS.X₁, scS.f y = 0 := fun y ↦ by
    have hy0 : (y : S.grading (-1)) = 0 :=
      Subtype.ext (eq_zero_of_sub_eq_bot (hS (-1) (by omega)) y.2)
    change scS.f (y : S.grading (-1)) = 0
    rw [hy0, map_zero]
  have hZ_f : ∀ u : Z.grading (-1), (scZ.f u).val = Z.d u.1 := fun u ↦ by
    change (Z.toCochainComplex.d (-1) ((-1 : ℤ) + 1) u).val = Z.d u.1
    rw [toCochainComplex_d]; rfl
  have hZ_g : ∀ z : Z.grading 0, (scZ.g z).val = Z.d z.1 := fun z ↦ by
    change (Z.toCochainComplex.d 0 ((0 : ℤ) + 1) z).val = Z.d z.1
    rw [toCochainComplex_d]; rfl
  constructor
  · intro x hx u hu hsu
    have hmk0 : hMap (Submodule.Quotient.mk ⟨⟨x, hx⟩, hS_g_zero ⟨x, hx⟩⟩) = 0 := by
      rw [hmap_mk ⟨x, hx⟩ (hS_g_zero ⟨x, hx⟩)]
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨⟨u, hu⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      change (scZ.f ⟨u, hu⟩).val = s.toFun x
      rw [hZ_f ⟨u, hu⟩, hsu]
    have hmk0' : (Submodule.Quotient.mk ⟨⟨x, hx⟩, hS_g_zero ⟨x, hx⟩⟩ :
        scS.moduleCatLeftHomologyData.H) = 0 := hbij.1 (by rw [hmk0, map_zero])
    rw [Submodule.Quotient.mk_eq_zero] at hmk0'
    obtain ⟨y, hy⟩ := hmk0'
    have hy0 : scS.f y = 0 := hS_f_zero y
    have hval := congrArg (fun a : LinearMap.ker scS.g.hom ↦ a.1.1) hy
    change (scS.f y).val = x at hval
    rw [hy0] at hval
    exact hval.symm
  · intro z hz hdz
    have hzker : ⟨z, hz⟩ ∈ LinearMap.ker scZ.g.hom := by
      change scZ.g ⟨z, hz⟩ = 0
      apply Subtype.ext
      rw [hZ_g ⟨z, hz⟩, hdz]; rfl
    obtain ⟨c, hc⟩ := hbij.2 (Submodule.Quotient.mk ⟨⟨z, hz⟩, hzker⟩)
    obtain ⟨⟨⟨x, hx⟩, hxker⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [hmap_mk ⟨x, hx⟩ hxker] at hc
    have hdiff : (Submodule.Quotient.mk
        (⟨⟨z, hz⟩, hzker⟩ - ⟨⟨s.toFun x, s.map_grading 0 x hx⟩, by
          change scZ.g ⟨s.toFun x, s.map_grading 0 x hx⟩ = 0
          apply Subtype.ext
          rw [hZ_g]
          have hd := LinearMap.congr_fun s.map_d x
          dsimp only [LinearMap.comp_apply] at hd
          rw [← hd]
          have hdx : S.d x = 0 :=
            eq_zero_of_sub_eq_bot (hS 1 (by omega)) (by simpa using S.d_mem 0 x hx)
          rw [hdx, map_zero]; rfl⟩) : scZ.moduleCatLeftHomologyData.H) = 0 := by
      rw [Submodule.Quotient.mk_sub, sub_eq_zero]
      exact hc.symm
    rw [Submodule.Quotient.mk_eq_zero] at hdiff
    obtain ⟨u, hu⟩ := hdiff
    refine ⟨x, hx, u.1, u.2, ?_⟩
    have hval := congrArg (fun a : LinearMap.ker scZ.g.hom ↦ a.1.1) hu
    change (scZ.f u).val = z - s.toFun x at hval
    rw [hZ_f u] at hval
    exact eq_add_of_sub_eq' hval.symm

/-- Nonpositivity of a differential graded algebra `T`: `T.grading n = ⊥` for all `n > 0`. -/
def IsNonpositiveDGA (T : DifferentialGradedAlgebra.{u, u} R) : Prop :=
  ∀ n : ℤ, 0 < n → T.grading n = ⊥

lemma isNonpositiveDGA_of_isSupportedIn {d : ℕ} [IsSupportedIn T d] :
    IsNonpositiveDGA T := fun n hn ↦
  IsSupportedIn.grading_eq_bot (d := d) n (Or.inr hn)

/-- The degree-`n` piece of the `≤ 0` truncation submodule `truncLeZeroSub Z`:
degree `n < 0` is `Z^n`, degree `0` is `d(Z^{-1})`, degree `n > 0` is `⊥`. -/
def truncLeZeroGrading (Z : DifferentialGradedModule.{u, u, u} T) (n : ℤ) : Submodule R Z.M :=
  if n < 0 then Z.grading n
  else if n = 0 then (Z.grading (-1)).map Z.d
  else ⊥

lemma truncLeZeroGrading_le (Z : DifferentialGradedModule.{u, u, u} T) (n : ℤ) :
    truncLeZeroGrading Z n ≤ Z.grading n := by
  unfold truncLeZeroGrading
  split_ifs with h1 h2
  · exact le_refl _
  · subst h2
    rintro _ ⟨u, hu, rfl⟩
    have h := Z.d_mem (-1) u hu
    simpa using h
  · exact bot_le

lemma truncLeZeroGrading_d_mem (Z : DifferentialGradedModule.{u, u, u} T) (n : ℤ)
    (x : Z.M) (hx : x ∈ truncLeZeroGrading Z n) :
    Z.d x ∈ truncLeZeroGrading Z (n + 1) := by
  unfold truncLeZeroGrading at hx ⊢
  split_ifs at hx with h1 h2
  · by_cases h1' : n + 1 < 0
    · rw [if_pos h1']
      exact Z.d_mem n x hx
    · have hn : n = -1 := by omega
      subst hn
      rw [if_neg (by omega), if_pos (by omega)]
      exact ⟨x, hx, rfl⟩
  · subst h2
    rcases hx with ⟨u, _, rfl⟩
    have hdd : Z.d (Z.d u) = 0 := LinearMap.congr_fun Z.d_comp_d u
    rw [hdd]
    exact Submodule.zero_mem _
  · rw [Submodule.mem_bot] at hx
    subst hx
    rw [map_zero]
    exact Submodule.zero_mem _

lemma truncLeZeroGrading_smul_mem (hT : IsNonpositiveDGA T)
    (Z : DifferentialGradedModule.{u, u, u} T)
    (n m : ℤ) (x : Z.M) (a : T.A)
    (hx : x ∈ truncLeZeroGrading Z n) (ha : a ∈ T.grading m) :
    MulOpposite.op a • x ∈ truncLeZeroGrading Z (n + m) := by
  by_cases hmpos : 0 < m
  · have ha0 : a = 0 := eq_zero_of_sub_eq_bot (hT m hmpos) ha
    subst ha0
    simp
  · unfold truncLeZeroGrading at hx ⊢
    split_ifs at hx with h1 h2
    · rw [if_pos (by omega)]
      exact Z.smul_mem n m x a hx ha
    · subst h2
      rcases hx with ⟨u, hu, rfl⟩
      by_cases hm0 : m = 0
      · subst hm0
        rw [if_neg (by omega), if_pos (by omega)]
        have hda0 : T.d a = 0 :=
          eq_zero_of_sub_eq_bot (hT 1 (by omega)) (by simpa using T.d_mem 0 a ha)
        have hleib := Z.leibniz (-1) 0 u a hu ha
        rw [hda0, MulOpposite.op_zero, zero_smul, smul_zero, add_zero] at hleib
        refine ⟨MulOpposite.op a • u, ?_, hleib⟩
        simpa using Z.smul_mem (-1) 0 u a hu ha
      · rw [if_pos (by omega)]
        have hdu : Z.d u ∈ Z.grading 0 := by simpa using Z.d_mem (-1) u hu
        exact Z.smul_mem 0 m (Z.d u) a hdu ha
    · rw [Submodule.mem_bot] at hx
      subst hx
      rw [smul_zero]
      exact Submodule.zero_mem _

/-- The underlying `T.Aᵐᵒᵖ`-submodule `⨆ n, truncLeZeroGrading Z n ⊆ Z.M`. -/
def truncLeZeroCarrier (hT : IsNonpositiveDGA T) (Z : DifferentialGradedModule.{u, u, u} T) :
    Submodule (MulOpposite T.A) Z.M where
  carrier := (⨆ n : ℤ, truncLeZeroGrading Z n : Submodule R Z.M)
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  smul_mem' a x hx := by
    induction a using MulOpposite.rec' with
    | h a =>
      induction a using DirectSum.Decomposition.inductionOn T.grading with
      | zero => simp
      | add a₁ a₂ h₁ h₂ =>
        rw [MulOpposite.op_add, add_smul]
        exact Submodule.add_mem _ h₁ h₂
      | @homogeneous m y =>
        induction hx using Submodule.iSup_induction' with
        | mem n z hz =>
          exact Submodule.mem_iSup_of_mem (n + m) (truncLeZeroGrading_smul_mem hT Z n m z y.1 hz y.2)
        | zero => simp
        | add z₁ z₂ _ _ hz₁ hz₂ =>
          rw [smul_add]
          exact Submodule.add_mem _ hz₁ hz₂

/-- The `R`-submodule version `⨆ n, truncLeZeroGrading Z n ⊆ Z.M`. -/
abbrev truncLeZeroSubR (hT : IsNonpositiveDGA T) (Z : DifferentialGradedModule.{u, u, u} T) :
    Submodule R Z.M :=
  (truncLeZeroCarrier hT Z).restrictScalars R

lemma mem_truncLeZeroSubR_iff (hT : IsNonpositiveDGA T)
    (Z : DifferentialGradedModule.{u, u, u} T) (x : Z.M) :
    x ∈ truncLeZeroSubR hT Z ↔
      ∀ n : ℤ, (DirectSum.decompose Z.grading x n : Z.M) ∈ truncLeZeroGrading Z n := by
  classical
  constructor
  · intro hx
    have hx' : x ∈ (⨆ n : ℤ, truncLeZeroGrading Z n : Submodule R Z.M) := hx
    clear hx
    induction hx' using Submodule.iSup_induction' with
    | mem m z hz =>
      intro n
      have hzm : z ∈ Z.grading m := truncLeZeroGrading_le Z m hz
      rw [DirectSum.decompose_of_mem Z.grading hzm]
      by_cases hmn : m = n
      · subst hmn; simpa using hz
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn)]
        exact Submodule.zero_mem _
    | zero => intro n; simp
    | add z₁ z₂ _ _ h₁ h₂ =>
      intro n
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
      exact Submodule.add_mem _ (h₁ n) (h₂ n)
  · intro hx
    rw [← DirectSum.sum_support_decompose Z.grading x]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    exact Submodule.mem_iSup_of_mem n (hx n)

lemma truncLeZeroSubR_homogeneous (hT : IsNonpositiveDGA T)
    (Z : DifferentialGradedModule.{u, u, u} T) :
    ∀ (i : ℤ) (m : Z.M), m ∈ truncLeZeroSubR hT Z →
      (DirectSum.decompose Z.grading m i : Z.M) ∈ truncLeZeroSubR hT Z := by
  intro i m hm
  exact Submodule.mem_iSup_of_mem i ((mem_truncLeZeroSubR_iff hT Z m).mp hm i)

lemma truncLeZeroSubR_d_mem (hT : IsNonpositiveDGA T)
    (Z : DifferentialGradedModule.{u, u, u} T)
    {x : Z.M} (hx : x ∈ truncLeZeroSubR hT Z) : Z.d x ∈ truncLeZeroSubR hT Z := by
  have hx' : x ∈ (⨆ n : ℤ, truncLeZeroGrading Z n : Submodule R Z.M) := hx
  clear hx
  induction hx' using Submodule.iSup_induction' with
  | mem n z hz =>
    exact Submodule.mem_iSup_of_mem (n + 1) (truncLeZeroGrading_d_mem Z n z hz)
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ =>
    rw [map_add]
    exact Submodule.add_mem _ h₁ h₂

/-- The truncation DG `T`-submodule `truncLeZeroSub hT Z`. -/
noncomputable def truncLeZeroSub (hT : IsNonpositiveDGA T)
    (Z : DifferentialGradedModule.{u, u, u} T) :
    DifferentialGradedModule.{u, u, u} T where
  M := truncLeZeroSubR hT Z
  addCommGroup := inferInstance
  module := inferInstance
  rmodule := (truncLeZeroCarrier hT Z).module
  isScalarTower :=
    { smul_assoc := fun r a x ↦ Subtype.ext (smul_assoc r a x.1) }
  grading n := Submodule.inducedGrading Z.grading (truncLeZeroSubR hT Z) n
  decomposition := Submodule.inducedGrading.decomposition Z.grading (truncLeZeroSubR hT Z)
    (truncLeZeroSubR_homogeneous hT Z)
  d :=
    { toFun := fun x ↦ ⟨Z.d x.1, truncLeZeroSubR_d_mem hT Z x.2⟩
      map_add' := fun x y ↦ Subtype.ext (Z.d.map_add x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (Z.d.map_smul r x.1) }
  d_mem := fun n x hx ↦ Z.d_mem n x.1 hx
  d_comp_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun Z.d_comp_d x.1)
  smul_mem := fun n m x a hx ha ↦ Z.smul_mem n m x.1 a hx ha
  leibniz := fun n m x a hx ha ↦ Subtype.ext (Z.leibniz n m x.1 a hx ha)

/-- The quotient DG `T`-module `truncGeZero hT Z := Z / truncLeZeroSub hT Z`. -/
noncomputable def truncGeZero (hT : IsNonpositiveDGA T)
    (Z : DifferentialGradedModule.{u, u, u} T) :
    DifferentialGradedModule.{u, u, u} T where
  M := Z.M ⧸ truncLeZeroSubR hT Z
  addCommGroup := inferInstance
  module := inferInstance
  rmodule := Submodule.Quotient.module (truncLeZeroCarrier hT Z)
  isScalarTower := by
    letI : Module (MulOpposite T.A) (Z.M ⧸ truncLeZeroSubR hT Z) :=
      Submodule.Quotient.module (truncLeZeroCarrier hT Z)
    exact
      { smul_assoc := fun r a x ↦ by
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (truncLeZeroSubR hT Z) x
          change Submodule.Quotient.mk ((r • a) • z) = Submodule.Quotient.mk (r • (a • z))
          rw [smul_assoc] }
  grading n := Submodule.quotientGrading Z.grading (truncLeZeroSubR hT Z) n
  decomposition := Submodule.quotientGrading.decomposition Z.grading (truncLeZeroSubR hT Z)
    (truncLeZeroSubR_homogeneous hT Z)
  d := (truncLeZeroSubR hT Z).mapQ (truncLeZeroSubR hT Z) Z.d
    (fun x hx ↦ truncLeZeroSubR_d_mem hT Z hx)
  d_mem := fun n x hx ↦ by
    rcases hx with ⟨z, hz, rfl⟩
    exact ⟨Z.d z, Z.d_mem n z hz, rfl⟩
  d_comp_d := LinearMap.ext fun x ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (truncLeZeroSubR hT Z) x
    change Submodule.Quotient.mk (Z.d (Z.d z)) = 0
    have hdd : Z.d (Z.d z) = 0 := LinearMap.congr_fun Z.d_comp_d z
    rw [hdd, Submodule.Quotient.mk_zero]
  smul_mem := fun n m x a hx ha ↦ by
    rcases hx with ⟨z, hz, rfl⟩
    exact ⟨MulOpposite.op a • z, Z.smul_mem n m z a hz ha, rfl⟩
  leibniz := fun n m x a hx ha ↦ by
    rcases hx with ⟨z, hz, rfl⟩
    change Submodule.Quotient.mk (Z.d (MulOpposite.op a • z)) =
      Submodule.Quotient.mk (MulOpposite.op a • Z.d z + (n.negOnePow : ℤ) • (MulOpposite.op (T.d a) • z))
    rw [Z.leibniz n m z a hz ha]

/-- Inclusion `truncLeZeroSub hT Z ⟶ Z`. -/
noncomputable def truncIncl (hT : IsNonpositiveDGA T)
    (Z : DifferentialGradedModule.{u, u, u} T) :
    truncLeZeroSub hT Z ⟶ Z where
  toFun := (truncLeZeroSubR hT Z).subtype
  map_smul := fun _ _ ↦ rfl
  map_grading := fun _ _ hx ↦ hx
  map_d := LinearMap.ext fun _ ↦ rfl

/-- Quotient projection `Z ⟶ truncGeZero hT Z`. -/
noncomputable def truncProj (hT : IsNonpositiveDGA T)
    (Z : DifferentialGradedModule.{u, u, u} T) :
    Z ⟶ truncGeZero hT Z where
  toFun := (truncLeZeroSubR hT Z).mkQ
  map_smul := fun _ _ ↦ rfl
  map_grading := fun _ x hx ↦ ⟨x, hx, rfl⟩
  map_d := LinearMap.ext fun _ ↦ rfl

/-- The canonical short complex `0 → truncLeZeroSub Z → Z → truncGeZero Z → 0`. -/
noncomputable def truncShortComplex (hT : IsNonpositiveDGA T)
    (Z : DifferentialGradedModule.{u, u, u} T) :
    ShortComplex (DifferentialGradedModule.{u, u, u} T) where
  X₁ := truncLeZeroSub hT Z
  X₂ := Z
  X₃ := truncGeZero hT Z
  f := truncIncl hT Z
  g := truncProj hT Z
  zero := by
    apply DifferentialGradedModule.Hom.ext; ext x
    change Submodule.Quotient.mk x.1 = (0 : Z.M ⧸ truncLeZeroSubR hT Z)
    exact (Submodule.Quotient.mk_eq_zero (truncLeZeroSubR hT Z)).mpr x.2

/-- The truncation sequence `0 → truncLeZeroSub Z → Z → truncGeZero Z → 0` is short exact
in `DifferentialGradedModule T`. -/
lemma truncShortComplex_shortExact (hT : IsNonpositiveDGA T)
    (Z : DifferentialGradedModule.{u, u, u} T) :
    (truncShortComplex hT Z).ShortExact := by
  have hmono : Mono (truncShortComplex hT Z).f := by
    constructor
    intro W u v huv
    apply DifferentialGradedModule.Hom.ext; ext w
    apply Subtype.ext
    exact congrArg (fun φ : W ⟶ Z ↦ φ.toFun w) huv
  have hepi : Epi (truncShortComplex hT Z).g := by
    constructor
    intro W u v huv
    apply DifferentialGradedModule.Hom.ext; ext q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (truncLeZeroSubR hT Z) q
    exact congrArg (fun φ : Z ⟶ W ↦ φ.toFun z) huv
  have hcolim : IsColimit (CokernelCofork.ofπ (truncShortComplex hT Z).g (truncShortComplex hT Z).zero) := by
    refine CokernelCofork.IsColimit.ofπ _ _ (fun {W} ψ hψ ↦ ?_) (fun {W} ψ hψ ↦ ?_)
      (fun {W} ψ hψ u hu ↦ ?_)
    · have hkill : ∀ z ∈ truncLeZeroSubR hT Z, ψ.toFun z = 0 := fun z hz ↦
        congrArg (fun φ : truncLeZeroSub hT Z ⟶ W ↦ φ.toFun ⟨z, hz⟩) hψ
      let fLin : (truncGeZero hT Z).M →ₗ[R] W.M :=
        (truncLeZeroSubR hT Z).liftQ ψ.toFun (fun z hz ↦ hkill z hz)
      refine
        { toFun := fLin
          map_smul := fun q a ↦ by
            obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (truncLeZeroSubR hT Z) q
            exact ψ.map_smul z a
          map_grading := fun n q hq ↦ by
            rcases hq with ⟨z, hz, rfl⟩
            exact ψ.map_grading n z hz
          map_d := LinearMap.ext fun q ↦ by
            obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (truncLeZeroSubR hT Z) q
            exact LinearMap.congr_fun ψ.map_d z }
    · apply DifferentialGradedModule.Hom.ext; ext z; rfl
    · apply DifferentialGradedModule.Hom.ext; ext q
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (truncLeZeroSubR hT Z) q
      exact congrArg (fun φ : Z ⟶ W ↦ φ.toFun z) hu
  exact ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel (truncShortComplex hT Z) hcolim) hmono hepi

/-- If `H^{< 0}(Z) = 0`, then `truncLeZeroSub hT Z` is acyclic in every degree. -/
lemma truncLeZeroSub_exactAtDeg (hT : IsNonpositiveDGA T)
    (Z : DifferentialGradedModule.{u, u, u} T)
    (hZ : ∀ n : ℤ, n < 0 → ExactAtDeg Z n) (n : ℤ) :
    ExactAtDeg (truncLeZeroSub hT Z) n := by
  intro x hx hdx
  have hxm : x.1 ∈ truncLeZeroGrading Z n := by
    have hcomp := (mem_truncLeZeroSubR_iff hT Z x.1).mp x.2 n
    have hxn : x.1 ∈ Z.grading n := hx
    rwa [DirectSum.decompose_of_mem_same Z.grading hxn] at hcomp
  unfold truncLeZeroGrading at hxm
  split_ifs at hxm with h1 h2
  · obtain ⟨y, hy, hdy⟩ := hZ n h1 x.1 hxm (congrArg Subtype.val hdx)
    have hy_sub : y ∈ truncLeZeroSubR hT Z := by
      refine Submodule.mem_iSup_of_mem (n - 1) ?_
      unfold truncLeZeroGrading
      rw [if_pos (by omega)]
      exact hy
    exact ⟨⟨y, hy_sub⟩, hy, Subtype.ext hdy⟩
  · subst h2
    rcases hxm with ⟨u, hu, hdu⟩
    have hu_sub : u ∈ truncLeZeroSubR hT Z := by
      refine Submodule.mem_iSup_of_mem (-1) ?_
      unfold truncLeZeroGrading
      rw [if_pos (by omega)]
      exact hu
    exact ⟨⟨u, hu_sub⟩, hu, Subtype.ext hdu⟩
  · rw [Submodule.mem_bot] at hxm
    have hx0 : x = 0 := Subtype.ext hxm
    subst hx0
    exact ⟨0, Submodule.zero_mem _, map_zero _⟩

/-- If `H^{< 0}(Z) = 0`, then `(toDerivedCategory' T).map (truncProj hT Z)` is an isomorphism
in `derivedCategory' T`. -/
lemma isIso_toDerivedCategory'_truncProj (hT : IsNonpositiveDGA T)
    (Z : DifferentialGradedModule.{u, u, u} T)
    (hZ : ∀ n : ℤ, n < 0 → ExactAtDeg Z n) :
    IsIso ((toDerivedCategory' T).map (truncProj hT Z)) := by
  obtain ⟨δStr, _⟩ := exists_deltaFunctorStructure_δ_eq_neg (A := T)
  have hdist := δStr.distinguished (truncShortComplex_shortExact hT Z)
  have hzero : IsZero ((toDerivedCategory' T).obj (truncLeZeroSub hT Z)) :=
    isZero_toDerivedCategory'_of_exactAtDeg (truncLeZeroSub hT Z) (truncLeZeroSub_exactAtDeg hT Z hZ)
  exact (Triangle.isZero₁_iff_isIso₂ _ hdist).mp hzero

/-- **Corollary A**: If `T` is nonpositive, `Y` is supported in degrees `≤ 0`, and
`H^{≤ 0}(W) = 0`, then `Hom_{D(T)}(Y, W) = 0`. -/
lemma hom_derivedCategory_eq_zero_of_nonpositive_of_cohomology_pos
    (hT : IsNonpositiveDGA T)
    (Y W : DifferentialGradedModule.{u, u, u} T)
    (hY : ∀ n : ℤ, 0 < n → Y.grading n = ⊥)
    (hW : ∀ n : ℤ, n ≤ 0 → ExactAtDeg W n) :
    Subsingleton ((toDerivedCategory' T).obj Y ⟶ (toDerivedCategory' T).obj W) := by
  refine subsingleton_of_forall_eq 0 fun α ↦ ?_
  obtain ⟨φ, rfl⟩ := Localization.exists_leftFraction (L := (quasiIsomorphisms' T).Q)
    (W := quasiIsomorphisms' T) α
  obtain ⟨Z', gK, sK, hsK, rfl⟩ := φ.cases
  cases Z' with
  | mk Z =>
    obtain ⟨g, rfl⟩ := (toHomotopyCategory T).map_surjective gK
    obtain ⟨s, rfl⟩ := (toHomotopyCategory T).map_surjective sK
    have hs_qis : QuasiIso ((forgetToCochainComplex T).map s) :=
      (quasiIsomorphisms_map_iff' T s).mp hsK
    have hZ : ∀ n : ℤ, n ≤ 0 → ExactAtDeg Z n := fun n hn ↦
      (exactAtDeg_iff_of_quasiIso s hs_qis n).mp (hW n hn)
    have : IsIso ((toDerivedCategory' T).map (truncProj hT Z)) :=
      isIso_toDerivedCategory'_truncProj hT Z (fun n hn ↦ hZ n (le_of_lt hn))
    have hgπ : g ≫ truncProj hT Z = 0 := by
      apply DifferentialGradedModule.Hom.ext; ext y
      change Submodule.Quotient.mk (g.toFun y) = (0 : Z.M ⧸ truncLeZeroSubR hT Z)
      rw [Submodule.Quotient.mk_eq_zero]
      induction y using DirectSum.Decomposition.inductionOn Y.grading with
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add y₁ y₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
      | @homogeneous n y =>
        by_cases hn : n < 0
        · refine Submodule.mem_iSup_of_mem n ?_
          unfold truncLeZeroGrading
          rw [if_pos hn]
          exact g.map_grading n y.1 y.2
        · by_cases hn0 : n = 0
          · subst hn0
            have hdy : Y.d y.1 = 0 :=
              eq_zero_of_sub_eq_bot (hY 1 (by omega)) (by simpa using Y.d_mem 0 y.1 y.2)
            have hdgy : Z.d (g.toFun y.1) = 0 := by
              have hd := LinearMap.congr_fun g.map_d y.1
              dsimp only [LinearMap.comp_apply] at hd
              rw [← hd, hdy, map_zero]
            obtain ⟨u, hu, hdu⟩ := hZ 0 (le_refl 0) (g.toFun y.1) (g.map_grading 0 y.1 y.2) hdgy
            refine Submodule.mem_iSup_of_mem 0 ?_
            unfold truncLeZeroGrading
            rw [if_neg (by omega), if_pos rfl]
            exact ⟨u, hu, hdu⟩
          · have hy0 : (y : Y.M) = 0 := eq_zero_of_sub_eq_bot (hY n (by omega)) y.2
            rw [hy0, map_zero]
            exact Submodule.zero_mem _
    have hQg0 : (toDerivedCategory' T).map g = 0 := by
      rw [← cancel_mono ((toDerivedCategory' T).map (truncProj hT Z)),
        ← Functor.map_comp, hgπ, Functor.map_zero, zero_comp]
    have hfac : MorphismProperty.LeftFraction.map
        (MorphismProperty.LeftFraction.mk ((toHomotopyCategory T).map g)
          ((toHomotopyCategory T).map s) hsK)
        (quasiIsomorphisms' T).Q (Localization.inverts _ _) ≫
        (toDerivedCategory' T).map s = (toDerivedCategory' T).map g :=
      MorphismProperty.LeftFraction.map_comp_map_s _ _ _
    have : IsIso ((toDerivedCategory' T).map s) :=
      Localization.inverts (quasiIsomorphisms' T).Q (quasiIsomorphisms' T) _ hsK
    rw [← cancel_mono ((toDerivedCategory' T).map s), hfac, hQg0, zero_comp]

private lemma decompose_zero_smul_zero (Y : DifferentialGradedModule.{u, u, u} T)
    (a : T.A) (ha : a ∈ T.grading 0) (y : Y.M) :
    (DirectSum.decompose Y.grading (MulOpposite.op a • y) 0 : Y.M) =
      MulOpposite.op a • (DirectSum.decompose Y.grading y 0 : Y.M) := by
  induction y using DirectSum.Decomposition.inductionOn Y.grading with
  | zero => simp
  | add y₁ y₂ h₁ h₂ =>
    rw [smul_add, DirectSum.decompose_add, DirectSum.decompose_add, DirectSum.add_apply,
      DirectSum.add_apply, Submodule.coe_add, Submodule.coe_add, smul_add, h₁, h₂]
  | @homogeneous k y =>
    have hsm : MulOpposite.op a • (y : Y.M) ∈ Y.grading k := by
      simpa using Y.smul_mem k 0 y.1 a y.2 ha
    rw [DirectSum.decompose_of_mem Y.grading hsm, DirectSum.decompose_of_mem Y.grading y.2]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk)]
      simp

private lemma decompose_zero_smul_neg (Y : DifferentialGradedModule.{u, u, u} T)
    (hY : ∀ n : ℤ, 0 < n → Y.grading n = ⊥)
    {m : ℤ} (hm : m < 0) (a : T.A) (ha : a ∈ T.grading m) (y : Y.M) :
    (DirectSum.decompose Y.grading (MulOpposite.op a • y) 0 : Y.M) = 0 := by
  induction y using DirectSum.Decomposition.inductionOn Y.grading with
  | zero => simp
  | add y₁ y₂ h₁ h₂ =>
    rw [smul_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, h₁, h₂, add_zero]
  | @homogeneous k y =>
    by_cases hk : 0 < k
    · have hy0 : (y : Y.M) = 0 := eq_zero_of_sub_eq_bot (hY k hk) y.2
      rw [hy0, smul_zero, DirectSum.decompose_zero]; rfl
    · have hsm : MulOpposite.op a • (y : Y.M) ∈ Y.grading (k + m) := Y.smul_mem k m y.1 a y.2 ha
      rw [DirectSum.decompose_of_mem Y.grading hsm, DirectSum.of_eq_of_ne _ _ _ (by omega)]
      rfl

private lemma decompose_zero_d (Y : DifferentialGradedModule.{u, u, u} T) (y : Y.M) :
    (DirectSum.decompose Y.grading (Y.d y) 0 : Y.M) =
      Y.d (DirectSum.decompose Y.grading y (-1) : Y.M) := by
  induction y using DirectSum.Decomposition.inductionOn Y.grading with
  | zero => simp
  | add y₁ y₂ h₁ h₂ =>
    rw [map_add, DirectSum.decompose_add, DirectSum.decompose_add, DirectSum.add_apply,
      DirectSum.add_apply, Submodule.coe_add, Submodule.coe_add, map_add, h₁, h₂]
  | @homogeneous k y =>
    have hdm : Y.d (y : Y.M) ∈ Y.grading (k + 1) := Y.d_mem k y.1 y.2
    rw [DirectSum.decompose_of_mem Y.grading hdm, DirectSum.decompose_of_mem Y.grading y.2]
    by_cases hk : k = -1
    · subst hk; simp
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ (by omega)]
      simp

/-- **Corollary B**: If `T` is nonpositive, `Y` is supported in degrees `≤ 0`, and
`S` is supported in degree `0` (`S.grading n = ⊥` for `n ≠ 0`), then
`(toDerivedCategory' T).map : (Y ⟶ S) → Hom_{D(T)}(Y, S)` is bijective. -/
lemma toDerivedCategory'_map_bijective_of_degreeZero
    (hT : IsNonpositiveDGA T)
    (Y S : DifferentialGradedModule.{u, u, u} T)
    (hY : ∀ n : ℤ, 0 < n → Y.grading n = ⊥)
    (hS : ∀ n : ℤ, n ≠ 0 → S.grading n = ⊥) :
    Function.Bijective
      (fun f : Y ⟶ S ↦ (toDerivedCategory' T).map f) := by
  have hS_lt : ∀ n : ℤ, n < 0 → ExactAtDeg S n := fun n hn x hx _ ↦ by
    have hx0 : x = 0 := eq_zero_of_sub_eq_bot (hS n (by omega)) hx
    exact ⟨0, Submodule.zero_mem _, by rw [map_zero]; exact hx0.symm⟩
  constructor
  · -- Injectivity
    intro f₁ f₂ hf
    dsimp only at hf
    have hsub : (toDerivedCategory' T).map (f₁ - f₂) = 0 := by
      rw [Functor.map_sub, hf, sub_self]
    have hpost := (MorphismProperty.map_eq_iff_postcomp (L := (quasiIsomorphisms' T).Q)
      (W := quasiIsomorphisms' T) ((toHomotopyCategory T).map (f₁ - f₂)) 0).mp (by
        simpa using hsub)
    obtain ⟨Z', sK, hsK, hcomp⟩ := hpost
    cases Z' with
    | mk Z =>
      obtain ⟨s, rfl⟩ := (toHomotopyCategory T).map_surjective sK
      have hs_qis : QuasiIso ((forgetToCochainComplex T).map s) :=
        (quasiIsomorphisms_map_iff' T s).mp hsK
      have hhom : Homotopic ((f₁ - f₂) ≫ s) 0 := by
        rw [zero_comp, ← (toHomotopyCategory T).map_comp, ← (toHomotopyCategory T).map_zero] at hcomp
        exact (CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel T) _ _).mp hcomp
      obtain ⟨h⟩ := hhom
      have hdata := (quasiIso_degreeZero_data hS s hs_qis).1
      apply DifferentialGradedModule.Hom.ext; ext y
      suffices h0 : (f₁ - f₂).toFun y = 0 by
        have hsuby : (f₁ - f₂).toFun y = f₁.toFun y - f₂.toFun y := by
          rw [sub_eq_add_neg, sub_eq_add_neg]; rfl
        rw [hsuby] at h0
        exact sub_eq_zero.mp h0
      induction y using DirectSum.Decomposition.inductionOn Y.grading with
      | zero => exact map_zero _
      | add y₁ y₂ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
      | @homogeneous n y =>
        by_cases hn0 : n = 0
        · subst hn0
          have hdy : Y.d y.1 = 0 :=
            eq_zero_of_sub_eq_bot (hY 1 (by omega)) (by simpa using Y.d_mem 0 y.1 y.2)
          have hheq := h.homotopy_eq y.1
          change s.toFun ((f₁ - f₂).toFun y.1) - 0 = Z.d (h.toLinearMap y.1) + h.toLinearMap (Y.d y.1)
            at hheq
          rw [sub_zero, hdy, map_zero, add_zero] at hheq
          have hmem : h.toLinearMap y.1 ∈ Z.grading (-1) := by
            simpa using h.map_grading 0 y.1 y.2
          exact hdata ((f₁ - f₂).toFun y.1) ((f₁ - f₂).map_grading 0 y.1 y.2) _ hmem hheq
        · exact eq_zero_of_sub_eq_bot (hS n hn0) ((f₁ - f₂).map_grading n y.1 y.2)
  · -- Surjectivity
    intro α
    obtain ⟨φ, rfl⟩ := Localization.exists_leftFraction (L := (quasiIsomorphisms' T).Q)
      (W := quasiIsomorphisms' T) α
    obtain ⟨Z', gK, sK, hsK, rfl⟩ := φ.cases
    cases Z' with
    | mk Z =>
      obtain ⟨g, rfl⟩ := (toHomotopyCategory T).map_surjective gK
      obtain ⟨s, rfl⟩ := (toHomotopyCategory T).map_surjective sK
      have hs_qis : QuasiIso ((forgetToCochainComplex T).map s) :=
        (quasiIsomorphisms_map_iff' T s).mp hsK
      have hZ_lt : ∀ n : ℤ, n < 0 → ExactAtDeg Z n := fun n hn ↦
        (exactAtDeg_iff_of_quasiIso s hs_qis n).mp (hS_lt n hn)
      have ⟨hS_inj, hS_surj⟩ := quasiIso_degreeZero_data hS s hs_qis
      have hlift : ∀ y : Y.M,
          ∃ x : S.M, x ∈ S.grading 0 ∧
            ∃ u : Z.M, u ∈ Z.grading (-1) ∧
              g.toFun (DirectSum.decompose Y.grading y 0 : Y.M) = s.toFun x + Z.d u := by
        intro y
        let y0 := DirectSum.decompose Y.grading y 0
        have hdy0 : Y.d y0.1 = 0 :=
          eq_zero_of_sub_eq_bot (hY 1 (by omega)) (by simpa using Y.d_mem 0 y0.1 y0.2)
        have hdgy0 : Z.d (g.toFun y0.1) = 0 := by
          have hd := LinearMap.congr_fun g.map_d y0.1
          dsimp only [LinearMap.comp_apply] at hd
          rw [← hd, hdy0, map_zero]
        exact hS_surj (g.toFun y0.1) (g.map_grading 0 y0.1 y0.2) hdgy0
      choose fFun hf_mem uFun hu_mem hfu using hlift
      have hf_uniq : ∀ (x₁ x₂ : S.M), x₁ ∈ S.grading 0 → x₂ ∈ S.grading 0 →
          ∀ (u₁ u₂ : Z.M), u₁ ∈ Z.grading (-1) → u₂ ∈ Z.grading (-1) →
            s.toFun x₁ + Z.d u₁ = s.toFun x₂ + Z.d u₂ → x₁ = x₂ := by
        intro x₁ x₂ hx₁ hx₂ u₁ u₂ hu₁ hu₂ heq
        have hsub : s.toFun (x₁ - x₂) = Z.d (u₂ - u₁) := by
          rw [map_sub, map_sub]
          exact sub_eq_sub_iff_add_eq_add.mpr (by rw [heq]; abel)
        exact sub_eq_zero.mp (hS_inj (x₁ - x₂) ((S.grading 0).sub_mem hx₁ hx₂)
          (u₂ - u₁) ((Z.grading (-1)).sub_mem hu₂ hu₁) hsub)
      let fLin : Y.M →ₗ[R] S.M :=
        { toFun := fFun
          map_add' := fun y₁ y₂ ↦ by
            refine hf_uniq _ _ (hf_mem _) ((S.grading 0).add_mem (hf_mem y₁) (hf_mem y₂))
              (uFun (y₁ + y₂)) (uFun y₁ + uFun y₂) (hu_mem _)
              ((Z.grading (-1)).add_mem (hu_mem y₁) (hu_mem y₂)) ?_
            have hdec : (DirectSum.decompose Y.grading (y₁ + y₂) 0 : Y.M) =
                (DirectSum.decompose Y.grading y₁ 0 : Y.M) +
                (DirectSum.decompose Y.grading y₂ 0 : Y.M) := by
              rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
            rw [← hfu (y₁ + y₂), hdec, map_add, hfu y₁, hfu y₂, map_add, map_add]
            abel
          map_smul' := fun r y ↦ by
            refine hf_uniq _ _ (hf_mem _) ((S.grading 0).smul_mem r (hf_mem y))
              (uFun (r • y)) (r • uFun y) (hu_mem _)
              ((Z.grading (-1)).smul_mem r (hu_mem y)) ?_
            have hdec : (DirectSum.decompose Y.grading (r • y) 0 : Y.M) =
                r • (DirectSum.decompose Y.grading y 0 : Y.M) := by
              rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
            rw [← hfu (r • y), hdec, map_smul, hfu y, smul_add, map_smul, map_smul]; rfl }
      let f : Y ⟶ S :=
        { toFun := fLin
          map_smul := fun y a ↦ by
            induction a using DirectSum.Decomposition.inductionOn T.grading with
            | zero => simp
            | add a₁ a₂ h₁ h₂ =>
              rw [MulOpposite.op_add, add_smul, add_smul, fLin.map_add, h₁, h₂]
            | @homogeneous m a =>
              by_cases hmpos : 0 < m
              · have ha0 : (a : T.A) = 0 := eq_zero_of_sub_eq_bot (hT m hmpos) a.2
                rw [ha0]; simp
              · by_cases hm0 : m = 0
                · subst hm0
                  have hdec := decompose_zero_smul_zero Y a.1 a.2 y
                  have hda0 : T.d (a : T.A) = 0 :=
                    eq_zero_of_sub_eq_bot (hT 1 (by omega)) (by simpa using T.d_mem 0 a.1 a.2)
                  have hleib : Z.d (MulOpposite.op (a : T.A) • uFun y) =
                      MulOpposite.op (a : T.A) • Z.d (uFun y) := by
                    have hl := Z.leibniz (-1) 0 (uFun y) a.1 (hu_mem y) a.2
                    rw [hda0, MulOpposite.op_zero, zero_smul, smul_zero, add_zero] at hl
                    exact hl
                  change fFun (MulOpposite.op (a : T.A) • y) = MulOpposite.op (a : T.A) • fFun y
                  refine hf_uniq _ _ (hf_mem _)
                    (by simpa using S.smul_mem 0 0 _ _ (hf_mem y) a.2)
                    (uFun (MulOpposite.op (a : T.A) • y)) (MulOpposite.op (a : T.A) • uFun y)
                    (hu_mem (MulOpposite.op (a : T.A) • y))
                    (by simpa using Z.smul_mem (-1) 0 _ _ (hu_mem y) a.2) ?_
                  rw [← hfu (MulOpposite.op (a : T.A) • y), hdec, g.map_smul, hfu y, smul_add,
                    s.map_smul, hleib]
                · have hdec0 := decompose_zero_smul_neg Y hY (by omega) a.1 a.2 y
                  have hLHS : fFun (MulOpposite.op (a : T.A) • y) = 0 :=
                    hf_uniq _ _ (hf_mem _) (Submodule.zero_mem _)
                      (uFun (MulOpposite.op (a : T.A) • y)) 0
                      (hu_mem (MulOpposite.op (a : T.A) • y))
                      (Submodule.zero_mem _) (by
                        rw [← hfu (MulOpposite.op (a : T.A) • y), hdec0]; simp)
                  have hRHS : MulOpposite.op (a : T.A) • fFun y = 0 :=
                    eq_zero_of_sub_eq_bot (hS m hm0) (by simpa using S.smul_mem 0 m (fFun y) a.1 (hf_mem y) a.2)
                  change fFun (MulOpposite.op (a : T.A) • y) = MulOpposite.op (a : T.A) • fFun y
                  rw [hLHS, hRHS]
          map_grading := fun n y hy ↦ by
            by_cases hn0 : n = 0
            · subst hn0; exact hf_mem y
            · have hdec0 : (DirectSum.decompose Y.grading y 0 : Y.M) = 0 := by
                rw [DirectSum.decompose_of_mem Y.grading hy, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hn0)]
                rfl
              have h0 : fFun y = 0 := hf_uniq _ _ (hf_mem y) (Submodule.zero_mem _)
                (uFun y) 0 (hu_mem y) (Submodule.zero_mem _) (by rw [← hfu y, hdec0]; simp)
              change fFun y ∈ S.grading n
              rw [h0]
              exact Submodule.zero_mem _
          map_d := LinearMap.ext fun y ↦ by
            change fFun (Y.d y) = S.d (fFun y)
            have hRHS : S.d (fFun y) = 0 :=
              eq_zero_of_sub_eq_bot (hS 1 (by omega)) (by simpa using S.d_mem 0 (fFun y) (hf_mem y))
            rw [hRHS]
            have hdec := decompose_zero_d Y y
            have hgd : g.toFun (Y.d (DirectSum.decompose Y.grading y (-1) : Y.M)) =
                Z.d (g.toFun (DirectSum.decompose Y.grading y (-1) : Y.M)) :=
              LinearMap.congr_fun g.map_d _
            refine hf_uniq _ _ (hf_mem _) (Submodule.zero_mem _) (uFun (Y.d y))
              (g.toFun (DirectSum.decompose Y.grading y (-1) : Y.M)) (hu_mem _)
              (g.map_grading (-1) _ (DirectSum.decompose Y.grading y (-1)).2) ?_
            rw [← hfu (Y.d y), hdec, hgd, map_zero, zero_add] }
      have hcomm : (f ≫ s) ≫ truncProj hT Z = g ≫ truncProj hT Z := by
        apply DifferentialGradedModule.Hom.ext; ext y
        change Submodule.Quotient.mk (s.toFun (fFun y)) = Submodule.Quotient.mk (g.toFun y)
        rw [Submodule.Quotient.eq]
        induction y using DirectSum.Decomposition.inductionOn Y.grading with
        | zero =>
          have hf0 : fFun 0 = 0 := f.toFun.map_zero
          rw [hf0, map_zero, map_zero, sub_self]
          exact Submodule.zero_mem _
        | add y₁ y₂ h₁ h₂ =>
          have hadd : fFun (y₁ + y₂) = fFun y₁ + fFun y₂ := f.toFun.map_add y₁ y₂
          rw [hadd, map_add, map_add]
          have hsub : (s.toFun (fFun y₁) + s.toFun (fFun y₂)) - (g.toFun y₁ + g.toFun y₂) =
              (s.toFun (fFun y₁) - g.toFun y₁) + (s.toFun (fFun y₂) - g.toFun y₂) := by abel
          rw [hsub]
          exact Submodule.add_mem _ h₁ h₂
        | @homogeneous n y =>
          by_cases hn0 : n = 0
          · subst hn0
            have hdec : (DirectSum.decompose Y.grading y.1 0 : Y.M) = y.1 :=
              DirectSum.decompose_of_mem_same Y.grading y.2
            have heq := hfu y.1
            rw [hdec] at heq
            have hsub : s.toFun (fFun y.1) - g.toFun y.1 = -(Z.d (uFun y.1)) := by
              rw [heq]; abel
            rw [hsub]
            refine Submodule.neg_mem _ (Submodule.mem_iSup_of_mem 0 ?_)
            unfold truncLeZeroGrading
            rw [if_neg (by omega), if_pos rfl]
            exact ⟨uFun y.1, hu_mem y.1, rfl⟩
          · have hf0 : fFun y.1 = 0 :=
              eq_zero_of_sub_eq_bot (hS n hn0) (f.map_grading n y.1 y.2)
            rw [hf0, map_zero, zero_sub]
            refine Submodule.neg_mem _ ?_
            by_cases hnlt : n < 0
            · refine Submodule.mem_iSup_of_mem n ?_
              unfold truncLeZeroGrading
              rw [if_pos hnlt]
              exact g.map_grading n y.1 y.2
            · have hy0 : (y : Y.M) = 0 := eq_zero_of_sub_eq_bot (hY n (by omega)) y.2
              rw [hy0, map_zero]
              exact Submodule.zero_mem _
      have : IsIso ((toDerivedCategory' T).map (truncProj hT Z)) :=
        isIso_toDerivedCategory'_truncProj hT Z hZ_lt
      have : IsIso ((toDerivedCategory' T).map s) :=
        Localization.inverts (quasiIsomorphisms' T).Q (quasiIsomorphisms' T) _ hsK
      refine ⟨f, ?_⟩
      have hfs : (toDerivedCategory' T).map f ≫ (toDerivedCategory' T).map s =
          (toDerivedCategory' T).map g := by
        rw [← cancel_mono ((toDerivedCategory' T).map (truncProj hT Z)),
          ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hcomm]
      have hfac : MorphismProperty.LeftFraction.map
          (MorphismProperty.LeftFraction.mk ((toHomotopyCategory T).map g)
            ((toHomotopyCategory T).map s) hsK)
          (quasiIsomorphisms' T).Q (Localization.inverts _ _) ≫
          (toDerivedCategory' T).map s = (toDerivedCategory' T).map g :=
        MorphismProperty.LeftFraction.map_comp_map_s _ _ _
      rw [← cancel_mono ((toDerivedCategory' T).map s), hfs, hfac]

end Truncation

section LayerZeroBase

variable {k : Type u} [Field k] {T : DifferentialGradedAlgebra.{u, u} k} {d : ℕ}
variable [IsSupportedIn T d]

/-- A `LineAlg T d`-module `S` is supported in layer `0` if `idem 0 • y = y` for all `y : S`. -/
def IsLayerZero (S : ModuleCat.{u} (LineAlg T d)) : Prop :=
  ∀ y : S, LineAlg.idem (T := T) (d := d) 0 • y = y

lemma isLayerZero_idem_ne_zero {S : ModuleCat.{u} (LineAlg T d)} (hS : IsLayerZero S)
    {i : Fin (d + 1)} (hi : i ≠ 0) (y : S) :
    LineAlg.idem (T := T) (d := d) i • y = 0 := by
  rw [← hS y, ← mul_smul, LineAlg.idem_mul_idem, if_neg hi, zero_smul]

lemma isLayerZero_toDG_grading_eq_bot {S : ModuleCat.{u} (LineAlg T d)} (hS : IsLayerZero S)
    (n : ℤ) (hn : n ≠ 0) :
    (LineAlg.toDG (T := T) (d := d) S).grading n = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  change y ∈ LineAlg.ToDG.grading (T := T) (d := d) (M := S) n at hy
  rw [LineAlg.ToDG.mem_grading_iff] at hy
  by_cases h : -(d : ℤ) ≤ n ∧ n ≤ 0
  · rw [dif_pos h] at hy
    have hne : (⟨(-n).toNat, by omega⟩ : Fin (d + 1)) ≠ 0 := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [Fin.val_zero] at hv
      omega
    have h0 : LineAlg.idem (T := T) (d := d) ⟨(-n).toNat, by omega⟩ • y.val = 0 :=
      isLayerZero_idem_ne_zero hS hne y.val
    apply LineAlg.ToDG.ext
    rw [← congrArg LineAlg.ToDG.val hy]
    exact h0
  · rw [dif_neg h] at hy
    exact hy

lemma toDG_grading_eq_bot_of_pos (X : ModuleCat.{u} (LineAlg T d))
    (n : ℤ) (hn : 0 < n) :
    (LineAlg.toDG (T := T) (d := d) X).grading n = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  change x ∈ LineAlg.ToDG.grading (T := T) (d := d) (M := X) n at hx
  rw [LineAlg.ToDG.mem_grading_iff, dif_neg (by omega)] at hx
  exact hx

/-- Helper: `pureElem i j a = idem i * pureHom (op a) * idem j` in `LineAlg T d`. -/
lemma pureElem_eq_idem_mul_pureHom_mul_idem (i j : Fin (d + 1))
    (a : T.grading ((j.val : ℤ) - (i.val : ℤ))) :
    LineAlg.pureElem (T := T) (d := d) i j a =
      LineAlg.idem (T := T) (d := d) i * LineAlg.pureHom (T := T) (d := d) (MulOpposite.op a.1) *
        LineAlg.idem (T := T) (d := d) j := by
  apply LineAlg.ext_val
  · intro r s
    rw [(LineAlg.mul_idem _ _).1, (LineAlg.idem_mul _ _).1, LineAlg.pureHom_pVal]
    by_cases hs : s = j
    · subst hs
      by_cases hr : r = i
      · subst hr
        rw [if_pos rfl, if_pos rfl, LineAlg.comp_of_mem a.2, if_pos rfl]
        simp [LineAlg.pureElem, LineAlg.pVal]
      · rw [if_pos rfl, if_neg hr]
        simp [LineAlg.pureElem, LineAlg.pVal, hr]
    · rw [if_neg hs]
      simp [LineAlg.pureElem, LineAlg.pVal, hs]
  · intro r s
    rw [(LineAlg.mul_idem _ _).2, (LineAlg.idem_mul _ _).2, LineAlg.pureHom_qVal]
    simp [LineAlg.pureElem, LineAlg.qVal]

/-- Helper: `diffElem 0 j a = deltaTotal * pureElem 0.succ j.succ a`. -/
lemma diffElem_zero_eq_deltaTotal_mul_pureElem (j : Fin d) (z : Fin d)
    (a : T.grading ((j.val : ℤ) - (z.val : ℤ))) :
    LineAlg.diffElem (T := T) (d := d) z j a =
      LineAlg.deltaTotal (T := T) (d := d) *
        LineAlg.pureElem (T := T) (d := d) z.succ j.succ
          ⟨a.1, by
            have hdeg : (j.succ.val : ℤ) - (z.succ.val : ℤ) = (j.val : ℤ) - (z.val : ℤ) := by
              simp [Fin.val_succ]
            rw [hdeg]; exact a.2⟩ := by
  apply LineAlg.ext_val
  · intro r s
    rw [LineAlg.mul_def, LineAlg.mul_pVal]
    simp only [LineAlg.deltaTotal_pVal, LineAlg.deltaTotal_qVal, zero_mul, mul_zero,
      Finset.sum_const_zero]
    have hq0 : ∀ (b : T.grading ((j.succ.val : ℤ) - (z.succ.val : ℤ))) u v,
        (LineAlg.pureElem (T := T) (d := d) z.succ j.succ b).qVal u v = 0 :=
      fun _ _ _ ↦ rfl
    have h2 : (if h : s.val = 0 ∧ r.val < d then
        ∑ k : Fin d, T.d ((LineAlg.pureElem (T := T) (d := d) z.succ j.succ ⟨a.1, by
            have hdeg : (j.succ.val : ℤ) - (z.succ.val : ℤ) = (j.val : ℤ) - (z.val : ℤ) := by
              simp [Fin.val_succ]
            rw [hdeg]; exact a.2⟩).pVal k.succ 0 *
          (if ⟨r.val, h.2⟩ = k then 1 else 0)) else 0) = 0 := by
      split_ifs with h
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : (0 : Fin (d + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        simp [LineAlg.pureElem, LineAlg.pVal, hne]
      · rfl
    have h0p : (LineAlg.diffElem z j a).pVal r s = 0 := rfl
    rw [h0p]
    simp only [hq0, zero_mul, smul_zero, Finset.sum_const_zero, dite_eq_ite, ite_self, sub_zero,
      zero_add]
    exact h2.symm
  · intro r s
    rw [LineAlg.mul_def, LineAlg.mul_qVal]
    simp only [LineAlg.deltaTotal_pVal, LineAlg.deltaTotal_qVal, mul_zero,
      Finset.sum_const_zero]
    have hq0 : ∀ (b : T.grading ((j.succ.val : ℤ) - (z.succ.val : ℤ))) u v,
        (LineAlg.pureElem (T := T) (d := d) z.succ j.succ b).qVal u v = 0 :=
      fun _ _ _ ↦ rfl
    simp only [hq0, zero_mul, map_zero, smul_zero, Finset.sum_const_zero, dite_eq_ite, ite_self,
      add_zero, sub_zero, zero_add]
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte, mul_one]
      simp only [LineAlg.diffElem, LineAlg.pureElem, LineAlg.pVal, LineAlg.qVal]
      by_cases hr : r = z
      · subst hr
        by_cases hs : s = j
        · subst hs; simp
        · have hs' : s.succ ≠ j.succ := fun h ↦ hs (Fin.succ_inj.mp h)
          simp [hs, hs']
      · have hr' : r.succ ≠ z.succ := fun h ↦ hr (Fin.succ_inj.mp h)
        simp [hr, hr']
    · intro k _ hne; simp [hne.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- For any `Γ`-module `S` supported in layer `0` (`IsLayerZero S`), `toDGFunctor.map` is a
bijection `Hom_Γ(X, S) ≃ Hom_{Mod_(T,d)}(toDG X, toDG S)` for every `X`. -/
lemma toDGFunctor_map_bijective_of_layerZero
    (X S : ModuleCat.{u} (LineAlg T d)) (hS : IsLayerZero S) :
    Function.Bijective
      (fun f : X ⟶ S ↦ (LineAlg.toDGFunctor (T := T) (d := d)).map f) := by
  constructor
  · intro f₁ f₂ h
    ext x
    exact congrArg LineAlg.ToDG.val (congrArg (fun φ : LineAlg.toDG X ⟶ LineAlg.toDG S ↦
      φ.toFun ⟨x⟩) h)
  · intro φ
    have hsumφ : ∀ {ι : Type} (s : Finset ι) (v : ι → X),
        (φ.toFun ⟨∑ t ∈ s, v t⟩).val = ∑ t ∈ s, (φ.toFun ⟨v t⟩).val := by
      intro ι s v
      have h1 : (⟨∑ t ∈ s, v t⟩ : LineAlg.ToDG T d X) = ∑ t ∈ s, ⟨v t⟩ := by
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons b s hb ih =>
          rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
      rw [h1, map_sum]
      clear h1
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons b s hb ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
    have hφ_idem : ∀ (i : Fin (d + 1)) (x : X),
        (φ.toFun ⟨LineAlg.idem (T := T) (d := d) i • x⟩).val =
          LineAlg.idem (T := T) (d := d) i • (φ.toFun ⟨x⟩).val := by
      intro i x
      have hmem : LineAlg.idem (T := T) (d := d) i • (⟨x⟩ : LineAlg.ToDG T d X) ∈
          (LineAlg.toDG X).grading (-(i.val : ℤ)) :=
        LineAlg.ToDG.idem_smul_mem_grading i ⟨x⟩
      have hmem' := φ.map_grading (-(i.val : ℤ)) _ hmem
      by_cases hi0 : i = 0
      · subst hi0
        have hsum : (∑ j : Fin (d + 1), (φ.toFun ⟨LineAlg.idem (T := T) (d := d) j • x⟩).val) =
            (φ.toFun ⟨x⟩).val := by
          rw [← hsumφ]
          have h1 : (∑ j : Fin (d + 1), LineAlg.idem (T := T) (d := d) j • x) = x := by
            rw [← Finset.sum_smul, LineAlg.sum_idem, one_smul]
          rw [h1]
        rw [Fin.sum_univ_succ] at hsum
        have hrest : (∑ j : Fin d, (φ.toFun ⟨LineAlg.idem (T := T) (d := d) j.succ • x⟩).val) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hm := φ.map_grading (-(j.succ.val : ℤ)) _
            (LineAlg.ToDG.idem_smul_mem_grading j.succ ⟨x⟩)
          have hne : -(j.succ.val : ℤ) ≠ 0 := by simp [Fin.val_succ]; omega
          rw [isLayerZero_toDG_grading_eq_bot hS _ hne] at hm
          exact congrArg LineAlg.ToDG.val hm
        rw [hrest, add_zero] at hsum
        rw [hsum, hS]
      · have hne : -(i.val : ℤ) ≠ 0 := by
          intro heq
          apply hi0
          apply Fin.ext
          change i.val = 0
          omega
        rw [isLayerZero_toDG_grading_eq_bot hS _ hne] at hmem'
        have h0 : (φ.toFun ⟨LineAlg.idem (T := T) (d := d) i • x⟩).val = 0 :=
          congrArg LineAlg.ToDG.val hmem'
        rw [h0, isLayerZero_idem_ne_zero hS hi0]
    have hφ_delta : ∀ x : X,
        (φ.toFun ⟨LineAlg.deltaTotal (T := T) (d := d) • x⟩).val = 0 := by
      intro x
      have hd := LinearMap.congr_fun φ.map_d ⟨x⟩
      dsimp only [LinearMap.comp_apply] at hd
      change (φ.toFun ⟨LineAlg.deltaTotal • x⟩) = ⟨LineAlg.deltaTotal • (φ.toFun ⟨x⟩).val⟩ at hd
      rw [congrArg LineAlg.ToDG.val hd, ← hS (φ.toFun ⟨x⟩).val, ← mul_smul,
        LineAlg.deltaTotal_mul_idem_zero, zero_smul]
    let f : X ⟶ S :=
      ModuleCat.ofHom
        { toFun := fun x ↦ (φ.toFun ⟨x⟩).val
          map_add' := fun x₁ x₂ ↦ congrArg LineAlg.ToDG.val (φ.toFun.map_add ⟨x₁⟩ ⟨x₂⟩)
          map_smul' := fun a x ↦ by
            simp only [RingHom.id_apply]
            rw [LineAlg.decompose a, add_smul, add_smul]
            have hlin : (φ.toFun ⟨(∑ i, ∑ j, LineAlg.pureElem i j (a.pure i j)) • x +
                (∑ i, ∑ j, LineAlg.diffElem i j (a.diff i j)) • x⟩).val =
                (φ.toFun ⟨(∑ i, ∑ j, LineAlg.pureElem i j (a.pure i j)) • x⟩).val +
                (φ.toFun ⟨(∑ i, ∑ j, LineAlg.diffElem i j (a.diff i j)) • x⟩).val :=
              congrArg LineAlg.ToDG.val (φ.toFun.map_add _ _)
            rw [hlin]
            congr 1
            · simp only [Finset.sum_smul]
              rw [hsumφ]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hsumφ]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [pureElem_eq_idem_mul_pureHom_mul_idem, mul_smul, mul_smul, mul_smul, mul_smul,
                hφ_idem i]
              congr 1
              have hsm := congrArg LineAlg.ToDG.val
                (φ.map_smul ⟨LineAlg.idem (T := T) (d := d) j • x⟩ (a.pure i j).1)
              change (φ.toFun ⟨LineAlg.pureHom (MulOpposite.op (a.pure i j).1) •
                  (LineAlg.idem (T := T) (d := d) j • x)⟩).val =
                LineAlg.pureHom (MulOpposite.op (a.pure i j).1) •
                  (φ.toFun ⟨LineAlg.idem (T := T) (d := d) j • x⟩).val at hsm
              rw [hsm, hφ_idem j]
            · simp only [Finset.sum_smul]
              rw [hsumφ]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hsumφ]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hRHS : LineAlg.diffElem (T := T) (d := d) i j (a.diff i j) • (φ.toFun ⟨x⟩).val = 0 := by
                rw [← hS (φ.toFun ⟨x⟩).val, ← mul_smul]
                have hmul0 : LineAlg.diffElem (T := T) (d := d) i j (a.diff i j) *
                    LineAlg.idem (T := T) (d := d) 0 = 0 := by
                  apply LineAlg.ext_val
                  · intro r s; rw [(LineAlg.mul_idem _ _).1]; split_ifs <;> rfl
                  · intro r s; rw [(LineAlg.mul_idem _ _).2, if_neg (Fin.succ_ne_zero s)]; rfl
                rw [hmul0, zero_smul]
              rw [hRHS]
              by_cases hi0 : i.val = 0
              · have hfac := diffElem_zero_eq_deltaTotal_mul_pureElem (T := T) (d := d) j i (a.diff i j)
                rw [hfac, mul_smul]
                exact hφ_delta _
              · have hne : i.castSucc ≠ 0 := fun h ↦ hi0 (congrArg Fin.val h)
                have hid : LineAlg.idem (T := T) (d := d) i.castSucc *
                    LineAlg.diffElem (T := T) (d := d) i j (a.diff i j) =
                    LineAlg.diffElem (T := T) (d := d) i j (a.diff i j) := by
                  apply LineAlg.ext_val
                  · intro r s; rw [(LineAlg.idem_mul _ _).1]; split_ifs <;> rfl
                  · intro r s
                    rw [(LineAlg.idem_mul _ _).2]
                    by_cases hr : r = i
                    · subst hr; simp
                    · have hne' : r.castSucc ≠ i.castSucc := fun hc ↦ hr (Fin.castSucc_injective d hc)
                      rw [if_neg hne']; simp [LineAlg.diffElem, LineAlg.qVal, hr]
                rw [← hid, mul_smul, hφ_idem i.castSucc, isLayerZero_idem_ne_zero hS hne] }
    refine ⟨f, ?_⟩
    apply DifferentialGradedModule.Hom.ext; ext x
    rfl

/-- Combining `toDGFunctor_map_bijective_of_layerZero` and Corollary B:
for any `X` and any layer-`0` module `S`, the composite functor
`Hom_Γ(X, S) → Hom_{D(T)}(toDG X, toDG S)` is bijective. -/
lemma toDerivedCategory'_toDG_map_bijective_of_layerZero
    (X S : ModuleCat.{u} (LineAlg T d)) (hS : IsLayerZero S) :
    Function.Bijective
      (fun f : X ⟶ S ↦ (toDerivedCategory' T).map ((LineAlg.toDGFunctor (T := T) (d := d)).map f)) :=
  (toDerivedCategory'_map_bijective_of_degreeZero (isNonpositiveDGA_of_isSupportedIn (T := T) (d := d))
    (LineAlg.toDG X) (LineAlg.toDG S) (toDG_grading_eq_bot_of_pos X)
    (isLayerZero_toDG_grading_eq_bot hS)).comp
    (toDGFunctor_map_bijective_of_layerZero X S hS)

lemma isAcyclicMod_pi_col_succ :
    LineAlg.IsAcyclicMod
      (ModuleCat.of (LineAlg T d) (∀ j : Fin d, LineAlg.col (T := T) (d := d) j.succ)) := by
  let rest : ModuleCat.{u} (LineAlg T d) :=
    ModuleCat.of (LineAlg T d) (∀ j : Fin d, LineAlg.col (T := T) (d := d) j.succ)
  intro n x hx hdx
  change x ∈ LineAlg.ToDG.grading (T := T) (d := d) (M := rest) n at hx
  rw [LineAlg.ToDG.mem_grading_iff] at hx
  by_cases hn : -(d : ℤ) ≤ n ∧ n ≤ 0
  · rw [dif_pos hn] at hx
    have hcoord : ∀ j : Fin d, ∃ y : (LineAlg.toDG (LineAlg.col (T := T) (d := d) j.succ)).M,
        y ∈ (LineAlg.toDG (LineAlg.col (T := T) (d := d) j.succ)).grading (n - 1) ∧
          (LineAlg.toDG (LineAlg.col (T := T) (d := d) j.succ)).d y = ⟨x.val j⟩ := by
      intro j
      refine LineAlg.isAcyclicMod_col_succ (T := T) (d := d) j n ⟨x.val j⟩ ?_ ?_
      · change (⟨x.val j⟩ : LineAlg.ToDG T d (LineAlg.col j.succ)) ∈
          LineAlg.ToDG.grading (T := T) (d := d) (M := LineAlg.col j.succ) n
        rw [LineAlg.ToDG.mem_grading_iff, dif_pos hn]
        exact LineAlg.ToDG.ext (congrFun (congrArg LineAlg.ToDG.val hx) j)
      · exact LineAlg.ToDG.ext (congrFun (congrArg LineAlg.ToDG.val hdx) j)
    choose ys hys_mem hys_d using hcoord
    refine ⟨⟨fun j ↦ (ys j).val⟩, ?_, ?_⟩
    · change (⟨fun j ↦ (ys j).val⟩ : LineAlg.ToDG T d rest) ∈
        LineAlg.ToDG.grading (T := T) (d := d) (M := rest) (n - 1)
      rw [LineAlg.ToDG.mem_grading_iff]
      by_cases h1 : -(d : ℤ) ≤ n - 1 ∧ n - 1 ≤ 0
      · rw [dif_pos h1]
        apply LineAlg.ToDG.ext; funext j
        have hj := hys_mem j
        change ys j ∈ LineAlg.ToDG.grading (T := T) (d := d) (M := LineAlg.col j.succ) (n - 1) at hj
        rw [LineAlg.ToDG.mem_grading_iff, dif_pos h1] at hj
        exact congrArg LineAlg.ToDG.val hj
      · rw [dif_neg h1]
        apply LineAlg.ToDG.ext; funext j
        have hj := hys_mem j
        change ys j ∈ LineAlg.ToDG.grading (T := T) (d := d) (M := LineAlg.col j.succ) (n - 1) at hj
        rw [LineAlg.ToDG.mem_grading_iff, dif_neg h1] at hj
        exact congrArg LineAlg.ToDG.val hj
    · apply LineAlg.ToDG.ext; funext j
      exact congrArg LineAlg.ToDG.val (hys_d j)
  · rw [dif_neg hn] at hx
    subst hx
    exact ⟨0, Submodule.zero_mem _, map_zero _⟩

/-- `toDG Γ ≅ regularModule T` in `derivedCategory' T`, because `Γ ≃ col 0 × ∏_{j : Fin d} col j.succ`,
`toDG (col 0) ≅ regularModule T`, and each `toDG (col j.succ)` is acyclic. -/
noncomputable def toDG_regular_iso_regularModule :
    (toDerivedCategory' T).obj (LineAlg.toDG (T := T) (d := d)
        (ModuleCat.of (LineAlg T d) (LineAlg T d))) ≅
      (toDerivedCategory' T).obj (regularModule T) := by
  let ΓMod : ModuleCat.{u} (LineAlg T d) := ModuleCat.of (LineAlg T d) (LineAlg T d)
  let col0 : ModuleCat.{u} (LineAlg T d) := LineAlg.col (T := T) (d := d) 0
  let rest : ModuleCat.{u} (LineAlg T d) :=
    ModuleCat.of (LineAlg T d) (∀ j : Fin d, LineAlg.col (T := T) (d := d) j.succ)
  let incl : col0 ⟶ ΓMod :=
    ModuleCat.ofHom
      { toFun := fun x ↦ x.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let proj : ΓMod ⟶ rest :=
    ModuleCat.ofHom
      { toFun := fun x j ↦ ⟨x * LineAlg.idem j.succ, by
          change x * LineAlg.idem j.succ * LineAlg.idem j.succ = x * LineAlg.idem j.succ
          rw [mul_assoc, LineAlg.idem_mul_idem, if_pos rfl]⟩
        map_add' := fun x y ↦ funext fun j ↦ Subtype.ext (add_mul x y _)
        map_smul' := fun a x ↦ funext fun j ↦ Subtype.ext (mul_assoc a x _) }
  let S : ShortComplex (ModuleCat.{u} (LineAlg T d)) :=
    { X₁ := col0
      X₂ := ΓMod
      X₃ := rest
      f := incl
      g := proj
      zero := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ funext fun j ↦ Subtype.ext <| by
        change x.1 * LineAlg.idem j.succ = 0
        rw [← x.2, mul_assoc, LineAlg.idem_mul_idem, if_neg (Fin.succ_ne_zero j).symm, mul_zero] }
  have hS : S.ShortExact := by
    have hinj : Function.Injective S.f := fun x y h ↦ Subtype.ext h
    have hsurj : Function.Surjective S.g := by
      intro f
      refine ⟨∑ j : Fin d, (f j).1, ?_⟩
      funext j
      apply Subtype.ext
      change (∑ k : Fin d, (f k).1) * LineAlg.idem j.succ = (f j).1
      rw [Finset.sum_mul, Finset.sum_eq_single j]
      · exact (f j).2
      · intro k _ hne
        rw [← (f k).2, mul_assoc, LineAlg.idem_mul_idem,
          if_neg (fun h ↦ hne (Fin.succ_inj.mp h)), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    have hex : S.Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro y hy
      have hyj : ∀ j : Fin d, y * LineAlg.idem (T := T) (d := d) j.succ = 0 := fun j ↦
        congrArg Subtype.val (congrFun hy j)
      have hsum : y * LineAlg.idem (T := T) (d := d) 0 = y := by
        have h1 : y = y * ∑ j : Fin (d + 1), LineAlg.idem (T := T) (d := d) j := by
          rw [LineAlg.sum_idem, mul_one]
        rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum] at h1
        have hz : (∑ j : Fin d, y * LineAlg.idem (T := T) (d := d) j.succ) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ hyj j
        rw [hz, add_zero] at h1
        exact h1.symm
      exact ⟨⟨y, hsum⟩, rfl⟩
    have : Mono S.f := (ModuleCat.mono_iff_injective S.f).mpr hinj
    have : Epi S.g := (ModuleCat.epi_iff_surjective S.g).mpr hsurj
    exact ShortComplex.ShortExact.mk hex
  have hzero : IsZero ((toDerivedCategory' T).obj (LineAlg.toDG rest)) :=
    isZero_toDerivedCategory'_of_exactAtDeg (LineAlg.toDG rest) (isAcyclicMod_pi_col_succ (T := T) (d := d))
  have : IsIso ((toDerivedCategory' T).map ((LineAlg.toDGFunctor (T := T) (d := d)).map incl)) := by
    obtain ⟨δStr, _⟩ := exists_deltaFunctorStructure_δ_eq_neg (A := T)
    have hdist := δStr.distinguished (LineAlg.toDG_shortExact hS)
    exact (Triangle.isZero₃_iff_isIso₁ _ hdist).mp hzero
  exact (asIso ((toDerivedCategory' T).map ((LineAlg.toDGFunctor (T := T) (d := d)).map incl))).symm ≪≫
    (toDerivedCategory' T).mapIso (LineAlg.toDGColZeroIso (T := T) (d := d))

/-- For any layer-`0` module `S` and any `n : ℕ`, `Hom_{D(T)}(toDG Γ, (toDG S)[n + 1]) = 0`. -/
lemma hom_derivedCategory_regular_layerZero_pos_eq_zero
    (S : ModuleCat.{u} (LineAlg T d)) (hS : IsLayerZero S) (n : ℕ) :
    Subsingleton
      ((toDerivedCategory' T).obj (LineAlg.toDG (T := T) (d := d)
          (ModuleCat.of (LineAlg T d) (LineAlg T d))) ⟶
        ((toDerivedCategory' T).obj (LineAlg.toDG S))⟦((n + 1 : ℕ) : ℤ)⟧) := by
  let e1 := toDG_regular_iso_regularModule (T := T) (d := d)
  let e2 := cohomologyLinearEquivHomRegular T ((n + 1 : ℕ) : ℤ)
    ((toDerivedCategory' T).obj (LineAlg.toDG S))
  have hH0 : IsZero ((degreeZeroCohomologyOnLocalization' T).obj
      (((toDerivedCategory' T).obj (LineAlg.toDG S))⟦((n + 1 : ℕ) : ℤ)⟧)) := by
    have heq := (degreeZeroCohomologyDescent' T).localizationIso
    have hshift : ((toDerivedCategory' T).obj (LineAlg.toDG S))⟦((n + 1 : ℕ) : ℤ)⟧ ≅
        (quasiIsomorphisms' T).Q.obj
          (((toHomotopyCategory T).obj (LineAlg.toDG S))⟦((n + 1 : ℕ) : ℤ)⟧) :=
      (((quasiIsomorphisms' T).Q.commShiftIso ((n + 1 : ℕ) : ℤ)).app
        ((toHomotopyCategory T).obj (LineAlg.toDG S))).symm
    refine IsZero.of_iso ?_ ((degreeZeroCohomologyOnLocalization' T).mapIso hshift ≪≫
      heq.app _)
    change IsZero ((degreeZeroHomologyOnHomotopy T).obj
      (((toHomotopyCategory T).obj (LineAlg.toDG S))⟦((n + 1 : ℕ) : ℤ)⟧))
    rw [degreeZeroHomology_shift_isZero_iff]
    change IsZero ((LineAlg.toDG S).toCochainComplex.homology ((n + 1 : ℕ) : ℤ))
    rw [← HomologicalComplex.exactAt_iff_isZero_homology, ← exactAtDeg_iff_exactAt]
    intro x hx _
    have hx0 : x = 0 := eq_zero_of_sub_eq_bot (isLayerZero_toDG_grading_eq_bot hS _ (by omega)) hx
    exact ⟨0, Submodule.zero_mem _, by rw [map_zero]; exact hx0.symm⟩
  refine subsingleton_of_forall_eq 0 fun f ↦ ?_
  have hf : e1.inv ≫ f = 0 := by
    let c := e2.symm (e1.inv ≫ f)
    have hc : c = 0 := by
      have hmap : (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ c) :
          ModuleCat.of k k ⟶ (degreeZeroCohomologyOnLocalization' T).obj
            (((toDerivedCategory' T).obj (LineAlg.toDG S))⟦((n + 1 : ℕ) : ℤ)⟧)) = 0 :=
        hH0.eq_of_tgt _ 0
      simpa using congrArg (fun φ : ModuleCat.of k k ⟶ _ ↦ φ 1) hmap
    have := congrArg e2 hc
    simpa [c] using this
  rw [← Category.id_comp f, ← e1.hom_inv_id, Category.assoc, hf, comp_zero]

end LayerZeroBase

end IntegralARC.Line
