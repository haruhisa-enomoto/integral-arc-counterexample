module

public import IntegralARC.Line.LineTrunc
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Comparison Map `Ext^n_Γ(X, Y) → Hom_{D(T)}(toDG X, (toDG Y)[n])`

For a nonpositive differential graded algebra `T` supported in `[-d, 0]` over a field `k`
and `Γ := LineAlg T d`, this file constructs the natural comparison homomorphisms

  `extToDerived n : Ext.{u} X Y n →+ (toD.obj X ⟶ (toD.obj Y)⟦(n : ℤ)⟧)`

by syzygy recursion, proves naturality in both variables and compatibility with both
contravariant and covariant connecting morphisms `δ`, and proves the base case
`extToDerived_bijective_of_layerZero`: for any finite-dimensional `X` and any layer-`0`
module `S`, `extToDerived n (X := X) (Y := S)` is bijective for every `n : ℕ`.
-/

@[expose] public section

namespace IntegralARC.Line

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Triangulated CategoryTheory.Pretriangulated
open DifferentialGradedModule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

universe u

section ExtToDerived

variable {k : Type u} [Field k] {T : DifferentialGradedAlgebra.{u, u} k} {d : ℕ}
variable [IsSupportedIn T d]

/-- The composite additive functor `Mod_Γ ⥤ D(T)`. -/
noncomputable abbrev toD (T : DifferentialGradedAlgebra.{u, u} k) (d : ℕ) [IsSupportedIn T d] :
    ModuleCat.{u} (LineAlg T d) ⥤ derivedCategory' T :=
  LineAlg.toDGFunctor (T := T) (d := d) ⋙ toDerivedCategory' T

/-- The connecting morphism in `D(T)` of a short exact sequence in `ModuleCat (LineAlg T d)`. -/
noncomputable def toDδ {S : ShortComplex (ModuleCat.{u} (LineAlg T d))} (hS : S.ShortExact) :
    (toD T d).obj S.X₃ ⟶ ((toD T d).obj S.X₁)⟦(1 : ℤ)⟧ :=
  shortExactδ' (LineAlg.toDG_shortExact hS)

lemma toD_distinguished {S : ShortComplex (ModuleCat.{u} (LineAlg T d))} (hS : S.ShortExact) :
    Triangle.mk ((toD T d).map S.f) ((toD T d).map S.g) (toDδ hS) ∈
      distTriang (derivedCategory' T) := by
  obtain ⟨δStr, hδ⟩ := exists_deltaFunctorStructure_δ_eq_neg (A := T)
  have h1 := δStr.distinguished (LineAlg.toDG_shortExact hS)
  obtain ⟨_, _, _, _, hEq⟩ := hδ (LineAlg.toDG_shortExact hS)
  have hEq' : δStr.δ (LineAlg.toDG_shortExact hS) = toDδ hS := by
    rw [hEq]; rfl
  simpa [toD, hEq'] using h1

lemma toDδ_naturality {S₁ S₂ : ShortComplex (ModuleCat.{u} (LineAlg T d))}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) :
    toDδ h₁ ≫ ((toD T d).map φ.τ₁)⟦(1 : ℤ)⟧' = (toD T d).map φ.τ₃ ≫ toDδ h₂ := by
  obtain ⟨δStr, hδ⟩ := exists_deltaFunctorStructure_δ_eq_neg (A := T)
  have hnat := δStr.δ_naturality (LineAlg.toDG_shortExact h₁) (LineAlg.toDG_shortExact h₂)
    ((LineAlg.toDGFunctor (T := T) (d := d)).mapShortComplex.map φ)
  obtain ⟨_, _, _, _, hEq₁⟩ := hδ (LineAlg.toDG_shortExact h₁)
  obtain ⟨_, _, _, _, hEq₂⟩ := hδ (LineAlg.toDG_shortExact h₂)
  have h1' : δStr.δ (LineAlg.toDG_shortExact h₁) = toDδ h₁ := by rw [hEq₁]; rfl
  have h2' : δStr.δ (LineAlg.toDG_shortExact h₂) = toDδ h₂ := by rw [hEq₂]; rfl
  simpa [toD, h1', h2'] using hnat

/-- Canonical shift isomorphism `(Z⟦n⟧)⟦1⟧ ≅ Z⟦n + 1⟧`. -/
noncomputable def shiftStep (Z : derivedCategory' T) (n : ℕ) :
    (Z⟦(n : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ Z⟦((n + 1 : ℕ) : ℤ)⟧ :=
  (shiftFunctorAdd' (derivedCategory' T) (n : ℤ) (1 : ℤ) ((n + 1 : ℕ) : ℤ)
    (by push_cast; ring)).symm.app Z

/-- Canonical shift isomorphism `(Z⟦1⟧)⟦n⟧ ≅ Z⟦n + 1⟧`. -/
noncomputable def shiftStepRight (Z : derivedCategory' T) (n : ℕ) :
    (Z⟦(1 : ℤ)⟧)⟦(n : ℤ)⟧ ≅ Z⟦((n + 1 : ℕ) : ℤ)⟧ :=
  (shiftFunctorAdd' (derivedCategory' T) (1 : ℤ) (n : ℤ) ((n + 1 : ℕ) : ℤ)
    (by push_cast; ring)).symm.app Z

lemma shiftStep_naturality {Z₁ Z₂ : derivedCategory' T} (f : Z₁ ⟶ Z₂) (n : ℕ) :
    ((f⟦(n : ℤ)⟧')⟦(1 : ℤ)⟧') ≫ (shiftStep Z₂ n).hom =
      (shiftStep Z₁ n).hom ≫ f⟦((n + 1 : ℕ) : ℤ)⟧' :=
  (shiftFunctorAdd' (derivedCategory' T) (n : ℤ) (1 : ℤ) ((n + 1 : ℕ) : ℤ)
    (by push_cast; ring)).inv.naturality f

lemma shiftStepRight_naturality {Z₁ Z₂ : derivedCategory' T} (f : Z₁ ⟶ Z₂) (n : ℕ) :
    ((f⟦(1 : ℤ)⟧')⟦(n : ℤ)⟧') ≫ (shiftStepRight Z₂ n).hom =
      (shiftStepRight Z₁ n).hom ≫ f⟦((n + 1 : ℕ) : ℤ)⟧' :=
  (shiftFunctorAdd' (derivedCategory' T) (1 : ℤ) (n : ℤ) ((n + 1 : ℕ) : ℤ)
    (by push_cast; ring)).inv.naturality f

lemma shiftStep_zero (Z : derivedCategory' T) :
    ((shiftFunctorZero (derivedCategory' T) ℤ).inv.app Z)⟦(1 : ℤ)⟧' ≫
      (shiftStep Z 0).hom = 𝟙 (Z⟦(1 : ℤ)⟧) := by
  change ((shiftFunctorZero (derivedCategory' T) ℤ).inv.app Z)⟦(1 : ℤ)⟧' ≫
    (shiftFunctorAdd' (derivedCategory' T) 0 (1 : ℤ) (1 : ℤ) (zero_add 1)).inv.app Z = 𝟙 _
  rw [shiftFunctorAdd'_zero_add_inv_app]
  simp

lemma shiftStepRight_zero (Z : derivedCategory' T) :
    (shiftFunctorZero (derivedCategory' T) ℤ).inv.app (Z⟦(1 : ℤ)⟧) ≫
      (shiftStepRight Z 0).hom = 𝟙 (Z⟦(1 : ℤ)⟧) := by
  change (shiftFunctorZero (derivedCategory' T) ℤ).inv.app (Z⟦(1 : ℤ)⟧) ≫
    (shiftFunctorAdd' (derivedCategory' T) (1 : ℤ) 0 (1 : ℤ) (add_zero 1)).inv.app Z = 𝟙 _
  rw [shiftFunctorAdd'_add_zero_inv_app]
  simp

lemma shiftStepRight_shiftStep_assoc (Z : derivedCategory' T) (n : ℕ) :
    ((shiftStepRight Z n).hom)⟦(1 : ℤ)⟧' ≫ (shiftStep Z (n + 1)).hom =
      (shiftStep (Z⟦(1 : ℤ)⟧) n).hom ≫ (shiftStepRight Z (n + 1)).hom := by
  have hgen : ∀ {a b c ab bc abc : ℤ} (hab : a + b = ab) (hbc : b + c = bc)
      (habc₁ : ab + c = abc) (habc₂ : a + bc = abc),
      ((shiftFunctorAdd' (derivedCategory' T) a b ab hab).inv.app Z)⟦c⟧' ≫
        (shiftFunctorAdd' (derivedCategory' T) ab c abc habc₁).inv.app Z =
      (shiftFunctorAdd' (derivedCategory' T) b c bc hbc).inv.app (Z⟦a⟧) ≫
        (shiftFunctorAdd' (derivedCategory' T) a bc abc habc₂).inv.app Z := by
    rintro a b c _ _ _ rfl rfl rfl habc₂
    simp only [shiftFunctorAdd', Iso.trans_inv, eqToIso.inv, NatTrans.comp_app,
      eqToHom_refl, Category.comp_id, Functor.map_id]
    exact shiftFunctorAdd_assoc_inv_app (C := derivedCategory' T) a b c Z
  exact hgen (a := (1 : ℤ)) (b := (n : ℤ)) (c := (1 : ℤ))
    (ab := ((n + 1 : ℕ) : ℤ)) (bc := ((n + 1 : ℕ) : ℤ)) (abc := ((n + 1 + 1 : ℕ) : ℤ))
    (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)

/-- Canonical free cover `X →₀ Γ ⟶ X` for any `X : ModuleCat Γ`. -/
noncomputable abbrev syzP (X : ModuleCat.{u} (LineAlg T d)) : ModuleCat.{u} (LineAlg T d) :=
  ModuleCat.of (LineAlg T d) (X →₀ LineAlg T d)

noncomputable def syzπ (X : ModuleCat.{u} (LineAlg T d)) : syzP X ⟶ X :=
  ModuleCat.ofHom (Finsupp.linearCombination (LineAlg T d) (id : X → X))

noncomputable abbrev syzΩ (X : ModuleCat.{u} (LineAlg T d)) : ModuleCat.{u} (LineAlg T d) :=
  ModuleCat.of (LineAlg T d) (LinearMap.ker (syzπ X).hom)

noncomputable def syzι (X : ModuleCat.{u} (LineAlg T d)) : syzΩ X ⟶ syzP X :=
  ModuleCat.ofHom (LinearMap.ker (syzπ X).hom).subtype

/-- Canonical projective presentation `0 → syzΩ X → syzP X → X → 0`. -/
noncomputable abbrev syzSES (X : ModuleCat.{u} (LineAlg T d)) :
    ShortComplex (ModuleCat.{u} (LineAlg T d)) where
  X₁ := syzΩ X
  X₂ := syzP X
  X₃ := X
  f := syzι X
  g := syzπ X
  zero := by
    ext x
    exact x.2

lemma syzP_projective (X : ModuleCat.{u} (LineAlg T d)) : Projective (syzP X) := by
  haveI : Module.Projective (LineAlg T d) (X →₀ LineAlg T d) :=
    Module.Projective.of_basis (Finsupp.basisSingleOne)
  exact ModuleCat.projective_of_categoryTheory_projective (R := LineAlg T d) (P := syzP X)

lemma syzSES_shortExact (X : ModuleCat.{u} (LineAlg T d)) : (syzSES X).ShortExact := by
  have hsurj : Function.Surjective (syzπ X) := fun x ↦
    ⟨Finsupp.single x (1 : LineAlg T d), by
      change Finsupp.linearCombination (LineAlg T d) id (Finsupp.single x 1) = x
      simp only [Finsupp.linearCombination_single, id_eq]
      exact one_smul (LineAlg T d) x⟩
  have hinj : Function.Injective (syzι X) := Subtype.val_injective
  have : Mono (syzSES X).f := (ModuleCat.mono_iff_injective (syzι X)).mpr hinj
  have : Epi (syzSES X).g := (ModuleCat.epi_iff_surjective (syzπ X)).mpr hsurj
  have hex : (syzSES X).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    exact ⟨⟨y, hy⟩, rfl⟩
  exact ShortComplex.ShortExact.mk hex

/-- Lifting a morphism `f : S₁.X₃ ⟶ S₂.X₃` between short exact sequences when `S₁.X₂` is projective. -/
lemma exists_shortComplexHom_of_projective
    {S₁ S₂ : ShortComplex (ModuleCat.{u} (LineAlg T d))}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) [Projective S₁.X₂]
    (f : S₁.X₃ ⟶ S₂.X₃) :
    ∃ φ : S₁ ⟶ S₂, φ.τ₃ = f := by
  have : Epi S₂.g := h₂.epi_g
  obtain ⟨τ₂, hτ₂⟩ := Projective.factors (S₁.g ≫ f) S₂.g
  have hker : S₁.f ≫ τ₂ ≫ S₂.g = 0 := by
    rw [hτ₂, ← Category.assoc, S₁.zero, zero_comp]
  have h2im : ∀ x : S₁.X₁, ∃ y : S₂.X₁, S₂.f y = τ₂ (S₁.f x) := fun x ↦ by
    have h0 : S₂.g (τ₂ (S₁.f x)) = 0 := congrArg (fun ψ : S₁.X₁ ⟶ S₂.X₃ ↦ ψ x) hker
    exact ((ShortComplex.moduleCat_exact_iff S₂).mp h₂.exact) (τ₂ (S₁.f x)) h0
  choose τ₁Fun hτ₁Fun using h2im
  have h2inj : Function.Injective S₂.f := (ModuleCat.mono_iff_injective S₂.f).mp h₂.mono_f
  let τ₁ : S₁.X₁ ⟶ S₂.X₁ :=
    ModuleCat.ofHom
      { toFun := τ₁Fun
        map_add' := fun x₁ x₂ ↦ h2inj (by
          rw [map_add S₂.f.hom, hτ₁Fun, hτ₁Fun, hτ₁Fun, map_add S₁.f.hom, map_add τ₂.hom])
        map_smul' := fun r x ↦ h2inj (by
          rw [RingHom.id_apply, map_smul S₂.f.hom, hτ₁Fun, hτ₁Fun, map_smul S₁.f.hom,
            map_smul τ₂.hom]) }
  refine ⟨{ τ₁ := τ₁, τ₂ := τ₂, τ₃ := f, comm₁₂ := ?_, comm₂₃ := hτ₂ }, rfl⟩
  ext x
  exact hτ₁Fun x

private lemma ext_comp_sub {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
    {X Y Z : C} {a b c : ℕ} (h : a + b = c) (f : Ext.{u} X Y a) (g₁ g₂ : Ext.{u} Y Z b) :
    f.comp (g₁ - g₂) h = f.comp g₁ h - f.comp g₂ h := by
  rw [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, ← sub_eq_add_neg]

/-- Degree-`0` comparison map `Ext⁰_Γ(X, Y) →+ Hom_{D(T)}(toDG X, (toDG Y)[0])`. -/
noncomputable def extToDerivedZero (X Y : ModuleCat.{u} (LineAlg T d)) :
    Ext.{u} X Y 0 →+ ((toD T d).obj X ⟶ ((toD T d).obj Y)⟦((0 : ℕ) : ℤ)⟧) where
  toFun e :=
    (toD T d).map (Ext.homEquiv₀ e) ≫
      (shiftFunctorZero (derivedCategory' T) ℤ).inv.app ((toD T d).obj Y)
  map_zero' := by
    have h0 : Ext.homEquiv₀ (0 : Ext.{u} X Y 0) = 0 :=
      Ext.homEquiv₀.symm.injective (by simp [Ext.mk₀_zero])
    rw [h0, Functor.map_zero, zero_comp]
  map_add' e₁ e₂ := by
    have ha : Ext.homEquiv₀ (e₁ + e₂) = Ext.homEquiv₀ e₁ + Ext.homEquiv₀ e₂ :=
      Ext.homEquiv₀.symm.injective (by simp [Ext.mk₀_add])
    rw [ha, Functor.map_add, Preadditive.add_comp]

lemma syzSES_extClass_surj (n : ℕ) (X Y : ModuleCat.{u} (LineAlg T d))
    (e : Ext.{u} X Y (n + 1)) :
    ∃ γ : Ext.{u} (syzΩ X) Y n,
      (syzSES_shortExact X).extClass.comp γ (add_comm 1 n) = e := by
  have : Projective (syzP X) := syzP_projective X
  have heP : (Ext.mk₀ (syzπ X)).comp e (zero_add (n + 1)) = 0 :=
    Ext.eq_zero_of_projective _
  exact Ext.contravariant_sequence_exact₃ (syzSES_shortExact X) Y e heP (add_comm 1 n)

/-- Inductive step from degree `n` to `n + 1` via `syzSES X`. -/
noncomputable def extToDerivedStep (n : ℕ)
    (prev : ∀ X Y : ModuleCat.{u} (LineAlg T d),
      Ext.{u} X Y n →+ ((toD T d).obj X ⟶ ((toD T d).obj Y)⟦(n : ℤ)⟧))
    (hprev0 : ∀ (X Y : ModuleCat.{u} (LineAlg T d)) (γ : Ext.{u} (syzΩ X) Y n),
      (syzSES_shortExact X).extClass.comp γ (add_comm 1 n) = 0 →
      toDδ (syzSES_shortExact X) ≫ (prev (syzΩ X) Y γ)⟦(1 : ℤ)⟧' ≫
        (shiftStep ((toD T d).obj Y) n).hom = 0)
    (X Y : ModuleCat.{u} (LineAlg T d)) :
    Ext.{u} X Y (n + 1) →+ ((toD T d).obj X ⟶ ((toD T d).obj Y)⟦((n + 1 : ℕ) : ℤ)⟧) :=
  let hsurj := syzSES_extClass_surj (T := T) (d := d) n X Y
  have hwelldef : ∀ (γ₁ γ₂ : Ext.{u} (syzΩ X) Y n),
      (syzSES_shortExact X).extClass.comp γ₁ (add_comm 1 n) =
        (syzSES_shortExact X).extClass.comp γ₂ (add_comm 1 n) →
      toDδ (syzSES_shortExact X) ≫ (prev (syzΩ X) Y γ₁)⟦(1 : ℤ)⟧' ≫
          (shiftStep ((toD T d).obj Y) n).hom =
        toDδ (syzSES_shortExact X) ≫ (prev (syzΩ X) Y γ₂)⟦(1 : ℤ)⟧' ≫
          (shiftStep ((toD T d).obj Y) n).hom := by
    intro γ₁ γ₂ hEq
    have hsub : (syzSES_shortExact X).extClass.comp (γ₁ - γ₂) (add_comm 1 n) = 0 := by
      rw [ext_comp_sub, hEq, sub_self]
    have h0 := hprev0 X Y (γ₁ - γ₂) hsub
    rw [map_sub] at h0
    have hsub1 : ((prev (syzΩ X) Y) γ₁ - (prev (syzΩ X) Y) γ₂)⟦(1 : ℤ)⟧' =
        ((prev (syzΩ X) Y) γ₁)⟦(1 : ℤ)⟧' - ((prev (syzΩ X) Y) γ₂)⟦(1 : ℤ)⟧' :=
      (CategoryTheory.shiftFunctor (derivedCategory' T) (1 : ℤ)).map_sub
    rw [hsub1, Preadditive.sub_comp, Preadditive.comp_sub] at h0
    exact sub_eq_zero.mp h0
  { toFun := fun e ↦
      let γ := Classical.choose (hsurj e)
      toDδ (syzSES_shortExact X) ≫ (prev (syzΩ X) Y γ)⟦(1 : ℤ)⟧' ≫
        (shiftStep ((toD T d).obj Y) n).hom
    map_zero' := by
      have h := hwelldef (Classical.choose (hsurj 0)) 0 (by
        rw [Classical.choose_spec (hsurj 0), Ext.comp_zero])
      have hz1 : ((0 : (toD T d).obj (syzΩ X) ⟶ ((toD T d).obj Y)⟦(n : ℤ)⟧))⟦(1 : ℤ)⟧' = 0 :=
        (CategoryTheory.shiftFunctor (derivedCategory' T) (1 : ℤ)).map_zero _ _
      rw [h, map_zero, hz1, zero_comp, comp_zero]
    map_add' := fun e₁ e₂ ↦ by
      have h := hwelldef (Classical.choose (hsurj (e₁ + e₂)))
        (Classical.choose (hsurj e₁) + Classical.choose (hsurj e₂)) (by
          rw [Ext.comp_add, Classical.choose_spec (hsurj (e₁ + e₂)),
            Classical.choose_spec (hsurj e₁), Classical.choose_spec (hsurj e₂)])
      have ha1 : ((prev (syzΩ X) Y) (Classical.choose (hsurj e₁)) +
          (prev (syzΩ X) Y) (Classical.choose (hsurj e₂)))⟦(1 : ℤ)⟧' =
          ((prev (syzΩ X) Y) (Classical.choose (hsurj e₁)))⟦(1 : ℤ)⟧' +
          ((prev (syzΩ X) Y) (Classical.choose (hsurj e₂)))⟦(1 : ℤ)⟧' :=
        (CategoryTheory.shiftFunctor (derivedCategory' T) (1 : ℤ)).map_add
      rw [h, map_add, ha1, Preadditive.add_comp, Preadditive.comp_add] }

lemma extToDerivedZero_kill_ker (X Y : ModuleCat.{u} (LineAlg T d))
    (γ : Ext.{u} (syzΩ X) Y 0)
    (hγ : (syzSES_shortExact X).extClass.comp γ (add_comm 1 0) = 0) :
    toDδ (syzSES_shortExact X) ≫ (extToDerivedZero (syzΩ X) Y γ)⟦(1 : ℤ)⟧' ≫
      (shiftStep ((toD T d).obj Y) 0).hom = 0 := by
  obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₁ (syzSES_shortExact X) Y γ
    (add_comm 1 0) hγ
  have hγeq : Ext.homEquiv₀ γ = syzι X ≫ Ext.homEquiv₀ β := by
    apply Ext.homEquiv₀.symm.injective
    change Ext.mk₀ (Ext.homEquiv₀ γ) = Ext.mk₀ (syzι X ≫ Ext.homEquiv₀ β)
    rw [Ext.mk₀_homEquiv₀_apply, ← hβ, ← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
  dsimp only [extToDerivedZero, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [hγeq, (toD T d).map_comp, Category.assoc,
    (CategoryTheory.shiftFunctor (derivedCategory' T) (1 : ℤ)).map_comp,
    Category.assoc, ← Category.assoc (toDδ (syzSES_shortExact X))]
  have hzero : toDδ (syzSES_shortExact X) ≫ ((toD T d).map (syzι X))⟦(1 : ℤ)⟧' = 0 :=
    comp_distTriang_mor_zero₃₁ _ (toD_distinguished (syzSES_shortExact X))
  rw [hzero, zero_comp]

lemma extToDerivedSucc_kill_ker (m : ℕ)
    (f : ∀ X Y : ModuleCat.{u} (LineAlg T d),
      Ext.{u} X Y (m + 1) →+ ((toD T d).obj X ⟶ ((toD T d).obj Y)⟦((m + 1 : ℕ) : ℤ)⟧))
    (X Y : ModuleCat.{u} (LineAlg T d))
    (γ : Ext.{u} (syzΩ X) Y (m + 1))
    (hγ : (syzSES_shortExact X).extClass.comp γ (add_comm 1 (m + 1)) = 0) :
    toDδ (syzSES_shortExact X) ≫ (f (syzΩ X) Y γ)⟦(1 : ℤ)⟧' ≫
      (shiftStep ((toD T d).obj Y) (m + 1)).hom = 0 := by
  have : Projective (syzP X) := syzP_projective X
  obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₁ (syzSES_shortExact X) Y γ
    (add_comm 1 (m + 1)) hγ
  have hβ0 : β = 0 := Ext.eq_zero_of_projective β
  rw [hβ0, Ext.comp_zero] at hβ
  rw [← hβ, map_zero, Functor.map_zero (CategoryTheory.shiftFunctor (derivedCategory' T) (1 : ℤ)),
    zero_comp, comp_zero]

/-- Recursive family of comparison homomorphisms
`Ext^n_Γ(X, Y) →+ Hom_{D(T)}(toDG X, (toDG Y)[n])`. -/
noncomputable def extToDerivedAux :
    ∀ (n : ℕ) (X Y : ModuleCat.{u} (LineAlg T d)),
      Ext.{u} X Y n →+ ((toD T d).obj X ⟶ ((toD T d).obj Y)⟦(n : ℤ)⟧)
  | 0 => extToDerivedZero
  | 1 => extToDerivedStep 0 extToDerivedZero extToDerivedZero_kill_ker
  | m + 2 =>
    let prev := extToDerivedAux (m + 1)
    extToDerivedStep (m + 1) prev (extToDerivedSucc_kill_ker m prev)

/-- The comparison homomorphism `Ext^n_Γ(X, Y) →+ Hom_{D(T)}(toDG X, (toDG Y)[n])`. -/
noncomputable abbrev extToDerived (n : ℕ) {X Y : ModuleCat.{u} (LineAlg T d)} :
    Ext.{u} X Y n →+ ((toD T d).obj X ⟶ ((toD T d).obj Y)⟦(n : ℤ)⟧) :=
  extToDerivedAux n X Y

lemma extToDerived_zero_mk₀ {X Y : ModuleCat.{u} (LineAlg T d)} (f : X ⟶ Y) :
    extToDerived 0 (Ext.mk₀ f) =
      (toD T d).map f ≫ (shiftFunctorZero (derivedCategory' T) ℤ).inv.app ((toD T d).obj Y) := by
  change (toD T d).map (Ext.homEquiv₀ (Ext.mk₀ f)) ≫ _ = _
  have h : Ext.homEquiv₀ (Ext.mk₀ f) = f := Ext.homEquiv₀.symm.injective (by simp)
  rw [h]

private lemma extToDerivedStep_spec (n : ℕ)
    (prev : ∀ X Y : ModuleCat.{u} (LineAlg T d),
      Ext.{u} X Y n →+ ((toD T d).obj X ⟶ ((toD T d).obj Y)⟦(n : ℤ)⟧))
    (hprev0 : ∀ (X Y : ModuleCat.{u} (LineAlg T d)) (γ : Ext.{u} (syzΩ X) Y n),
      (syzSES_shortExact X).extClass.comp γ (add_comm 1 n) = 0 →
      toDδ (syzSES_shortExact X) ≫ (prev (syzΩ X) Y γ)⟦(1 : ℤ)⟧' ≫
        (shiftStep ((toD T d).obj Y) n).hom = 0)
    (X Y : ModuleCat.{u} (LineAlg T d)) (γ : Ext.{u} (syzΩ X) Y n) :
    extToDerivedStep n prev hprev0 X Y ((syzSES_shortExact X).extClass.comp γ (add_comm 1 n)) =
      toDδ (syzSES_shortExact X) ≫ (prev (syzΩ X) Y γ)⟦(1 : ℤ)⟧' ≫
        (shiftStep ((toD T d).obj Y) n).hom := by
  unfold extToDerivedStep
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  set γ' := Classical.choose
    (syzSES_extClass_surj (T := T) (d := d) n X Y
      ((syzSES_shortExact X).extClass.comp γ (add_comm 1 n)))
  have hγ' : (syzSES_shortExact X).extClass.comp γ' (add_comm 1 n) =
      (syzSES_shortExact X).extClass.comp γ (add_comm 1 n) :=
    Classical.choose_spec
      (syzSES_extClass_surj (T := T) (d := d) n X Y
        ((syzSES_shortExact X).extClass.comp γ (add_comm 1 n)))
  have hsub : (syzSES_shortExact X).extClass.comp (γ' - γ) (add_comm 1 n) = 0 := by
    rw [ext_comp_sub, hγ', sub_self]
  have h0 := hprev0 X Y (γ' - γ) hsub
  rw [map_sub] at h0
  have hsub1 : ((prev (syzΩ X) Y) γ' - (prev (syzΩ X) Y) γ)⟦(1 : ℤ)⟧' =
      ((prev (syzΩ X) Y) γ')⟦(1 : ℤ)⟧' - ((prev (syzΩ X) Y) γ)⟦(1 : ℤ)⟧' :=
    (CategoryTheory.shiftFunctor (derivedCategory' T) (1 : ℤ)).map_sub
  rw [hsub1, Preadditive.sub_comp, Preadditive.comp_sub] at h0
  exact sub_eq_zero.mp h0

lemma extToDerived_syz_spec (n : ℕ) {X Y : ModuleCat.{u} (LineAlg T d)}
    (γ : Ext.{u} (syzΩ X) Y n) :
    extToDerived (n + 1) ((syzSES_shortExact X).extClass.comp γ (add_comm 1 n)) =
      toDδ (syzSES_shortExact X) ≫ (extToDerived n γ)⟦(1 : ℤ)⟧' ≫
        (shiftStep ((toD T d).obj Y) n).hom := by
  cases n with
  | zero => exact extToDerivedStep_spec 0 extToDerivedZero extToDerivedZero_kill_ker X Y γ
  | succ m =>
    exact extToDerivedStep_spec (m + 1) (extToDerivedAux (m + 1))
      (extToDerivedSucc_kill_ker m (extToDerivedAux (m + 1))) X Y γ

/-- Naturality of `extToDerived n` in the second variable `Y`. -/
lemma extToDerived_natural_right :
    ∀ (n : ℕ) {X Y₁ Y₂ : ModuleCat.{u} (LineAlg T d)} (e : Ext.{u} X Y₁ n) (g : Y₁ ⟶ Y₂),
      extToDerived n (e.comp (Ext.mk₀ g) (add_zero n)) =
        extToDerived n e ≫ ((toD T d).map g)⟦(n : ℤ)⟧'
  | 0, X, Y₁, Y₂, e, g => by
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y₁).2 e
    rw [Ext.mk₀_comp_mk₀, extToDerived_zero_mk₀, extToDerived_zero_mk₀, Functor.map_comp,
      Category.assoc]
    have hnat : (toD T d).map g ≫ (shiftFunctorZero (derivedCategory' T) ℤ).inv.app ((toD T d).obj Y₂) =
        (shiftFunctorZero (derivedCategory' T) ℤ).inv.app ((toD T d).obj Y₁) ≫
          ((toD T d).map g)⟦(0 : ℤ)⟧' :=
      (shiftFunctorZero (derivedCategory' T) ℤ).inv.naturality ((toD T d).map g)
    simp only [Nat.cast_zero, Category.assoc]
    exact congrArg ((toD T d).map f ≫ ·) hnat
  | n + 1, X, Y₁, Y₂, e, g => by
    have : Projective (syzP X) := syzP_projective X
    have heP : (Ext.mk₀ (syzπ X)).comp e (zero_add (n + 1)) = 0 := Ext.eq_zero_of_projective _
    obtain ⟨γ, rfl⟩ := Ext.contravariant_sequence_exact₃ (syzSES_shortExact X) Y₁ e heP
      (add_comm 1 n)
    rw [Ext.comp_assoc (syzSES_shortExact X).extClass γ (Ext.mk₀ g) (add_comm 1 n) (add_zero n)
        (add_comm 1 n),
      extToDerived_syz_spec n, extToDerived_syz_spec n,
      extToDerived_natural_right n γ g, Functor.map_comp, Category.assoc, Category.assoc,
      shiftStep_naturality, Category.assoc]

/-- Naturality of `extToDerived n` in the first variable `X`. -/
lemma extToDerived_natural_left :
    ∀ (n : ℕ) {X₁ X₂ Y : ModuleCat.{u} (LineAlg T d)} (f : X₁ ⟶ X₂) (e : Ext.{u} X₂ Y n),
      extToDerived n ((Ext.mk₀ f).comp e (zero_add n)) =
        (toD T d).map f ≫ extToDerived n e
  | 0, X₁, X₂, Y, f, e => by
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective X₂ Y).2 e
    rw [Ext.mk₀_comp_mk₀, extToDerived_zero_mk₀, extToDerived_zero_mk₀, Functor.map_comp,
      Category.assoc]
  | n + 1, X₁, X₂, Y, f, e => by
    haveI : Projective (syzP X₁) := syzP_projective X₁
    haveI : Projective (syzP X₂) := syzP_projective X₂
    have heP : (Ext.mk₀ (syzπ X₂)).comp e (zero_add (n + 1)) = 0 := Ext.eq_zero_of_projective _
    obtain ⟨γ, rfl⟩ := Ext.contravariant_sequence_exact₃ (syzSES_shortExact X₂) Y e heP
      (add_comm 1 n)
    obtain ⟨φ, hφ₃⟩ := exists_shortComplexHom_of_projective (syzSES_shortExact X₁)
      (syzSES_shortExact X₂) f
    have hnat := ShortComplex.ShortExact.extClass_naturality
      (syzSES_shortExact X₁) (syzSES_shortExact X₂) φ
    rw [hφ₃] at hnat
    rw [← Ext.comp_assoc (Ext.mk₀ f) (syzSES_shortExact X₂).extClass γ (zero_add 1) (add_comm 1 n)
        (add_comm 1 n),
      ← hnat,
      Ext.comp_assoc (syzSES_shortExact X₁).extClass (Ext.mk₀ φ.τ₁) γ (add_zero 1) (zero_add n)
        (add_comm 1 n),
      extToDerived_syz_spec n, extToDerived_syz_spec n,
      extToDerived_natural_left n φ.τ₁ γ, Functor.map_comp, Category.assoc,
      ← Category.assoc (toDδ (syzSES_shortExact X₁)),
      toDδ_naturality (syzSES_shortExact X₁) (syzSES_shortExact X₂) φ, hφ₃, Category.assoc]

/-- Contravariant `δ`-compatibility of `extToDerived` with ANY short exact sequence `S`. -/
lemma extToDerived_contravariant_δ (n : ℕ)
    {S : ShortComplex (ModuleCat.{u} (LineAlg T d))} (hS : S.ShortExact)
    {Y : ModuleCat.{u} (LineAlg T d)} (γ : Ext.{u} S.X₁ Y n) :
    extToDerived (n + 1) (hS.extClass.comp γ (add_comm 1 n)) =
      toDδ hS ≫ (extToDerived n γ)⟦(1 : ℤ)⟧' ≫ (shiftStep ((toD T d).obj Y) n).hom := by
  haveI : Projective (syzP S.X₃) := syzP_projective S.X₃
  obtain ⟨φ, hφ₃⟩ := exists_shortComplexHom_of_projective (syzSES_shortExact S.X₃) hS (𝟙 S.X₃)
  have hnat := ShortComplex.ShortExact.extClass_naturality (syzSES_shortExact S.X₃) hS φ
  rw [hφ₃, Ext.mk₀_id_comp] at hnat
  rw [← hnat,
    Ext.comp_assoc (syzSES_shortExact S.X₃).extClass (Ext.mk₀ φ.τ₁) γ (add_zero 1) (zero_add n)
      (add_comm 1 n),
    extToDerived_syz_spec n, extToDerived_natural_left n φ.τ₁ γ,
    Functor.map_comp, Category.assoc, ← Category.assoc (toDδ (syzSES_shortExact S.X₃)),
    toDδ_naturality (syzSES_shortExact S.X₃) hS φ, hφ₃, (toD T d).map_id, Category.id_comp]

/-- Covariant `δ`-compatibility of `extToDerived` with ANY short exact sequence `S` in the
second variable. -/
lemma extToDerived_covariant_δ :
    ∀ (n : ℕ) {X : ModuleCat.{u} (LineAlg T d)}
      {S : ShortComplex (ModuleCat.{u} (LineAlg T d))} (hS : S.ShortExact)
      (e : Ext.{u} X S.X₃ n),
      extToDerived (n + 1) (e.comp hS.extClass rfl) =
        extToDerived n e ≫ (toDδ hS)⟦(n : ℤ)⟧' ≫ (shiftStepRight ((toD T d).obj S.X₁) n).hom
  | 0, X, S, hS, e => by
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X S.X₃).2 e
    have h1 : (Ext.mk₀ f).comp hS.extClass rfl =
        (Ext.mk₀ f).comp (hS.extClass.comp (Ext.mk₀ (𝟙 S.X₁)) (add_comm 1 0)) (zero_add 1) := by
      rw [Ext.comp_mk₀_id]
    rw [h1, extToDerived_natural_left 1 f, extToDerived_contravariant_δ 0 hS,
      extToDerived_zero_mk₀ (𝟙 S.X₁), (toD T d).map_id, Category.id_comp, shiftStep_zero,
      Category.comp_id, extToDerived_zero_mk₀ f, Category.assoc]
    have hnat : toDδ hS ≫ (shiftFunctorZero (derivedCategory' T) ℤ).inv.app (((toD T d).obj S.X₁)⟦(1 : ℤ)⟧) =
        (shiftFunctorZero (derivedCategory' T) ℤ).inv.app ((toD T d).obj S.X₃) ≫
          (toDδ hS)⟦(0 : ℤ)⟧' :=
      (shiftFunctorZero (derivedCategory' T) ℤ).inv.naturality (toDδ hS)
    change (toD T d).map f ≫ toDδ hS =
      (toD T d).map f ≫ (shiftFunctorZero (derivedCategory' T) ℤ).inv.app ((toD T d).obj S.X₃) ≫
        (toDδ hS)⟦(0 : ℤ)⟧' ≫ (shiftStepRight ((toD T d).obj S.X₁) 0).hom
    rw [← Category.assoc ((shiftFunctorZero (derivedCategory' T) ℤ).inv.app _), ← hnat,
      Category.assoc, shiftStepRight_zero, Category.comp_id]
  | n + 1, X, S, hS, e => by
    have : Projective (syzP X) := syzP_projective X
    have heP : (Ext.mk₀ (syzπ X)).comp e (zero_add (n + 1)) = 0 := Ext.eq_zero_of_projective _
    obtain ⟨γ, rfl⟩ := Ext.contravariant_sequence_exact₃ (syzSES_shortExact X) S.X₃ e heP
      (add_comm 1 n)
    rw [Ext.comp_assoc (syzSES_shortExact X).extClass γ hS.extClass (add_comm 1 n) rfl
        (add_comm 1 (n + 1)),
      extToDerived_syz_spec (n + 1), extToDerived_covariant_δ n hS γ,
      extToDerived_syz_spec n]
    simp only [Functor.map_comp, Category.assoc]
    congr 1; congr 1
    rw [shiftStepRight_shiftStep_assoc, ← Category.assoc,
      shiftStep_naturality (toDδ hS) n, Category.assoc]

/-! ### Base case: bijectivity of `extToDerived n` for layer-`0` targets -/

/-- `Hom_{D(T)}(toDG (Fin N → Γ), (toDG S)[n + 1]) = 0` for any finite `N`, any layer-`0` `S`,
and any `n : ℕ`. -/
lemma hom_derivedCategory_finFree_layerZero_pos_eq_zero
    (N : ℕ) (S : ModuleCat.{u} (LineAlg T d)) (hS : IsLayerZero S) (n : ℕ) :
    Subsingleton
      ((toD T d).obj (ModuleCat.of (LineAlg T d) (Fin N → LineAlg T d)) ⟶
        ((toD T d).obj S)⟦((n + 1 : ℕ) : ℤ)⟧) := by
  induction N with
  | zero =>
    refine subsingleton_of_forall_eq 0 fun f ↦ ?_
    have h0 : IsZero (ModuleCat.of (LineAlg T d) (Fin 0 → LineAlg T d)) :=
      (IsZero.iff_id_eq_zero _).mpr (ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ funext fun i ↦
        Fin.elim0 i)
    exact ((toD T d).map_isZero h0).eq_of_src f 0
  | succ N ih =>
    let ΓMod := ModuleCat.of (LineAlg T d) (LineAlg T d)
    let FN := ModuleCat.of (LineAlg T d) (Fin N → LineAlg T d)
    let FN1 := ModuleCat.of (LineAlg T d) (Fin (N + 1) → LineAlg T d)
    let inc : ΓMod ⟶ FN1 :=
      ModuleCat.ofHom
        { toFun := fun a i ↦ Fin.cases a (fun _ ↦ 0) i
          map_add' := fun a b ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ (add_zero 0).symm) i
          map_smul' := fun r a ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ (smul_zero r).symm) i }
    let pr : FN1 ⟶ FN :=
      ModuleCat.ofHom
        { toFun := fun f i ↦ f i.succ
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    let ses : ShortComplex (ModuleCat.{u} (LineAlg T d)) :=
      { X₁ := ΓMod, X₂ := FN1, X₃ := FN, f := inc, g := pr
        zero := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ funext fun _ ↦ rfl }
    have hses : ses.ShortExact := by
      have hinj : Function.Injective ses.f := fun a b h ↦ congrFun h 0
      have hsurj : Function.Surjective ses.g := fun f ↦
        ⟨Fin.cases 0 f, funext fun _ ↦ rfl⟩
      have : Mono ses.f := (ModuleCat.mono_iff_injective ses.f).mpr hinj
      have : Epi ses.g := (ModuleCat.epi_iff_surjective ses.g).mpr hsurj
      have hex : ses.Exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        intro v hv
        refine ⟨v 0, funext fun i ↦ ?_⟩
        refine Fin.cases rfl (fun j ↦ ?_) i
        exact (congrFun hv j).symm
      exact ShortComplex.ShortExact.mk hex
    have hdist := toD_distinguished hses
    have : Subsingleton ((toD T d).obj ΓMod ⟶ ((toD T d).obj S)⟦((n + 1 : ℕ) : ℤ)⟧) :=
      hom_derivedCategory_regular_layerZero_pos_eq_zero S hS n
    have : Subsingleton ((toD T d).obj FN ⟶ ((toD T d).obj S)⟦((n + 1 : ℕ) : ℤ)⟧) := ih
    refine subsingleton_of_forall_eq 0 fun f ↦ ?_
    have hf1 : (toD T d).map ses.f ≫ f = 0 := Subsingleton.elim _ 0
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hdist f hf1
    dsimp only [Triangle.mk] at g hg
    have hg0 : g = 0 := Subsingleton.elim g 0
    rw [hg, hg0, comp_zero]

private lemma isFiniteDimMod_finFree [Module.Finite k T.A] (N : ℕ) :
    LineAlg.IsFiniteDimMod (T := T) (d := d)
      (ModuleCat.of (LineAlg T d) (Fin N → LineAlg T d)) := by
  have hpi : @Module.Finite k (Fin N → LineAlg T d) _ _ (Pi.module _ _ _) := by
    have : Module.Finite k (LineAlg T d) := inferInstance
    exact Module.Finite.pi
  have hmodEq : Module.compHom (Fin N → LineAlg T d) (algebraMap k (LineAlg T d)) =
      Pi.module (Fin N) (fun _ ↦ LineAlg T d) k := by
    apply Module.ext
    funext c v i
    change algebraMap k (LineAlg T d) c * v i = c • v i
    rw [Algebra.smul_def]
  change @Module.Finite k (Fin N → LineAlg T d) _ _
    (Module.compHom (Fin N → LineAlg T d) (algebraMap k (LineAlg T d)))
  rw [hmodEq]
  exact hpi

/-- For every finite-dimensional `Γ`-module `X`, there is a short exact sequence
`0 → Ω → (Fin N → Γ) → X → 0` where `Ω` is finite-dimensional. -/
lemma exists_finFree_presentation [Module.Finite k T.A]
    (X : ModuleCat.{u} (LineAlg T d)) (hXfin : LineAlg.IsFiniteDimMod X) :
    ∃ (N : ℕ) (S : ShortComplex (ModuleCat.{u} (LineAlg T d))),
      S.X₂ = ModuleCat.of (LineAlg T d) (Fin N → LineAlg T d) ∧ S.X₃ = X ∧
      S.ShortExact ∧ LineAlg.IsFiniteDimMod S.X₁ := by
  letI : Module k X := Module.compHom X (algebraMap k (LineAlg T d))
  haveI : Module.Finite k X := hXfin
  let N := Module.finrank k X
  let b : Module.Basis (Fin N) k X := Module.finBasis k X
  let P : ModuleCat.{u} (LineAlg T d) := ModuleCat.of (LineAlg T d) (Fin N → LineAlg T d)
  let π : P ⟶ X :=
    ModuleCat.ofHom
      { toFun := fun v ↦ ∑ i : Fin N, v i • b i
        map_add' := fun v w ↦ by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun a v ↦ by
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  have hsurj : Function.Surjective π := by
    intro x
    refine ⟨fun i ↦ algebraMap k (LineAlg T d) (b.repr x i), ?_⟩
    change ∑ i : Fin N, algebraMap k (LineAlg T d) (b.repr x i) • b i = x
    exact b.sum_repr x
  let Ω : ModuleCat.{u} (LineAlg T d) := ModuleCat.of (LineAlg T d) (LinearMap.ker π.hom)
  let ι : Ω ⟶ P := ModuleCat.ofHom (LinearMap.ker π.hom).subtype
  let S : ShortComplex (ModuleCat.{u} (LineAlg T d)) :=
    { X₁ := Ω, X₂ := P, X₃ := X, f := ι, g := π
      zero := by ext x; exact x.2 }
  have hS : S.ShortExact := by
    have : Mono S.f := (ModuleCat.mono_iff_injective ι).mpr Subtype.val_injective
    have : Epi S.g := (ModuleCat.epi_iff_surjective π).mpr hsurj
    have hex : S.Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro y hy
      exact ⟨⟨y, hy⟩, rfl⟩
    exact ShortComplex.ShortExact.mk hex
  have hΩfin : LineAlg.IsFiniteDimMod Ω := by
    letI : Module k P := Module.compHom P (algebraMap k (LineAlg T d))
    letI : Module k Ω := Module.compHom Ω (algebraMap k (LineAlg T d))
    haveI : Module.Finite k P := isFiniteDimMod_finFree N
    let ιK : Ω →ₗ[k] P :=
      { toFun := ι
        map_add' := map_add ι.hom
        map_smul' := fun c x ↦ map_smul ι.hom (algebraMap k (LineAlg T d) c) x }
    exact Module.Finite.of_injective ιK Subtype.val_injective
  exact ⟨N, S, rfl, rfl, hS, hΩfin⟩

/-- **Base case of Claim 115 §2**: for every finite-dimensional `Γ`-module `X`, every layer-`0`
module `S`, and every `n : ℕ`, `extToDerived n : Ext^n_Γ(X, S) → Hom_{D(T)}(toDG X, (toDG S)[n])`
is **bijective**. -/
lemma extToDerived_bijective_of_layerZero [Module.Finite k T.A] :
    ∀ (n : ℕ) (X S : ModuleCat.{u} (LineAlg T d)),
      LineAlg.IsFiniteDimMod X → IsLayerZero S →
      Function.Bijective (extToDerived n (T := T) (d := d) (X := X) (Y := S))
  | 0, X, S, _, hS => by
    have h1 := toDerivedCategory'_toDG_map_bijective_of_layerZero X S hS
    have h2 : Function.Bijective (fun f : (toD T d).obj X ⟶ (toD T d).obj S ↦
        f ≫ (shiftFunctorZero (derivedCategory' T) ℤ).inv.app ((toD T d).obj S)) :=
      ⟨fun f₁ f₂ h ↦ (cancel_mono _).mp h,
        fun g ↦ ⟨g ≫ (shiftFunctorZero (derivedCategory' T) ℤ).hom.app ((toD T d).obj S), by simp⟩⟩
    change Function.Bijective
      (((fun f : (toD T d).obj X ⟶ (toD T d).obj S ↦
          f ≫ (shiftFunctorZero (derivedCategory' T) ℤ).inv.app ((toD T d).obj S)) ∘
        (fun f : X ⟶ S ↦ (toD T d).map f)) ∘ Ext.homEquiv₀)
    exact (h2.comp h1).comp Ext.homEquiv₀.bijective
  | n + 1, X, S, hXfin, hS => by
    obtain ⟨N, ses, hX₂, hX₃, hses, hΩfin⟩ := exists_finFree_presentation X hXfin
    subst hX₃
    have hPproj : Projective ses.X₂ := by
      rw [hX₂]
      haveI : Module.Projective (LineAlg T d) (Fin N → LineAlg T d) :=
        Module.Projective.of_basis (Pi.basisFun (LineAlg T d) (Fin N))
      exact ModuleCat.projective_of_categoryTheory_projective (R := LineAlg T d)
        (P := ModuleCat.of (LineAlg T d) (Fin N → LineAlg T d))
    have hPfin : LineAlg.IsFiniteDimMod ses.X₂ := by
      rw [hX₂]; exact isFiniteDimMod_finFree N
    have hIH_Ω := extToDerived_bijective_of_layerZero n ses.X₁ S hΩfin hS
    have hIH_P := extToDerived_bijective_of_layerZero n ses.X₂ S hPfin hS
    have hdist := toD_distinguished hses
    have hD_pos : Subsingleton ((toD T d).obj ses.X₂ ⟶ ((toD T d).obj S)⟦((n + 1 : ℕ) : ℤ)⟧) := by
      rw [hX₂]
      exact hom_derivedCategory_finFree_layerZero_pos_eq_zero N S hS n
    have hD_surj : ∀ α : (toD T d).obj ses.X₃ ⟶ ((toD T d).obj S)⟦((n + 1 : ℕ) : ℤ)⟧,
        ∃ β : (toD T d).obj ses.X₁ ⟶ ((toD T d).obj S)⟦(n : ℤ)⟧,
          toDδ hses ≫ β⟦(1 : ℤ)⟧' ≫ (shiftStep ((toD T d).obj S) n).hom = α := by
      intro α
      have hα0 : (toD T d).map ses.g ≫ α = 0 := Subsingleton.elim _ 0
      obtain ⟨u, hu⟩ := Triangle.yoneda_exact₃ _ hdist α hα0
      let u' : ((toD T d).obj ses.X₁)⟦(1 : ℤ)⟧ ⟶ (((toD T d).obj S)⟦(n : ℤ)⟧)⟦(1 : ℤ)⟧ :=
        u ≫ (shiftStep ((toD T d).obj S) n).inv
      obtain ⟨β, hβ⟩ := (CategoryTheory.shiftFunctor (derivedCategory' T) (1 : ℤ)).map_surjective u'
      refine ⟨β, ?_⟩
      rw [hβ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact hu.symm
    have hD_ker : ∀ β : (toD T d).obj ses.X₁ ⟶ ((toD T d).obj S)⟦(n : ℤ)⟧,
        toDδ hses ≫ β⟦(1 : ℤ)⟧' ≫ (shiftStep ((toD T d).obj S) n).hom = 0 →
        ∃ γ : (toD T d).obj ses.X₂ ⟶ ((toD T d).obj S)⟦(n : ℤ)⟧,
          (toD T d).map ses.f ≫ γ = β := by
      intro β hβ
      have hrot := rot_of_distTriang _ hdist
      have hβ' : toDδ hses ≫ β⟦(1 : ℤ)⟧' = 0 := by
        rw [← cancel_mono (shiftStep ((toD T d).obj S) n).hom, Category.assoc, hβ, zero_comp]
      have hβ'' : (-toDδ hses) ≫ β⟦(1 : ℤ)⟧' = 0 := by rw [Preadditive.neg_comp, hβ', neg_zero]
      obtain ⟨w, hw⟩ := Triangle.yoneda_exact₂ _ (rot_of_distTriang _ hrot) (β⟦(1 : ℤ)⟧') (by
        simpa [Triangle.rotate] using hβ'')
      obtain ⟨γ₀, hγ₀⟩ := (CategoryTheory.shiftFunctor (derivedCategory' T) (1 : ℤ)).map_surjective w
      refine ⟨-γ₀, ?_⟩
      apply (CategoryTheory.shiftFunctor (derivedCategory' T) (1 : ℤ)).map_injective
      have hmap : ((toD T d).map ses.f ≫ (-γ₀))⟦(1 : ℤ)⟧' =
          -((toD T d).map ses.f)⟦(1 : ℤ)⟧' ≫ w := by
        rw [Preadditive.comp_neg,
          (CategoryTheory.shiftFunctor (derivedCategory' T) (1 : ℤ)).map_neg,
          (CategoryTheory.shiftFunctor (derivedCategory' T) (1 : ℤ)).map_comp,
          hγ₀]
      rw [hmap]
      simpa [Triangle.rotate] using hw.symm
    constructor
    · intro e₁ e₂ hEq
      have hsub : extToDerived (n + 1) (e₁ - e₂) = 0 := by rw [map_sub, hEq, sub_self]
      have heP : (Ext.mk₀ ses.g).comp (e₁ - e₂) (zero_add (n + 1)) = 0 :=
        Ext.eq_zero_of_projective _
      obtain ⟨c, hc⟩ := Ext.contravariant_sequence_exact₃ hses S (e₁ - e₂) heP (add_comm 1 n)
      rw [← hc, extToDerived_contravariant_δ n hses c] at hsub
      obtain ⟨γD, hγD⟩ := hD_ker (extToDerived n c) hsub
      obtain ⟨γE, hγE⟩ := hIH_P.2 γD
      have hc' : c = (Ext.mk₀ ses.f).comp γE (zero_add n) := by
        apply hIH_Ω.1
        rw [extToDerived_natural_left n ses.f γE, hγE, hγD]
      have h0 : e₁ - e₂ = 0 := by
        rw [← hc, hc', ← Ext.comp_assoc hses.extClass (Ext.mk₀ ses.f) γE (add_zero 1)
          (zero_add n) (add_comm 1 n), hses.extClass_comp, Ext.zero_comp]
      exact sub_eq_zero.mp h0
    · intro α
      obtain ⟨β, hβ⟩ := hD_surj α
      obtain ⟨c, hc⟩ := hIH_Ω.2 β
      refine ⟨hses.extClass.comp c (add_comm 1 n), ?_⟩
      rw [extToDerived_contravariant_δ n hses c, hc, hβ]

end ExtToDerived

end IntegralARC.Line
