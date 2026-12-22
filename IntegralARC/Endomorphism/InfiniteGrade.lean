module

public import IntegralARC.Statement
public import IntegralARC.Endomorphism.ExtVanishing
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Infinite grade and infinite projective dimension

We prove two foundational homological lemmas over any associative ring `A`:
1. A nonzero left `A`-module of infinite grade (`Ext^n_A(M, A) = 0` for all `n ≥ 0`) is not
   projective (`not_projective_of_infiniteGrade`).
2. Over an `R`-algebra `A` that is finitely generated and projective over a commutative ring `R`,
   any `A`-module `M` that is finitely generated and projective over `R`, has finite projective
   dimension over `A`, and satisfies `Ext^{n+1}_A(M, A) = 0` for all `n : ℕ` is projective
   (`projective_of_hasProjectiveDimensionLE_of_ext_regular_zero`). Consequently, any nonprojective
   such module has `projectiveDimension M = ⊤`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Endomorphism

open CategoryTheory CategoryTheory.Abelian

universe u

/-- A left `A`-module `M` has infinite grade if `Ext^n_A(M, A) = 0` for all `n : ℕ`. -/
def InfiniteGrade (A : Type u) [Ring A] (M : ModuleCat.{u} A) : Prop :=
  ∀ n : ℕ, Subsingleton (Ext M (ModuleCat.of A A) n)

lemma hom_eq_zero_of_ext_zero_subsingleton {A : Type u} [Ring A]
    {M N : ModuleCat.{u} A} (h : Subsingleton (Ext M N 0)) (f : M ⟶ N) : f = 0 := by
  apply Ext.homEquiv₀.symm.injective
  exact h.elim _ _

lemma not_projective_of_infiniteGrade {A : Type u} [Ring A]
    {M : Type u} [AddCommGroup M] [Module A M] [Nontrivial M]
    (h : InfiniteGrade A (ModuleCat.of A M)) : ¬ Module.Projective A M := by
  intro hP
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (Finsupp.linearCombination A (id : M → M)) LinearMap.id
    (fun m ↦ ⟨Finsupp.single m 1, by simp⟩)
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have hsm : s m = 0 := by
    ext x
    let proj : (M →₀ A) →ₗ[A] A := Finsupp.lapply x
    let g : ModuleCat.of A M ⟶ ModuleCat.of A A := ModuleCat.ofHom (proj.comp s)
    have hg : g = 0 := hom_eq_zero_of_ext_zero_subsingleton (h 0) g
    exact congrArg (fun φ : ModuleCat.of A M ⟶ ModuleCat.of A A ↦ φ m) hg
  have hm0 : m = 0 := by
    have := congrArg (fun f : M →ₗ[A] M ↦ f m) hs
    simpa [hsm] using this.symm
  exact hm hm0

/-- Helper constructor for short exact sequences in `ModuleCat`. -/
lemma shortExact_of_injective_surjective_exact {A : Type u} [Ring A]
    (S : ShortComplex (ModuleCat.{u} A))
    (hf : Function.Injective S.f) (hg : Function.Surjective S.g)
    (hex : ∀ x : S.X₂, S.g x = 0 → ∃ y : S.X₁, S.f y = x) : S.ShortExact where
  exact := S.moduleCat_exact_iff.mpr hex
  mono_f := (ModuleCat.mono_iff_injective S.f).mpr hf
  epi_g := (ModuleCat.epi_iff_surjective S.g).mpr hg

/-- If `M` is finitely generated over `A` and `Ext^1(M, K) = 0` for the kernel `K` of a
surjection `π : (Fin r → A) →ₗ[A] M`, then `π` splits and `M` is projective. -/
lemma projective_of_surj_ext_one_zero {A : Type u} [Ring A]
    {M : Type u} [AddCommGroup M] [Module A M]
    {r : ℕ} (π : (Fin r → A) →ₗ[A] M) (hπ : Function.Surjective π)
    (hext : Subsingleton (Ext (ModuleCat.of A M) (ModuleCat.of A (LinearMap.ker π)) 1)) :
    Module.Projective A M := by
  obtain ⟨s, hs⟩ := lift_of_ext_one (LinearMap.shortExact_shortComplexKer hπ) hext (𝟙 _)
  exact Module.Projective.of_split s.hom π (congrArg ModuleCat.Hom.hom hs)

/-- **Classical finite-projective-dimension reduction for ARC:**
If `A` is a finite-projective `R`-algebra and `M` is an `A`-module that is finite-projective over
`R`, has finite projective dimension `≤ d` over `A`, and satisfies `Ext^{n+1}_A(M, A) = 0` for
all `n : ℕ`, then `M` is projective over `A`. -/
theorem projective_of_hasProjectiveDimensionLE_of_ext_regular_zero
    {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
    [Module.Finite R A] [Module.Projective R A]
    (d : ℕ) :
    ∀ {M : Type u} [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
      [Module.Finite R M] [Module.Projective R M],
      HasProjectiveDimensionLE (ModuleCat.of A M) d →
      (∀ n : ℕ, Subsingleton (Ext (ModuleCat.of A M) (ModuleCat.of A A) (n + 1))) →
      Module.Projective A M := by
  induction d with
  | zero =>
    intro M _ _ _ _ _ _ hle _
    exact (IsProjective.iff_projective (R := A) M).mpr
      (projective_iff_hasProjectiveDimensionLT_one.mpr hle)
  | succ d ih =>
    intro M _ _ _ _ _ _ hle hext
    have _ : Module.Finite A M := Module.Finite.of_restrictScalars_finite R A M
    obtain ⟨r, π, hπ⟩ := Module.Finite.exists_fin' A M
    let K := LinearMap.ker π
    let πR : (Fin r → A) →ₗ[R] M := π.restrictScalars R
    obtain ⟨p, hp⟩ := (((LinearMap.exact_subtype_ker_map πR).split_tfae
      Subtype.val_injective hπ).out 1 2).mp (Module.projective_lifting_property πR LinearMap.id hπ)
    have : Module.Finite R K := Module.Finite.of_surjective p fun k ↦
      ⟨k.1, LinearMap.congr_fun hp k⟩
    have : Module.Projective R K := Module.Projective.of_split (K.subtype.restrictScalars R) p hp
    have hS := LinearMap.shortExact_shortComplexKer hπ
    have hP : Projective π.shortComplexKer.X₂ := ModuleCat.projective_of_free (Pi.basisFun A (Fin r))
    have hKle := (hS.hasProjectiveDimensionLT_X₃_iff d hP).mp hle
    have hKext := fun n ↦ (ext_syzygy_iff hS (ModuleCat.of A A) n).mp (hext (n + 1))
    have hKprojA : Module.Projective A K := ih hKle hKext
    have hKfinA : Module.Finite A K := Module.Finite.of_restrictScalars_finite R A K
    have hExt1K : Subsingleton (Ext (ModuleCat.of A M) (ModuleCat.of A K) 1) :=
      ext_subsingleton_of_fg_projective (ModuleCat.of A M) 1 (hext 0)
    exact projective_of_surj_ext_one_zero π hπ hExt1K

/-- If `M` is finite-projective over `R`, nonprojective over `A`, and satisfies
`Ext^{n+1}_A(M, A) = 0` for all `n : ℕ`, then `projectiveDimension M = ⊤`. -/
theorem projectiveDimension_eq_top_of_not_projective
    {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
    [Module.Finite R A] [Module.Projective R A]
    {M : Type u} [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    [Module.Finite R M] [Module.Projective R M]
    (hnp : ¬ Module.Projective A M)
    (hext : ∀ n : ℕ, Subsingleton (Ext (ModuleCat.of A M) (ModuleCat.of A A) (n + 1))) :
    projectiveDimension (ModuleCat.of A M) = ⊤ := by
  by_contra hne
  obtain ⟨d, hd⟩ := (projectiveDimension_ne_top_iff (ModuleCat.of A M)).mp hne
  exact hnp (projective_of_hasProjectiveDimensionLE_of_ext_regular_zero (R := R) d hd hext)

end IntegralARC.Endomorphism
