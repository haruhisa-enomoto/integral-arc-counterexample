module

public import IntegralARC.BaseChange.Lattice

/-! # The Hom comparison for lattices

For a finite free source, Hom commutes with base change. For a lattice,
precomposition with a free cover embeds its Hom group as a kernel in a
lattice. This gives injectivity of the comparison over every base ring.
If the integral Ext¹ vanishes, the Hom sequence for the cover is short
exact, so the same square also gives surjectivity.
-/

@[expose] public noncomputable section

namespace IntegralARC.BaseChange

open TensorProduct CategoryTheory CategoryTheory.Abelian

universe u

lemma baseMod_map_add {R : Type u} [CommRing R] {Γ : Type 0} [Ring Γ]
    {M N : Type 0} [AddCommGroup M] [Module Γ M] [AddCommGroup N] [Module Γ N]
    (f g : M →ₗ[Γ] N) :
    BaseMod.map R (f + g) = BaseMod.map R f + BaseMod.map R g := by
  apply LinearMap.ext; intro x; apply BaseMod.ext
  change (((f + g).restrictScalars ℤ).lTensor R) x.val =
    ((f.restrictScalars ℤ).lTensor R) x.val + ((g.restrictScalars ℤ).lTensor R) x.val
  have hfg : (f + g).restrictScalars ℤ = f.restrictScalars ℤ + g.restrictScalars ℤ := rfl
  rw [hfg, LinearMap.lTensor_add, LinearMap.add_apply]

variable {Γ : Type 0} [Ring Γ]
variable {M N : Type 0} [AddCommGroup M] [Module Γ M] [AddCommGroup N] [Module Γ N]

/-- The `ℤ`-module `M →ₗ[Γ] N` is finitely generated and free over `ℤ` whenever `M, N` are. -/
theorem hom_finite_free_int [Module.Free ℤ M] [Module.Finite ℤ M]
    [Module.Free ℤ N] [Module.Finite ℤ N] :
    Module.Finite ℤ (M →ₗ[Γ] N) ∧ Module.Free ℤ (M →ₗ[Γ] N) := by
  let incl : (M →ₗ[Γ] N) →ₗ[ℤ] (M →ₗ[ℤ] N) :=
    { toFun := fun f ↦ f.restrictScalars ℤ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective incl := fun f g h ↦
    LinearMap.ext fun m ↦ congrArg (fun φ : M →ₗ[ℤ] N ↦ φ m) h
  have e : (M →ₗ[Γ] N) ≃ₗ[ℤ] LinearMap.range incl := LinearEquiv.ofInjective incl hinj
  have ⟨hfin, hfree⟩ := submodule_finite_free_int (LinearMap.range incl)
  exact ⟨Module.Finite.equiv e.symm, Module.Free.of_equiv e.symm⟩

/-- The canonical `R`-linear base-change map on Hom spaces,
sending `r ⊗ₜ f` to `r • BaseMod.map R f`. -/
def homBaseChange (R : Type u) [CommRing R] :
    R ⊗[ℤ] (M →ₗ[Γ] N) →ₗ[R] (BaseMod R Γ M →ₗ[BaseAlg R Γ] BaseMod R Γ N) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun r ↦
        { toFun := fun f ↦ r • BaseMod.map R f
          map_add' := fun f g ↦ by
            rw [baseMod_map_add, smul_add]
          map_smul' := fun n f ↦ by
            apply LinearMap.ext; intro x; apply BaseMod.ext
            change r • (((n • f).restrictScalars ℤ).lTensor R x.val) =
              n • (r • ((f.restrictScalars ℤ).lTensor R x.val))
            have hnf : (n • f).restrictScalars ℤ = n • (f.restrictScalars ℤ) := rfl
            rw [hnf, LinearMap.lTensor_smul, LinearMap.smul_apply, smul_comm] }
      map_add' := fun r s ↦ LinearMap.ext fun f ↦ add_smul r s _
      map_smul' := fun s r ↦ LinearMap.ext fun f ↦ mul_smul s r _ }

lemma homBaseChange_tmul (R : Type u) [CommRing R] (r : R) (f : M →ₗ[Γ] N) :
    homBaseChange R (r ⊗ₜ[ℤ] f) = r • BaseMod.map R f := rfl

variable {P : Type} [AddCommGroup P] [Module Γ P]

/-- A submodule of a lattice is a lattice. -/
lemma ker_lattice [Module.Free ℤ P] [Module.Finite ℤ P] (π : P →ₗ[Γ] M) :
    Module.Finite ℤ (LinearMap.ker π) ∧ Module.Free ℤ (LinearMap.ker π) :=
  submodule_finite_free_int ((LinearMap.ker π).restrictScalars ℤ)

/-- Naturality in the source. -/
lemma homBaseChange_precomp (R : Type u) [CommRing R] (π : P →ₗ[Γ] M)
    (z : R ⊗[ℤ] (M →ₗ[Γ] N)) :
    homBaseChange R ((BaseMod.precompZ π N).lTensor R z) =
      (homBaseChange R z).comp (BaseMod.map R π) := by
  induction z using TensorProduct.inductionOn with
  | tmul r f =>
    change homBaseChange R (r ⊗ₜ[ℤ] (f.comp π)) = _
    rw [homBaseChange_tmul, homBaseChange_tmul, BaseMod.map_comp]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, LinearMap.add_comp]

/-- The comparison on a finite free module is evaluation on the extended basis. -/
theorem homBaseChange_free (R : Type u) [CommRing R] (r : ℕ) :
    Function.Bijective (homBaseChange (Γ := Γ) (M := Fin r → Γ) (N := N) R) := by
  convert (BaseMod.homFreeEquiv (R := R) (Γ := Γ) (N := N) r).bijective using 1
  funext z
  induction z using TensorProduct.inductionOn with
  | tmul a f => exact (BaseMod.homFreeEquiv_tmul r a f).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Left exactness of Hom in the first argument. -/
lemma precomp_exact (π : P →ₗ[Γ] M) (hπ : Function.Surjective π) (N : Type)
    [AddCommGroup N] [Module Γ N] :
    Function.Injective (BaseMod.precompZ π N) ∧
    Function.Exact (BaseMod.precompZ π N) (BaseMod.precompZ (LinearMap.ker π).subtype N) := by
  have hS := LinearMap.shortExact_shortComplexKer hπ
  have := hS.epi_g
  refine ⟨fun f g he ↦ LinearMap.ext fun z ↦ ?_, fun f ↦ ⟨fun hf ↦ ?_, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hπ z
    exact LinearMap.congr_fun he x
  · obtain ⟨g, hg⟩ := hS.exact.desc' (ModuleCat.ofHom f) (ModuleCat.hom_ext hf)
    exact ⟨g.hom, congrArg ModuleCat.Hom.hom hg⟩
  · rintro ⟨g, rfl⟩
    exact LinearMap.ext fun x ↦ (congrArg g x.2).trans (map_zero _)

/-- The obstruction to surjectivity is an extension class. -/
lemma precomp_surjective (π : P →ₗ[Γ] M) (hπ : Function.Surjective π)
    (h : Subsingleton (Ext (ModuleCat.of Γ M) (ModuleCat.of Γ N) 1)) :
    Function.Surjective (BaseMod.precompZ (LinearMap.ker π).subtype N) := by
  intro f
  obtain ⟨g, hg⟩ := extend_of_ext_one (LinearMap.shortExact_shortComplexKer hπ)
    (ModuleCat.of Γ N) h (ModuleCat.ofHom f)
  exact ⟨g.hom, congrArg ModuleCat.Hom.hom hg⟩

variable [Module.Free ℤ Γ] [Module.Finite ℤ Γ]
  [Module.Free ℤ N] [Module.Finite ℤ N]

/-- No flatness or Ext vanishing is needed for injectivity. -/
theorem homBaseChange_injective [Module.Finite ℤ M] (R : Type u) [CommRing R] :
    Function.Injective (homBaseChange (Γ := Γ) (M := M) (N := N) R) := by
  obtain ⟨r, π, hπ⟩ := BaseMod.exists_finFree_surjection (Γ := Γ) (M := M)
  obtain ⟨_, _⟩ := ker_lattice π
  obtain ⟨_, _⟩ := hom_finite_free_int (Γ := Γ) (M := LinearMap.ker π) (N := N)
  obtain ⟨hi, he⟩ := precomp_exact π hπ N
  let d := BaseMod.precompZ (LinearMap.ker π).subtype N
  have hr : Function.Exact (BaseMod.precompZ π N) d.rangeRestrict :=
    LinearMap.exact_iff.mpr (d.ker_rangeRestrict.trans (LinearMap.exact_iff.mp he))
  obtain ⟨s, hs⟩ := leftInverse_of_exact _ _ hi d.surjective_rangeRestrict hr
  intro x y h
  apply lTensor_injective_of_leftInverse hs
  apply (homBaseChange_free (Γ := Γ) (N := N) R r).1
  rw [homBaseChange_precomp, homBaseChange_precomp, h]

/-- **Lemma 2.10, Hom comparison.** Vanishing of just the first integral Ext
group suffices for an isomorphism after every base change. -/
theorem homBaseChange_of_ext_one [Module.Free ℤ M] [Module.Finite ℤ M]
    (h : Subsingleton (Ext (ModuleCat.of Γ M) (ModuleCat.of Γ N) 1))
    (R : Type u) [CommRing R] :
    Function.Bijective (homBaseChange (Γ := Γ) (M := M) (N := N) R) := by
  obtain ⟨r, π, hπ⟩ := BaseMod.exists_finFree_surjection (Γ := Γ) (M := M)
  obtain ⟨_, _⟩ := ker_lattice π
  let i := (LinearMap.ker π).subtype
  have he := lTensor_exact R (precomp_exact π hπ N).2 (precomp_surjective π hπ h)
  have hS := BaseMod.shortExact_syzygyShortComplex R π hπ
  have hR : Function.Surjective (BaseMod.map R π) :=
    (ModuleCat.epi_iff_surjective _).mp hS.epi_g
  refine ⟨homBaseChange_injective R, fun f ↦ ?_⟩
  obtain ⟨z, hz⟩ := (homBaseChange_free R r).2 (f.comp (BaseMod.map R π))
  have hz' : (BaseMod.precompZ i N).lTensor R z = 0 := by
    apply homBaseChange_injective R
    rw [homBaseChange_precomp, hz, map_zero, LinearMap.comp_assoc]
    have hw : (BaseMod.map R π).comp (BaseMod.map R i) = 0 :=
      congrArg ModuleCat.Hom.hom (BaseMod.syzygyShortComplex R π).zero
    rw [hw, LinearMap.comp_zero]
  obtain ⟨y, hy⟩ := (he z).mp hz'
  refine ⟨y, ?_⟩
  rw [← hy, homBaseChange_precomp] at hz
  exact LinearMap.ext fun x ↦ by
    obtain ⟨v, rfl⟩ := hR x
    exact LinearMap.congr_fun hz v

end IntegralARC.BaseChange
