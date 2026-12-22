module

public import IntegralARC.BaseChange.Hom

/-! # Ext vanishing over the integers, prime fields and arbitrary bases

A single free cover suffices for both directions. To descend Ext¹, use
injectivity of the Hom comparison on the kernel and test surjectivity of
restriction modulo primes. To ascend Ext¹, use surjectivity on the kernel,
which follows from integral Ext² vanishing. Dimension shifting then gives
the result in every positive degree.
-/

@[expose] public noncomputable section

namespace IntegralARC.BaseChange

open CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct

universe u

variable {Γ : Type} [Ring Γ] {M N : Type} [AddCommGroup M] [Module Γ M]
  [AddCommGroup N] [Module Γ N] {r : ℕ}

section Presentation

variable (π : (Fin r → Γ) →ₗ[Γ] M) (hπ : Function.Surjective π)

local notation "ι" => Submodule.subtype (LinearMap.ker π)

include hπ in
lemma ext_one_iff_precomp :
    Subsingleton (Ext (ModuleCat.of Γ M) (ModuleCat.of Γ N) 1) ↔
      Function.Surjective (BaseMod.precompZ ι N) := by
  have : Projective π.shortComplexKer.X₂ := ModuleCat.projective_of_free (Pi.basisFun Γ (Fin r))
  refine ⟨precomp_surjective π hπ, fun h ↦ (ext_one_iff_extend
    (LinearMap.shortExact_shortComplexKer hπ) (ModuleCat.of Γ N)).mpr fun f ↦ ?_⟩
  obtain ⟨g, hg⟩ := h f.hom
  exact ⟨ModuleCat.ofHom g, ModuleCat.hom_ext hg⟩

include hπ in
lemma ext_one_baseMod_iff_precomp [Module.Free ℤ M] (R : Type u) [CommRing R] :
    Subsingleton (Ext (BaseMod.cat R Γ M) (BaseMod.cat R Γ N) 1) ↔
      ∀ f : BaseMod R Γ (LinearMap.ker π) →ₗ[BaseAlg R Γ] BaseMod R Γ N,
        ∃ g : BaseMod R Γ (Fin r → Γ) →ₗ[BaseAlg R Γ] BaseMod R Γ N,
          g.comp (BaseMod.map R ι) = f := by
  have : Projective (BaseMod.syzygyShortComplex R π).X₂ :=
    ModuleCat.projective_of_free (BaseMod.freeBasis r)
  refine (ext_one_iff_extend (BaseMod.shortExact_syzygyShortComplex R π hπ)
    (BaseMod.cat R Γ N)).trans ?_
  constructor
  · intro h f
    obtain ⟨g, hg⟩ := h (ModuleCat.ofHom f)
    exact ⟨g.hom, congrArg ModuleCat.Hom.hom hg⟩
  · intro h f
    obtain ⟨g, hg⟩ := h f.hom
    exact ⟨ModuleCat.ofHom g, ModuleCat.hom_ext hg⟩

end Presentation

section Lattices

variable [Module.Free ℤ Γ] [Module.Finite ℤ Γ] [Module.Free ℤ N] [Module.Finite ℤ N]
variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- Prime-field Ext¹ detects integral Ext¹. No rational fibre is required. -/
lemma ext_one_int_of_zmod
    (h : ∀ (p : ℕ) [Fact p.Prime],
      Subsingleton (Ext (BaseMod.cat (ZMod p) Γ M) (BaseMod.cat (ZMod p) Γ N) 1)) :
    Subsingleton (Ext (ModuleCat.of Γ M) (ModuleCat.of Γ N) 1) := by
  obtain ⟨r, π, hπ⟩ := BaseMod.exists_finFree_surjection (Γ := Γ) (M := M)
  obtain ⟨_, _⟩ := ker_lattice π
  have := (hom_finite_free_int (Γ := Γ) (M := LinearMap.ker π) (N := N)).1
  apply (ext_one_iff_precomp π hπ).mpr
  apply surjective_of_surjective_zmod
  intro p hp x
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := (ext_one_baseMod_iff_precomp π hπ (ZMod p)).mp (h p)
    (homBaseChange (ZMod p) x)
  obtain ⟨z, hz⟩ := (homBaseChange_free (ZMod p) r).2 g
  refine ⟨z, homBaseChange_injective (ZMod p) ?_⟩
  rw [homBaseChange_precomp, hz, hg]

/-- Vanishing in a single positive degree descends from all prime fields. -/
theorem ext_int_of_zmod (n : ℕ)
    (h : ∀ (p : ℕ) [Fact p.Prime],
      Subsingleton (Ext (BaseMod.cat (ZMod p) Γ M) (BaseMod.cat (ZMod p) Γ N) (n + 1))) :
    Subsingleton (Ext (ModuleCat.of Γ M) (ModuleCat.of Γ N) (n + 1)) := by
  induction n generalizing M with
  | zero => exact ext_one_int_of_zmod h
  | succ n ih =>
    obtain ⟨r, π, hπ⟩ := BaseMod.exists_finFree_surjection (Γ := Γ) (M := M)
    obtain ⟨_, _⟩ := ker_lattice π
    have : Projective π.shortComplexKer.X₂ := ModuleCat.projective_of_free (Pi.basisFun Γ (Fin r))
    refine (ext_syzygy_iff (LinearMap.shortExact_shortComplexKer hπ) (ModuleCat.of Γ N) n).mpr
      (ih (M := LinearMap.ker π) ?_)
    exact fun p _ ↦ (BaseMod.ext_shift_subsingleton_iff (ZMod p) π hπ n).mp (h p)

/-- Transport vanishing in positive degree `n + 1` using just two adjacent
integral degrees. -/
theorem ext_succ_baseMod_of_int (R : Type u) [CommRing R] (n : ℕ)
    (h : Subsingleton (Ext (ModuleCat.of Γ M) (ModuleCat.of Γ N) (n + 1)))
    (h' : Subsingleton (Ext (ModuleCat.of Γ M) (ModuleCat.of Γ N) (n + 2))) :
    Subsingleton (Ext (BaseMod.cat R Γ M) (BaseMod.cat R Γ N) (n + 1)) := by
  induction n using Nat.strongRecOn generalizing M with
  | ind n ih =>
    obtain ⟨r, π, hπ⟩ := BaseMod.exists_finFree_surjection (Γ := Γ) (M := M)
    obtain ⟨_, _⟩ := ker_lattice π
    have : Projective π.shortComplexKer.X₂ := ModuleCat.projective_of_free (Pi.basisFun Γ (Fin r))
    have shift := ext_syzygy_iff (LinearMap.shortExact_shortComplexKer hπ) (ModuleCat.of Γ N)
    cases n with
    | zero =>
      refine (ext_one_baseMod_iff_precomp π hπ R).mpr fun f ↦ ?_
      obtain ⟨y, hy⟩ := (homBaseChange_of_ext_one ((shift 0).mp h') R).2 f
      obtain ⟨z, hz⟩ := LinearMap.lTensor_surjective R (precomp_surjective π hπ h) y
      exact ⟨homBaseChange R z, by rw [← homBaseChange_precomp, hz, hy]⟩
    | succ m =>
      exact (BaseMod.ext_shift_subsingleton_iff R π hπ m).mpr
        (ih m (Nat.lt_succ_self m) (M := LinearMap.ker π) ((shift m).mp h) ((shift (m + 1)).mp h'))

/-- Degree zero is the Hom comparison. -/
theorem ext_zero_baseMod_of_int (R : Type u) [CommRing R]
    (h : Subsingleton (Ext (ModuleCat.of Γ M) (ModuleCat.of Γ N) 0))
    (h' : Subsingleton (Ext (ModuleCat.of Γ M) (ModuleCat.of Γ N) 1)) :
    Subsingleton (Ext (BaseMod.cat R Γ M) (BaseMod.cat R Γ N) 0) := by
  have : Subsingleton (M →ₗ[Γ] N) :=
    ModuleCat.homAddEquiv.subsingleton_congr.mp (Ext.homEquiv₀.subsingleton_congr.mp h)
  have hR := (Equiv.ofBijective _ (homBaseChange_of_ext_one h' R)).subsingleton_congr.mp
    (by infer_instance)
  exact Ext.homEquiv₀.subsingleton_congr.mpr (ModuleCat.homAddEquiv.subsingleton_congr.mpr hR)

/-- Vanishing in two adjacent degrees over the integers implies vanishing
in the first degree over every base, including degree zero. -/
theorem ext_baseMod_of_int (R : Type u) [CommRing R] (n : ℕ)
    (h : Subsingleton (Ext (ModuleCat.of Γ M) (ModuleCat.of Γ N) n))
    (h' : Subsingleton (Ext (ModuleCat.of Γ M) (ModuleCat.of Γ N) (n + 1))) :
    Subsingleton (Ext (BaseMod.cat R Γ M) (BaseMod.cat R Γ N) n) := by
  cases n with
  | zero => exact ext_zero_baseMod_of_int R h h'
  | succ m => exact ext_succ_baseMod_of_int R m h h'

end Lattices

/-- **Lemma 2.10 (Hom base change):** If `Ext¹_{Γ_p}(M_p, N_p) = 0` for every prime `p`,
then `homBaseChange R` is an `R`-linear equivalence for every commutative ring `R`. -/
theorem homBaseChange_bijective [Module.Free ℤ Γ] [Module.Finite ℤ Γ]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    (hext1 : ∀ (p : ℕ) [Fact p.Prime],
      Subsingleton (Ext (BaseMod.cat (ZMod p) Γ M) (BaseMod.cat (ZMod p) Γ N) 1))
    (R : Type u) [CommRing R] :
    Function.Bijective (homBaseChange (Γ := Γ) (M := M) (N := N) R) := by
  exact homBaseChange_of_ext_one (ext_one_int_of_zmod hext1) R

/-- `homBaseChange R` promoted to an `R`-linear equivalence under `Ext¹ = 0` on prime fields. -/
def homBaseChangeEquiv [Module.Free ℤ Γ] [Module.Finite ℤ Γ]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    (hext1 : ∀ (p : ℕ) [Fact p.Prime],
      Subsingleton (Ext (BaseMod.cat (ZMod p) Γ M) (BaseMod.cat (ZMod p) Γ N) 1))
    (R : Type u) [CommRing R] :
    R ⊗[ℤ] (M →ₗ[Γ] N) ≃ₗ[R] (BaseMod R Γ M →ₗ[BaseAlg R Γ] BaseMod R Γ N) :=
  LinearEquiv.ofBijective (homBaseChange R) (homBaseChange_bijective hext1 R)

namespace BaseMod

/-- **Ext vanishing descent.** If `Ext^{m+1}` vanishes on all `ZMod p` fibers for all `m`, then
`Ext^{n+1}` vanishes after base change to every commutative ring `R : Type u`. -/
theorem ext_subsingleton_baseMod_of_zmod_fibers
    [Module.Free ℤ Γ] [Module.Finite ℤ Γ]
    [Module.Free ℤ N] [Module.Finite ℤ N] (n : ℕ) :
    ∀ (M : Type 0) [AddCommGroup M] [Module Γ M] [Module.Free ℤ M] [Module.Finite ℤ M],
      (∀ (p : ℕ) [Fact p.Prime] (m : ℕ),
        Subsingleton (Ext (cat (ZMod p) Γ M) (cat (ZMod p) Γ N) (m + 1))) →
      ∀ (R : Type u) [CommRing R],
        Subsingleton (Ext (cat R Γ M) (cat R Γ N) (n + 1)) := by
  intro M _ _ _ _ h R _
  exact ext_succ_baseMod_of_int R n (ext_int_of_zmod n fun p _ ↦ h p n)
    (ext_int_of_zmod (n + 1) fun p _ ↦ h p (n + 1))

end BaseMod

end IntegralARC.BaseChange
