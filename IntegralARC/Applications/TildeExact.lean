module

public import IntegralARC.Applications.TildeMod
public import IntegralARC.BaseChange.IntegralBaseChange
public import IntegralARC.BaseChange.ProjectiveStep

/-! # Lifting a projective presentation

The obstruction to lifting `0 → K → P → Z → 0` is the failure of maps
`K → Δ` to extend. When this obstruction vanishes, the sequence of duals
is exact, hence split over the integers. Dualizing once more over the
integers gives the second summand of the lifted sequence.
-/

@[expose] public noncomputable section

namespace IntegralARC.Applications.TildeMod

open CategoryTheory CategoryTheory.Abelian IntegralARC.BaseChange IntegralARC.Endomorphism

universe u

variable {Δ : Type} [Ring Δ] {P Z : Type} [AddCommGroup P] [Module Δ P]
  [AddCommGroup Z] [Module Δ Z] (π : P →ₗ[Δ] Z) (hπ : Function.Surjective π)
  (h : Subsingleton (Ext (ModuleCat.of Δ Z) (ModuleCat.of Δ Δ) 1))

local notation "K" => LinearMap.ker π
local notation "ι" => Submodule.subtype (LinearMap.ker π)

variable [Module.Free ℤ Δ] [Module.Finite ℤ Δ] [Module.Free ℤ Z] [Module.Finite ℤ Z]
  [Module.Free ℤ P] [Module.Finite ℤ P]

include hπ h in
/-- Lift a presentation and extend scalars in one step. -/
lemma shortExact (R : Type u) [CommRing R] :
    ∃ w : BaseMod.catMap R (map ι) ≫ BaseMod.catMap R (map π) = 0,
      (ShortComplex.mk (BaseMod.catMap R (map ι)) (BaseMod.catMap R (map π)) w).ShortExact := by
  obtain ⟨hf, hex⟩ := precomp_exact π hπ Δ
  have hg := precomp_surjective π hπ h
  obtain ⟨_, _⟩ := ker_lattice π
  have := (hom_finite_free_int (Γ := Δ) (M := K) (N := Δ)).2
  obtain ⟨hi, hp, he⟩ := dual_shortExact _ _ hf hg hex
  refine BaseMod.shortExact_of_exact R (map ι) (map π)
    (fun x y hxy ↦ TildeMod.ext (Subtype.ext (congrArg z hxy)) (hi (congrArg ψ hxy)))
    (fun x ↦ ?_) (fun x ↦ ⟨fun hx ↦ ?_, ?_⟩)
  · obtain ⟨y, hy⟩ := hπ x.z
    obtain ⟨φ, hφ⟩ := hp x.ψ
    exact ⟨⟨y, φ⟩, TildeMod.ext hy hφ⟩
  · obtain ⟨φ, hφ⟩ := (he x.ψ).mp (congrArg ψ hx)
    exact ⟨⟨⟨x.z, congrArg z hx⟩, φ⟩, TildeMod.ext rfl hφ⟩
  · rintro ⟨y, rfl⟩
    exact TildeMod.ext y.z.2 ((he _).mpr ⟨y.ψ, rfl⟩)

end IntegralARC.Applications.TildeMod
