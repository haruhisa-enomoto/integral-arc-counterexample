module

public import IntegralARC.Applications.TildeHom

/-! # Transport of Ext vanishing to the trivial extension

Suppose that all positive Ext groups from a lattice to the regular module vanish.
The same holds for its syzygy, and one free presentation stays exact under lifting
and arbitrary base change. In degree one, the comparison of Hom groups identifies
the two extension problems. In higher degrees we shift the two groups together.
-/

@[expose] public noncomputable section

namespace IntegralARC.Applications

open CategoryTheory CategoryTheory.Abelian IntegralARC.BaseChange IntegralARC.Endomorphism

universe u

namespace TildeMod

variable {Δ : Type} [Ring Δ] [Module.Free ℤ Δ] [Module.Finite ℤ Δ]
  (R : Type u) [CommRing R] (W : ModuleCat.{u} (BaseAlg R Δ))

local notation "I" => ModuleCat.restrictScalars (quotient (Δ := Δ) R)
local notation "F(" Z ")" => BaseMod.cat R (SymTrivExt Δ) (TildeMod Δ Z)
local notation "G(" Z ")" => BaseMod.cat R Δ Z

/-- Lifting preserves positive Ext vanishing against any inflated target. -/
theorem ext_succ_iff (n : ℕ)
    {Z : Type} [AddCommGroup Z] [Module Δ Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
    (hZ : ∀ m, Subsingleton (Ext (ModuleCat.of Δ Z) (ModuleCat.of Δ Δ) (m + 1))) :
    Subsingleton (Ext F(Z) ((I).obj W) (n + 1)) ↔ Subsingleton (Ext G(Z) W (n + 1)) := by
  induction n using Nat.strongRecOn generalizing Z with
  | ind n ih =>
    obtain ⟨r, π, hπ⟩ := BaseMod.exists_finFree_surjection (Γ := Δ) (M := Z)
    let ι := (LinearMap.ker π).subtype
    obtain ⟨_, _⟩ := ker_lattice π
    have hs := LinearMap.shortExact_shortComplexKer hπ
    have : Projective π.shortComplexKer.X₂ :=
      ModuleCat.projective_of_free (Pi.basisFun Δ (Fin r))
    have hK := fun m ↦ (ext_syzygy_iff hs (ModuleCat.of Δ Δ) m).mp (hZ (m + 1))
    have h₀ := BaseMod.shortExact_syzygyShortComplex R π hπ
    obtain ⟨w, h₁⟩ := shortExact π hπ (hZ 0) R
    have : Projective (BaseMod.syzygyShortComplex R π).X₂ :=
      ModuleCat.projective_of_free (BaseMod.freeBasis r)
    have : Projective F(Fin r → Δ) :=
      ModuleCat.projective_of_free
        ((Pi.basisFun _ (Fin r)).map (freeBaseEquiv (Δ := Δ) R r).symm)
    cases n with
    | zero =>
      refine (ext_one_iff_extend h₁ ((I).obj W)).trans (Iff.trans ?_ (ext_one_iff_extend h₀ W).symm)
      constructor
      · intro h f
        obtain ⟨g, hg⟩ := h (pull R W f)
        obtain ⟨u, hu⟩ := pull_free_surjective R W r g
        exact ⟨u, pull_injective R W ((pull_natural R W ι u).trans
          ((congrArg (BaseMod.catMap R (map ι) ≫ ·) hu).trans hg))⟩
      · intro h f
        obtain ⟨v, hv⟩ := pull_surjective R W (hK 0) f
        obtain ⟨u, hu⟩ := h v
        exact ⟨pull R W u, (pull_natural R W ι u).symm.trans ((congrArg (pull R W) hu).trans hv)⟩
    | succ m =>
      exact (ext_syzygy_iff h₁ ((I).obj W) m).trans
        ((ih m (Nat.lt_succ_self _) hK).trans (ext_syzygy_iff h₀ W m).symm)

end TildeMod

/-- In grade infinity the lift of the augmentation lattice is the augmentation
lattice of the trivial extension. Hence the comparison applies directly. -/
theorem symTrivExt_ext_succ_iff {Δ : Type} [Ring Δ] [Module.Free ℤ Δ] [Module.Finite ℤ Δ]
    (ε : Δ →+* ℤ)
    (h : InfiniteGrade Δ (ModuleCat.of Δ (AugModR ℤ Δ ε.toIntAlgHom)))
    (R : Type u) [CommRing R] (W : ModuleCat.{u} (BaseAlg R Δ)) (n : ℕ) :
    Subsingleton (Ext (ModuleCat.of (BaseAlg R (SymTrivExt Δ))
      (AugMod (ε.comp SymTrivExt.proj) R))
      ((ModuleCat.restrictScalars (TildeMod.quotient R)).obj W) (n + 1)) ↔
    Subsingleton (Ext (ModuleCat.of (BaseAlg R Δ) (AugMod ε R)) W (n + 1)) := by
  let Z := AugModR ℤ Δ ε.toIntAlgHom
  let S := SymTrivExt Δ
  let εS : S →+* ℤ := ε.comp SymTrivExt.proj
  have hz : Subsingleton (Z →ₗ[Δ] Δ) :=
    subsingleton_of_forall_eq 0 fun f ↦
      congrArg ModuleCat.Hom.hom (hom_eq_zero_of_ext_zero_subsingleton (h 0) (ModuleCat.ofHom f))
  let e : TildeMod Δ Z ≃ₗ[S] AugModR ℤ S εS.toIntAlgHom := by
    letI : Module S Z := Module.compHom Z SymTrivExt.proj
    exact (TildeMod.equivOfDualSubsingleton hz).trans
      { toFun x := ⟨x.val⟩
        invFun x := ⟨x.val⟩
        left_inv _ := rfl
        right_inv _ := rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
  let i := (baseModAugEquiv ε R).toModuleIso
  let j := ((BaseMod.congr R e).trans (baseModAugEquiv εS R)).toModuleIso
  have t := TildeMod.ext_succ_iff R W n (Z := Z) (fun m ↦ h (m + 1))
  exact ⟨fun a ↦ ext_subsingleton_of_iso i.symm (Iso.refl _) _
      (t.mp (ext_subsingleton_of_iso j (Iso.refl _) _ a)),
    fun b ↦ ext_subsingleton_of_iso j.symm (Iso.refl _) _
      (t.mpr (ext_subsingleton_of_iso i (Iso.refl _) _ b))⟩

end IntegralARC.Applications
