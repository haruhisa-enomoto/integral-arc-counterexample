module

public import IntegralARC.Applications.TildeExact

/-! # Maps from a lifted lattice to an inflated target

Projection onto the first summand induces a natural map on Hom. It is
injective because the projection is onto. On finite free modules it is
surjective by the universal property of a basis. A single presentation
then gives surjectivity for any lattice with vanishing first Ext into Δ.
-/

@[expose] public noncomputable section

namespace IntegralARC.Applications.TildeMod

open CategoryTheory CategoryTheory.Abelian IntegralARC.BaseChange
open scoped TensorProduct

universe u

variable {Δ : Type} [Ring Δ] (R : Type u) [CommRing R]
  {X Z : Type} [AddCommGroup X] [Module Δ X] [AddCommGroup Z] [Module Δ Z]

local notation "S" => SymTrivExt Δ

/-- Projection of the trivial extension after base change. -/
def quotient : BaseAlg R S →+* BaseAlg R Δ :=
  (Algebra.TensorProduct.map (AlgHom.id R R) SymTrivExt.proj.toIntAlgHom).toRingHom

local notation "I" => ModuleCat.restrictScalars (quotient (Δ := Δ) R)
local notation "F(" Z ")" => BaseMod.cat R S (TildeMod Δ Z)
local notation "G(" Z ")" => BaseMod.cat R Δ Z

/-- The projection from the lifted lattice to the original one. -/
def projZ : TildeMod Δ Z →ₗ[ℤ] Z :=
  (LinearMap.fst ℤ _ _).comp toProdEquiv.toLinearMap

variable (Z) in
/-- The projection after base change is linear over the trivial extension. -/
def proj : F(Z) ⟶ (I).obj (G(Z)) := by
  let p := (projZ (Δ := Δ) (Z := Z)).lTensor R
  let g : BaseMod R S (TildeMod Δ Z) →+ BaseMod R Δ Z :=
    { toFun x := ⟨p x.val⟩
      map_zero' := BaseMod.ext (map_zero p)
      map_add' x y := BaseMod.ext (map_add p x.val y.val) }
  refine ModuleCat.homMk (AddCommGrpCat.ofHom
    (X := AddCommGrpCat.of (BaseMod R S (TildeMod Δ Z)))
    (Y := AddCommGrpCat.of (BaseMod R Δ Z)) g) fun a ↦ ?_
  ext x
  change BaseMod R S (TildeMod Δ Z) at x
  change quotient (Δ := Δ) R a • g x = g (a • x)
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, add_smul, add_smul, map_add, ha, hb]
  | tmul r s =>
    rcases x with ⟨x⟩
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [show (⟨x + y⟩ : BaseMod R S (TildeMod Δ Z)) = ⟨x⟩ + ⟨y⟩ from rfl,
        map_add, smul_add, smul_add, map_add, hx, hy]
    | tmul t z =>
      change (r ⊗ₜ[ℤ] s.a) • (⟨t ⊗ₜ[ℤ] z.z⟩ : BaseMod R Δ Z) = _
      rw [BaseMod.smul_tmul, BaseMod.smul_tmul]
      rfl

lemma proj_surjective : Function.Surjective (proj (Δ := Δ) R Z) := by
  have hp : Function.Surjective (projZ (Δ := Δ) (Z := Z)) := fun x ↦ ⟨⟨x, 0⟩, rfl⟩
  intro z
  obtain ⟨y, hy⟩ := LinearMap.lTensor_surjective R hp (show BaseMod R Δ Z from z).val
  exact ⟨(⟨y⟩ : BaseMod R S (TildeMod Δ Z)), BaseMod.ext hy⟩

lemma proj_natural (u : X →ₗ[Δ] Z) :
    BaseMod.catMap R (map u) ≫ proj R Z = proj R X ≫ (I).map (BaseMod.catMap R u) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply BaseMod.ext
  change (projZ.lTensor R) (((map u).restrictScalars ℤ).lTensor R x.val) =
    ((u.restrictScalars ℤ).lTensor R) (projZ.lTensor R x.val)
  rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
  rfl

variable (W : ModuleCat.{u} (BaseAlg R Δ))

/-- Pull back a map to an inflated module. -/
def pull (f : G(Z) ⟶ W) : F(Z) ⟶ (I).obj W := proj R Z ≫ (I).map f

lemma pull_injective : Function.Injective (pull (Z := Z) R W) := by
  have : Epi (proj (Δ := Δ) R Z) := (ModuleCat.epi_iff_surjective _).mpr (proj_surjective R)
  exact fun _ _ h ↦ (I).map_injective ((cancel_epi (proj R Z)).mp h)

lemma pull_natural (u : X →ₗ[Δ] Z) (f : G(Z) ⟶ W) :
    pull R W (BaseMod.catMap R u ≫ f) = BaseMod.catMap R (map u) ≫ pull R W f := by
  rw [pull, pull, Functor.map_comp, ← Category.assoc, ← proj_natural, Category.assoc]


/-- Lifting and base change both preserve the chosen rank. -/
def freeBaseEquiv (r : ℕ) : BaseMod R S (TildeMod Δ (Fin r → Δ)) ≃ₗ[BaseAlg R S]
    (Fin r → BaseAlg R S) :=
  (BaseMod.congr R (freeEquiv r)).trans (BaseMod.freeEquiv r)

/-- Projection carries the standard generators to standard generators. -/
lemma proj_basis {r : ℕ} (i : Fin r) :
    proj (Δ := Δ) R (Fin r → Δ)
        ((freeBaseEquiv R r).symm (Pi.basisFun (BaseAlg R S) (Fin r) i)) =
      (BaseMod.freeEquiv (Γ := Δ) (R := R) r).symm
        (Pi.basisFun (BaseAlg R Δ) (Fin r) i) := by
  rw [Pi.basisFun_apply, Pi.basisFun_apply, BaseMod.freeEquiv_symm_single]
  change proj R (Fin r → Δ)
    (BaseMod.map R (freeEquiv (Δ := Δ) r).symm.toLinearMap
      ((BaseMod.freeEquiv (Γ := S) (R := R) r).symm (Pi.single i 1))) = _
  rw [BaseMod.freeEquiv_symm_single, BaseMod.map_tmul]
  apply BaseMod.ext
  change (1 : R) ⊗ₜ[ℤ] (fun j ↦ (Pi.single (M := fun _ : Fin r ↦ S) i (1 : S) j).a) =
    (1 : R) ⊗ₜ[ℤ] (Pi.single (M := fun _ : Fin r ↦ Δ) i (1 : Δ))
  congr 1
  ext j
  by_cases hj : j = i
  · subst j; simp; rfl
  · simp [Pi.single_eq_of_ne hj]; rfl

/-- A map from a lifted free module is specified by the images of its basis. -/
lemma pull_free_surjective (r : ℕ) :
    Function.Surjective (pull (Z := Fin r → Δ) R W) := by
  let b := BaseMod.freeBasis (R := R) (Γ := Δ) r
  let c := (Pi.basisFun (BaseAlg R S) (Fin r)).map (freeBaseEquiv R r).symm
  intro f
  let g : BaseMod R Δ (Fin r → Δ) →ₗ[BaseAlg R Δ] W := b.constr ℕ fun i ↦ f (c i)
  refine ⟨ModuleCat.ofHom g, ModuleCat.hom_ext (c.ext fun i ↦ ?_)⟩
  change g (proj (Δ := Δ) R (Fin r → Δ) (c i)) = f (c i)
  rw [show proj (Δ := Δ) R (Fin r → Δ) (c i) = b i from proj_basis R i]
  exact b.constr_basis ℕ _ i


/-- The Hom comparison for a lattice. Present it by a finite free module.
The lifted presentation is exact, so a map from its middle term descends
precisely when it kills the lifted kernel. -/
lemma pull_surjective [Module.Free ℤ Δ] [Module.Finite ℤ Δ]
    [Module.Free ℤ Z] [Module.Finite ℤ Z]
    (h : Subsingleton (Ext (ModuleCat.of Δ Z) (ModuleCat.of Δ Δ) 1)) :
    Function.Surjective (pull (Z := Z) R W) := by
  obtain ⟨r, π, hπ⟩ := BaseMod.exists_finFree_surjection (Γ := Δ) (M := Z)
  let ι := (LinearMap.ker π).subtype
  have h₀ := BaseMod.shortExact_syzygyShortComplex R π hπ
  obtain ⟨w, h₁⟩ := shortExact π hπ h R
  have := h₀.epi_g
  have : Epi (BaseMod.catMap R (map π)) := h₁.epi_g
  intro f
  obtain ⟨g, hg⟩ := pull_free_surjective R W r (BaseMod.catMap R (map π) ≫ f)
  have hz : BaseMod.catMap R ι ≫ g = 0 := by
    apply pull_injective R W
    rw [pull_natural, hg, ← Category.assoc, w, Limits.zero_comp, pull, Functor.map_zero,
      Limits.comp_zero]
  obtain ⟨l, hl⟩ := h₀.exact.desc' g hz
  refine ⟨l, (cancel_epi (BaseMod.catMap R (map π))).mp ?_⟩
  exact (pull_natural R W π l).symm.trans ((congrArg (pull R W) hl).trans hg)

end IntegralARC.Applications.TildeMod
