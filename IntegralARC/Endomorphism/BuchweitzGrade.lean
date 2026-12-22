module

public import IntegralARC.Endomorphism.Corner
public import IntegralARC.Endomorphism.ExtVanishing
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-! # Buchweitz's grade theorem via the corner adjunction

Let `V = A × M`, `B = End_A(V)ᵒᵖ` and let `e` project onto `A`. Suppose that
`Ext_A^{>0}(V,V) = 0`. Then `Ext_B^{>0}(X,B) = 0` whenever
`Ext_A^{>0}(eX,V) = 0`. We use this twice.

* When `eX = 0`, even `Hom_B(X,B)` vanishes. This gives Theorem 5.1.
* When `A` is symmetric over a field and `X = D B`, we have `eX ≃ V`.
  This gives the Ext assertion in Proposition 6.3.

The functor `F = Hom_A(V,-)` need not be exact. It takes an injective resolution
of `V` to one of `B` because each successive cosyzygy stays right orthogonal to
`V` in positive degrees. Dimension shifting below uses just one step at a time.
No finiteness or projectivity over a base ring is needed.
-/

@[expose] public noncomputable section

namespace IntegralARC.Endomorphism.CornerE

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u

variable {A M : Type u} [Ring A] [AddCommGroup M] [Module A M]

local notation "B" => EndOp A M
local notation "V" => ModuleCat.of A (A × M)
local notation "F" => coind A M

/-- Coinduction preserves a short exact sequence if the obstruction to
lifting maps from the generator vanishes. -/
lemma coind_shortExact {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (h : Subsingleton (Ext V S.X₁ 1)) : (S.map F).ShortExact := by
  have := (adj A M).rightAdjoint_preservesLimits
  have := hS.mono_f
  refine { exact := hS.exact.map_of_mono_of_preservesKernel F hS.mono_f inferInstance
           mono_f := Functor.map_mono F S.f
           epi_g := (ModuleCat.epi_iff_surjective _).mpr ?_ }
  intro f
  obtain ⟨g, hg⟩ := lift_of_ext_one hS h (ModuleCat.ofHom f.val)
  exact ⟨⟨g.hom⟩, EndOpHomMod.ext (congrArg ModuleCat.Hom.hom hg)⟩

/-- Coinduction transfers positive Ext vanishing from the corner whenever
its target is right orthogonal to `V` in positive degrees. -/
theorem ext_coind_of_corner (X : ModuleCat.{u} B) (Y : ModuleCat.{u} A)
    (hV : ∀ m, Subsingleton (Ext V Y (m + 1)))
    (hX : ∀ m, Subsingleton (Ext ((restrict A M).obj X) Y (m + 1))) (n : ℕ) :
    Subsingleton (Ext X ((F).obj Y) (n + 1)) := by
  induction n generalizing Y
  all_goals
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι Y))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    have hF := coind_shortExact hS (hV 0)
    have : Injective (S.map F).X₂ := Functor.injective_obj F (Injective.under Y)
    refine subsingleton_of_forall_eq 0 fun c ↦ ?_
    obtain ⟨d, hd⟩ := Ext.covariant_sequence_exact₁ X hF c (Ext.eq_zero_of_injective _) rfl
    rw [← hd]
  case zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 d
    obtain ⟨g, hg⟩ := lift_of_ext_one hS (hX 0) (((adj A M).homEquiv X S.X₃).symm f)
    have hf : (adj A M).homEquiv X S.X₂ g ≫ (S.map F).g = f := by
      rw [show (S.map F).g = (F).map S.g from rfl, ← Adjunction.homEquiv_naturality_right,
        hg, Equiv.apply_symm_apply]
    rw [← hf, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero _ _ _ (zero_add 1),
      hF.comp_extClass, Ext.comp_zero]
  case succ n ih =>
    have hz := ih S.X₃ (ext_cosyzygy hS hV) (ext_cosyzygy hS hX)
    rw [hz.elim d 0, Ext.zero_comp]

/-- The regular `B`-module is the coinduction of `V`. -/
theorem ext_succ_zero_of_corner_ext_zero
    (hV : ∀ m, Subsingleton (Ext V V (m + 1)))
    {X : Type u} [AddCommGroup X] [Module (EndOp A M) X]
    (hX : ∀ m, Subsingleton (Ext (ModuleCat.of A (cornerE (EndOp.idemE A M) X)) V (m + 1)))
    (n : ℕ) :
    Subsingleton (Ext (ModuleCat.of B X) (ModuleCat.of B B) (n + 1)) :=
  ext_subsingleton_of_iso (Iso.refl _) EndOpHomMod.regularEquiv.symm.toModuleIso (n + 1)
    (ext_coind_of_corner (ModuleCat.of B X) V hV hX n)

/-- **Theorem 5.1** (Buchweitz, infinite-grade case). Every module annihilated
by the regular idempotent has infinite grade if `V` is self-orthogonal. -/
theorem infiniteGrade_of_idemE_smul_zero
    (hV : ∀ m, Subsingleton (Ext V V (m + 1)))
    {Q : Type u} [AddCommGroup Q] [Module (EndOp A M) Q]
    (hann : ∀ q : Q, EndOp.idemE A M • q = 0) :
    InfiniteGrade B (ModuleCat.of B Q) := by
  have hQ : Subsingleton (cornerE (EndOp.idemE A M) Q) := ⟨fun x y ↦
    Subtype.ext (x.2.symm.trans ((hann _).trans ((hann _).symm.trans y.2)))⟩
  have hz := (ModuleCat.isZero_iff_subsingleton
    (M := ModuleCat.of A (cornerE (EndOp.idemE A M) Q))).mpr hQ
  intro n
  cases n with
  | zero =>
    refine ext_subsingleton_of_iso (Iso.refl _) EndOpHomMod.regularEquiv.symm.toModuleIso 0 ?_
    exact Ext.homEquiv₀.subsingleton_congr.mpr
      (((adj A M).homEquiv _ V).subsingleton_congr.mp ⟨fun f g ↦ hz.eq_of_src f g⟩)
  | succ n =>
    refine ext_succ_zero_of_corner_ext_zero hV (fun m ↦ ?_) n
    refine subsingleton_of_forall_eq 0 fun c ↦ ?_
    rw [← Ext.mk₀_id_comp c, hz.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.zero_comp]

end IntegralARC.Endomorphism.CornerE
