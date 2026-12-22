module

public import IntegralARC.Endomorphism.InfiniteGrade
public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-! # Ext of a pushout along a monomorphism

For a square presenting C by U and V with common part K, apply Ext(−,W)
to the short exact sequence K → U ⊞ V → C. The only map needed for
vanishing is the difference of the two restrictions to K.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace IntegralARC.Endomorphism.PushoutExt

universe u v

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{v} A]
  {K U V C : A} {f : K ⟶ U} {g : K ⟶ V} {i : U ⟶ C} {j : V ⟶ C}
  {sq : CommSq f g i j}

abbrev res {U V : A} (f : U ⟶ V) {W : A} {n : ℕ} (a : Ext V W n) :=
  (Ext.mk₀ f).comp a (zero_add n)

lemma restrict_pair (sq : CommSq f g i j) {W : A} {n : ℕ}
    (a : Ext U W n) (b : Ext V W n) :
    res sq.shortComplex.f (Ext.biprodAddEquiv.symm (a,b)) = res f a - res g b := by
  simp [res, Ext.biprodAddEquiv_symm_apply, Ext.mk₀_comp_mk₀_assoc,
    sub_eq_add_neg, Ext.mk₀_neg, Ext.neg_comp]

/-- Surjectivity of the difference in degree n lets the two restrictions
detect zero on the pushout in degree n+1. -/
theorem eq_zero_of_restrictions (hs : sq.shortComplex.ShortExact) {W : A} {n : ℕ}
    (surj : ∀ z : Ext K W n, ∃ (a : Ext U W n) (b : Ext V W n), res f a - res g b = z)
    (y : Ext C W (n+1)) (hi : res i y = 0) (hj : res j y = 0) : y = 0 := by
  have h : res sq.shortComplex.g y = 0 := by
    apply Ext.biprodAddEquiv.injective
    unfold res at hi hj
    apply Prod.ext <;> simp [res, Ext.mk₀_comp_mk₀_assoc, hi, hj]
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₃ hs W y h (n₀ := n) (Nat.add_comm _ _)
  obtain ⟨a, b, rfl⟩ := surj z
  rw [← hz, ← restrict_pair sq]
  exact hs.extClass_comp_assoc _

/-- If every class on the overlap is a difference of restrictions in degree n,
and the only compatible pair in degree n+1 is zero, then Extⁿ⁺¹(C,W) vanishes. -/
theorem ext_succ (hs : sq.shortComplex.ShortExact) {W : A} {n : ℕ}
    (surj : ∀ z : Ext K W n, ∃ (a : Ext U W n) (b : Ext V W n), res f a - res g b = z)
    (inj : ∀ (a : Ext U W (n+1)) (b : Ext V W (n+1)), res f a = res g b → a = 0 ∧ b = 0) :
    Subsingleton (Ext C W (n+1)) := by
  refine subsingleton_of_forall_eq 0 fun y ↦ ?_
  have h : res f (res i y) = res g (res j y) := by
    simp only [res, Ext.mk₀_comp_mk₀_assoc, sq.w]
  exact (inj _ _ h).elim (eq_zero_of_restrictions hs surj y)

/-- In degree zero, an endomorphism is determined by its restriction to V
if restriction from U to K is injective. -/
theorem hom_injective (hs : sq.shortComplex.ShortExact) {W : A}
    (hf : Function.Injective (res f (W := W) (n := 0))) :
    Function.Injective (fun a : C ⟶ W ↦ j ≫ a) := by
  intro a b h
  have h' : i ≫ a = i ≫ b := by
    apply (Ext.mk₀_bijective _ _).1
    apply hf
    dsimp only at h
    simp only [res, Ext.mk₀_comp_mk₀, sq.w_assoc, h]
  have : Epi sq.shortComplex.g := hs.epi_g
  apply (cancel_epi sq.shortComplex.g).mp
  apply biprod.hom_ext'
  · simpa using h'
  · simpa using h

/-- If each of the three input terms is left orthogonal to W, so is the pushout. -/
theorem orthogonal (hs : sq.shortComplex.ShortExact) {W : A}
    (hu : ∀ n, Subsingleton (Ext U W n)) (hv : ∀ n, Subsingleton (Ext V W n))
    (hk : ∀ n, Subsingleton (Ext K W n)) (n : ℕ) :
    Subsingleton (Ext C W n) := by
  cases n with
  | zero =>
    have : Epi sq.shortComplex.g := hs.epi_g
    have : Subsingleton (Ext sq.shortComplex.X₂ W 0) :=
      Ext.biprodAddEquiv.subsingleton_congr.mpr (by have := hu 0; have := hv 0; infer_instance)
    exact (Ext.precomp_mk₀_injective_of_epi W sq.shortComplex.g).subsingleton
  | succ n =>
    exact ext_succ hs (fun z ↦ ⟨0, 0, (hk n).elim _ z⟩)
      (fun a b _ ↦ ⟨(hu _).elim a 0, (hv _).elim b 0⟩)

section Modules

variable {R : Type u} [Ring R] {K U V C : ModuleCat.{u} R}
  {f : K ⟶ U} {g : K ⟶ V} {i : U ⟶ C} {j : V ⟶ C}

/-- Check the presentation on elements without choosing coordinates for the biproduct. -/
lemma shortExact (sq : CommSq f g i j) (hf : Function.Injective f)
    (surj : ∀ c : C, ∃ (a : U) (b : V), i a + j b = c)
    (ker : ∀ (a : U) (b : V), i a + j b = 0 → ∃ x : K, f x = a ∧ -g x = b) :
    sq.shortComplex.ShortExact := by
  let π₁ : U ⊞ V ⟶ U := biprod.fst
  let π₂ : U ⊞ V ⟶ V := biprod.snd
  let ι₁ : U ⟶ U ⊞ V := biprod.inl
  let ι₂ : V ⟶ U ⊞ V := biprod.inr
  have fst (x : K) : π₁ (sq.shortComplex.f x) = f x :=
    ConcreteCategory.congr_hom (biprod.lift_fst f (-g)) x
  have snd (x : K) : π₂ (sq.shortComplex.f x) = -g x :=
    ConcreteCategory.congr_hom (biprod.lift_snd f (-g)) x
  have desc (a : U) (b : V) :
      sq.shortComplex.g (ι₁ a + ι₂ b) = i a + j b := by
    rw [map_add]
    exact congrArg₂ (· + ·) (ConcreteCategory.congr_hom (biprod.inl_desc i j) a)
      (ConcreteCategory.congr_hom (biprod.inr_desc i j) b)
  refine shortExact_of_injective_surjective_exact _ ?_ ?_ ?_
  · intro a b h
    exact hf ((fst a).symm.trans ((congrArg π₁ h).trans (fst b)))
  · intro c
    obtain ⟨a, b, hab⟩ := surj c
    exact ⟨_, (desc a b).trans hab⟩
  · intro y hy
    have split (z : (U ⊞ V : ModuleCat R)) :
        ι₁ (π₁ z) + ι₂ (π₂ z) = z :=
      ConcreteCategory.congr_hom (biprod.total (X := U) (Y := V)) z
    obtain ⟨x, hx, hx'⟩ := ker (π₁ y) (π₂ y)
      (by rw [← desc, split, hy])
    refine ⟨x, ?_⟩
    rw [← split (sq.shortComplex.f x), fst, snd, hx, hx', split]

end Modules

end IntegralARC.Endomorphism.PushoutExt
