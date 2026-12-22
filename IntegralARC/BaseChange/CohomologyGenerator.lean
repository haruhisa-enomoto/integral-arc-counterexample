module

public import IntegralARC.BaseChange.SplitExactZ
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.Data.Nat.Prime.Infinite

/-! # A generator of cohomology detected over the prime fields

For a complex `X → Y → Z` of abelian groups and a cycle `z : Y`, adjoin
`z` to the incoming differential. Exactness of this augmented complex
gives generation. Uniqueness makes the coefficient of `z` a well-defined
functional on cycles. Extend the functional to `Y` and tensor it with any
ring to read off the coefficient after base change.
-/

@[expose] public noncomputable section

namespace IntegralARC.BaseChange

open TensorProduct

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

/-- Every cohomology class has a unique scalar representative along `z`. -/
def IsCohomologyGenerator (d : X →ₗ[ℤ] Y) (g : Y →ₗ[ℤ] Z) (z : Y)
    (R : Type*) [CommRing R] : Prop :=
  ∀ y, g.lTensor R y = 0 → ∃! c : R, y - c ⊗ₜ[ℤ] z ∈ LinearMap.range (d.lTensor R)

private def augment (d : X →ₗ[ℤ] Y) (z : Y) : (ℤ × X) →ₗ[ℤ] Y :=
  (LinearMap.toSpanSingleton ℤ Y z).coprod d

private lemma mem_range_augment (d : X →ₗ[ℤ] Y) (z : Y) (R : Type*) [CommRing R]
    (y : R ⊗[ℤ] Y) :
    y ∈ LinearMap.range ((augment d z).lTensor R) ↔
      ∃ c : R, y - c ⊗ₜ[ℤ] z ∈ LinearMap.range (d.lTensor R) := by
  let e := (prodRight ℤ ℤ R ℤ X).trans ((TensorProduct.rid ℤ R).prodCongr (LinearEquiv.refl ℤ _))
  have h (v : R ⊗[ℤ] (ℤ × X)) :
      (augment d z).lTensor R v = (e v).1 ⊗ₜ[ℤ] z + d.lTensor R (e v).2 := by
    induction v using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, Prod.fst_add, Prod.snd_add, add_tmul, ha, hb]; abel
    | tmul r a =>
      change r ⊗ₜ[ℤ] (a.1 • z + d a.2) = (a.1 • r) ⊗ₜ[ℤ] z + r ⊗ₜ[ℤ] d a.2
      rw [tmul_add, tmul_smul, smul_tmul']
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, (e v).2, eq_sub_of_add_eq' (h v).symm⟩
  · rintro ⟨c, w, hw⟩
    obtain ⟨v, hv⟩ := e.surjective (c, w)
    exact ⟨v, by rw [h, hv]; exact add_eq_of_eq_sub' hw⟩

variable [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ Z]

/-- A functional killing the relations descends through a presentation of
the cycles and extends to the middle term, since the image of `g` is free. -/
private lemma extend_coefficient (f : X →ₗ[ℤ] Y) (g : Y →ₗ[ℤ] Z) (l : X →ₗ[ℤ] ℤ)
    (hex : Function.Exact f g) (h : ∀ x, f x = 0 → l x = 0) :
    ∃ π : Y →ₗ[ℤ] ℤ, π.comp f = l := by
  let t := f.codRestrict (LinearMap.ker g) hex.apply_apply_eq_zero
  have ht : Function.Surjective t := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := (hex y).mp hy
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property t LinearMap.id ht
  obtain ⟨r, hr⟩ := leftInverse_of_exact (LinearMap.ker g).subtype g.rangeRestrict
    Subtype.val_injective g.surjective_rangeRestrict
    (LinearMap.exact_iff.mpr (g.ker_rangeRestrict.trans (Submodule.range_subtype _).symm))
  refine ⟨l.comp (s.comp r), LinearMap.ext fun x ↦ ?_⟩
  change l (s ((r.comp (LinearMap.ker g).subtype) (t x))) = l x
  rw [hr, LinearMap.id_apply, ← sub_eq_zero, ← map_sub]
  exact h _ (by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val (LinearMap.congr_fun hs (t x))))

/-- A cycle giving a basis for cohomology after reduction at each prime
gives a basis after arbitrary scalar extension. Only `Y` and `Z` need be lattices. -/
theorem cohomologyGenerator_of_zmod [Module.Finite ℤ Z] (d : X →ₗ[ℤ] Y) (g : Y →ₗ[ℤ] Z)
    (hd : g.comp d = 0) (z : Y) (hz : g z = 0)
    (h : ∀ p : ℕ, p.Prime → IsCohomologyGenerator d g z (ZMod p))
    (R : Type*) [CommRing R] : IsCohomologyGenerator d g z R := by
  let f := augment d z
  have gf : g.comp f = 0 := by
    apply LinearMap.ext
    intro x
    change g (x.1 • z + d x.2) = 0
    rw [map_add, map_smul, hz, smul_zero, zero_add]
    exact LinearMap.congr_fun hd _
  have he (p : ℕ) (hp : p.Prime) :
      LinearMap.range (f.lTensor (ZMod p)) = LinearMap.ker (g.lTensor (ZMod p)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.lTensor_comp_apply, gf, LinearMap.lTensor_zero,
        LinearMap.zero_apply]
    · exact fun y hy ↦ (mem_range_augment d z _ y).mpr (h p hp y hy).exists
  have hex : Function.Exact f g := by
    intro y
    constructor
    · intro hy
      have hy' : (1 : ℤ) ⊗ₜ[ℤ] y ∈ LinearMap.ker (g.lTensor ℤ) := by simp [hy]
      rw [← exact_lTensor_of_exact_zmod f g gf he ℤ] at hy'
      obtain ⟨v, hv⟩ := hy'
      have hnat : f (TensorProduct.lid ℤ _ v) = TensorProduct.lid ℤ _ (f.lTensor ℤ v) := by
        clear hv
        induction v using TensorProduct.inductionOn with
        | add a b ha hb => simp only [map_add, ha, hb]
        | tmul r x => simp
      exact ⟨_, hnat.trans (by rw [hv, lid_tmul, one_smul])⟩
    · rintro ⟨x, rfl⟩
      exact LinearMap.congr_fun gf x
  obtain ⟨π, hπ⟩ := extend_coefficient f g (LinearMap.fst ℤ ℤ X) hex (by
    rintro ⟨a, x⟩ hx
    change a • z + d x = 0 at hx
    change a = 0
    by_contra ha
    obtain ⟨p, hlt, hp⟩ := Nat.exists_infinite_primes (a.natAbs + 1)
    have hu : (a : ZMod p) = 0 := by
      refine (h p hp 0 (map_zero _)).unique ⟨(1 : ZMod p) ⊗ₜ[ℤ] x, ?_⟩ (by simp)
      rw [LinearMap.lTensor_tmul, ← sub_eq_iff_eq_add'.mpr hx.symm, tmul_sub, tmul_zero,
        tmul_smul, smul_tmul', zsmul_eq_mul, mul_one]
    exact Nat.not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha)
      (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hu))) hlt)
  have hπz : π z = 1 := by
    have e := LinearMap.congr_fun hπ (1, 0)
    change π ((1 : ℤ) • z + d 0) = 1 at e
    simpa using e
  have hπd : π.comp d = 0 := by
    apply LinearMap.ext
    intro x
    have e := LinearMap.congr_fun hπ (0, x)
    change π ((0 : ℤ) • z + d x) = 0 at e
    simpa using e
  intro y hy
  obtain ⟨c, hc⟩ := (mem_range_augment d z R y).mp
    (by rw [exact_lTensor_of_exact_zmod f g gf he R]; exact hy)
  have unique (a : R) (ha : y - a ⊗ₜ[ℤ] z ∈ LinearMap.range (d.lTensor R)) :
      TensorProduct.rid ℤ R (π.lTensor R y) = a := by
    obtain ⟨x, hx⟩ := ha
    have e := congrArg (π.lTensor R) hx
    rw [← LinearMap.lTensor_comp_apply, hπd, LinearMap.lTensor_zero, LinearMap.zero_apply,
      map_sub, LinearMap.lTensor_tmul, hπz, eq_comm, sub_eq_zero] at e
    rw [e, rid_tmul, one_smul]
  exact ⟨c, hc, fun a ha ↦ (unique a ha).symm.trans (unique c hc)⟩

end IntegralARC.BaseChange
