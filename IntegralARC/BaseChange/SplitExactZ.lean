module

public import Mathlib.Algebra.Ring.Int.Field
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Algebra.Field.ZMod

/-! # Detecting split exactness by prime fields

Factor the second differential through its image. The complex is exact after
arbitrary base change if the first differential surjects onto the kernel and
the image inclusion splits. Test these two assertions separately over prime
fields. The second is itself a surjectivity assertion on Hom.
-/

@[expose] public noncomputable section

namespace IntegralARC.BaseChange

open TensorProduct

universe u

/-- A nonzero finitely generated abelian group has a simple quotient,
and every simple abelian group is a prime field as a module. -/
theorem subsingleton_of_zmod_tensor_subsingleton {H : Type*} [AddCommGroup H] [Module.Finite ℤ H]
    (h : ∀ p : ℕ, Nat.Prime p → Subsingleton (ZMod p ⊗[ℤ] H)) : Subsingleton H := by
  by_contra! hn
  obtain ⟨M, hM, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule ℤ H)).resolve_left bot_ne_top
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp
    (isSimpleModule_iff_isCoatom.mpr hM)
  obtain ⟨a, rfl⟩ : ∃ a : ℤ, Ideal.span {a} = I :=
    ⟨_, Submodule.IsPrincipal.span_singleton_generator I⟩
  have hp := Int.prime_iff_natAbs_prime.mp (irreducible_iff_prime.mp
    ((Ideal.irreducible_iff_isMaximal_span_singleton_of_not_isField Int.not_isField).mpr hI))
  let p := a.natAbs
  have : Fact p.Prime := ⟨hp⟩
  let q := (e.trans (Int.quotientSpanEquivZMod a).toIntAlgEquiv.toLinearEquiv)
  let f := q.toLinearMap.comp M.mkQ
  obtain ⟨x, hx⟩ := (q.surjective.comp M.mkQ_surjective) (1 : ZMod p)
  have he : (1 : ZMod p) ⊗ₜ[ℤ] x = 0 := (h p hp).elim _ _
  have hh := congrArg (LinearMap.liftBaseChangeEquiv (ZMod p) f) he
  rw [map_zero] at hh
  change (1 : ZMod p) • q (M.mkQ x) = 0 at hh
  change q (M.mkQ x) = 1 at hx
  rw [one_smul, hx] at hh
  exact one_ne_zero hh

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

/-- Surjectivity onto a finitely generated abelian group is detected modulo primes. -/
theorem surjective_of_surjective_zmod [Module.Finite ℤ Y] (f : X →ₗ[ℤ] Y)
    (h : ∀ p : ℕ, Nat.Prime p → Function.Surjective (f.lTensor (ZMod p))) :
    Function.Surjective f := by
  rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
  apply subsingleton_of_zmod_tensor_subsingleton
  intro p hp
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective (ZMod p) (LinearMap.range f).mkQ_surjective x
  obtain ⟨z, rfl⟩ := h p hp y
  rw [← LinearMap.lTensor_comp_apply, LinearMap.range_mkQ_comp, LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- Restricting a homomorphism along an integral map commutes with extension of scalars. -/
private lemma precomp_baseChange [Module.Finite ℤ X] [Module.Free ℤ X]
    [Module.Finite ℤ Y] [Module.Free ℤ Y] (i : X →ₗ[ℤ] Y) (K : Type) [Field K]
    (z : K ⊗[ℤ] (Y →ₗ[ℤ] X)) :
    let j := TensorProduct.isBaseChange ℤ X K
    let k := TensorProduct.isBaseChange ℤ Y K
    (j.linearMapLeftRight j).equiv ((i.lcomp ℤ X).lTensor K z) =
      ((k.linearMapLeftRight j).equiv z).comp (i.baseChange K) := by
  dsimp only
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, LinearMap.add_comp]
  | tmul a f =>
    rw [IsBaseChange.equiv_tmul, LinearMap.lTensor_tmul, IsBaseChange.equiv_tmul]
    ext x
    simp
    erw [IsBaseChange.linearMapLeftRightHom_comp_apply, IsBaseChange.linearMapLeftRightHom_comp_apply]
    rfl

/-- An inclusion between lattices splits if every reduction is injective.
Apply the surjectivity criterion to restriction of homomorphisms. -/
theorem leftInverse_of_injective_zmod [Module.Finite ℤ X] [Module.Free ℤ X]
    [Module.Finite ℤ Y] [Module.Free ℤ Y] (i : X →ₗ[ℤ] Y)
    (h : ∀ p : ℕ, Nat.Prime p → Function.Injective (i.lTensor (ZMod p))) :
    ∃ r, r ∘ₗ i = LinearMap.id := by
  refine surjective_of_surjective_zmod (i.lcomp ℤ X) ?_ LinearMap.id
  intro p hp z
  have : Fact p.Prime := ⟨hp⟩
  let j := TensorProduct.isBaseChange ℤ X (ZMod p)
  let k := TensorProduct.isBaseChange ℤ Y (ZMod p)
  obtain ⟨r, hr⟩ := (i.baseChange (ZMod p)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (h p hp))
  obtain ⟨w, hw⟩ := (k.linearMapLeftRight j).equiv.surjective
    (((j.linearMapLeftRight j).equiv z).comp r)
  refine ⟨w, (j.linearMapLeftRight j).equiv.injective ?_⟩
  rw [precomp_baseChange i (ZMod p), hw, LinearMap.comp_assoc, hr, LinearMap.comp_id]

lemma leftInverse_of_exact [Module.Free ℤ Z] (i : X →ₗ[ℤ] Y) (p : Y →ₗ[ℤ] Z)
    (hi : Function.Injective i) (hp : Function.Surjective p) (h : Function.Exact i p) :
    ∃ r, r ∘ₗ i = LinearMap.id :=
  ((h.split_tfae hi hp).out 1 2).mp (Module.projective_lifting_property p LinearMap.id hp)

/-- Duality on a short exact sequence of lattices. -/
lemma dual_shortExact [Module.Free ℤ Z] (i : X →ₗ[ℤ] Y) (p : Y →ₗ[ℤ] Z)
    (hi : Function.Injective i) (hp : Function.Surjective p) (h : Function.Exact i p) :
    Function.Injective p.dualMap ∧ Function.Surjective i.dualMap ∧
    Function.Exact p.dualMap i.dualMap := by
  obtain ⟨r, hr⟩ := leftInverse_of_exact i p hi hp h
  refine ⟨LinearMap.dualMap_injective_of_surjective hp, fun φ ↦ ⟨φ.comp r, ?_⟩,
    LinearMap.exact_lcomp_of_exact_of_surjective ℤ h hp⟩
  exact LinearMap.ext fun x ↦ congrArg φ (LinearMap.congr_fun hr x)

/-- A submodule of a finite-free `ℤ`-module is finitely generated and free over `ℤ`. -/
theorem submodule_finite_free_int {M : Type*} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] (S : Submodule ℤ M) : Module.Finite ℤ S ∧ Module.Free ℤ S :=
  ⟨inferInstance, inferInstance⟩

/-- If `i : A →ₗ[ℤ] B` has a `ℤ`-linear left inverse `r`, then `i.lTensor R` is injective
for every commutative ring `R`. -/
lemma lTensor_injective_of_leftInverse {R : Type u} [CommRing R] {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] {i : A →ₗ[ℤ] B} {r : B →ₗ[ℤ] A} (h : r.comp i = LinearMap.id) :
    Function.Injective (i.lTensor R) := by
  intro x y hxy
  have := congrArg (r.lTensor R) hxy
  simpa [← LinearMap.lTensor_comp_apply, h] using this

/-- Factor a complex as `A → X ↪ Y ↠ Z → B`, where the middle three terms
form a short exact sequence. Exactness at `Y` is a condition on the outer maps. -/
lemma exact_middle_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (t : A →ₗ[ℤ] X) (i : X →ₗ[ℤ] Y) (q : Y →ₗ[ℤ] Z) (j : Z →ₗ[ℤ] B)
    (hi : Function.Injective i) (hq : Function.Surjective q) (h : Function.Exact i q) :
    Function.Exact (i.comp t) (j.comp q) ↔ Function.Surjective t ∧ Function.Injective j := by
  constructor
  · intro e
    constructor
    · intro x
      obtain ⟨a, ha⟩ := (e (i x)).mp (by rw [LinearMap.comp_apply, h.apply_apply_eq_zero, map_zero])
      exact ⟨a, hi ha⟩
    · refine (injective_iff_map_eq_zero j).mpr fun z hz ↦ ?_
      obtain ⟨y, rfl⟩ := hq z
      obtain ⟨a, ha⟩ := (e y).mp hz
      exact (h y).mpr ⟨t a, ha⟩
  · rintro ⟨ht, hj⟩ y
    rw [LinearMap.comp_apply, map_eq_zero_iff j hj, h y]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := ht x
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨t a, rfl⟩

/-- The criterion survives scalar extension whenever the middle sequence splits. -/
lemma exact_lTensor_middle_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module.Free ℤ Z]
    (t : A →ₗ[ℤ] X) (i : X →ₗ[ℤ] Y) (q : Y →ₗ[ℤ] Z) (j : Z →ₗ[ℤ] B)
    (hi : Function.Injective i) (hq : Function.Surjective q) (h : Function.Exact i q)
    (K : Type u) [CommRing K] :
    LinearMap.range ((i.comp t).lTensor K) = LinearMap.ker ((j.comp q).lTensor K) ↔
      Function.Surjective (t.lTensor K) ∧ Function.Injective (j.lTensor K) := by
  obtain ⟨s, hs⟩ := leftInverse_of_exact i q hi hq h
  rw [LinearMap.lTensor_comp, LinearMap.lTensor_comp, eq_comm, ← LinearMap.exact_iff]
  exact exact_middle_iff _ _ _ _ (lTensor_injective_of_leftInverse hs)
    (LinearMap.lTensor_surjective K hq) (lTensor_exact K h hq)

/-- **Exactness descent from prime fields.** It suffices that the middle and
last groups are lattices. No finiteness assumption is needed on the source. -/
theorem exact_lTensor_of_exact_zmod [Module.Free ℤ Y] [Module.Finite ℤ Y]
    [Module.Free ℤ Z] [Module.Finite ℤ Z]
    (f : X →ₗ[ℤ] Y) (g : Y →ₗ[ℤ] Z) (h : g.comp f = 0)
    (e : ∀ p : ℕ, Nat.Prime p →
      LinearMap.range (f.lTensor (ZMod p)) = LinearMap.ker (g.lTensor (ZMod p)))
    (R : Type u) [CommRing R] :
    LinearMap.range (f.lTensor R) = LinearMap.ker (g.lTensor R) := by
  let t := f.codRestrict (LinearMap.ker g) fun x ↦ LinearMap.congr_fun h x
  let i := (LinearMap.ker g).subtype
  let q := g.rangeRestrict
  let j := (LinearMap.range g).subtype
  have he : Function.Exact i q :=
    LinearMap.exact_iff.mpr (g.ker_rangeRestrict.trans (Submodule.range_subtype _).symm)
  have hq := LinearMap.surjective_rangeRestrict g
  have hp := fun p h ↦
    (exact_lTensor_middle_iff t i q j Subtype.val_injective hq he (ZMod p)).mp (e p h)
  have ht := surjective_of_surjective_zmod t fun p h ↦ (hp p h).1
  obtain ⟨r, hr⟩ := leftInverse_of_injective_zmod j fun p h ↦ (hp p h).2
  exact (exact_lTensor_middle_iff t i q j Subtype.val_injective hq he R).mpr
    ⟨LinearMap.lTensor_surjective R ht, lTensor_injective_of_leftInverse hr⟩

end IntegralARC.BaseChange
