module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Integral and finite-field counterexamples to the Auslander–Reiten and Tachikawa conjectures

This file states the headline theorems of *An integral counterexample to the
Auslander–Reiten conjecture* using Mathlib definitions only:

* `IntegralAugmentedRefutation` (Theorem A): a single finite-free augmented `ℤ`-algebra
  `Δ →+* ℤ` whose rank-one augmentation module `S_R` over every nontrivial commutative
  ring `R` has endomorphism ring `R`, infinite projective dimension, vanishing positive
  self-Ext, and vanishing Ext into the regular module in all degrees `n ≥ 0` (infinite
  grade), and is injective simple over every field.
* `CommRingRefutation` and `FiniteFieldRefutation`: the Auslander–Reiten conjecture fails
  for finite-free algebras over every nontrivial commutative ring and for
  finite-dimensional algebras over every finite field.
* `SymmetricTachikawaRefutation` (Corollary B): a single finite-free symmetric `ℤ`-algebra
  `S` with a self-orthogonal nonprojective rank-one augmentation module of infinite
  projective dimension over every nontrivial commutative ring (simple over every field),
  and the finite-free `ℤ`-algebra `Γ` opposite to the endomorphism algebra of the direct sum
  of `S` and the augmentation module. Its field fibres have infinite dominant dimension and are
  non-self-injective yet satisfy `Ext^{n+1}(D_k Γ_k, Γ_k) = 0` for all `n : ℕ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct

namespace IntegralARC

universe u

/-- Scalar extension of an integral augmentation `ε : Δ →+* ℤ` to `R ⊗[ℤ] Δ →ₐ[R] R`. -/
noncomputable def baseChangeAug {Δ : Type} [Ring Δ] (ε : Δ →+* ℤ)
    (R : Type u) [CommRing R] : (R ⊗[ℤ] Δ) →ₐ[R] R :=
  Algebra.TensorProduct.lift (Algebra.ofId R R)
    ((Algebra.ofId ℤ R).comp ε.toIntAlgHom) (fun _ _ ↦ Commute.all _ _)

/-- The rank-one augmentation left module over `R ⊗[ℤ] Δ` induced by `ε : Δ →+* ℤ`. -/
def AugMod {Δ : Type} [Ring Δ] (_ε : Δ →+* ℤ) (R : Type u) : Type u := R

namespace AugMod

variable {Δ : Type} [Ring Δ] (ε : Δ →+* ℤ) (R : Type u) [CommRing R]

instance : AddCommGroup (AugMod ε R) := inferInstanceAs (AddCommGroup R)

instance instBaseModule : Module R (AugMod ε R) := inferInstanceAs (Module R R)

noncomputable instance instAlgModule : Module (R ⊗[ℤ] Δ) (AugMod ε R) :=
  Module.compHom R (baseChangeAug ε R).toRingHom

noncomputable instance instScalarTower : IsScalarTower R (R ⊗[ℤ] Δ) (AugMod ε R) where
  smul_assoc r x m := by
    let m' : R := m
    change (baseChangeAug ε R (r • x)) * m' = r * ((baseChangeAug ε R x) * m')
    rw [map_smul, smul_eq_mul, mul_assoc]

instance : Module.Free R (AugMod ε R) := inferInstanceAs (Module.Free R R)

instance : Module.Finite R (AugMod ε R) := inferInstanceAs (Module.Finite R R)

end AugMod

/-- The rank-one augmentation left module over `S` itself induced by `ε : S →+* ℤ`. -/
def AugInt {S : Type} [Ring S] (_ε : S →+* ℤ) : Type := ℤ

namespace AugInt

variable {S : Type} [Ring S] (ε : S →+* ℤ)

instance : AddCommGroup (AugInt ε) := inferInstanceAs (AddCommGroup ℤ)

instance : Module S (AugInt ε) := Module.compHom ℤ ε

end AugInt

/-- A finite-free `ℤ`-algebra `S` is symmetric if it admits a symmetric `ℤ`-linear trace
form inducing a `ℤ`-linear bijection `S ≃ₗ[ℤ] Module.Dual ℤ S`. -/
def IsSymmetricIntAlgebra (S : Type) [Ring S] : Prop :=
  ∃ tr : S →ₗ[ℤ] ℤ,
    (∀ a b : S, tr (a * b) = tr (b * a)) ∧
    Function.Bijective (fun a : S ↦ tr.comp (LinearMap.mulLeft ℤ a))

/-- The left `A`-module structure on the `k`-linear dual `Module.Dual k A` given by
`(a • f)(x) = f(x * a)`. -/
def DualRegular (k : Type u) [CommRing k] (A : Type u) [Ring A] [Algebra k A] : Type u :=
  Module.Dual k A

namespace DualRegular

variable (k : Type u) [CommRing k] (A : Type u) [Ring A] [Algebra k A]

instance : AddCommGroup (DualRegular k A) := inferInstanceAs (AddCommGroup (Module.Dual k A))

instance : Module A (DualRegular k A) where
  smul a f :=
    let f' : Module.Dual k A := f
    { toFun := fun x ↦ f' (x * a)
      map_add' := fun x y ↦ by rw [add_mul, map_add]
      map_smul' := fun r x ↦ by
        rw [Algebra.smul_mul_assoc, map_smul, RingHom.id_apply] }
  one_smul f := by
    let f' : Module.Dual k A := f
    apply LinearMap.ext; intro x; change f' (x * 1) = f' x; rw [mul_one]
  mul_smul a b f := by
    let f' : Module.Dual k A := f
    apply LinearMap.ext; intro x; change f' (x * (a * b)) = f' (x * a * b); rw [mul_assoc]
  smul_zero a := by apply LinearMap.ext; intro x; rfl
  smul_add a f g := by apply LinearMap.ext; intro x; rfl
  add_smul a b f := by
    let f' : Module.Dual k A := f
    apply LinearMap.ext; intro x; change f' (x * (a + b)) = f' (x * a) + f' (x * b)
    rw [mul_add, map_add]
  zero_smul f := by
    let f' : Module.Dual k A := f
    apply LinearMap.ext; intro x; change f' (x * 0) = 0; rw [mul_zero, map_zero]

end DualRegular

/-- A ring `B` has infinite dominant dimension if there is an exact sequence
`0 → B → I 0 → I 1 → ⋯` of left modules whose terms are finitely generated, projective and
injective. For a finite-dimensional algebra over a field this means that all terms of the
minimal injective resolution of the regular module are projective, since the minimal
resolution is a direct summand of every other one. -/
def HasInfiniteDominantDimension (B : Type u) [Ring B] : Prop :=
  ∃ (I : ℕ → ModuleCat.{u} B) (η : B →ₗ[B] I 0) (d : ∀ n, I n →ₗ[B] I (n + 1)),
    (∀ n, Module.Finite B (I n) ∧ Module.Projective B (I n) ∧ Module.Injective B (I n)) ∧
      Function.Injective η ∧ Function.Exact η (d 0) ∧ ∀ n, Function.Exact (d n) (d (n + 1))

/-- **Theorem A (integral rank-one infinite-grade ARC refutation).**
There is a single finite-free `ℤ`-algebra `Δ` with an augmentation `ε : Δ →+* ℤ` such that
for every nontrivial commutative ring `R`, the rank-one augmentation left `(R ⊗[ℤ] Δ)`-module
`S_R` has endomorphism ring `R`, infinite projective dimension, zero positive self-Ext, and zero
Ext into the regular module in all degrees `n ≥ 0` (infinite grade). Over every field `k`, `S_k` is an injective
simple module. -/
def IntegralAugmentedRefutation : Prop :=
  ∃ (Δ : Type) (_ : Ring Δ) (_ : Module.Free ℤ Δ) (_ : Module.Finite ℤ Δ) (ε : Δ →+* ℤ),
    (∀ (R : Type u) [CommRing R] [Nontrivial R],
      let M : ModuleCat.{u} (R ⊗[ℤ] Δ) := ModuleCat.of (R ⊗[ℤ] Δ) (AugMod ε R)
      Nonempty (Module.End (R ⊗[ℤ] Δ) (AugMod ε R) ≃+* R) ∧
      ¬ Module.Projective (R ⊗[ℤ] Δ) (AugMod ε R) ∧
      projectiveDimension M = ⊤ ∧
      (∀ n : ℕ, Subsingleton (Ext M M (n + 1))) ∧
      (∀ n : ℕ, Subsingleton (Ext M (ModuleCat.of (R ⊗[ℤ] Δ) (R ⊗[ℤ] Δ)) n))) ∧
    (∀ (k : Type u) [Field k],
      IsSimpleModule (k ⊗[ℤ] Δ) (AugMod ε k) ∧
      Module.Injective (k ⊗[ℤ] Δ) (AugMod ε k))

/-- There is a finite-free algebra over the given commutative ring with a finite-free,
nonprojective left module whose positive self-Ext and regular-coefficient Ext groups vanish. -/
def HasFreeCounterexample (R : Type u) [CommRing R] : Prop :=
  ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (_ : Module.Free R A) (_ : Module.Finite R A)
    (M : ModuleCat.{u} A) (_ : Module R M) (_ : IsScalarTower R A M),
    Module.Free R M ∧ Module.Finite R M ∧ ¬ Module.Projective A M ∧
      ∀ n : ℕ, Subsingleton (Ext M M (n + 1)) ∧
        Subsingleton (Ext M (ModuleCat.of A A) (n + 1))

/-- The Auslander–Reiten conjecture fails over every nontrivial commutative ring,
with both the algebra and module finite free over the base ring. -/
def CommRingRefutation : Prop :=
  ∀ (R : Type u) [CommRing R] [Nontrivial R], HasFreeCounterexample R

/-- There is a finite-dimensional algebra over the given field with a finitely generated,
nonprojective left module whose positive self-Ext and regular-coefficient Ext groups vanish. -/
def HasCounterexample (k : Type u) [Field k] : Prop :=
  ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : FiniteDimensional k A)
    (M : ModuleCat.{u} A), Module.Finite A M ∧ ¬ Module.Projective A M ∧
      ∀ n : ℕ, Subsingleton (Ext M M (n + 1)) ∧
        Subsingleton (Ext M (ModuleCat.of A A) (n + 1))

/-- The finite-field refutation quantifies over every finite field. -/
def FiniteFieldRefutation : Prop :=
  ∀ (k : Type u) [Field k] [Finite k], HasCounterexample k

/-- **Corollary B (symmetric Tachikawa II and Tachikawa I over every field).**
There is a finite-free symmetric `ℤ`-algebra `S` with an augmentation `ε : S →+* ℤ` whose
rank-one augmentation module has infinite projective dimension and zero positive self-Ext over
every nontrivial commutative ring (and is simple over every field). The opposite `Γ` of the
endomorphism ring of the left module `S ⊕ S_ℤ`, where `S_ℤ` is the augmentation module, is a
finite-free `ℤ`-algebra whose field fibres have infinite dominant dimension and are
non-self-injective yet satisfy `Ext^{n+1}(D_k Γ_k, Γ_k) = 0` for all `n : ℕ`. -/
def SymmetricTachikawaRefutation : Prop :=
  ∃ (S : Type) (_ : Ring S) (_ : Module.Free ℤ S) (_ : Module.Finite ℤ S)
      (_ : IsSymmetricIntAlgebra S) (ε : S →+* ℤ),
    (∀ (R : Type u) [CommRing R] [Nontrivial R],
      let M : ModuleCat.{u} (R ⊗[ℤ] S) := ModuleCat.of (R ⊗[ℤ] S) (AugMod ε R)
      ¬ Module.Projective (R ⊗[ℤ] S) (AugMod ε R) ∧
      projectiveDimension M = ⊤ ∧
      ∀ n : ℕ, Subsingleton (Ext M M (n + 1))) ∧
    (∀ (k : Type u) [Field k],
      IsSimpleModule (k ⊗[ℤ] S) (AugMod ε k)) ∧
    ∃ (Γ : Type) (_ : Ring Γ) (_ : Module.Free ℤ Γ) (_ : Module.Finite ℤ Γ)
      (_ : Γ ≃+* (Module.End S (S × AugInt ε))ᵐᵒᵖ),
    ∀ (k : Type u) [Field k],
      HasInfiniteDominantDimension (k ⊗[ℤ] Γ) ∧
      ¬ Module.Injective (k ⊗[ℤ] Γ) (k ⊗[ℤ] Γ) ∧
      ∀ n : ℕ, Subsingleton (Ext
        (ModuleCat.of (k ⊗[ℤ] Γ) (DualRegular k (k ⊗[ℤ] Γ)))
        (ModuleCat.of (k ⊗[ℤ] Γ) (k ⊗[ℤ] Γ)) (n + 1))

/-- Theorem A immediately implies the commutative-ring ARC refutation. -/
theorem commRingRefutation_of_integralAugmented
    (h : IntegralAugmentedRefutation.{u}) : CommRingRefutation.{u} := by
  rcases h with ⟨Δ, _, _, _, ε, hR, _⟩
  intro R _ _
  obtain ⟨_, hnp, _, hself, hreg⟩ := hR R
  exact ⟨R ⊗[ℤ] Δ, inferInstance, inferInstance, inferInstance, inferInstance,
    ModuleCat.of (R ⊗[ℤ] Δ) (AugMod ε R), inferInstance, inferInstance,
    inferInstance, inferInstance, hnp, fun n ↦ ⟨hself n, hreg (n + 1)⟩⟩

/-- The commutative-ring refutation immediately implies the all-fields refutation. -/
theorem hasCounterexample_of_hasFreeCounterexample {k : Type u} [Field k]
    (h : HasFreeCounterexample k) : HasCounterexample k := by
  rcases h with ⟨A, _, _, _, _, M, _, _, _, hMfin, hnp, hext⟩
  exact ⟨A, inferInstance, inferInstance, inferInstance, M,
    Module.Finite.of_restrictScalars_finite k A M, hnp, hext⟩

/-- The commutative-ring refutation immediately implies the finite-field refutation. -/
theorem finiteFieldRefutation_of_commRingRefutation (h : CommRingRefutation.{u}) :
    FiniteFieldRefutation.{u} :=
  fun k _ _ ↦ hasCounterexample_of_hasFreeCounterexample (h k)

end IntegralARC
