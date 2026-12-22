module

public import IntegralARC.Statement
public import IntegralARC.BaseChange.ExtDescent
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Integral base-change descent for Auslander–Reiten counterexamples

Given a single `ℤ`-algebra `Γ` and left `Γ`-module `M`, both finitely generated and free over `ℤ`,
whose fibers over `ℚ` and every `ZMod p` are nonprojective and whose `ZMod p` fibers have
vanishing positive self-Ext and regular-coefficient Ext, base change `R ⊗[ℤ] Γ` and `R ⊗[ℤ] M` yields a
finite-free counterexample to the Auslander–Reiten conjecture over every nontrivial commutative
ring `R` (in every universe `u`), and in particular over every finite field. -/

@[expose] public noncomputable section

namespace IntegralARC.BaseChange

open TensorProduct CategoryTheory CategoryTheory.Abelian

universe u v

namespace BaseMod

variable {R : Type u} [CommRing R] {Γ : Type 0} [Ring Γ]
  {M N P : Type 0} [AddCommGroup M] [Module Γ M] [AddCommGroup N] [Module Γ N]
  [AddCommGroup P] [Module Γ P]

/-- Push forward a `BaseMod R Γ X` along any `ℤ`-linear map `φ : R →ₗ[ℤ] S`. -/
def pushLinear {S : Type v} [CommRing S] (φ : R →ₗ[ℤ] S)
    (X : Type 0) [AddCommGroup X] [Module Γ X] :
    BaseMod R Γ X →ₗ[ℤ] BaseMod S Γ X where
  toFun x := ⟨TensorProduct.map φ (LinearMap.id : X →ₗ[ℤ] X) x.val⟩
  map_add' x y := ext (map_add _ x.val y.val)
  map_smul' n x := ext (map_zsmul _ n x.val)

lemma pushLinear_smul {S : Type v} [CommRing S] (φ : R →ₗ[ℤ] S)
    (X : Type 0) [AddCommGroup X] [Module Γ X] (a : Γ) (x : BaseMod R Γ X) :
    pushLinear φ X (((1 : R) ⊗ₜ[ℤ] a) • x) = ((1 : S) ⊗ₜ[ℤ] a) • pushLinear φ X x := by
  cases x with | mk x =>
  induction x using TensorProduct.inductionOn with
  | tmul r m =>
    rw [smul_tmul, one_mul]
    apply ext
    change TensorProduct.map φ LinearMap.id (r ⊗ₜ[ℤ] (a • m)) =
      (((1 : S) ⊗ₜ[ℤ] a) • (⟨TensorProduct.map φ LinearMap.id (r ⊗ₜ[ℤ] m)⟩ : BaseMod S Γ X)).val
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
    change (φ r) ⊗ₜ[ℤ] (a • m) = (((1 : S) ⊗ₜ[ℤ] a) • (⟨(φ r) ⊗ₜ[ℤ] m⟩ : BaseMod S Γ X)).val
    rw [smul_tmul, one_mul]
  | add x₁ x₂ h₁ h₂ =>
    change pushLinear φ X (((1 : R) ⊗ₜ[ℤ] a) • (⟨x₁⟩ + ⟨x₂⟩)) =
      ((1 : S) ⊗ₜ[ℤ] a) • pushLinear φ X (⟨x₁⟩ + ⟨x₂⟩)
    rw [smul_add, map_add, h₁, h₂, map_add, smul_add]

lemma pushLinear_map {S : Type v} [CommRing S] (φ : R →ₗ[ℤ] S) (f : M →ₗ[Γ] N)
    (x : BaseMod R Γ M) :
    map S f (pushLinear φ M x) = pushLinear φ N (map R f x) := by
  cases x with | mk x =>
  induction x using TensorProduct.inductionOn with
  | tmul r m =>
    apply ext
    change ((f.restrictScalars ℤ).lTensor S) (TensorProduct.map φ LinearMap.id (r ⊗ₜ[ℤ] m)) =
      TensorProduct.map φ LinearMap.id (((f.restrictScalars ℤ).lTensor R) (r ⊗ₜ[ℤ] m))
    simp [TensorProduct.map_tmul, LinearMap.lTensor_tmul]
  | add x₁ x₂ h₁ h₂ =>
    change map S f (pushLinear φ M (⟨x₁⟩ + ⟨x₂⟩)) = pushLinear φ N (map R f (⟨x₁⟩ + ⟨x₂⟩))
    rw [map_add, map_add, map_add, map_add, h₁, h₂]

/-- Generate the extended module by the integral elements. -/
def unit (R : Type u) [CommRing R] (Γ M : Type) [Ring Γ] [AddCommGroup M] [Module Γ M] :
    M →ₗ[ℤ] BaseMod R Γ M :=
  ((toTensorEquiv (Γ := Γ)).symm.toLinearMap.restrictScalars ℤ).comp (TensorProduct.mk ℤ R M 1)

/-- A compatible map on generators extends linearly over the base-changed algebra. -/
def lift (f : M →ₗ[ℤ] BaseMod R Γ N)
    (hf : ∀ a : Γ, ∀ m, f (a • m) = ((1 : R) ⊗ₜ[ℤ] a) • f m) :
    BaseMod R Γ M →ₗ[BaseAlg R Γ] BaseMod R Γ N :=
  let g := LinearMap.liftBaseChangeEquiv R f
  { toFun x := g x.val
    map_add' x y := map_add g x.val y.val
    map_smul' a x := by
      rcases x with ⟨x⟩
      change g (actionHom a x) = a • g x
      induction a using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb, add_smul]
      | tmul c a =>
        induction x using TensorProduct.inductionOn with
        | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
        | tmul d m =>
          have h := smul_tmul (Γ := Γ) c d a m
          change g (((c ⊗ₜ[ℤ] a) • (⟨d ⊗ₜ[ℤ] m⟩ : BaseMod R Γ M)).val) = _
          rw [h]
          change (c * d) • f (a • m) = (c ⊗ₜ[ℤ] a) • d • f m
          have ht : (c ⊗ₜ[ℤ] a) = c • ((1 : R) ⊗ₜ[ℤ] a) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hf, ht, smul_assoc, smul_comm ((1 : R) ⊗ₜ[ℤ] a) d, ← mul_smul] }

/-- A splitting over `R` gives a splitting over `S` as soon as a linear
functional carries the unit of `R` to the unit of `S`. -/
theorem projective_of_unital_linear [Module.Finite ℤ M] {S : Type v} [CommRing S]
    (φ : R →ₗ[ℤ] S) (hφ : φ 1 = 1) (h : Module.Projective (BaseAlg R Γ) (BaseMod R Γ M)) :
    Module.Projective (BaseAlg S Γ) (BaseMod S Γ M) := by
  obtain ⟨r, π, hπ⟩ := exists_finFree_surjection (Γ := Γ) (M := M)
  have hπR : Function.Surjective (map R π) :=
    (ModuleCat.epi_iff_surjective _).mp (epi_catMap R π hπ)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (map R π) LinearMap.id hπR
  let f := (pushLinear (Γ := Γ) φ (Fin r → Γ)).comp
    ((s.restrictScalars ℤ).comp (unit R Γ M))
  have hf (a : Γ) (m : M) : f (a • m) = ((1 : S) ⊗ₜ[ℤ] a) • f m := by
    have hm : unit R Γ M (a • m) = ((1 : R) ⊗ₜ[ℤ] a) • unit R Γ M m := by
      change (⟨(1 : R) ⊗ₜ[ℤ] (a • m)⟩ : BaseMod R Γ M) =
        ((1 : R) ⊗ₜ[ℤ] a) • (⟨(1 : R) ⊗ₜ[ℤ] m⟩ : BaseMod R Γ M)
      rw [smul_tmul, one_mul]
    change pushLinear φ _ (s (unit R Γ M (a • m))) = _
    rw [hm, map_smul, pushLinear_smul]
    rfl
  have he (m : M) : map S π (f m) = unit S Γ M m := by
    change map S π (pushLinear φ _ (s (unit R Γ M m))) = _
    rw [pushLinear_map, ← LinearMap.comp_apply, hs, LinearMap.id_apply]
    apply BaseMod.ext
    change TensorProduct.map φ LinearMap.id ((1 : R) ⊗ₜ[ℤ] m) = (1 : S) ⊗ₜ[ℤ] m
    rw [TensorProduct.map_tmul, hφ, LinearMap.id_apply]
  refine Module.Projective.of_split (lift f hf) (map S π) (LinearMap.ext fun ⟨x⟩ ↦ ?_)
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [show (⟨x + y⟩ : BaseMod S Γ M) = ⟨x⟩ + ⟨y⟩ from rfl, map_add, hx, hy, map_add]
  | tmul c m =>
    change map S π (c • f m) = (⟨c ⊗ₜ[ℤ] m⟩ : BaseMod S Γ M)
    rw [LinearMap.map_smul_of_tower, he]
    apply BaseMod.ext
    change c • ((1 : S) ⊗ₜ[ℤ] m) = c ⊗ₜ[ℤ] m
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- A linear retraction of any field extension. -/
lemma exists_field_retraction {k₀ : Type} [Field k₀] {k : Type u} [Field k] [Algebra k₀ k] :
    ∃ ρ : k →ₗ[k₀] k₀, ρ 1 = 1 := by
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap k₀ k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k₀ k).injective)
  refine ⟨ρ, ?_⟩
  simpa using LinearMap.congr_fun hρ 1

/-- Nonprojectivity over the rational and prime-characteristic fibers implies nonprojectivity
after base change to every nontrivial commutative ring. -/
theorem nonprojective_baseMod_of_prime_field_fibers [Module.Finite ℤ M]
    (hnp_rat : ¬ Module.Projective (BaseAlg ℚ Γ) (BaseMod ℚ Γ M))
    (hnp_zmod : ∀ (p : ℕ) [Fact p.Prime],
      ¬ Module.Projective (BaseAlg (ZMod p) Γ) (BaseMod (ZMod p) Γ M))
    (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ Module.Projective (BaseAlg R Γ) (BaseMod R Γ M) := by
  intro hproj
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R
  let k : Type u := R ⧸ 𝔪
  let _ : Field k := Ideal.Quotient.field 𝔪
  let q : R →+* k := Ideal.Quotient.mk 𝔪
  let qLin : R →ₗ[ℤ] k := q.toAddMonoidHom.toIntLinearMap
  have hproject (k₀ : Type) [Field k₀] (ι : k₀ →+* k) :
      Module.Projective (BaseAlg k₀ Γ) (BaseMod k₀ Γ M) := by
    let _ := ι.toAlgebra
    obtain ⟨ρ, hρ⟩ := exists_field_retraction (k₀ := k₀) (k := k)
    apply projective_of_unital_linear ((ρ.restrictScalars ℤ).comp qLin) _ hproj
    change ρ (q 1) = 1
    rw [map_one, hρ]
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | h0
  · have _ : Fact (ringChar k).Prime := ⟨hp⟩
    exact hnp_zmod (ringChar k) (hproject (ZMod (ringChar k)) (ZMod.castHom dvd_rfl k))
  · have hspec : CharP k 0 := ⟨by
      intro x
      have hsp := ringChar.spec k x
      rwa [h0] at hsp⟩
    have _ : CharZero k := CharP.charP_to_charZero k
    exact hnp_rat (hproject ℚ (Rat.castHom k))

end BaseMod

/-- **Main integral base-change theorem.**
A single finite-free `ℤ`-algebra `Γ` and finite-free `Γ`-module `M` whose fibers over
`ℚ` and every `ZMod p` are nonprojective and whose `ZMod p` fibers have vanishing positive self-Ext and
regular-coefficient Ext yield `CommRingRefutation.{u}` in every universe `u` (and hence
`FiniteFieldRefutation.{u}`). -/
theorem commRingRefutation_of_integral_witness
    (Γ : Type 0) [Ring Γ] [Module.Free ℤ Γ] [Module.Finite ℤ Γ]
    (M : Type 0) [AddCommGroup M] [Module Γ M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (hnp_rat : ¬ Module.Projective (BaseAlg ℚ Γ) (BaseMod ℚ Γ M))
    (hnp_zmod : ∀ (p : ℕ) [Fact p.Prime],
      ¬ Module.Projective (BaseAlg (ZMod p) Γ) (BaseMod (ZMod p) Γ M))
    (hext : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ),
      Subsingleton (Ext (BaseMod.cat (ZMod p) Γ M) (BaseMod.cat (ZMod p) Γ M) (n + 1)) ∧
      Subsingleton (Ext (BaseMod.cat (ZMod p) Γ M)
        (ModuleCat.of (BaseAlg (ZMod p) Γ) (BaseAlg (ZMod p) Γ)) (n + 1))) :
    CommRingRefutation.{u} := by
  intro R _ _
  have _ : Module.Finite R (BaseAlg R Γ) := finite_tensor_of_finite R Γ
  have _ : Module.Free R (BaseAlg R Γ) := Module.Free.of_equiv (BaseMod.toTensorEquiv (R := R) (Γ := Γ) (M := Γ))
  have hext_reg_zmod : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ),
      Subsingleton (Ext (BaseMod.cat (ZMod p) Γ M) (BaseMod.cat (ZMod p) Γ Γ) (n + 1)) := by
    intro p _ n
    let e : BaseMod.cat (ZMod p) Γ Γ ≅ ModuleCat.of (BaseAlg (ZMod p) Γ) (BaseAlg (ZMod p) Γ) :=
      (BaseMod.regularEquiv (R := ZMod p) (Γ := Γ)).toModuleIso
    exact ((extFunctor (n + 1)).obj (Opposite.op (BaseMod.cat (ZMod p) Γ M)) |>.mapIso e)
      |>.addCommGroupIsoToAddEquiv.subsingleton_congr.mpr (hext p n).2
  refine ⟨BaseAlg R Γ, inferInstance, inferInstance, inferInstance, inferInstance,
    BaseMod.cat R Γ M, inferInstance, inferInstance, inferInstance, inferInstance,
    BaseMod.nonprojective_baseMod_of_prime_field_fibers hnp_rat hnp_zmod R, fun n ↦ ⟨?_, ?_⟩⟩
  · exact BaseMod.ext_subsingleton_baseMod_of_zmod_fibers (Γ := Γ) (N := M) n M
      (fun p _ m ↦ (hext p m).1) R
  · have hreg := BaseMod.ext_subsingleton_baseMod_of_zmod_fibers (Γ := Γ) (N := Γ) n M
      hext_reg_zmod R
    let e : BaseMod.cat R Γ Γ ≅ ModuleCat.of (BaseAlg R Γ) (BaseAlg R Γ) :=
      (BaseMod.regularEquiv (R := R) (Γ := Γ)).toModuleIso
    exact ((extFunctor (n + 1)).obj (Opposite.op (BaseMod.cat R Γ M)) |>.mapIso e)
      |>.addCommGroupIsoToAddEquiv.symm.subsingleton_congr.mpr hreg

end IntegralARC.BaseChange
