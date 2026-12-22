module

public import IntegralARC.BaseChange.ProjectiveStep
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import IntegralARC.BaseChange.SplitExactZ
public import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Scalar extension of lattices

Extend an integral algebra and its modules to a commutative base ring.
A presentation with free integral quotient stays exact, even when the
new base ring has torsion. On a finite free source the Hom comparison
is the usual isomorphism commuting finite products with tensor products.
-/

@[expose] public noncomputable section

namespace IntegralARC.BaseChange

open TensorProduct CategoryTheory CategoryTheory.Abelian

universe u v

/-- Base change of a `ℤ`-algebra `Γ` to a commutative ring `R`. -/
abbrev BaseAlg (R : Type u) [CommRing R] (Γ : Type 0) [Ring Γ] : Type u :=
  R ⊗[ℤ] Γ

/-- Base change of a left `Γ`-module `M` to a left `BaseAlg R Γ`-module. Wrapped as a one-field
structure so the `R`-module and `(R ⊗[ℤ] Γ)`-module instances have no typeclass diamonds. -/
structure BaseMod (R : Type u) [CommRing R] (Γ : Type 0) [Ring Γ]
    (M : Type 0) [AddCommGroup M] [Module Γ M] : Type u where
  val : R ⊗[ℤ] M

/-- If `M` is finitely generated over `ℤ`, then `R ⊗[ℤ] M` is finitely generated over `R`. -/
lemma finite_tensor_of_finite (R : Type u) [CommRing R] (M : Type 0) [AddCommGroup M]
    [Module.Finite ℤ M] : Module.Finite R (R ⊗[ℤ] M) := by
  infer_instance

namespace BaseMod

variable {R : Type u} [CommRing R] {Γ : Type 0} [Ring Γ]
  {M N P : Type 0} [AddCommGroup M] [Module Γ M] [AddCommGroup N] [Module Γ N]
  [AddCommGroup P] [Module Γ P]

@[ext] lemma ext {x y : BaseMod R Γ M} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg mk h

instance : AddCommGroup (BaseMod R Γ M) :=
  Equiv.addCommGroup
    { toFun := BaseMod.val
      invFun := BaseMod.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp] lemma val_zero : (0 : BaseMod R Γ M).val = 0 := rfl
@[simp] lemma val_add (x y : BaseMod R Γ M) : (x + y).val = x.val + y.val := rfl
@[simp] lemma val_neg (x : BaseMod R Γ M) : (-x).val = -x.val := rfl
@[simp] lemma val_sub (x y : BaseMod R Γ M) : (x - y).val = x.val - y.val := rfl
@[simp] lemma val_zsmul (n : ℤ) (x : BaseMod R Γ M) : (n • x).val = n • x.val := rfl

instance : Module R (BaseMod R Γ M) where
  smul r x := ⟨r • x.val⟩
  one_smul x := ext (one_smul R x.val)
  mul_smul r s x := ext (mul_smul r s x.val)
  smul_zero r := ext (smul_zero r)
  smul_add r x y := ext (smul_add r x.val y.val)
  add_smul r s x := ext (add_smul r s x.val)
  zero_smul x := ext (zero_smul R x.val)

/-- The `R`-linear equivalence identifying `BaseMod R Γ M` with `R ⊗[ℤ] M`. -/
def toTensorEquiv : BaseMod R Γ M ≃ₗ[R] (R ⊗[ℤ] M) where
  toFun := BaseMod.val
  invFun := BaseMod.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Module.Free ℤ M] : Module.Free R (BaseMod R Γ M) :=
  Module.Free.of_equiv toTensorEquiv.symm

instance [Module.Finite ℤ M] : Module.Finite R (BaseMod R Γ M) :=
  have _ := finite_tensor_of_finite R M
  Module.Finite.equiv toTensorEquiv.symm

/-- Scalar extension of an algebra action, including actions valued in
an opposite algebra. -/
def extendAction {E : Type u} [Ring E] [Algebra R E] (ρ : Γ →+* E) :
    BaseAlg R Γ →ₐ[R] E :=
  Algebra.TensorProduct.lift (Algebra.ofId R E) ρ.toIntAlgHom fun r a ↦ Algebra.commutes r (ρ a)

lemma extendAction_tmul {E : Type u} [Ring E] [Algebra R E] (ρ : Γ →+* E)
    (r : R) (a : Γ) : extendAction ρ (r ⊗ₜ[ℤ] a) = r • ρ a :=
  (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (Algebra.smul_def r (ρ a)).symm

/-- Extend the representation of Γ by integer-linear endomorphisms. -/
def actionHom : BaseAlg R Γ →ₐ[R] Module.End R (R ⊗[ℤ] M) :=
  extendAction ((Module.End.baseChangeHom ℤ R M).toRingHom.comp (Module.toModuleEnd ℤ M))

instance : Module (BaseAlg R Γ) (BaseMod R Γ M) :=
  letI := Module.compHom (R ⊗[ℤ] M) (actionHom (R := R) (Γ := Γ) (M := M)).toRingHom
  (toTensorEquiv (R := R) (Γ := Γ) (M := M)).toAddEquiv.module _

lemma smul_tmul (r s : R) (a : Γ) (m : M) :
    ((r ⊗ₜ[ℤ] a) : BaseAlg R Γ) • (⟨s ⊗ₜ[ℤ] m⟩ : BaseMod R Γ M) =
      ⟨(r * s) ⊗ₜ[ℤ] (a • m)⟩ := by
  apply ext
  change actionHom (r ⊗ₜ[ℤ] a) (s ⊗ₜ[ℤ] m) = (r * s) ⊗ₜ[ℤ] (a • m)
  rw [actionHom, extendAction_tmul]
  change r • (s ⊗ₜ[ℤ] (a • m)) = (r * s) ⊗ₜ[ℤ] (a • m)
  rw [TensorProduct.smul_tmul', smul_eq_mul]

instance : IsScalarTower R (BaseAlg R Γ) (BaseMod R Γ M) where
  smul_assoc r x y := by
    apply ext
    change actionHom (r • x) y.val = r • (actionHom x y.val)
    rw [map_smul]
    rfl

/-- Base change of `Γ` as a left `Γ`-module is isomorphic to the regular `BaseAlg R Γ`-module. -/
def regularEquiv : BaseMod R Γ Γ ≃ₗ[BaseAlg R Γ] BaseAlg R Γ where
  toFun := BaseMod.val
  invFun := BaseMod.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' x y := by
    change actionHom x y.val = x * y.val
    induction x using TensorProduct.inductionOn with
    | tmul r a =>
      induction y.val using TensorProduct.inductionOn with
      | tmul s b =>
        have h1 : actionHom (r ⊗ₜ[ℤ] a) (s ⊗ₜ[ℤ] b) = (r * s) ⊗ₜ[ℤ] (a * b) :=
          congrArg BaseMod.val (smul_tmul (Γ := Γ) r s a b)
        rw [h1, Algebra.TensorProduct.tmul_mul_tmul]
      | add z₁ z₂ h₁ h₂ => rw [map_add, mul_add, h₁, h₂]
    | add x₁ x₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, add_mul, h₁, h₂]

/-- Base change of a `Γ`-linear map `f : M →ₗ[Γ] N`. -/
def map (R : Type u) [CommRing R] (f : M →ₗ[Γ] N) :
    BaseMod R Γ M →ₗ[BaseAlg R Γ] BaseMod R Γ N where
  toFun x := ⟨((f.restrictScalars ℤ).lTensor R) x.val⟩
  map_add' x y := ext (map_add _ x.val y.val)
  map_smul' a x := by
    apply ext
    change ((f.restrictScalars ℤ).lTensor R) (actionHom a x.val) =
      actionHom a (((f.restrictScalars ℤ).lTensor R) x.val)
    induction a using TensorProduct.inductionOn with
    | tmul r g =>
      induction x.val using TensorProduct.inductionOn with
      | tmul s m =>
        have h1 : actionHom (r ⊗ₜ[ℤ] g) (s ⊗ₜ[ℤ] m) = (r * s) ⊗ₜ[ℤ] (g • m) :=
          congrArg BaseMod.val (smul_tmul (Γ := Γ) r s g m)
        have h2 : actionHom (r ⊗ₜ[ℤ] g) (s ⊗ₜ[ℤ] f m) = (r * s) ⊗ₜ[ℤ] (g • f m) :=
          congrArg BaseMod.val (smul_tmul (Γ := Γ) r s g (f m))
        rw [h1, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
        change (r * s) ⊗ₜ[ℤ] f (g • m) = actionHom (r ⊗ₜ[ℤ] g) (s ⊗ₜ[ℤ] f m)
        rw [h2, map_smul]
      | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | add a₁ a₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, h₁, h₂]

lemma map_tmul (f : M →ₗ[Γ] N) (s : R) (m : M) :
    map R f ⟨s ⊗ₜ[ℤ] m⟩ = ⟨s ⊗ₜ[ℤ] f m⟩ := by
  apply ext
  exact LinearMap.lTensor_tmul R (f.restrictScalars ℤ) s m

lemma map_id : map R (LinearMap.id : M →ₗ[Γ] M) = LinearMap.id := by
  ext x
  change ((LinearMap.id : M →ₗ[ℤ] M).lTensor R) x.val = x.val
  simp

lemma map_comp (g : N →ₗ[Γ] P) (f : M →ₗ[Γ] N) :
    map R (g.comp f) = (map R g).comp (map R f) := by
  ext x
  change (((g.restrictScalars ℤ).comp (f.restrictScalars ℤ)).lTensor R) x.val =
    ((g.restrictScalars ℤ).lTensor R) (((f.restrictScalars ℤ).lTensor R) x.val)
  rw [LinearMap.lTensor_comp_apply]

/-- `BaseMod R Γ (Fin r → Γ) ≃ₗ[BaseAlg R Γ] (Fin r → BaseAlg R Γ)`. -/
def freeEquiv (r : ℕ) : BaseMod R Γ (Fin r → Γ) ≃ₗ[BaseAlg R Γ] (Fin r → BaseAlg R Γ) :=
  let e := TensorProduct.piRight ℤ R R (fun _ : Fin r ↦ Γ)
  let p : BaseMod R Γ (Fin r → Γ) →ₗ[BaseAlg R Γ] (Fin r → BaseAlg R Γ) :=
    LinearMap.pi fun i ↦ regularEquiv.toLinearMap.comp (map R (LinearMap.proj i))
  LinearEquiv.ofBijective p (by
    have h : ∀ x, p x = e x.val := by
      rintro ⟨x⟩
      induction x using TensorProduct.inductionOn with
      | tmul r f => rfl
      | add x y hx hy =>
        rw [show (⟨x + y⟩ : BaseMod R Γ (Fin r → Γ)) = ⟨x⟩ + ⟨y⟩ from rfl,
          map_add, hx, hy]
        exact (map_add e x y).symm
    exact (show (⇑p) = e ∘ toTensorEquiv from funext h).symm ▸
      (e.bijective.comp (toTensorEquiv (Γ := Γ)).bijective))

lemma freeEquiv_symm_single (r : ℕ) (i : Fin r) :
    (freeEquiv (R := R) (Γ := Γ) r).symm (Pi.single (M := fun _ : Fin r ↦ BaseAlg R Γ) i 1) =
      ⟨(1 : R) ⊗ₜ[ℤ] (Pi.single (M := fun _ : Fin r ↦ Γ) i (1 : Γ))⟩ := by
  apply (freeEquiv (R := R) (Γ := Γ) r).injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  change _ = (1 : R) ⊗ₜ[ℤ] (Pi.single (M := fun _ : Fin r ↦ Γ) i (1 : Γ) j)
  by_cases hj : j = i
  · subst j; simp; rfl
  · simp [Pi.single_eq_of_ne hj]

instance free_baseMod_fin (r : ℕ) : Module.Free (BaseAlg R Γ) (BaseMod R Γ (Fin r → Γ)) :=
  Module.Free.of_equiv (freeEquiv r).symm

/-- Evaluate on the standard basis. -/
def homFreeEvalZ (r : ℕ) : ((Fin r → Γ) →ₗ[Γ] N) ≃ₗ[ℤ] (Fin r → N) :=
  ((Pi.basisFun Γ (Fin r)).constr ℤ).symm

/-- The basis obtained by base change of the free module. -/
def freeBasis (r : ℕ) : Module.Basis (Fin r) (BaseAlg R Γ) (BaseMod R Γ (Fin r → Γ)) :=
  (Pi.basisFun _ (Fin r)).map (freeEquiv r).symm

/-- The Hom comparison for a free source is the canonical comparison between
tensoring a finite product and taking a finite product of tensors. -/
def homFreeEquiv (r : ℕ) :
    (R ⊗[ℤ] ((Fin r → Γ) →ₗ[Γ] N)) ≃ₗ[R]
      (BaseMod R Γ (Fin r → Γ) →ₗ[BaseAlg R Γ] BaseMod R Γ N) :=
  (LinearEquiv.baseChange ℤ R _ _ (homFreeEvalZ r)) ≪≫ₗ
    TensorProduct.piRight ℤ R R (fun _ : Fin r ↦ N) ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ ↦ (toTensorEquiv (Γ := Γ)).symm) ≪≫ₗ
    (freeBasis r).constr R

/-- On pure tensors the comparison is scalar multiplication of the extended map. -/
lemma homFreeEquiv_tmul (r : ℕ) (s : R) (φ : (Fin r → Γ) →ₗ[Γ] N) :
    homFreeEquiv (R := R) r (s ⊗ₜ[ℤ] φ) = s • map R φ := by
  apply (freeBasis r).ext
  intro i
  rw [homFreeEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Module.Basis.constr_basis]
  simp only [LinearEquiv.baseChange_tmul, TensorProduct.piRight_apply,
    TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply, homFreeEvalZ,
    Module.Basis.constr_symm_apply, freeBasis, Module.Basis.map_apply, Pi.basisFun_apply,
    LinearMap.smul_apply]
  change (⟨s ⊗ₜ[ℤ] φ (Pi.single i 1)⟩ : BaseMod R Γ N) =
    s • map R φ ((freeEquiv r).symm (Pi.single i 1))
  rw [freeEquiv_symm_single, map_tmul]
  apply BaseMod.ext
  change s ⊗ₜ[ℤ] _ = s • ((1 : R) ⊗ₜ[ℤ] _)
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Precomposition by `g : M' →ₗ[Γ] M` as a `ℤ`-linear map on `Γ`-linear maps into `N`. -/
def precompZ {M' : Type 0} [AddCommGroup M'] [Module Γ M']
    (g : M' →ₗ[Γ] M) (N : Type 0) [AddCommGroup N] [Module Γ N] :
    (M →ₗ[Γ] N) →ₗ[ℤ] (M' →ₗ[Γ] N) where
  toFun φ := φ.comp g
  map_add' φ₁ φ₂ := LinearMap.ext fun x ↦ by simp
  map_smul' n φ := LinearMap.ext fun x ↦ by simp

/-- View `BaseMod R Γ M` as an object of `ModuleCat (BaseAlg R Γ)`. -/
abbrev cat (R : Type u) [CommRing R] (Γ : Type 0) [Ring Γ]
    (M : Type 0) [AddCommGroup M] [Module Γ M] : ModuleCat.{u} (BaseAlg R Γ) :=
  ModuleCat.of (BaseAlg R Γ) (BaseMod R Γ M)

/-- View `BaseMod.map R f` as a morphism in `ModuleCat (BaseAlg R Γ)`. -/
abbrev catMap (R : Type u) [CommRing R] (f : M →ₗ[Γ] N) :
    cat R Γ M ⟶ cat R Γ N :=
  ModuleCat.ofHom (map R f)

section
variable (R : Type u) [CommRing R]

/-- A linear isomorphism induces an isomorphism on extension of scalars. -/
def congr (e : M ≃ₗ[Γ] N) : BaseMod R Γ M ≃ₗ[BaseAlg R Γ] BaseMod R Γ N :=
  LinearEquiv.ofLinearMap (map R e.toLinearMap) (map R e.symm.toLinearMap)
    (by rw [← map_comp, show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id from
        LinearMap.ext e.apply_symm_apply, map_id])
    (by rw [← map_comp, show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id from
        LinearMap.ext e.symm_apply_apply, map_id])

/-- A short exact sequence with free integral quotient stays exact over any base. -/
lemma shortExact_of_exact [Module.Free ℤ P] (i : M →ₗ[Γ] N) (p : N →ₗ[Γ] P)
    (hi : Function.Injective i) (hp : Function.Surjective p) (h : Function.Exact i p) :
    ∃ w : catMap R i ≫ catMap R p = 0, (ShortComplex.mk (catMap R i) (catMap R p) w).ShortExact := by
  let f := i.restrictScalars ℤ
  let g := p.restrictScalars ℤ
  obtain ⟨r, hr⟩ := leftInverse_of_exact f g hi hp h
  have hf := lTensor_injective_of_leftInverse (R := R) hr
  have hg := LinearMap.lTensor_surjective R (show Function.Surjective g from hp)
  have he := lTensor_exact R (show Function.Exact f g from h) hp
  have hex : Function.Exact (map R i) (map R p) := by
    intro x
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨y, hy⟩ := (he x.val).mp (congrArg BaseMod.val hx)
      exact ⟨⟨y⟩, BaseMod.ext hy⟩
    · rintro ⟨y, rfl⟩
      exact BaseMod.ext ((he _).mpr ⟨y.val, rfl⟩)
  refine ⟨ModuleCat.hom_ext hex.linearMap_comp_eq_zero,
    ModuleCat.shortComplex_shortExact _ hex (fun x y hxy ↦ BaseMod.ext (hf (congrArg BaseMod.val hxy)))
      (fun z ↦ ?_)⟩
  obtain ⟨y, hy⟩ := hg z.val
  exact ⟨⟨y⟩, BaseMod.ext hy⟩

/-- Tensoring a surjection gives an epimorphism over the extended algebra. -/
lemma epi_catMap (f : M →ₗ[Γ] N) (hf : Function.Surjective f) : Epi (catMap R f) := by
  refine (ModuleCat.epi_iff_surjective _).mpr fun y ↦ ?_
  obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective R
    (show Function.Surjective (f.restrictScalars ℤ) from hf) (show BaseMod R Γ N from y).val
  exact ⟨⟨x⟩, BaseMod.ext hx⟩

end

/-- A finite set of additive generators also generates over the acting ring. -/
lemma exists_finFree_surjection [Module.Finite ℤ M] :
    ∃ (r : ℕ) (π : (Fin r → Γ) →ₗ[Γ] M), Function.Surjective π := by
  have := Module.Finite.of_restrictScalars_finite ℤ Γ M
  exact Module.Finite.exists_fin' Γ M

/-- The short complex `0 → ker π → P → M → 0` after `BaseMod R`. -/
def syzygyShortComplex (R : Type u) [CommRing R] (π : P →ₗ[Γ] M) :
    ShortComplex (ModuleCat.{u} (BaseAlg R Γ)) :=
  ShortComplex.mk (catMap R (LinearMap.ker π).subtype) (catMap R π) (by
    ext x
    change ((π.restrictScalars ℤ).lTensor R)
      ((((LinearMap.ker π).subtype.restrictScalars ℤ).lTensor R) x.val) = 0
    rw [← LinearMap.lTensor_comp_apply]
    have h0 : (π.restrictScalars ℤ).comp ((LinearMap.ker π).subtype.restrictScalars ℤ) = 0 := by
      ext ⟨y, hy⟩; exact hy
    rw [h0, LinearMap.lTensor_zero, LinearMap.zero_apply])

/-- A `ℤ`-split short exact sequence of `Γ`-modules remains short exact after `BaseMod R`. -/
lemma shortExact_syzygyShortComplex (R : Type u) [CommRing R] [Module.Free ℤ M]
    (π : P →ₗ[Γ] M) (hπ : Function.Surjective π) :
    (syzygyShortComplex R π).ShortExact :=
  (shortExact_of_exact R (LinearMap.ker π).subtype π Subtype.val_injective hπ
    π.exact_subtype_ker_map).choose_spec

/-- Dimension-shifting equivalence for `Ext^{m+2}` across a finite-free syzygy. -/
lemma ext_shift_subsingleton_iff (S : Type v) [CommRing S] [Module.Free ℤ M]
    {r₀ : ℕ} (π : (Fin r₀ → Γ) →ₗ[Γ] M) (hπ : Function.Surjective π) (m : ℕ) :
    Subsingleton (Ext (cat S Γ M) (cat S Γ N) (m + 2)) ↔
      Subsingleton (Ext (cat S Γ (LinearMap.ker π)) (cat S Γ N) (m + 1)) := by
  have : Projective (syzygyShortComplex S π).X₂ :=
    ModuleCat.projective_of_free (Module.Free.chooseBasis (BaseAlg S Γ) (BaseMod S Γ (Fin r₀ → Γ)))
  exact ext_syzygy_iff (shortExact_syzygyShortComplex S π hπ) _ m

end BaseMod

end IntegralARC.BaseChange
