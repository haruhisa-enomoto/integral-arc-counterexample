/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Endomorphism.CoindIdem
public import IntegralARC.Endomorphism.ExternalTensor
public import IntegralARC.Endomorphism.InfiniteGrade

/-! # Computing Ext by evaluation in the second tensor factor

Evaluation at 1 ⊗ e has an exact right adjoint when eS₂ is projective
over the ground ring. For eX₂ ≅ R and eS₂ finite free the adjunction gives
`extBoxCoindEquiv`, identifying Ext from X₁ ⊠ X₂ to Y₁ ⊠ D(eS₂)
with Ext from X₁ to Y₁, compatibly with maps of extensions.
-/

@[expose] public section

universe u

open CategoryTheory Abelian Limits IntegralARC.Endomorphism
open scoped TensorProduct

namespace IntegralARC

section Coinduction

variable (R : Type u) [CommRing R]
  (S₁ : Type u) [Ring S₁] [Algebra R S₁]
  (S₂ : Type u) [Ring S₂] [Algebra R S₂]
  (e : S₂)

/-- The idempotent `1 ⊗ₜ e` in `S₁ ⊗[R] S₂`. -/
noncomputable def rightIdem : S₁ ⊗[R] S₂ := (1 : S₁) ⊗ₜ[R] e

lemma rightIdem_mul_self (he : e * e = e) :
    rightIdem R S₁ S₂ e * rightIdem R S₁ S₂ e = rightIdem R S₁ S₂ e := by
  simp [rightIdem, Algebra.TensorProduct.tmul_mul_tmul, he]

/-- `S₁`-module structure on `idemSubgroup (1 ⊗ₜ e) X` via `s₁ • x = (s₁ ⊗ₜ 1) • x`. -/
noncomputable instance instModuleS1EvalRightIdem (X : Type u) [AddCommGroup X]
    [Module (S₁ ⊗[R] S₂) X] :
    Module S₁ (idemSubgroup (rightIdem R S₁ S₂ e) X) where
  smul s₁ x := ⟨(s₁ ⊗ₜ[R] (1 : S₂)) • x.1, by
    change rightIdem R S₁ S₂ e • ((s₁ ⊗ₜ[R] (1 : S₂)) • x.1) = (s₁ ⊗ₜ[R] (1 : S₂)) • x.1
    rw [← mul_smul]
    have hcomm : rightIdem R S₁ S₂ e * (s₁ ⊗ₜ[R] (1 : S₂)) =
        (s₁ ⊗ₜ[R] (1 : S₂)) * rightIdem R S₁ S₂ e := by
      simp [rightIdem, Algebra.TensorProduct.tmul_mul_tmul]
    rw [hcomm, mul_smul, x.2]⟩
  one_smul x := Subtype.ext (by
    change ((1 : S₁) ⊗ₜ[R] (1 : S₂)) • x.1 = x.1
    rw [← Algebra.TensorProduct.one_def, one_smul])
  mul_smul s₁ s₁' x := Subtype.ext (by
    change ((s₁ * s₁') ⊗ₜ[R] (1 : S₂)) • x.1 =
      (s₁ ⊗ₜ[R] (1 : S₂)) • ((s₁' ⊗ₜ[R] (1 : S₂)) • x.1)
    rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one])
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul s₁ s₁' x := Subtype.ext (by
    change ((s₁ + s₁') ⊗ₜ[R] (1 : S₂)) • x.1 =
      (s₁ ⊗ₜ[R] (1 : S₂)) • x.1 + (s₁' ⊗ₜ[R] (1 : S₂)) • x.1
    rw [TensorProduct.add_tmul, add_smul])
  zero_smul x := Subtype.ext (by
    change ((0 : S₁) ⊗ₜ[R] (1 : S₂)) • x.1 = 0
    rw [TensorProduct.zero_tmul, zero_smul])

/-- Exact functor `evalRightIdem : ModuleCat (S₁ ⊗[R] S₂) ⥤ ModuleCat S₁` sending
`X ↦ (1 ⊗ₜ e) • X`. -/
noncomputable def evalRightIdem : ModuleCat.{u} (S₁ ⊗[R] S₂) ⥤ ModuleCat.{u} S₁ where
  obj X := ModuleCat.of S₁ (idemSubgroup (rightIdem R S₁ S₂ e) X)
  map {X Y} f := ModuleCat.ofHom
    { toFun := fun x ↦ ⟨f.hom x.1, by
        change rightIdem R S₁ S₂ e • f.hom x.1 = f.hom x.1
        rw [← map_smul, x.2]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add f.hom x.1 y.1)
      map_smul' := fun s₁ x ↦ Subtype.ext (map_smul f.hom (s₁ ⊗ₜ[R] (1 : S₂)) x.1) }
  map_id _ := rfl
  map_comp _ _ := rfl

instance instEvalRightIdemAdditive : (evalRightIdem R S₁ S₂ e).Additive where
  map_add := fun {_ _ _ _} ↦ rfl

lemma evalRightIdem_map_exact (he : e * e = e)
    (K : ShortComplex (ModuleCat.{u} (S₁ ⊗[R] S₂))) (hK : K.Exact) :
    (K.map (evalRightIdem R S₁ S₂ e)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff] at hK ⊢
  intro y hy
  obtain ⟨x, hx⟩ := idemSubgroup_exact (rightIdem R S₁ S₂ e) (rightIdem_mul_self R S₁ S₂ e he)
    K.f.hom K.g.hom hK y (congrArg Subtype.val hy)
  exact ⟨x, Subtype.ext hx⟩

lemma evalRightIdem_preservesFiniteLimits (he : e * e = e) :
    PreservesFiniteLimits (evalRightIdem R S₁ S₂ e) := by
  have h := ((Functor.exact_tfae (evalRightIdem R S₁ S₂ e)).out 2 4).mp
    (evalRightIdem_map_exact R S₁ S₂ e he)
  exact h.1

lemma evalRightIdem_preservesFiniteColimits (he : e * e = e) :
    PreservesFiniteColimits (evalRightIdem R S₁ S₂ e) := by
  have h := ((Functor.exact_tfae (evalRightIdem R S₁ S₂ e)).out 2 4).mp
    (evalRightIdem_map_exact R S₁ S₂ e he)
  exact h.2

/-- Carrier for the right adjoint `coindRightIdem`: `RightIdemSub R S₂ e →ₗ[R] Y₁`. -/
structure CoindRightObj (Y₁ : Type u) [AddCommGroup Y₁] [Module S₁ Y₁] where
  toLinearMap :
    letI : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
    RightIdemSub R S₂ e →ₗ[R] Y₁

namespace CoindRightObj

variable {R S₁ S₂ e} {Y₁ : Type u} [AddCommGroup Y₁] [Module S₁ Y₁]

@[ext]
lemma ext {φ ψ : CoindRightObj R S₁ S₂ e Y₁} (h : φ.toLinearMap = ψ.toLinearMap) : φ = ψ := by
  cases φ; cases ψ; congr

/-- Underlying equivalence to `RightIdemSub R S₂ e →ₗ[R] Y₁`. -/
def toLinearMapEquiv :
    letI : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
    CoindRightObj R S₁ S₂ e Y₁ ≃ (RightIdemSub R S₂ e →ₗ[R] Y₁) where
  toFun := toLinearMap
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (CoindRightObj R S₁ S₂ e Y₁) :=
  letI : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
  toLinearMapEquiv.addCommGroup

instance instModuleR : Module R (CoindRightObj R S₁ S₂ e Y₁) :=
  letI : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
  { smul := fun r φ ↦ ⟨r • φ.toLinearMap⟩
    one_smul := fun φ ↦ ext (one_smul R φ.toLinearMap)
    mul_smul := fun r₁ r₂ φ ↦ ext (mul_smul r₁ r₂ φ.toLinearMap)
    smul_zero := fun r ↦ ext (smul_zero r)
    smul_add := fun r φ ψ ↦ ext (smul_add r φ.toLinearMap ψ.toLinearMap)
    add_smul := fun r₁ r₂ φ ↦ ext (add_smul r₁ r₂ φ.toLinearMap)
    zero_smul := fun φ ↦ ext (zero_smul R φ.toLinearMap) }

/-- `R`-linear equivalence to `RightIdemSub R S₂ e →ₗ[R] Y₁`. -/
def toLinearMapLinearEquiv :
    letI : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
    CoindRightObj R S₁ S₂ e Y₁ ≃ₗ[R] (RightIdemSub R S₂ e →ₗ[R] Y₁) := by
  letI : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
  exact
    { toEquiv := toLinearMapEquiv
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Action of `S₁ ⊗[R] S₂` on `CoindRightObj R S₁ S₂ e Y₁` via
`((s₁ ⊗ₜ s₂) • φ)(q) = s₁ • φ(q * s₂)`. -/
noncomputable def actionAlgHom :
    S₁ ⊗[R] S₂ →ₐ[R] Module.End R (CoindRightObj R S₁ S₂ e Y₁) :=
  letI : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
  Algebra.TensorProduct.lift
    { toFun := fun s₁ ↦
        { toFun := fun φ ↦ ⟨{
            toFun := fun q ↦ s₁ • φ.toLinearMap q
            map_add' := fun q₁ q₂ ↦ by rw [map_add, smul_add]
            map_smul' := fun r q ↦ by
              rw [map_smul]
              change s₁ • (algebraMap R S₁ r • φ.toLinearMap q) =
                algebraMap R S₁ r • (s₁ • φ.toLinearMap q)
              rw [← mul_smul, ← mul_smul, Algebra.commutes] }⟩
          map_add' := fun φ₁ φ₂ ↦ ext (by ext q; exact smul_add s₁ _ _)
          map_smul' := fun r φ ↦ ext (by
            ext q
            change s₁ • (algebraMap R S₁ r • φ.toLinearMap q) =
              algebraMap R S₁ r • (s₁ • φ.toLinearMap q)
            rw [← mul_smul, ← mul_smul, Algebra.commutes]) }
      map_one' := by ext φ q; exact one_smul S₁ _
      map_mul' := fun s₁ s₁' ↦ by ext φ q; exact mul_smul s₁ s₁' _
      map_zero' := by ext φ q; exact zero_smul S₁ _
      map_add' := fun s₁ s₁' ↦ by ext φ q; exact add_smul s₁ s₁' _
      commutes' := fun r ↦ by ext φ q; rfl }
    { toFun := fun s₂ ↦
        { toFun := fun φ ↦ ⟨{
            toFun := fun q ↦ φ.toLinearMap (RightIdemSub.mulRight q s₂)
            map_add' := fun q₁ q₂ ↦ by
              have : RightIdemSub.mulRight (q₁ + q₂) s₂ =
                  RightIdemSub.mulRight q₁ s₂ + RightIdemSub.mulRight q₂ s₂ :=
                Subtype.ext (add_mul q₁.1 q₂.1 s₂)
              rw [this, map_add]
            map_smul' := fun r q ↦ by
              have : RightIdemSub.mulRight (r • q) s₂ = r • RightIdemSub.mulRight q s₂ :=
                Subtype.ext (smul_mul_assoc r q.1 s₂)
              rw [this, map_smul]; rfl }⟩
          map_add' := fun φ₁ φ₂ ↦ ext (by ext q; rfl)
          map_smul' := fun r φ ↦ ext (by ext q; rfl) }
      map_one' := by
        ext φ q; exact congrArg φ.toLinearMap (Subtype.ext (mul_one q.1))
      map_mul' := fun s₂ s₂' ↦ by
        ext φ q; exact congrArg φ.toLinearMap (Subtype.ext (mul_assoc q.1 s₂ s₂').symm)
      map_zero' := by
        ext φ q
        have : RightIdemSub.mulRight q 0 = 0 := Subtype.ext (mul_zero q.1)
        exact (congrArg φ.toLinearMap this).trans (map_zero _)
      map_add' := fun s₂ s₂' ↦ by
        ext φ q
        have : RightIdemSub.mulRight q (s₂ + s₂') =
            RightIdemSub.mulRight q s₂ + RightIdemSub.mulRight q s₂' :=
          Subtype.ext (mul_add q.1 s₂ s₂')
        exact (congrArg φ.toLinearMap this).trans (map_add _ _ _)
      commutes' := fun r ↦ by
        ext φ q
        have : RightIdemSub.mulRight q (algebraMap R S₂ r) = r • q :=
          Subtype.ext (by
            change q.1 * algebraMap R S₂ r = r • q.1
            rw [Algebra.smul_def, Algebra.commutes])
        change φ.toLinearMap (RightIdemSub.mulRight q (algebraMap R S₂ r)) = r • φ.toLinearMap q
        rw [this, map_smul] }
    fun s₁ s₂ ↦ by ext φ q; rfl

noncomputable instance instModuleTensor : Module (S₁ ⊗[R] S₂) (CoindRightObj R S₁ S₂ e Y₁) where
  smul a φ := actionAlgHom a φ
  one_smul φ := by change actionAlgHom 1 φ = φ; rw [map_one]; rfl
  mul_smul a b φ := by change actionAlgHom (a * b) φ = _; rw [map_mul]; rfl
  smul_zero a := by change actionAlgHom a 0 = 0; exact map_zero _
  smul_add a φ ψ := by change actionAlgHom a (φ + ψ) = _; exact map_add _ φ ψ
  add_smul a b φ := by change actionAlgHom (a + b) φ = _; rw [map_add]; rfl
  zero_smul φ := by change actionAlgHom 0 φ = 0; rw [map_zero]; rfl

@[simp]
lemma smul_tmul_apply (s₁ : S₁) (s₂ : S₂) (φ : CoindRightObj R S₁ S₂ e Y₁)
    (q : RightIdemSub R S₂ e) :
    ((s₁ ⊗ₜ[R] s₂) • φ).toLinearMap q = s₁ • φ.toLinearMap (RightIdemSub.mulRight q s₂) := by
  change (actionAlgHom (s₁ ⊗ₜ[R] s₂) φ).toLinearMap q = _
  simp [actionAlgHom]

end CoindRightObj

/-- Exact right adjoint `coindRightIdem : ModuleCat S₁ ⥤ ModuleCat (S₁ ⊗[R] S₂)`
sending `Y₁ ↦ Hom_R(e S₂, Y₁)`. -/
noncomputable def coindRightIdem : ModuleCat.{u} S₁ ⥤ ModuleCat.{u} (S₁ ⊗[R] S₂) where
  obj Y₁ := ModuleCat.of (S₁ ⊗[R] S₂) (CoindRightObj R S₁ S₂ e Y₁)
  map {Y₁ Y₂} f :=
    letI : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
    letI : Module R Y₂ := Module.compHom Y₂ (algebraMap R S₁)
    ModuleCat.ofHom
      { toFun := fun φ ↦ ⟨{
          toFun := fun q ↦ f.hom (φ.toLinearMap q)
          map_add' := fun q₁ q₂ ↦ by rw [map_add, map_add]
          map_smul' := fun r q ↦ by
            rw [map_smul]
            exact map_smul f.hom (algebraMap R S₁ r) _ }⟩
        map_add' := fun φ₁ φ₂ ↦ CoindRightObj.ext (by ext q; exact map_add f.hom _ _)
        map_smul' := fun a φ ↦ by
          induction a using TensorProduct.inductionOn with
          | add a₁ a₂ h₁ h₂ =>
            apply CoindRightObj.ext; apply LinearMap.ext; intro q
            have h1 := congrArg (fun ψ : CoindRightObj R S₁ S₂ e Y₂ ↦ ψ.toLinearMap q) h₁
            have h2 := congrArg (fun ψ : CoindRightObj R S₁ S₂ e Y₂ ↦ ψ.toLinearMap q) h₂
            let ψ : CoindRightObj R S₁ S₂ e Y₂ :=
              ⟨{ toFun := fun q ↦ f.hom (φ.toLinearMap q)
                 map_add' := fun q₁ q₂ ↦ by rw [map_add, map_add]
                 map_smul' := fun r q ↦ by
                   rw [map_smul]
                   exact map_smul f.hom (algebraMap R S₁ r) _ }⟩
            change f.hom (((a₁ + a₂) • φ).toLinearMap q) = ((a₁ + a₂) • ψ).toLinearMap q
            rw [add_smul, add_smul]
            change f.hom ((a₁ • φ).toLinearMap q + (a₂ • φ).toLinearMap q) =
              (a₁ • ψ).toLinearMap q + (a₂ • ψ).toLinearMap q
            rw [map_add]
            exact congrArg₂ (· + ·) h1 h2
          | tmul s₁ s₂ =>
            apply CoindRightObj.ext; apply LinearMap.ext; intro q
            simp only [CoindRightObj.smul_tmul_apply, RingHom.id_apply]
            exact map_smul f.hom s₁ _ }
  map_id _ := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; rfl
  map_comp _ _ := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; rfl

instance instCoindRightIdemAdditive : (coindRightIdem R S₁ S₂ e).Additive where
  map_add := fun {Y₁ Y₂ _ _} ↦ by
    let : Module R Y₂ := Module.compHom Y₂ (algebraMap R S₁)
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
    apply CoindRightObj.ext; apply LinearMap.ext; intro q; rfl

lemma coindRightIdem_map_exact [Module.Free R (RightIdemSub R S₂ e)]
    [Module.Finite R (RightIdemSub R S₂ e)]
    (K : ShortComplex (ModuleCat.{u} S₁)) (hK : K.Exact) :
    (K.map (coindRightIdem R S₁ S₂ e)).Exact := by
  let : Module R K.X₁ := Module.compHom K.X₁ (algebraMap R S₁)
  let : Module R K.X₂ := Module.compHom K.X₂ (algebraMap R S₁)
  let : Module R K.X₃ := Module.compHom K.X₃ (algebraMap R S₁)
  rw [ShortComplex.moduleCat_exact_iff] at hK ⊢
  let b := Module.Free.chooseBasis R (RightIdemSub R S₂ e)
  intro φ hφ
  have hcoord : ∀ i, ∃ x_i : K.X₁, K.f.hom x_i = φ.toLinearMap (b i) := fun i ↦ by
    apply hK
    have := congrArg (fun ψ : CoindRightObj R S₁ S₂ e K.X₃ ↦ ψ.toLinearMap (b i)) hφ
    exact this
  choose xfun hxfun using hcoord
  refine ⟨⟨b.constr R xfun⟩, CoindRightObj.ext ?_⟩
  apply b.ext; intro i
  change K.f.hom (b.constr R xfun (b i)) = φ.toLinearMap (b i)
  rw [Module.Basis.constr_basis, hxfun i]

instance instCoindRightIdemPreservesFiniteLimits [Module.Free R (RightIdemSub R S₂ e)]
    [Module.Finite R (RightIdemSub R S₂ e)] :
    PreservesFiniteLimits (coindRightIdem R S₁ S₂ e) := by
  have h := ((Functor.exact_tfae (coindRightIdem R S₁ S₂ e)).out 2 4).mp
    (coindRightIdem_map_exact R S₁ S₂ e)
  exact h.1

instance instCoindRightIdemPreservesFiniteColimits [Module.Free R (RightIdemSub R S₂ e)]
    [Module.Finite R (RightIdemSub R S₂ e)] :
    PreservesFiniteColimits (coindRightIdem R S₁ S₂ e) := by
  have h := ((Functor.exact_tfae (coindRightIdem R S₁ S₂ e)).out 2 4).mp
    (coindRightIdem_map_exact R S₁ S₂ e)
  exact h.2

/-- Helper forward map for `adjRightIdem`. -/
noncomputable def adjRightIdemToFun
    {X : ModuleCat.{u} (S₁ ⊗[R] S₂)} {Y₁ : ModuleCat.{u} S₁}
    (f : (evalRightIdem R S₁ S₂ e).obj X ⟶ Y₁) :
    X ⟶ (coindRightIdem R S₁ S₂ e).obj Y₁ :=
  letI : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
  let mkObj : X → CoindRightObj R S₁ S₂ e Y₁ := fun x ↦ ⟨{
    toFun := fun q ↦ f.hom ⟨((1 : S₁) ⊗ₜ[R] q.1) • x, by
      change rightIdem R S₁ S₂ e • (((1 : S₁) ⊗ₜ[R] q.1) • x) = _
      rw [← mul_smul, rightIdem, Algebra.TensorProduct.tmul_mul_tmul, one_mul, q.2]⟩
    map_add' := fun q₁ q₂ ↦ by
      have : (⟨((1 : S₁) ⊗ₜ[R] (q₁.1 + q₂.1)) • x, by
          change rightIdem R S₁ S₂ e • (((1 : S₁) ⊗ₜ[R] (q₁.1 + q₂.1)) • x) = _
          rw [← mul_smul, rightIdem, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            mul_add, q₁.2, q₂.2]⟩ :
          idemSubgroup (rightIdem R S₁ S₂ e) X) =
        ⟨((1 : S₁) ⊗ₜ[R] q₁.1) • x, by
          change rightIdem R S₁ S₂ e • (((1 : S₁) ⊗ₜ[R] q₁.1) • x) = _
          rw [← mul_smul, rightIdem, Algebra.TensorProduct.tmul_mul_tmul, one_mul, q₁.2]⟩ +
        ⟨((1 : S₁) ⊗ₜ[R] q₂.1) • x, by
          change rightIdem R S₁ S₂ e • (((1 : S₁) ⊗ₜ[R] q₂.1) • x) = _
          rw [← mul_smul, rightIdem, Algebra.TensorProduct.tmul_mul_tmul, one_mul, q₂.2]⟩ := by
        apply Subtype.ext
        change ((1 : S₁) ⊗ₜ[R] (q₁.1 + q₂.1)) • x =
          ((1 : S₁) ⊗ₜ[R] q₁.1) • x + ((1 : S₁) ⊗ₜ[R] q₂.1) • x
        rw [TensorProduct.tmul_add, add_smul]
      exact (congrArg f.hom this).trans (map_add f.hom _ _)
    map_smul' := fun r q ↦ by
      have : (⟨((1 : S₁) ⊗ₜ[R] (r • q.1)) • x, by
          change rightIdem R S₁ S₂ e • (((1 : S₁) ⊗ₜ[R] (r • q.1)) • x) = _
          rw [← mul_smul, rightIdem, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            mul_smul_comm, q.2]⟩ :
          idemSubgroup (rightIdem R S₁ S₂ e) X) =
        (algebraMap R S₁ r) • ⟨((1 : S₁) ⊗ₜ[R] q.1) • x, by
          change rightIdem R S₁ S₂ e • (((1 : S₁) ⊗ₜ[R] q.1) • x) = _
          rw [← mul_smul, rightIdem, Algebra.TensorProduct.tmul_mul_tmul, one_mul, q.2]⟩ := by
        apply Subtype.ext
        change ((1 : S₁) ⊗ₜ[R] (r • q.1)) • x =
          ((algebraMap R S₁ r) ⊗ₜ[R] (1 : S₂)) • (((1 : S₁) ⊗ₜ[R] q.1) • x)
        rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      exact (congrArg f.hom this).trans (map_smul f.hom (algebraMap R S₁ r) _) }⟩
  ModuleCat.ofHom
    { toFun := mkObj
      map_add' := fun x₁ x₂ ↦ CoindRightObj.ext (by
        ext q
        have : (⟨((1 : S₁) ⊗ₜ[R] q.1) • (x₁ + x₂), by
            change rightIdem R S₁ S₂ e • (((1 : S₁) ⊗ₜ[R] q.1) • (x₁ + x₂)) = _
            rw [← mul_smul, rightIdem, Algebra.TensorProduct.tmul_mul_tmul, one_mul, q.2]⟩ :
            idemSubgroup (rightIdem R S₁ S₂ e) X) =
          ⟨((1 : S₁) ⊗ₜ[R] q.1) • x₁, by
            change rightIdem R S₁ S₂ e • (((1 : S₁) ⊗ₜ[R] q.1) • x₁) = _
            rw [← mul_smul, rightIdem, Algebra.TensorProduct.tmul_mul_tmul, one_mul, q.2]⟩ +
          ⟨((1 : S₁) ⊗ₜ[R] q.1) • x₂, by
            change rightIdem R S₁ S₂ e • (((1 : S₁) ⊗ₜ[R] q.1) • x₂) = _
            rw [← mul_smul, rightIdem, Algebra.TensorProduct.tmul_mul_tmul, one_mul, q.2]⟩ :=
          Subtype.ext (smul_add _ x₁ x₂)
        exact (congrArg f.hom this).trans (map_add f.hom _ _))
      map_smul' := fun a x ↦ by
        induction a using TensorProduct.inductionOn with
        | add a₁ a₂ h₁ h₂ =>
          apply CoindRightObj.ext; apply LinearMap.ext; intro q
          have h1 : (mkObj (a₁ • x)).toLinearMap q = (a₁ • mkObj x).toLinearMap q :=
            congrArg (fun ψ : CoindRightObj R S₁ S₂ e Y₁ ↦ ψ.toLinearMap q) h₁
          have h2 : (mkObj (a₂ • x)).toLinearMap q = (a₂ • mkObj x).toLinearMap q :=
            congrArg (fun ψ : CoindRightObj R S₁ S₂ e Y₁ ↦ ψ.toLinearMap q) h₂
          have hadd : (⟨((1 : S₁) ⊗ₜ[R] q.1) • ((a₁ + a₂) • x), by
              change rightIdem R S₁ S₂ e • _ = _
              rw [← mul_smul, rightIdem, Algebra.TensorProduct.tmul_mul_tmul, one_mul, q.2]⟩ :
              idemSubgroup (rightIdem R S₁ S₂ e) X) =
            ⟨((1 : S₁) ⊗ₜ[R] q.1) • (a₁ • x), by
              change rightIdem R S₁ S₂ e • _ = _
              rw [← mul_smul, rightIdem, Algebra.TensorProduct.tmul_mul_tmul, one_mul, q.2]⟩ +
            ⟨((1 : S₁) ⊗ₜ[R] q.1) • (a₂ • x), by
              change rightIdem R S₁ S₂ e • _ = _
              rw [← mul_smul, rightIdem, Algebra.TensorProduct.tmul_mul_tmul, one_mul, q.2]⟩ := by
            apply Subtype.ext
            change ((1 : S₁) ⊗ₜ[R] q.1) • ((a₁ + a₂) • x) =
              ((1 : S₁) ⊗ₜ[R] q.1) • (a₁ • x) + ((1 : S₁) ⊗ₜ[R] q.1) • (a₂ • x)
            rw [add_smul, smul_add]
          have hL : (mkObj ((a₁ + a₂) • x)).toLinearMap q =
              (mkObj (a₁ • x)).toLinearMap q + (mkObj (a₂ • x)).toLinearMap q :=
            (congrArg f.hom hadd).trans (map_add f.hom _ _)
          have hR : ((a₁ + a₂) • mkObj x).toLinearMap q =
              (a₁ • mkObj x).toLinearMap q + (a₂ • mkObj x).toLinearMap q := by
            rw [add_smul]; rfl
          exact hL.trans ((congrArg₂ (· + ·) h1 h2).trans hR.symm)
        | tmul s₁ s₂ =>
          apply CoindRightObj.ext; ext q
          simp only [CoindRightObj.smul_tmul_apply, RingHom.id_apply]
          have hsmul : (⟨((1 : S₁) ⊗ₜ[R] q.1) • ((s₁ ⊗ₜ[R] s₂) • x), by
              change rightIdem R S₁ S₂ e • _ = _
              rw [← mul_smul, rightIdem, Algebra.TensorProduct.tmul_mul_tmul, one_mul, q.2]⟩ :
              idemSubgroup (rightIdem R S₁ S₂ e) X) =
            s₁ • ⟨((1 : S₁) ⊗ₜ[R] (q.1 * s₂)) • x, by
              change rightIdem R S₁ S₂ e • _ = _
              rw [← mul_smul, rightIdem, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
                ← mul_assoc, q.2]⟩ := by
            apply Subtype.ext
            change ((1 : S₁) ⊗ₜ[R] q.1) • ((s₁ ⊗ₜ[R] s₂) • x) =
              (s₁ ⊗ₜ[R] (1 : S₂)) • (((1 : S₁) ⊗ₜ[R] (q.1 * s₂)) • x)
            rw [← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
              Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul]
          exact (congrArg f.hom hsmul).trans (map_smul f.hom s₁ _) }

/-- Helper inverse map for `adjRightIdem`. -/
noncomputable def adjRightIdemInvFun (he : e * e = e)
    {X : ModuleCat.{u} (S₁ ⊗[R] S₂)} {Y₁ : ModuleCat.{u} S₁}
    (g : X ⟶ (coindRightIdem R S₁ S₂ e).obj Y₁) :
    (evalRightIdem R S₁ S₂ e).obj X ⟶ Y₁ :=
  letI : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
  ModuleCat.ofHom
    { toFun := fun x ↦ (g.hom x.1).toLinearMap ⟨e, he⟩
      map_add' := fun x₁ x₂ ↦ by
        change (g.hom (x₁.1 + x₂.1)).toLinearMap ⟨e, he⟩ = _
        rw [map_add]; rfl
      map_smul' := fun s₁ x ↦ by
        let gx : CoindRightObj R S₁ S₂ e Y₁ := g.hom x.1
        have hmap : (g.hom ((s₁ ⊗ₜ[R] (1 : S₂)) • x.1)).toLinearMap ⟨e, he⟩ =
            ((s₁ ⊗ₜ[R] (1 : S₂)) • gx).toLinearMap ⟨e, he⟩ :=
          congrArg (fun ψ : CoindRightObj R S₁ S₂ e Y₁ ↦ ψ.toLinearMap ⟨e, he⟩)
            (map_smul g.hom (s₁ ⊗ₜ[R] (1 : S₂)) x.1)
        have hst : ((s₁ ⊗ₜ[R] (1 : S₂)) • gx).toLinearMap ⟨e, he⟩ =
            s₁ • gx.toLinearMap (RightIdemSub.mulRight ⟨e, he⟩ 1) :=
          CoindRightObj.smul_tmul_apply s₁ 1 gx ⟨e, he⟩
        have h1 : RightIdemSub.mulRight (⟨e, he⟩ : RightIdemSub R S₂ e) 1 = ⟨e, he⟩ :=
          Subtype.ext (mul_one e)
        exact hmap.trans (hst.trans (by rw [h1]; rfl)) }

/-- Exact adjunction `evalRightIdem ⊣ coindRightIdem`. -/
noncomputable def adjRightIdem (he : e * e = e) :
    evalRightIdem R S₁ S₂ e ⊣ coindRightIdem R S₁ S₂ e :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y₁ ↦
        letI : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
        { toFun := fun f ↦ adjRightIdemToFun R S₁ S₂ e f
          invFun := fun g ↦ adjRightIdemInvFun R S₁ S₂ e he g
          left_inv := fun f ↦ by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
            exact congrArg f.hom (Subtype.ext x.2)
          right_inv := fun g ↦ by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
            apply CoindRightObj.ext; apply LinearMap.ext; intro q
            let gx : CoindRightObj R S₁ S₂ e Y₁ := g.hom x
            have hmap : (g.hom (((1 : S₁) ⊗ₜ[R] q.1) • x)).toLinearMap ⟨e, he⟩ =
                (((1 : S₁) ⊗ₜ[R] q.1) • gx).toLinearMap ⟨e, he⟩ :=
              congrArg (fun ψ : CoindRightObj R S₁ S₂ e Y₁ ↦ ψ.toLinearMap ⟨e, he⟩)
                (map_smul g.hom ((1 : S₁) ⊗ₜ[R] q.1) x)
            have hst : (((1 : S₁) ⊗ₜ[R] q.1) • gx).toLinearMap ⟨e, he⟩ =
                (1 : S₁) • gx.toLinearMap (RightIdemSub.mulRight ⟨e, he⟩ q.1) :=
              CoindRightObj.smul_tmul_apply 1 q.1 gx ⟨e, he⟩
            exact hmap.trans (hst.trans (by rw [one_smul]; exact congrArg gx.toLinearMap (Subtype.ext q.2))) }
      homEquiv_naturality_left_symm := fun _ _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
      homEquiv_naturality_right := fun {X Y Y'} _ _ ↦ by
        let : Module R Y' := Module.compHom Y' (algebraMap R S₁)
        exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦
          CoindRightObj.ext (LinearMap.ext fun _ ↦ rfl)) }

/-- Underlying `R`-linear equivalence for `boxCoindObjIso`. -/
noncomputable def boxCoindObjREquiv [Module.Free R (RightIdemSub R S₂ e)]
    [Module.Finite R (RightIdemSub R S₂ e)] (Y₁ : ModuleCat.{u} S₁) :
    letI : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
    letI : IsScalarTower R S₁ Y₁ := ⟨fun r s y ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    BoxMod R S₁ S₂ Y₁ (CoindIdem R S₂ e) ≃ₗ[R] CoindRightObj R S₁ S₂ e Y₁ :=
  letI : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
  letI : IsScalarTower R S₁ Y₁ := ⟨fun r s y ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  (BoxMod.valLinearEquiv).trans
    ((TensorProduct.comm R Y₁ (CoindIdem R S₂ e)).trans
      ((TensorProduct.congr (CoindIdem.toDualLinearEquiv e) (LinearEquiv.refl R Y₁)).trans
        ((dualTensorHomEquiv R (RightIdemSub R S₂ e) Y₁).trans
          CoindRightObj.toLinearMapLinearEquiv.symm)))

lemma boxCoindObjREquiv_smul [Module.Free R (RightIdemSub R S₂ e)]
    [Module.Finite R (RightIdemSub R S₂ e)] (Y₁ : ModuleCat.{u} S₁) :
    letI : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
    letI : IsScalarTower R S₁ Y₁ := ⟨fun r s y ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    ∀ (a : S₁ ⊗[R] S₂) (x : BoxMod R S₁ S₂ Y₁ (CoindIdem R S₂ e)),
      boxCoindObjREquiv R S₁ S₂ e Y₁ (a • x) = a • boxCoindObjREquiv R S₁ S₂ e Y₁ x := by
  let : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
  let : IsScalarTower R S₁ Y₁ := ⟨fun r s y ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  intro a x
  induction a using TensorProduct.inductionOn with
  | add a₁ a₂ h₁ h₂ => rw [add_smul, map_add, add_smul, h₁, h₂]
  | tmul s₁ s₂ =>
    rcases x with ⟨v⟩
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ =>
      have hv : boxCoindObjREquiv R S₁ S₂ e Y₁
            ((s₁ ⊗ₜ[R] s₂) • (⟨v₁ + v₂⟩ : BoxMod R S₁ S₂ Y₁ (CoindIdem R S₂ e))) =
          boxCoindObjREquiv R S₁ S₂ e Y₁ ((s₁ ⊗ₜ[R] s₂) • ⟨v₁⟩) +
          boxCoindObjREquiv R S₁ S₂ e Y₁ ((s₁ ⊗ₜ[R] s₂) • ⟨v₂⟩) := by
        rw [← map_add, ← smul_add]; rfl
      rw [hv, h₁, h₂, ← smul_add, ← map_add]; rfl
    | tmul y₁ φ =>
      apply CoindRightObj.ext; apply LinearMap.ext; intro q
      simp only [BoxMod.smul_tmul, CoindRightObj.smul_tmul_apply]
      change (φ.toDual (RightIdemSub.mulRight q s₂)) • (s₁ • y₁) =
        s₁ • ((φ.toDual (RightIdemSub.mulRight q s₂)) • y₁)
      change (algebraMap R S₁ (φ.toDual (RightIdemSub.mulRight q s₂))) • (s₁ • y₁) =
        s₁ • ((algebraMap R S₁ (φ.toDual (RightIdemSub.mulRight q s₂))) • y₁)
      rw [← mul_smul, ← mul_smul, Algebra.commutes]

/-- Object-level isomorphism for `boxCoindNatIso`. -/
noncomputable def boxCoindObjIso [Module.Free R (RightIdemSub R S₂ e)]
    [Module.Finite R (RightIdemSub R S₂ e)] (Y₁ : ModuleCat.{u} S₁) :
    (BoxMod.rightFunctor R S₁ S₂ (CoindIdem R S₂ e)).obj Y₁ ≅
      (coindRightIdem R S₁ S₂ e).obj Y₁ :=
  letI : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
  letI : IsScalarTower R S₁ Y₁ := ⟨fun r s y ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  LinearEquiv.toModuleIso
    { toEquiv := (boxCoindObjREquiv R S₁ S₂ e Y₁).toEquiv
      map_add' := (boxCoindObjREquiv R S₁ S₂ e Y₁).map_add'
      map_smul' := boxCoindObjREquiv_smul R S₁ S₂ e Y₁ }

lemma boxCoindObjREquiv_naturality [Module.Free R (RightIdemSub R S₂ e)]
    [Module.Finite R (RightIdemSub R S₂ e)] {Y₁ Y₂ : ModuleCat.{u} S₁} (f : Y₁ ⟶ Y₂) :
    letI : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
    letI : IsScalarTower R S₁ Y₁ := ⟨fun r s y ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    letI : Module R Y₂ := Module.compHom Y₂ (algebraMap R S₁)
    letI : IsScalarTower R S₁ Y₂ := ⟨fun r s y ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    ∀ z : BoxMod R S₁ S₂ Y₁ (CoindIdem R S₂ e),
      boxCoindObjREquiv R S₁ S₂ e Y₂ (BoxMod.map f.hom LinearMap.id z) =
        ((coindRightIdem R S₁ S₂ e).map f).hom (boxCoindObjREquiv R S₁ S₂ e Y₁ z) := by
  let : Module R Y₁ := Module.compHom Y₁ (algebraMap R S₁)
  let : IsScalarTower R S₁ Y₁ := ⟨fun r s y ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let : Module R Y₂ := Module.compHom Y₂ (algebraMap R S₁)
  let : IsScalarTower R S₁ Y₂ := ⟨fun r s y ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  intro ⟨v⟩
  induction v using TensorProduct.inductionOn with
  | add v₁ v₂ h₁ h₂ =>
    have hadd : (⟨v₁ + v₂⟩ : BoxMod R S₁ S₂ Y₁ (CoindIdem R S₂ e)) = ⟨v₁⟩ + ⟨v₂⟩ := rfl
    rw [hadd, map_add, map_add, map_add, h₁, h₂]
    exact (map_add ((coindRightIdem R S₁ S₂ e).map f).hom
      (boxCoindObjREquiv R S₁ S₂ e Y₁ ⟨v₁⟩) (boxCoindObjREquiv R S₁ S₂ e Y₁ ⟨v₂⟩)).symm
  | tmul y₁ φ =>
    apply CoindRightObj.ext; apply LinearMap.ext; intro q
    change (φ.toDual q) • f.hom y₁ = f.hom ((φ.toDual q) • y₁)
    exact (map_smul f.hom (algebraMap R S₁ (φ.toDual q)) y₁).symm

/-- Natural isomorphism `rightFunctor (CoindIdem R S₂ e) ≅ coindRightIdem`
when `e • S₂` is finite free over `R`. -/
noncomputable def boxCoindNatIso [Module.Free R (RightIdemSub R S₂ e)]
    [Module.Finite R (RightIdemSub R S₂ e)] :
    BoxMod.rightFunctor R S₁ S₂ (CoindIdem R S₂ e) ≅ coindRightIdem R S₁ S₂ e :=
  NatIso.ofComponents (boxCoindObjIso R S₁ S₂ e) fun f ↦
    ModuleCat.hom_ext (LinearMap.ext (boxCoindObjREquiv_naturality R S₁ S₂ e f))

/-- For an `S₂`-module `X₂` with an `R`-linear isomorphism `hX₂ : idemSubmodule R e X₂ ≃ₗ[R] R`,
we have `evalRightIdem (BoxMod X₁ X₂) ≅ X₁`. -/
noncomputable def evalRightIdemBoxOneIso
    (he : e * e = e)
    (X₁ : ModuleCat.{u} S₁)
    (X₂ : Type u) [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂] [IsScalarTower R S₂ X₂]
    (hX₂ : idemSubmodule R e X₂ ≃ₗ[R] R) :
    (evalRightIdem R S₁ S₂ e).obj ((BoxMod.rightFunctor R S₁ S₂ X₂).obj X₁) ≅ X₁ := by
  letI : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
  letI : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let x₂₀ : idemSubmodule R e X₂ := hX₂.symm 1
  let ρ : X₂ →ₗ[R] R :=
    { toFun := fun x₂ ↦ hX₂ ⟨e • x₂, by change e • (e • x₂) = e • x₂; rw [← mul_smul, he]⟩
      map_add' := fun a b ↦ by
        have : (⟨e • (a + b), by change e • (e • (a + b)) = _; rw [← mul_smul, he]⟩ :
            idemSubmodule R e X₂) =
          ⟨e • a, by change e • (e • a) = _; rw [← mul_smul, he]⟩ +
          ⟨e • b, by change e • (e • b) = _; rw [← mul_smul, he]⟩ := Subtype.ext (smul_add e a b)
        exact (congrArg hX₂ this).trans (map_add hX₂ _ _)
      map_smul' := fun r a ↦ by
        have : (⟨e • (r • a), by change e • (e • (r • a)) = _; rw [← mul_smul, he]⟩ :
            idemSubmodule R e X₂) =
          r • ⟨e • a, by change e • (e • a) = _; rw [← mul_smul, he]⟩ := by
          apply Subtype.ext
          change e • (r • a) = r • (e • a)
          rw [← smul_one_smul S₂ r a, ← mul_smul, ← smul_one_smul S₂ r (e • a), ← mul_smul]
          congr 1; rw [← Algebra.algebraMap_eq_smul_one, Algebra.commutes]
        exact (congrArg hX₂ this).trans (map_smul hX₂ r _) }
  let fwdBase : X₁ ⊗[R] X₂ →ₗ[R] X₁ :=
    TensorProduct.lift
      { toFun := fun x₁ ↦
          { toFun := fun x₂ ↦ (ρ x₂) • x₁
            map_add' := fun a b ↦ by rw [map_add, add_smul]
            map_smul' := fun r a ↦ by
              change (ρ (r • a)) • x₁ = r • ((ρ a) • x₁)
              rw [map_smul, smul_eq_mul, mul_smul] }
        map_add' := fun a b ↦ by ext x₂; exact smul_add (ρ x₂) a b
        map_smul' := fun r a ↦ by
          apply LinearMap.ext; intro x₂
          change (ρ x₂) • (r • a) = r • ((ρ x₂) • a)
          rw [← mul_smul, mul_comm, mul_smul] }
  have hfwdSmul : ∀ (s₁ : S₁) (v : X₁ ⊗[R] X₂),
      fwdBase (BoxMod.actionAlgHom (s₁ ⊗ₜ[R] (1 : S₂)) v) = s₁ • fwdBase v := fun s₁ v ↦ by
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, smul_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | tmul x₁ x₂ =>
      change (ρ ((1 : S₂) • x₂)) • (s₁ • x₁) = s₁ • ((ρ x₂) • x₁)
      rw [one_smul]
      change (algebraMap R S₁ (ρ x₂)) • (s₁ • x₁) = s₁ • ((algebraMap R S₁ (ρ x₂)) • x₁)
      rw [← mul_smul, ← mul_smul, Algebra.commutes]
  let fwd : idemSubgroup (rightIdem R S₁ S₂ e) (BoxMod R S₁ S₂ X₁ X₂) →ₗ[S₁] X₁ :=
    { toFun := fun z ↦ fwdBase z.1.val
      map_add' := fun z₁ z₂ ↦ map_add fwdBase z₁.1.val z₂.1.val
      map_smul' := fun s₁ z ↦ hfwdSmul s₁ z.1.val }
  let bwd : X₁ →ₗ[S₁] idemSubgroup (rightIdem R S₁ S₂ e) (BoxMod R S₁ S₂ X₁ X₂) :=
    { toFun := fun x₁ ↦ ⟨⟨x₁ ⊗ₜ[R] x₂₀.1⟩, by
        change rightIdem R S₁ S₂ e • (⟨x₁ ⊗ₜ[R] x₂₀.1⟩ : BoxMod R S₁ S₂ X₁ X₂) = ⟨x₁ ⊗ₜ[R] x₂₀.1⟩
        rw [rightIdem, BoxMod.smul_tmul, one_smul, x₂₀.2]⟩
      map_add' := fun a b ↦ Subtype.ext (BoxMod.ext (TensorProduct.add_tmul a b x₂₀.1))
      map_smul' := fun s₁ a ↦ Subtype.ext (BoxMod.ext (by
        change (s₁ • a) ⊗ₜ[R] x₂₀.1 = (s₁ • a) ⊗ₜ[R] ((1 : S₂) • x₂₀.1)
        rw [one_smul])) }
  have hleft : ∀ z, bwd (fwd z) = z := by
    intro z
    apply Subtype.ext; apply BoxMod.ext
    have hz : rightIdem R S₁ S₂ e • z.1 = z.1 := z.2
    have hact : ∀ v : X₁ ⊗[R] X₂,
        (fwdBase v) ⊗ₜ[R] x₂₀.1 = (rightIdem R S₁ S₂ e • (⟨v⟩ : BoxMod R S₁ S₂ X₁ X₂)).val := by
      intro v
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ =>
        rw [map_add, TensorProduct.add_tmul, h₁, h₂]
        change _ = (rightIdem R S₁ S₂ e • (⟨v₁⟩ + ⟨v₂⟩ : BoxMod R S₁ S₂ X₁ X₂)).val
        rw [smul_add]; rfl
      | tmul x₁ x₂ =>
        change ((ρ x₂) • x₁) ⊗ₜ[R] x₂₀.1 = ((1 : S₁) • x₁) ⊗ₜ[R] (e • x₂)
        rw [one_smul, TensorProduct.smul_tmul]
        congr 1
        have h1 : ρ x₂ • x₂₀ = ⟨e • x₂, by change e • (e • x₂) = _; rw [← mul_smul, he]⟩ := by
          apply hX₂.injective
          rw [map_smul, hX₂.apply_symm_apply, smul_eq_mul, mul_one]; rfl
        exact congrArg Subtype.val h1
    exact (hact z.1.val).trans (congrArg BoxMod.val hz)
  have hright : ∀ x₁, fwd (bwd x₁) = x₁ := fun x₁ ↦ by
    change (ρ x₂₀.1) • x₁ = x₁
    have hρ : ρ x₂₀.1 = 1 := by
      change hX₂ ⟨e • x₂₀.1, _⟩ = 1
      have : (⟨e • x₂₀.1, by change e • (e • x₂₀.1) = _; rw [← mul_smul, he]⟩ :
          idemSubmodule R e X₂) = x₂₀ := Subtype.ext x₂₀.2
      rw [this, hX₂.apply_symm_apply]
    rw [hρ, one_smul]
  exact LinearEquiv.toModuleIso (LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright)
    (LinearMap.ext hleft))

/-- **Fact K1**: For an idempotent `e : S₂` with `e S₂` finite free over `R`, and any `S₂`-module
`X₂` with `e X₂ ≃ₗ[R] R`,
`Ext^n_{S₁ ⊗ S₂}(X₁ ⊠ X₂, Y₁ ⊠ CoindIdem R S₂ e) ≃+ Ext^n_{S₁}(X₁, Y₁)`. -/
noncomputable def extBoxCoindEquiv
    (he : e * e = e)
    [Module.Free R (RightIdemSub R S₂ e)] [Module.Finite R (RightIdemSub R S₂ e)]
    (X₁ Y₁ : ModuleCat.{u} S₁)
    (X₂ : Type u) [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂] [IsScalarTower R S₂ X₂]
    (hX₂ : idemSubmodule R e X₂ ≃ₗ[R] R) (n : ℕ) :
    Ext ((BoxMod.rightFunctor R S₁ S₂ X₂).obj X₁)
        ((BoxMod.rightFunctor R S₁ S₂ (CoindIdem R S₂ e)).obj Y₁) n ≃+
      Ext X₁ Y₁ n :=
  haveI : PreservesFiniteLimits (evalRightIdem R S₁ S₂ e) :=
    evalRightIdem_preservesFiniteLimits R S₁ S₂ e he
  haveI : PreservesFiniteColimits (evalRightIdem R S₁ S₂ e) :=
    evalRightIdem_preservesFiniteColimits R S₁ S₂ e he
  let isoTarget := (boxCoindNatIso R S₁ S₂ e).app Y₁
  let isoEval := evalRightIdemBoxOneIso R S₁ S₂ e he X₁ X₂ hX₂
  let e1 : Ext ((BoxMod.rightFunctor R S₁ S₂ X₂).obj X₁)
      ((BoxMod.rightFunctor R S₁ S₂ (CoindIdem R S₂ e)).obj Y₁) n ≃+
      Ext ((BoxMod.rightFunctor R S₁ S₂ X₂).obj X₁)
        ((coindRightIdem R S₁ S₂ e).obj Y₁) n :=
    { toFun := fun α ↦ α.comp (Ext.mk₀ isoTarget.hom) (add_zero n)
      invFun := fun β ↦ β.comp (Ext.mk₀ isoTarget.inv) (add_zero n)
      left_inv := fun α ↦ by
        dsimp only
        rw [Ext.comp_assoc _ _ _ _ (add_zero 0) (add_zero n),
          Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id]
      right_inv := fun β ↦ by
        dsimp only
        rw [Ext.comp_assoc _ _ _ _ (add_zero 0) (add_zero n),
          Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id]
      map_add' := fun α₁ α₂ ↦ Ext.add_comp α₁ α₂ (Ext.mk₀ isoTarget.hom) (add_zero n) }
  let e2 := ((adjRightIdem R S₁ S₂ e he).extEquiv
    (X := (BoxMod.rightFunctor R S₁ S₂ X₂).obj X₁) (Y := Y₁) (n := n)).symm
  let e3 : Ext ((evalRightIdem R S₁ S₂ e).obj ((BoxMod.rightFunctor R S₁ S₂ X₂).obj X₁)) Y₁ n ≃+
      Ext X₁ Y₁ n :=
    { toFun := fun α ↦ (Ext.mk₀ isoEval.inv).comp α (zero_add n)
      invFun := fun β ↦ (Ext.mk₀ isoEval.hom).comp β (zero_add n)
      left_inv := fun α ↦ by
        dsimp only
        rw [← Ext.comp_assoc _ _ _ (zero_add 0) _ (zero_add n),
          Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.mk₀_id_comp]
      right_inv := fun β ↦ by
        dsimp only
        rw [← Ext.comp_assoc _ _ _ (zero_add 0) _ (zero_add n),
          Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.mk₀_id_comp]
      map_add' := fun α₁ α₂ ↦ Ext.comp_add (Ext.mk₀ isoEval.inv) α₁ α₂ (zero_add n) }
  e1.trans (e2.trans e3)

/-- Naturality of `extBoxCoindEquiv` on classes induced by `rightFunctor (CoindIdem R S₂ e)`
precomposed with `id ⊠ f₂`. -/
lemma extBoxCoindEquiv_rightNatTrans_comp
    (he : e * e = e)
    [Module.Free R (RightIdemSub R S₂ e)] [Module.Finite R (RightIdemSub R S₂ e)]
    (X₁ Y₁ : ModuleCat.{u} S₁)
    (X₂ : Type u) [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂] [IsScalarTower R S₂ X₂]
    (hX₂ : idemSubmodule R e X₂ ≃ₗ[R] R)
    (f₂ : X₂ →ₗ[S₂] CoindIdem R S₂ e)
    (hf₂ : ∀ x : idemSubmodule R e X₂, (f₂ x.1).toDual ⟨e, he⟩ = hX₂ x)
    {n : ℕ} (y : Ext X₁ Y₁ n) :
    extBoxCoindEquiv R S₁ S₂ e he X₁ Y₁ X₂ hX₂ n
      ((Ext.mk₀ ((BoxMod.rightNatTrans f₂).app X₁)).comp
        (y.mapExactFunctor (BoxMod.rightFunctor R S₁ S₂ (CoindIdem R S₂ e))) (zero_add n)) = y := by
  have : PreservesFiniteLimits (evalRightIdem R S₁ S₂ e) :=
    evalRightIdem_preservesFiniteLimits R S₁ S₂ e he
  have : PreservesFiniteColimits (evalRightIdem R S₁ S₂ e) :=
    evalRightIdem_preservesFiniteColimits R S₁ S₂ e he
  let iso := boxCoindNatIso R S₁ S₂ e
  let isoEval := evalRightIdemBoxOneIso R S₁ S₂ e he X₁ X₂ hX₂
  let τ := BoxMod.rightNatTrans (R := R) (S₁ := S₁) (S₂ := S₂) f₂
  -- Step 1: commute `iso.hom` past `mapExactFunctor`.
  have h1 :
      ((Ext.mk₀ (τ.app X₁)).comp
          (y.mapExactFunctor (BoxMod.rightFunctor R S₁ S₂ (CoindIdem R S₂ e))) (zero_add n)).comp
        (Ext.mk₀ (iso.hom.app Y₁)) (add_zero n) =
      (Ext.mk₀ (τ.app X₁ ≫ iso.hom.app X₁)).comp
        (y.mapExactFunctor (coindRightIdem R S₁ S₂ e)) (zero_add n) := by
    rw [Ext.comp_assoc _ _ _ _ (add_zero n) (zero_add n),
      Ext.mapExactFunctor_comp_mk₀_natTransApp y iso.hom,
      ← Ext.comp_assoc _ _ _ (zero_add 0) _ (zero_add n),
      Ext.mk₀_comp_mk₀]
  -- Step 2: compute the adjoint of `τ.app X₁ ≫ iso.hom.app X₁`.
  have hadj :
      ((adjRightIdem R S₁ S₂ e he).homEquiv _ _).symm (τ.app X₁ ≫ iso.hom.app X₁) =
        isoEval.hom := by
    let : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
    let : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro ⟨⟨v⟩, hv⟩
    -- Evaluate on `v = (1 ⊗ₜ e) • v`.
    have hIdemBox : ∀ z : BoxMod R S₁ S₂ X₁ X₂,
        rightIdem R S₁ S₂ e • (rightIdem R S₁ S₂ e • z) = rightIdem R S₁ S₂ e • z := fun z ↦ by
      rw [← mul_smul, rightIdem_mul_self R S₁ S₂ e he]
    let mkIdem : BoxMod R S₁ S₂ X₁ X₂ →
        idemSubgroup (rightIdem R S₁ S₂ e) ((BoxMod.rightFunctor R S₁ S₂ X₂).obj X₁) :=
      fun z ↦ ⟨rightIdem R S₁ S₂ e • z, hIdemBox z⟩
    have hmain : ∀ w : X₁ ⊗[R] X₂,
        (((adjRightIdem R S₁ S₂ e he).homEquiv _ _).symm (τ.app X₁ ≫ iso.hom.app X₁)).hom
          (mkIdem ⟨w⟩) =
        isoEval.hom.hom (mkIdem ⟨w⟩) := by
      intro w
      induction w using TensorProduct.inductionOn with
      | add v₁ v₂ ih₁ ih₂ =>
        have hadd : mkIdem ⟨v₁ + v₂⟩ = mkIdem ⟨v₁⟩ + mkIdem ⟨v₂⟩ :=
          Subtype.ext (smul_add (rightIdem R S₁ S₂ e) (⟨v₁⟩ : BoxMod R S₁ S₂ X₁ X₂) ⟨v₂⟩)
        let L := (((adjRightIdem R S₁ S₂ e he).homEquiv _ _).symm (τ.app X₁ ≫ iso.hom.app X₁)).hom
        let R' := isoEval.hom.hom
        exact (congrArg L hadd).trans ((map_add L _ _).trans
          ((congrArg₂ (· + ·) ih₁ ih₂).trans ((map_add R' _ _).symm.trans (congrArg R' hadd.symm))))
      | tmul x₁ x₂ =>
        have hterm : mkIdem ⟨x₁ ⊗ₜ[R] x₂⟩ =
          ⟨(⟨x₁ ⊗ₜ[R] (e • x₂)⟩ : BoxMod R S₁ S₂ X₁ X₂), by
            change rightIdem R S₁ S₂ e • (⟨x₁ ⊗ₜ[R] (e • x₂)⟩ : BoxMod R S₁ S₂ X₁ X₂) = _
            exact (BoxMod.smul_tmul (1 : S₁) e x₁ (e • x₂)).trans
              (BoxMod.ext (by rw [one_smul, ← mul_smul, he]))⟩ :=
          Subtype.ext (by
            change ((1 : S₁) ⊗ₜ[R] e) • (⟨x₁ ⊗ₜ[R] x₂⟩ : BoxMod R S₁ S₂ X₁ X₂) = _
            exact (BoxMod.smul_tmul (1 : S₁) e x₁ x₂).trans
              (BoxMod.ext (congrArg (fun a ↦ a ⊗ₜ[R] (e • x₂)) (one_smul S₁ x₁))))
        rw [hterm]
        change ((f₂ (e • x₂)).toDual ⟨e, he⟩) • x₁ =
          (hX₂ ⟨e • (e • x₂), by change e • (e • (e • x₂)) = _; rw [← mul_smul, he]⟩) • x₁
        have he2 : (⟨e • (e • x₂), by change e • (e • (e • x₂)) = _; rw [← mul_smul, he]⟩ :
            idemSubmodule R e X₂) =
          ⟨e • x₂, by change e • (e • x₂) = _; rw [← mul_smul, he]⟩ :=
          Subtype.ext (by change e • (e • x₂) = e • x₂; rw [← mul_smul, he])
        rw [he2, hf₂ ⟨e • x₂, by change e • (e • x₂) = _; rw [← mul_smul, he]⟩]
    have hsub : (⟨⟨v⟩, hv⟩ :
        idemSubgroup (rightIdem R S₁ S₂ e) ((BoxMod.rightFunctor R S₁ S₂ X₂).obj X₁)) =
        mkIdem ⟨v⟩ :=
      Subtype.ext hv.symm
    rw [hsub]
    exact hmain v
  -- Step 3: combine via `extEquiv_symm_naturality_right`.
  change (Ext.mk₀ isoEval.inv).comp
      ((adjRightIdem R S₁ S₂ e he).extEquiv.symm
        (((Ext.mk₀ (τ.app X₁)).comp
            (y.mapExactFunctor (BoxMod.rightFunctor R S₁ S₂ (CoindIdem R S₂ e))) (zero_add n)).comp
          (Ext.mk₀ (iso.hom.app Y₁)) (add_zero n))) (zero_add n) = y
  rw [h1, (adjRightIdem R S₁ S₂ e he).extEquiv_symm_naturality_right,
    (adjRightIdem R S₁ S₂ e he).extEquiv_symm_mk₀, hadj,
    ← Ext.comp_assoc _ _ _ (zero_add 0) _ (zero_add n),
    Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.mk₀_id_comp]

/-- Naturality of `extBoxCoindEquiv` on classes induced by `rightFunctor X₂`
postcomposed with `id ⊠ f₂`. -/
lemma extBoxCoindEquiv_comp_rightNatTrans
    (he : e * e = e)
    [Module.Free R (RightIdemSub R S₂ e)] [Module.Finite R (RightIdemSub R S₂ e)]
    (X₁ Y₁ : ModuleCat.{u} S₁)
    (X₂ : Type u) [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂] [IsScalarTower R S₂ X₂]
    [Module.Free R X₂] [Module.Finite R X₂]
    (hX₂ : idemSubmodule R e X₂ ≃ₗ[R] R)
    (f₂ : X₂ →ₗ[S₂] CoindIdem R S₂ e)
    (hf₂ : ∀ x : idemSubmodule R e X₂, (f₂ x.1).toDual ⟨e, he⟩ = hX₂ x)
    {n : ℕ} (x : Ext X₁ Y₁ n) :
    extBoxCoindEquiv R S₁ S₂ e he X₁ Y₁ X₂ hX₂ n
      ((x.mapExactFunctor (BoxMod.rightFunctor R S₁ S₂ X₂)).comp
        (Ext.mk₀ ((BoxMod.rightNatTrans f₂).app Y₁)) (add_zero n)) = x := by
  rw [Ext.mapExactFunctor_comp_mk₀_natTransApp x (BoxMod.rightNatTrans f₂)]
  exact extBoxCoindEquiv_rightNatTrans_comp R S₁ S₂ e he X₁ Y₁ X₂ hX₂ f₂ hf₂ x

/-- Special case when `X₂ = CoindIdem R S₂ e` and `f₂ = id`:
`extBoxCoindEquiv` is the left inverse of `mapExactFunctor (rightFunctor (CoindIdem R S₂ e))`. -/
lemma extBoxCoindEquiv_mapExactFunctor_self
    (he : e * e = e)
    [Module.Free R (RightIdemSub R S₂ e)] [Module.Finite R (RightIdemSub R S₂ e)]
    (X₁ Y₁ : ModuleCat.{u} S₁)
    (hC : idemSubmodule R e (CoindIdem R S₂ e) ≃ₗ[R] R)
    (hhC : ∀ x : idemSubmodule R e (CoindIdem R S₂ e), x.1.toDual ⟨e, he⟩ = hC x)
    {n : ℕ} (x : Ext X₁ Y₁ n) :
    extBoxCoindEquiv R S₁ S₂ e he X₁ Y₁ (CoindIdem R S₂ e) hC n
      (x.mapExactFunctor (BoxMod.rightFunctor R S₁ S₂ (CoindIdem R S₂ e))) = x := by
  have h := extBoxCoindEquiv_rightNatTrans_comp R S₁ S₂ e he X₁ Y₁
    (CoindIdem R S₂ e) hC LinearMap.id hhC x
  have hid : (BoxMod.rightNatTrans (R := R) (S₁ := S₁) (S₂ := S₂)
      (LinearMap.id : CoindIdem R S₂ e →ₗ[S₂] CoindIdem R S₂ e)).app X₁ = 𝟙 _ := by
    let : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
    let : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro ⟨v⟩
    apply BoxMod.ext
    change TensorProduct.map LinearMap.id LinearMap.id v = v
    simp
  rw [hid, Ext.mk₀_id_comp] at h
  exact h

end Coinduction

end IntegralARC
