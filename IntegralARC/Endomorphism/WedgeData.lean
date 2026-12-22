module

public import IntegralARC.Endomorphism.WedgeArms
public import IntegralARC.Endomorphism.TensorExt

/-! # The three algebras and two bimodules of the wedge

Write M for the augmentation line and I for the dual regular module.
The map M → I is dual to the augmentation. The two outer vertices use
the auxiliary algebras J(M) and J(I). The middle algebra is W ⊗ A.
The two arrows are the external products Hᵢ(A) ⊠ A with their commuting
right actions.
-/

@[expose] public noncomputable section

namespace IntegralARC.Endomorphism.Wedge

open TensorProduct CategoryTheory CategoryTheory.Abelian MulOpposite
open IntegralARC.Endomorphism IntegralARC.Endomorphism.WedgeAlg
open IntegralARC.Endomorphism.TriAlg3 (TriMod3)

universe u

section Core

variable (R : Type u) [CommRing R]
variable (A : Type u) [Ring A] [Algebra R A]
variable (ε : A →ₐ[R] R)

/-- Canonical `A`-linear map `j : AugModR R A ε →ₗ[A] CoindRegular R A` sending `⟨r⟩` to
`a ↦ ε a * r`. -/
def augToCoind : AugModR R A ε →ₗ[A] CoindRegular R A :=
  toCoindRegular (AugModR.toRLinearEquiv (ε := ε)).toLinearMap

lemma augToCoind_toDual (m : AugModR R A ε) (q : RightIdemSub R A (1 : A)) :
    (augToCoind R A ε m).toDual q = ε q.1 * m.val := rfl

/-- `idemSubmodule R (1 : A) (AugModR R A ε) ≃ₗ[R] R`. -/
def augIdemOneEquiv :
    idemSubmodule R (1 : A) (AugModR R A ε) ≃ₗ[R] R where
  toFun x := x.1.val
  invFun r := ⟨⟨r⟩, one_smul A _⟩
  left_inv _ := Subtype.ext (AugModR.ext rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma augToCoind_eval_one (x : idemSubmodule R (1 : A) (AugModR R A ε)) :
    (augToCoind R A ε x.1).toDual ⟨1, one_mul 1⟩ = augIdemOneEquiv R A ε x := by
  change ε 1 * x.1.val = x.1.val
  rw [map_one, one_mul]

/-- Auxiliary algebra `J₁ = AuxAlg R A M`. -/
abbrev AlgJ₁ : Type u := AuxAlg R A (AugModR R A ε)

/-- Auxiliary algebra `J₂ = AuxAlg R A I` where `I = CoindRegular R A`. -/
abbrev AlgJ₂ : Type u := AuxAlg R A (CoindRegular R A)

/-- Auxiliary coinduced module `L₁ = AuxMod R A M`. -/
abbrev ModL₁ : Type u := AuxMod R A (AugModR R A ε)

/-- Auxiliary coinduced module `L₂ = AuxMod R A I`. -/
abbrev ModL₂ : Type u := AuxMod R A (CoindRegular R A)

/-- Corner algebra `A₁ = A ⊗[R] J₁`. -/
abbrev AlgA₁ : Type u := A ⊗[R] AlgJ₁ R A ε

/-- Corner algebra `A₂ = A ⊗[R] J₂`. -/
abbrev AlgA₂ : Type u := A ⊗[R] AlgJ₂ R A

/-- Corner algebra `A₀ = W ⊗[R] A`. -/
abbrev AlgA₀ : Type u := WedgeAlg R A ⊗[R] A

/-- Pure-tensor constructor for `(BoxMod.rightFunctor R S₁ S₂ X₂).obj X₁` hiding `Module.compHom`. -/
def boxRightTmul (S₁ S₂ : Type u) [Ring S₁] [Algebra R S₁] [Ring S₂] [Algebra R S₂]
    (X₁ : ModuleCat.{u} S₁)
    (X₂ : Type u) [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂] [IsScalarTower R S₂ X₂]
    (x₁ : X₁) (x₂ : X₂) : (BoxMod.rightFunctor R S₁ S₂ X₂).obj X₁ :=
  let : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
  let : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  (⟨x₁ ⊗ₜ[R] x₂⟩ : BoxMod R S₁ S₂ X₁ X₂)

lemma boxRightTmul_add_left (S₁ S₂ : Type u) [Ring S₁] [Algebra R S₁] [Ring S₂] [Algebra R S₂]
    (X₁ : ModuleCat.{u} S₁)
    (X₂ : Type u) [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂] [IsScalarTower R S₂ X₂]
    (a b : X₁) (x₂ : X₂) :
    boxRightTmul R S₁ S₂ X₁ X₂ (a + b) x₂ =
      boxRightTmul R S₁ S₂ X₁ X₂ a x₂ + boxRightTmul R S₁ S₂ X₁ X₂ b x₂ := by
  let : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
  let : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  exact BoxMod.ext (TensorProduct.add_tmul a b x₂)

lemma boxRightTmul_add_right (S₁ S₂ : Type u) [Ring S₁] [Algebra R S₁] [Ring S₂] [Algebra R S₂]
    (X₁ : ModuleCat.{u} S₁)
    (X₂ : Type u) [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂] [IsScalarTower R S₂ X₂]
    (x₁ : X₁) (a b : X₂) :
    boxRightTmul R S₁ S₂ X₁ X₂ x₁ (a + b) =
      boxRightTmul R S₁ S₂ X₁ X₂ x₁ a + boxRightTmul R S₁ S₂ X₁ X₂ x₁ b := by
  let : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
  let : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  exact BoxMod.ext (TensorProduct.tmul_add x₁ a b)

lemma boxRightTmul_smul_right (S₁ S₂ : Type u) [Ring S₁] [Algebra R S₁] [Ring S₂] [Algebra R S₂]
    (X₁ : ModuleCat.{u} S₁)
    (X₂ : Type u) [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂] [IsScalarTower R S₂ X₂]
    (x₁ : X₁) (r : R) (x₂ : X₂) :
    boxRightTmul R S₁ S₂ X₁ X₂ x₁ (r • x₂) =
      (algebraMap R (S₁ ⊗[R] S₂) r) • boxRightTmul R S₁ S₂ X₁ X₂ x₁ x₂ := by
  let : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
  let : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  change (⟨x₁ ⊗ₜ[R] (r • x₂)⟩ : BoxMod R S₁ S₂ X₁ X₂) =
    (algebraMap R (S₁ ⊗[R] S₂) r) • (⟨x₁ ⊗ₜ[R] x₂⟩ : BoxMod R S₁ S₂ X₁ X₂)
  rw [algebraMap_smul (S₁ ⊗[R] S₂) r]
  exact BoxMod.ext (TensorProduct.tmul_smul r x₁ x₂)

lemma boxRightTmul_smul_left (S₁ S₂ : Type u) [Ring S₁] [Algebra R S₁] [Ring S₂] [Algebra R S₂]
    (X₁ : ModuleCat.{u} S₁)
    (X₂ : Type u) [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂] [IsScalarTower R S₂ X₂]
    (r : R) (x₁ : X₁) (x₂ : X₂) :
    boxRightTmul R S₁ S₂ X₁ X₂ ((algebraMap R S₁ r) • x₁) x₂ =
      (algebraMap R (S₁ ⊗[R] S₂) r) • boxRightTmul R S₁ S₂ X₁ X₂ x₁ x₂ := by
  let : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
  let : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  change (⟨(r • x₁) ⊗ₜ[R] x₂⟩ : BoxMod R S₁ S₂ X₁ X₂) =
    (algebraMap R (S₁ ⊗[R] S₂) r) • (⟨x₁ ⊗ₜ[R] x₂⟩ : BoxMod R S₁ S₂ X₁ X₂)
  rw [algebraMap_smul (S₁ ⊗[R] S₂) r]
  exact BoxMod.ext (TensorProduct.smul_tmul' r x₁ x₂)

lemma boxRightTmul_smul_tensor (S₁ S₂ : Type u) [Ring S₁] [Algebra R S₁] [Ring S₂] [Algebra R S₂]
    (X₁ : ModuleCat.{u} S₁)
    (X₂ : Type u) [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂] [IsScalarTower R S₂ X₂]
    (s₁ : S₁) (s₂ : S₂) (x₁ : X₁) (x₂ : X₂) :
    (s₁ ⊗ₜ[R] s₂ : S₁ ⊗[R] S₂) • boxRightTmul R S₁ S₂ X₁ X₂ x₁ x₂ =
      boxRightTmul R S₁ S₂ X₁ X₂ (s₁ • x₁) (s₂ • x₂) := by
  let : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
  let : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  exact BoxMod.smul_tmul s₁ s₂ x₁ x₂

/-- Universal property lift out of `(BoxMod.rightFunctor R S₁ S₂ X₂).obj X₁` into an `R`-module `Y`. -/
def boxRightLift (S₁ S₂ : Type u) [Ring S₁] [Algebra R S₁] [Ring S₂] [Algebra R S₂]
    (X₁ : ModuleCat.{u} S₁)
    (X₂ : Type u) [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂] [IsScalarTower R S₂ X₂]
    (Y : Type u) [AddCommGroup Y] [Module R Y]
    (f : X₁ → X₂ → Y)
    (hadd₁ : ∀ a b x₂, f (a + b) x₂ = f a x₂ + f b x₂)
    (hadd₂ : ∀ x₁ a b, f x₁ (a + b) = f x₁ a + f x₁ b)
    (hsmul₁ : ∀ (r : R) (x₁ : X₁) (x₂ : X₂), f ((algebraMap R S₁ r) • x₁) x₂ = r • f x₁ x₂)
    (hsmul₂ : ∀ (r : R) (x₁ : X₁) (x₂ : X₂), f x₁ (r • x₂) = r • f x₁ x₂) :
    ((BoxMod.rightFunctor R S₁ S₂ X₂).obj X₁) →+ Y :=
  let : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
  let : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let g : X₁ →ₗ[R] X₂ →ₗ[R] Y :=
    { toFun := fun x₁ ↦
        { toFun := fun x₂ ↦ f x₁ x₂
          map_add' := hadd₂ x₁
          map_smul' := fun r x₂ ↦ hsmul₂ r x₁ x₂ }
      map_add' := fun a b ↦ LinearMap.ext fun x₂ ↦ hadd₁ a b x₂
      map_smul' := fun r x₁ ↦ LinearMap.ext fun x₂ ↦ hsmul₁ r x₁ x₂ }
  ((TensorProduct.lift g).comp BoxMod.valLinearEquiv.toLinearMap).toAddMonoidHom

lemma boxRightLift_tmul (S₁ S₂ : Type u) [Ring S₁] [Algebra R S₁] [Ring S₂] [Algebra R S₂]
    (X₁ : ModuleCat.{u} S₁)
    (X₂ : Type u) [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂] [IsScalarTower R S₂ X₂]
    (Y : Type u) [AddCommGroup Y] [Module R Y]
    (f : X₁ → X₂ → Y) (hadd₁ hadd₂ hsmul₁ hsmul₂) (x₁ : X₁) (x₂ : X₂) :
    boxRightLift R S₁ S₂ X₁ X₂ Y f hadd₁ hadd₂ hsmul₁ hsmul₂
      (boxRightTmul R S₁ S₂ X₁ X₂ x₁ x₂) = f x₁ x₂ := rfl

lemma boxRight_ext_hom (S₁ S₂ : Type u) [Ring S₁] [Algebra R S₁] [Ring S₂] [Algebra R S₂]
    (X₁ : ModuleCat.{u} S₁)
    (X₂ : Type u) [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂] [IsScalarTower R S₂ X₂]
    {Y : Type u} [AddCommGroup Y]
    (g₁ g₂ : ((BoxMod.rightFunctor R S₁ S₂ X₂).obj X₁) →+ Y)
    (h : ∀ (x₁ : X₁) (x₂ : X₂),
      g₁ (boxRightTmul R S₁ S₂ X₁ X₂ x₁ x₂) = g₂ (boxRightTmul R S₁ S₂ X₁ X₂ x₁ x₂)) :
    g₁ = g₂ := by
  let : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
  let : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let g₁' : BoxMod R S₁ S₂ X₁ X₂ →+ Y := g₁
  let g₂' : BoxMod R S₁ S₂ X₁ X₂ →+ Y := g₂
  ext z
  change g₁' z = g₂' z
  rcases z with ⟨v⟩
  induction v using TensorProduct.inductionOn with
  | add v₁ v₂ hv₁ hv₂ =>
    have hv : (⟨v₁ + v₂⟩ : BoxMod R S₁ S₂ X₁ X₂) = ⟨v₁⟩ + ⟨v₂⟩ := rfl
    rw [hv, map_add g₁', map_add g₂', hv₁, hv₂]
  | tmul x₁ x₂ => exact h x₁ x₂

/-- Canonical `(S₁ ⊗[R] S₂)`-linear equivalence between `BoxMod R S₁ S₂ X₁ X₂` (using the native
`Module R X₁`) and `(BoxMod.rightFunctor R S₁ S₂ X₂).obj (ModuleCat.of S₁ X₁)` (which uses `compHom`). -/
def boxModCompHomEquiv (S₁ S₂ : Type u) [Ring S₁] [Algebra R S₁] [Ring S₂] [Algebra R S₂]
    (X₁ : Type u) [AddCommGroup X₁] [Module R X₁] [Module S₁ X₁] [IsScalarTower R S₁ X₁]
    (X₂ : Type u) [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂] [IsScalarTower R S₂ X₂] :
    BoxMod R S₁ S₂ X₁ X₂ ≃ₗ[S₁ ⊗[R] S₂]
      ((BoxMod.rightFunctor R S₁ S₂ X₂).obj (ModuleCat.of S₁ X₁)) :=
  let Y := (BoxMod.rightFunctor R S₁ S₂ X₂).obj (ModuleCat.of S₁ X₁)
  let : Module R Y := Module.compHom Y (algebraMap R (S₁ ⊗[R] S₂))
  let toL : BoxMod R S₁ S₂ X₁ X₂ →ₗ[R] Y :=
    (TensorProduct.lift
      { toFun := fun x₁ : X₁ ↦
          { toFun := fun x₂ : X₂ ↦ boxRightTmul R S₁ S₂ (ModuleCat.of S₁ X₁) X₂ x₁ x₂
            map_add' := boxRightTmul_add_right R S₁ S₂ (ModuleCat.of S₁ X₁) X₂ x₁
            map_smul' := fun r x₂ ↦ boxRightTmul_smul_right R S₁ S₂ (ModuleCat.of S₁ X₁) X₂ x₁ r x₂ }
        map_add' := fun a b ↦ LinearMap.ext fun x₂ ↦
          boxRightTmul_add_left R S₁ S₂ (ModuleCat.of S₁ X₁) X₂ a b x₂
        map_smul' := fun r x₁ ↦ LinearMap.ext fun x₂ ↦ by
          change boxRightTmul R S₁ S₂ (ModuleCat.of S₁ X₁) X₂ (r • x₁) x₂ =
            (algebraMap R (S₁ ⊗[R] S₂) r) • boxRightTmul R S₁ S₂ (ModuleCat.of S₁ X₁) X₂ x₁ x₂
          rw [← algebraMap_smul S₁ r x₁]
          exact boxRightTmul_smul_left R S₁ S₂ (ModuleCat.of S₁ X₁) X₂ r x₁ x₂ }).comp
      BoxMod.valLinearEquiv.toLinearMap
  let invA : Y →+ BoxMod R S₁ S₂ X₁ X₂ :=
    boxRightLift R S₁ S₂ (ModuleCat.of S₁ X₁) X₂ (BoxMod R S₁ S₂ X₁ X₂)
      (fun x₁ x₂ ↦ ⟨x₁ ⊗ₜ[R] x₂⟩)
      (fun a b x₂ ↦ BoxMod.ext (TensorProduct.add_tmul a b x₂))
      (fun x₁ a b ↦ BoxMod.ext (TensorProduct.tmul_add x₁ a b))
      (fun r x₁ x₂ ↦ by
        rw [algebraMap_smul S₁ r x₁]
        exact BoxMod.ext (TensorProduct.smul_tmul' r x₁ x₂))
      (fun r x₁ x₂ ↦ BoxMod.ext (TensorProduct.tmul_smul r x₁ x₂))
  { toFun := toL
    invFun := invA
    left_inv := fun ⟨v⟩ ↦ by
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ =>
        have hv : (⟨v₁ + v₂⟩ : BoxMod R S₁ S₂ X₁ X₂) = ⟨v₁⟩ + ⟨v₂⟩ := rfl
        rw [hv, map_add, map_add, h₁, h₂]
      | tmul x₁ x₂ => rfl
    right_inv := fun y ↦ by
      have hcomp : toL.toAddMonoidHom.comp invA = AddMonoidHom.id Y :=
        boxRight_ext_hom R S₁ S₂ (ModuleCat.of S₁ X₁) X₂ _ _ fun x₁ x₂ ↦ rfl
      exact DFunLike.congr_fun hcomp y
    map_add' := map_add toL
    map_smul' := fun a ⟨v⟩ ↦ by
      induction a using TensorProduct.inductionOn with
      | add p₁ p₂ h₁ h₂ =>
        simp only [RingHom.id_apply, add_smul, map_add] at h₁ h₂ ⊢
        exact congrArg₂ (· + ·) h₁ h₂
      | tmul s₁ s₂ =>
        rw [RingHom.id_apply]
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ =>
          have hv : (⟨v₁ + v₂⟩ : BoxMod R S₁ S₂ X₁ X₂) = ⟨v₁⟩ + ⟨v₂⟩ := rfl
          rw [hv, smul_add, map_add, map_add, smul_add, h₁, h₂]
        | tmul x₁ x₂ =>
          rw [BoxMod.smul_tmul]
          exact (boxRightTmul_smul_tensor R S₁ S₂ (ModuleCat.of S₁ X₁) X₂ s₁ s₂ x₁ x₂).symm }

lemma boxModCompHomEquiv_tmul (S₁ S₂ : Type u) [Ring S₁] [Algebra R S₁] [Ring S₂] [Algebra R S₂]
    (X₁ : Type u) [AddCommGroup X₁] [Module R X₁] [Module S₁ X₁] [IsScalarTower R S₁ X₁]
    (X₂ : Type u) [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂] [IsScalarTower R S₂ X₂]
    (x₁ : X₁) (x₂ : X₂) :
    boxModCompHomEquiv R S₁ S₂ X₁ X₂ ⟨x₁ ⊗ₜ[R] x₂⟩ =
      boxRightTmul R S₁ S₂ (ModuleCat.of S₁ X₁) X₂ x₁ x₂ := rfl

/-- Corner module `Z₁ = M ⊠ L₁` as a `ModuleCat (AlgA₁ R A ε)` object. -/
abbrev modZ₁Cat : ModuleCat.{u} (AlgA₁ R A ε) :=
  (BoxMod.rightFunctor R A (AlgJ₁ R A ε) (ModL₁ R A ε)).obj (ModuleCat.of A (AugModR R A ε))

/-- Corner module `Z₂ = M ⊠ L₂` as a `ModuleCat (AlgA₂ R A)` object. -/
abbrev modZ₂Cat : ModuleCat.{u} (AlgA₂ R A) :=
  (BoxMod.rightFunctor R A (AlgJ₂ R A) (ModL₂ R A)).obj (ModuleCat.of A (AugModR R A ε))

/-- Corner module `Z₁ = M ⊠ L₁` over `A₁`, definitionally matching `BoxMod.rightFunctor`. -/
abbrev ModZ₁ : Type u := (modZ₁Cat R A ε).carrier

/-- Corner module `Z₂ = M ⊠ L₂` over `A₂`, definitionally matching `BoxMod.rightFunctor`. -/
abbrev ModZ₂ : Type u := (modZ₂Cat R A ε).carrier

instance instModZ₁ModuleR : Module R (ModZ₁ R A ε) :=
  Module.compHom (ModZ₁ R A ε) (algebraMap R (AlgA₁ R A ε))

instance instModZ₁ScalarTower : IsScalarTower R (AlgA₁ R A ε) (ModZ₁ R A ε) :=
  ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩

instance instModZ₂ModuleR : Module R (ModZ₂ R A ε) :=
  Module.compHom (ModZ₂ R A ε) (algebraMap R (AlgA₂ R A))

instance instModZ₂ScalarTower : IsScalarTower R (AlgA₂ R A) (ModZ₂ R A ε) :=
  ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩

/-! ## Bimodules `U₁`, `U₂` and the 3-corner algebra `Ξ` -/

lemma arm1_op_algebraMap_smul (r : R) (x : Arm1Obj R A ε A) :
    op (algebraMap R A r) • x = r • x := ArmObj.op_algebraMap_smul r x

lemma arm2_op_algebraMap_smul (r : R) (x : Arm2Obj R A ε A) :
    op (algebraMap R A r) • x = r • x := ArmObj.op_algebraMap_smul r x

/-- Generic `R`-algebra homomorphism `(A ⊗[R] AuxAlg R A T)ᵐᵒᵖ →ₐ[R] End_R(BoxMod R W A X A)`
acting on the first factor via `Module Aᵐᵒᵖ X` and on the second factor via right multiplication
by `TriAlg2.proj₁`. -/
def boxRightAlgHom {X T : Type u} [AddCommGroup X] [Module R X] [Module (WedgeAlg R A) X]
    [IsScalarTower R (WedgeAlg R A) X] [Module Aᵐᵒᵖ X]
    [SMulCommClass (WedgeAlg R A) Aᵐᵒᵖ X] [SMulCommClass R Aᵐᵒᵖ X]
    (hcentral : ∀ (r : R) (x : X), op (algebraMap R A r) • x = r • x)
    [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T] :
    (A ⊗[R] AuxAlg R A T)ᵐᵒᵖ →ₐ[R] Module.End R (BoxMod R (WedgeAlg R A) A X A) :=
  let toEnd1 : A →ₐ[R] (Module.End R (BoxMod R (WedgeAlg R A) A X A))ᵐᵒᵖ :=
    { toFun := fun a ↦ op <|
        (BoxMod.valLinearEquiv).symm.toLinearMap.comp
          ((LinearMap.rTensor A
            { toFun := fun x : X ↦ op a • x
              map_add' := fun x y ↦ smul_add (op a) x y
              map_smul' := fun r x ↦ (smul_comm r (op a) x).symm }).comp
            (BoxMod.valLinearEquiv).toLinearMap)
      map_one' := MulOpposite.unop_injective (by
        apply LinearMap.ext; intro ⟨v⟩; apply BoxMod.ext
        change LinearMap.rTensor A _ v = v
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ => rw [map_add, h₁, h₂]
        | tmul x b => change ((1 : Aᵐᵒᵖ) • x) ⊗ₜ[R] b = x ⊗ₜ[R] b; rw [one_smul])
      map_mul' := fun a₁ a₂ ↦ MulOpposite.unop_injective (by
        apply LinearMap.ext; intro ⟨v⟩; apply BoxMod.ext
        change LinearMap.rTensor A _ v = LinearMap.rTensor A _ (LinearMap.rTensor A _ v)
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
        | tmul x b =>
          change (op (a₁ * a₂) • x) ⊗ₜ[R] b = (op a₂ • (op a₁ • x)) ⊗ₜ[R] b
          rw [MulOpposite.op_mul, mul_smul])
      map_zero' := MulOpposite.unop_injective (by
        apply LinearMap.ext; intro ⟨v⟩; apply BoxMod.ext
        change LinearMap.rTensor A _ v = 0
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
        | tmul x b => change ((0 : Aᵐᵒᵖ) • x) ⊗ₜ[R] b = 0; rw [zero_smul, TensorProduct.zero_tmul])
      map_add' := fun a₁ a₂ ↦ MulOpposite.unop_injective (by
        apply LinearMap.ext; intro ⟨v⟩; apply BoxMod.ext
        change LinearMap.rTensor A _ v = LinearMap.rTensor A _ v + LinearMap.rTensor A _ v
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]; abel
        | tmul x b =>
          change (op (a₁ + a₂) • x) ⊗ₜ[R] b = (op a₁ • x) ⊗ₜ[R] b + (op a₂ • x) ⊗ₜ[R] b
          rw [MulOpposite.op_add, add_smul, TensorProduct.add_tmul])
      commutes' := fun r ↦ MulOpposite.unop_injective (by
        apply LinearMap.ext; intro ⟨v⟩; apply BoxMod.ext
        change LinearMap.rTensor A _ v = r • v
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ => rw [map_add, smul_add, h₁, h₂]
        | tmul x b =>
          change (op (algebraMap R A r) • x) ⊗ₜ[R] b = r • (x ⊗ₜ[R] b)
          rw [hcentral r x, TensorProduct.smul_tmul']) }
  let toEnd2 : AuxAlg R A T →ₐ[R] (Module.End R (BoxMod R (WedgeAlg R A) A X A))ᵐᵒᵖ :=
    { toFun := fun j ↦ op <|
        (BoxMod.valLinearEquiv).symm.toLinearMap.comp
          ((LinearMap.lTensor X
            { toFun := fun b : A ↦ b * j.s
              map_add' := fun b₁ b₂ ↦ add_mul b₁ b₂ j.s
              map_smul' := fun r b ↦ Algebra.smul_mul_assoc r b j.s }).comp
            (BoxMod.valLinearEquiv).toLinearMap)
      map_one' := MulOpposite.unop_injective (by
        apply LinearMap.ext; intro ⟨v⟩; apply BoxMod.ext
        change LinearMap.lTensor X _ v = v
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ => rw [map_add, h₁, h₂]
        | tmul x b => change x ⊗ₜ[R] (b * 1) = x ⊗ₜ[R] b; rw [mul_one])
      map_mul' := fun j₁ j₂ ↦ MulOpposite.unop_injective (by
        apply LinearMap.ext; intro ⟨v⟩; apply BoxMod.ext
        change LinearMap.lTensor X _ v = LinearMap.lTensor X _ (LinearMap.lTensor X _ v)
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
        | tmul x b =>
          change x ⊗ₜ[R] (b * (j₁.s * j₂.s)) = x ⊗ₜ[R] (b * j₁.s * j₂.s)
          rw [mul_assoc])
      map_zero' := MulOpposite.unop_injective (by
        apply LinearMap.ext; intro ⟨v⟩; apply BoxMod.ext
        change LinearMap.lTensor X _ v = 0
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
        | tmul x b => change x ⊗ₜ[R] (b * 0) = 0; rw [mul_zero, TensorProduct.tmul_zero])
      map_add' := fun j₁ j₂ ↦ MulOpposite.unop_injective (by
        apply LinearMap.ext; intro ⟨v⟩; apply BoxMod.ext
        change LinearMap.lTensor X _ v = LinearMap.lTensor X _ v + LinearMap.lTensor X _ v
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]; abel
        | tmul x b =>
          change x ⊗ₜ[R] (b * (j₁.s + j₂.s)) = x ⊗ₜ[R] (b * j₁.s) + x ⊗ₜ[R] (b * j₂.s)
          rw [mul_add, TensorProduct.tmul_add])
      commutes' := fun r ↦ MulOpposite.unop_injective (by
        apply LinearMap.ext; intro ⟨v⟩; apply BoxMod.ext
        change LinearMap.lTensor X _ v = r • v
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ => rw [map_add, smul_add, h₁, h₂]
        | tmul x b =>
          change x ⊗ₜ[R] (b * algebraMap R A r) = r • (x ⊗ₜ[R] b)
          rw [← Algebra.commutes, ← Algebra.smul_def, TensorProduct.tmul_smul]) }
  let g : (A ⊗[R] AuxAlg R A T) →ₐ[R] (Module.End R (BoxMod R (WedgeAlg R A) A X A))ᵐᵒᵖ :=
    Algebra.TensorProduct.lift toEnd1 toEnd2 fun a j ↦ MulOpposite.unop_injective (by
      apply LinearMap.ext; intro ⟨v⟩; apply BoxMod.ext
      change LinearMap.lTensor X _ (LinearMap.rTensor A _ v) =
        LinearMap.rTensor A _ (LinearMap.lTensor X _ v)
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
      | tmul x b => rfl)
  { toFun := fun a₁ ↦ (g a₁.unop).unop
    map_one' := by change (g 1).unop = 1; rw [map_one]; rfl
    map_mul' := fun a₁ a₂ ↦ by
      change (g (a₂.unop * a₁.unop)).unop = (g a₁.unop).unop * (g a₂.unop).unop
      rw [map_mul]; rfl
    map_zero' := by change (g 0).unop = 0; rw [map_zero]; rfl
    map_add' := fun a₁ a₂ ↦ by
      change (g (a₁.unop + a₂.unop)).unop = (g a₁.unop).unop + (g a₂.unop).unop
      rw [map_add]; rfl
    commutes' := fun r ↦ by
      change (g (algebraMap R (A ⊗[R] AuxAlg R A T) r)).unop = _
      rw [AlgHom.commutes]; rfl }

lemma boxRightAlgHom_op_tmul {X T : Type u} [AddCommGroup X] [Module R X]
    [Module (WedgeAlg R A) X] [IsScalarTower R (WedgeAlg R A) X] [Module Aᵐᵒᵖ X]
    [SMulCommClass (WedgeAlg R A) Aᵐᵒᵖ X] [SMulCommClass R Aᵐᵒᵖ X]
    (hcentral : ∀ (r : R) (x : X), op (algebraMap R A r) • x = r • x)
    [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T]
    (a : A) (j : AuxAlg R A T) (x : X) (b : A) :
    boxRightAlgHom R A hcentral (op (a ⊗ₜ[R] j)) ⟨x ⊗ₜ[R] b⟩ =
      ⟨(op a • x) ⊗ₜ[R] (b * j.s)⟩ := rfl

lemma boxRightAlgHom_comm_left {X T : Type u} [AddCommGroup X] [Module R X]
    [Module (WedgeAlg R A) X] [IsScalarTower R (WedgeAlg R A) X] [Module Aᵐᵒᵖ X]
    [SMulCommClass (WedgeAlg R A) Aᵐᵒᵖ X] [SMulCommClass R Aᵐᵒᵖ X]
    (hcentral : ∀ (r : R) (x : X), op (algebraMap R A r) • x = r • x)
    [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T]
    (a₀ : AlgA₀ R A) (a₁ : (A ⊗[R] AuxAlg R A T)ᵐᵒᵖ)
    (u : BoxMod R (WedgeAlg R A) A X A) :
    a₀ • boxRightAlgHom R A hcentral a₁ u =
      boxRightAlgHom R A hcentral a₁ (a₀ • u) := by
  induction a₀ using TensorProduct.inductionOn with
  | add p₁ p₂ h₁ h₂ => simp only [add_smul, map_add, h₁, h₂]
  | tmul w c =>
    induction a₁ using MulOpposite.rec' with
    | h a₁' =>
      induction a₁' using TensorProduct.inductionOn with
      | add q₁ q₂ h₁ h₂ =>
        rw [MulOpposite.op_add, map_add, LinearMap.add_apply, LinearMap.add_apply, smul_add, h₁, h₂]
      | tmul a j =>
        rcases u with ⟨v⟩
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ =>
          have hv : (⟨v₁ + v₂⟩ : BoxMod R (WedgeAlg R A) A X A) = ⟨v₁⟩ + ⟨v₂⟩ := rfl
          rw [hv, map_add, smul_add, smul_add, map_add, h₁, h₂]
        | tmul x b =>
          rw [boxRightAlgHom_op_tmul, BoxMod.smul_tmul, BoxMod.smul_tmul, boxRightAlgHom_op_tmul]
          apply BoxMod.ext
          rw [smul_comm w (op a) x]
          simp only [smul_eq_mul, mul_assoc]

/-- Bimodule `U₁ = BoxMod R W A (Arm1Obj R A ε A) A`. -/
abbrev BimodU₁ : Type u := BoxMod R (WedgeAlg R A) A (Arm1Obj R A ε A) A

/-- Bimodule `U₂ = BoxMod R W A (Arm2Obj R A ε A) A`. -/
abbrev BimodU₂ : Type u := BoxMod R (WedgeAlg R A) A (Arm2Obj R A ε A) A

instance instBimodU₁RightA₁ : Module (AlgA₁ R A ε)ᵐᵒᵖ (BimodU₁ R A ε) :=
  Module.compHom (BimodU₁ R A ε)
    (boxRightAlgHom R A (arm1_op_algebraMap_smul R A ε) (T := AugModR R A ε)).toRingHom

instance instBimodU₁ScalarTowerRA₁ : IsScalarTower R (AlgA₁ R A ε)ᵐᵒᵖ (BimodU₁ R A ε) where
  smul_assoc r a₁ u := by
    change boxRightAlgHom R A (arm1_op_algebraMap_smul R A ε) (r • a₁) u =
      r • boxRightAlgHom R A (arm1_op_algebraMap_smul R A ε) a₁ u
    rw [map_smul]; rfl

instance instBimodU₁SMulCommA₀A₁ : SMulCommClass (AlgA₀ R A) (AlgA₁ R A ε)ᵐᵒᵖ (BimodU₁ R A ε) where
  smul_comm a₀ a₁ u :=
    boxRightAlgHom_comm_left R A (arm1_op_algebraMap_smul R A ε) a₀ a₁ u

instance instBimodU₁SMulCommRA₁ : SMulCommClass R (AlgA₁ R A ε)ᵐᵒᵖ (BimodU₁ R A ε) where
  smul_comm r a₁ u := (map_smul (boxRightAlgHom R A (arm1_op_algebraMap_smul R A ε) a₁) r u).symm

lemma bimodU₁_right_tmul (a : A) (j : AlgJ₁ R A ε) (x : Arm1Obj R A ε A) (b : A) :
    (op (a ⊗ₜ[R] j) : (AlgA₁ R A ε)ᵐᵒᵖ) • (⟨x ⊗ₜ[R] b⟩ : BimodU₁ R A ε) =
      ⟨(op a • x) ⊗ₜ[R] (b * j.s)⟩ :=
  boxRightAlgHom_op_tmul R A (arm1_op_algebraMap_smul R A ε) a j x b

instance instBimodU₂RightA₂ : Module (AlgA₂ R A)ᵐᵒᵖ (BimodU₂ R A ε) :=
  Module.compHom (BimodU₂ R A ε)
    (boxRightAlgHom R A (arm2_op_algebraMap_smul R A ε) (T := CoindRegular R A)).toRingHom

instance instBimodU₂ScalarTowerRA₂ : IsScalarTower R (AlgA₂ R A)ᵐᵒᵖ (BimodU₂ R A ε) where
  smul_assoc r a₂ u := by
    change boxRightAlgHom R A (arm2_op_algebraMap_smul R A ε) (r • a₂) u =
      r • boxRightAlgHom R A (arm2_op_algebraMap_smul R A ε) a₂ u
    rw [map_smul]; rfl

instance instBimodU₂SMulCommA₀A₂ : SMulCommClass (AlgA₀ R A) (AlgA₂ R A)ᵐᵒᵖ (BimodU₂ R A ε) where
  smul_comm a₀ a₂ u :=
    boxRightAlgHom_comm_left R A (arm2_op_algebraMap_smul R A ε) a₀ a₂ u

instance instBimodU₂SMulCommRA₂ : SMulCommClass R (AlgA₂ R A)ᵐᵒᵖ (BimodU₂ R A ε) where
  smul_comm r a₂ u := (map_smul (boxRightAlgHom R A (arm2_op_algebraMap_smul R A ε) a₂) r u).symm

lemma bimodU₂_right_tmul (a : A) (j : AlgJ₂ R A) (x : Arm2Obj R A ε A) (b : A) :
    (op (a ⊗ₜ[R] j) : (AlgA₂ R A)ᵐᵒᵖ) • (⟨x ⊗ₜ[R] b⟩ : BimodU₂ R A ε) =
      ⟨(op a • x) ⊗ₜ[R] (b * j.s)⟩ :=
  boxRightAlgHom_op_tmul R A (arm2_op_algebraMap_smul R A ε) a j x b

/-- The 3-corner lower-triangular `R`-algebra `Ξ = TriAlg3 R A₁ A₂ A₀ U₁ U₂`. -/
abbrev AlgΞ : Type u :=
  TriAlg3 R (AlgA₁ R A ε) (AlgA₂ R A) (AlgA₀ R A) (BimodU₁ R A ε) (BimodU₂ R A ε)

end Core

end IntegralARC.Endomorphism.Wedge
