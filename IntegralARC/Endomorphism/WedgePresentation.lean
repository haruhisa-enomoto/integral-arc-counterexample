module

public import IntegralARC.Endomorphism.WedgeCore
public import IntegralARC.Endomorphism.PushoutExt

/-! # The wedge module as a pushout

Write K = I₀(F₁Z₁), U = I₁(Z₁) and V = I₂(Z₂). The glue map
φ : F₁Z₁ → F₂Z₂ defines the presentation K → U ⊞ V → C.
At vertex zero it is the split sequence x ↦ (x, −φ x), (x,y) ↦ φ x + y.
At each of the other vertices the second arrow is the identity.
-/

@[expose] public noncomputable section

namespace IntegralARC.Endomorphism.Wedge

open TensorProduct CategoryTheory CategoryTheory.Abelian MulOpposite
open IntegralARC.Endomorphism IntegralARC.Endomorphism.WedgeAlg
open IntegralARC.Endomorphism.TriAlg3 (TriMod3)

universe u

variable (R : Type u) [CommRing R]
variable (A : Type u) [Ring A] [Algebra R A]
variable (ε : A →ₐ[R] R)

variable [Module.Free R A] [Module.Finite R A]

/-- The common vertex of the two induced modules, extended by zero. -/
abbrev overlap : ModuleCat.{u} (AlgΞ R A ε) :=
  (TriAlg3.extZero₀ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A)
    (S₀ := AlgA₀ R A) (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε)).obj
    ((functorF₁ R A ε).obj (modZ₁Cat R A ε))

abbrev induced₁ : ModuleCat.{u} (AlgΞ R A ε) := (indI₁ R A ε).obj (modZ₁Cat R A ε)
abbrev induced₂ : ModuleCat.{u} (AlgΞ R A ε) := (indI₂ R A ε).obj (modZ₂Cat R A ε)

local notation "C₀" => ModuleCat.of (AlgΞ R A ε) (ModC R A ε)

def glueMap : F1Obj R A ε (ModZ₁ R A ε) →ₗ[AlgA₀ R A] F2Obj R A ε (ModZ₂ R A ε) :=
  (gluePhi R A ε).hom

local notation "φ₀" => glueMap R A ε

def fromOverlap₁ : overlap R A ε ⟶ induced₁ R A ε :=
  ModuleCat.ofHom (X := overlap R A ε) (Y := induced₁ R A ε)
    { toFun := fun y ↦ indI₁Mk R A ε (N := modZ₁Cat R A ε) 0 y
      map_add' := fun _ _ ↦ indI₁_ext R A ε (add_zero 0).symm rfl
      map_smul' := fun ξ y ↦ by
        apply indI₁_ext R A ε
        · exact (smul_zero ξ.s₁).symm
        · let y' : F1Obj R A ε (ModZ₁ R A ε) := y
          change ξ.s₀ • y' = mu1 R A ε (ModZ₁ R A ε) ξ.u₁ 0 + 0 + ξ.s₀ • y'
          rw [map_zero, add_zero, zero_add] }

def fromOverlap₂ : overlap R A ε ⟶ induced₂ R A ε :=
  ModuleCat.ofHom (X := overlap R A ε) (Y := induced₂ R A ε)
      { toFun := fun y ↦ indI₂Mk R A ε (N := modZ₂Cat R A ε) 0 (φ₀ y)
        map_add' := fun a b ↦ indI₂_ext R A ε (add_zero 0).symm (map_add φ₀ a b)
        map_smul' := fun ξ y ↦ by
          apply indI₂_ext R A ε
          · exact (smul_zero ξ.s₂).symm
          · let y' : F1Obj R A ε (ModZ₁ R A ε) := y
            change φ₀ (ξ.s₀ • y') =
              0 + mu2 R A ε (ModZ₂ R A ε) ξ.u₂ 0 + ξ.s₀ • φ₀ y'
            rw [map_zero, add_zero, zero_add, map_smul] }

def toPushout₁ : induced₁ R A ε ⟶ C₀ :=
  ModuleCat.ofHom
      { toFun := fun x ↦ (⟨indI₁X₁ R A ε x, 0, φ₀ (indI₁X₀ R A ε x)⟩ : ModC R A ε)
        map_add' := fun a b ↦ TriMod3.ext rfl (add_zero 0).symm (map_add φ₀ _ _)
        map_smul' := fun ξ x ↦ TriMod3.ext rfl (smul_zero ξ.s₂).symm (by
          change φ₀ (mu1 R A ε (ModZ₁ R A ε) ξ.u₁ (indI₁X₁ R A ε x) + 0 +
              ξ.s₀ • indI₁X₀ R A ε x) =
            mu1C R A ε ξ.u₁ (indI₁X₁ R A ε x) + mu2 R A ε (ModZ₂ R A ε) ξ.u₂ 0 +
              ξ.s₀ • φ₀ (indI₁X₀ R A ε x)
          rw [add_zero, map_zero, add_zero, map_add φ₀, map_smul φ₀]; rfl) }

def toPushout₂ : induced₂ R A ε ⟶ C₀ :=
  ModuleCat.ofHom
    { toFun := fun x ↦ ⟨0, indI₂X₂ R A ε x, indI₂X₀ R A ε x⟩
      map_add' := fun _ _ ↦ TriMod3.ext (add_zero 0).symm rfl rfl
      map_smul' := fun ξ x ↦ TriMod3.ext (smul_zero ξ.s₁).symm rfl (by
        change 0 + mu2 R A ε (ModZ₂ R A ε) ξ.u₂ (indI₂X₂ R A ε x) + ξ.s₀ • indI₂X₀ R A ε x =
          mu1C R A ε ξ.u₁ 0 + mu2 R A ε (ModZ₂ R A ε) ξ.u₂ (indI₂X₂ R A ε x) + ξ.s₀ • indI₂X₀ R A ε x
        rw [map_zero]) }

lemma wedgeSquare : CommSq (fromOverlap₁ R A ε) (fromOverlap₂ R A ε)
    (toPushout₁ R A ε) (toPushout₂ R A ε) := by
  constructor
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x ↦ TriMod3.ext rfl rfl rfl

/-- The sole short exact sequence needed to compute Ext from C. -/
lemma presentation_shortExact : (wedgeSquare R A ε).shortComplex.ShortExact := by
  apply PushoutExt.shortExact
  · intro a b hab
    exact congrArg (indI₁X₀ R A ε (N := modZ₁Cat R A ε)) hab
  · intro c
    let z : ModC R A ε := c
    refine ⟨indI₁Mk R A ε (N := modZ₁Cat R A ε) z.x₁ 0,
      indI₂Mk R A ε (N := modZ₂Cat R A ε) z.x₂ z.x₀, ?_⟩
    exact TriMod3.ext (add_zero z.x₁) (zero_add z.x₂) (by
      change φ₀ 0 + z.x₀ = z.x₀
      rw [map_zero, zero_add])
  · intro a b h
    have h₁ : indI₁X₁ R A ε a + 0 = 0 := congrArg TriMod3.x₁ h
    have h₂ : 0 + indI₂X₂ R A ε b = 0 := congrArg TriMod3.x₂ h
    have h₀ : φ₀ (indI₁X₀ R A ε a) + indI₂X₀ R A ε b = 0 := congrArg TriMod3.x₀ h
    rw [add_zero] at h₁
    rw [zero_add] at h₂
    exact ⟨indI₁X₀ R A ε a, indI₁_ext R A ε h₁.symm rfl,
      indI₂_ext R A ε (neg_zero.trans h₂.symm) (neg_eq_of_add_eq_zero_right h₀)⟩

end IntegralARC.Endomorphism.Wedge
