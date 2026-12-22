module

public import IntegralARC.Endomorphism.WedgeInduction
public import IntegralARC.Endomorphism.WedgeTensor

/-! # The module C and its three corners

The central component of C is F₂(Z₂). The first arrow uses the map
F₁(Z₁) → F₂(Z₂) induced by the identity of P and the inclusion M → I.
This choice realizes the pushout in `WedgePresentation`.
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

section NaturalIsos

variable [Module.Free R A] [Module.Finite R A]

/-- The gluing morphism `φ : F₁(Z₁) ⟶ F₂(Z₂)` corresponding to `1_P ⊠ j : P ⊠ M ⟶ P ⊠ I`. -/
def gluePhi :
    (functorF₁ R A ε).obj (modZ₁Cat R A ε) ⟶ (functorF₂ R A ε).obj (modZ₂Cat R A ε) :=
  let M : ModuleCat.{u} A := ModuleCat.of A (AugModR R A ε)
  let P : ModuleCat.{u} (WedgeAlg R A) := ModuleCat.of (WedgeAlg R A) (WedgeP R A ε)
  ((natIsoF₁ R A ε).hom.app M) ≫
    ((BoxMod.rightNatTrans (R := R) (S₁ := WedgeAlg R A) (S₂ := A) (augToCoind R A ε)).app P) ≫
    ((BoxMod.rightFunctor R (WedgeAlg R A) A (CoindRegular R A)).map (arm2ToP R A ε).inv) ≫
    ((natIsoF₂ R A ε).inv.app M)

/-- The left `AlgA₀`-linear action `μ₁_C : U₁ →ₗ[A₀] Z₁ →ₗ[R] F₂(Z₂)` given by `φ ∘ μ₁`. -/
def mu1C : BimodU₁ R A ε →ₗ[AlgA₀ R A] ModZ₁ R A ε →ₗ[R] F2Obj R A ε (ModZ₂ R A ε) :=
  let phiHom : F1Obj R A ε (ModZ₁ R A ε) →ₗ[AlgA₀ R A] F2Obj R A ε (ModZ₂ R A ε) :=
    (gluePhi R A ε).hom
  { toFun := fun u ↦ (phiHom.restrictScalars R).comp (mu1 R A ε (ModZ₁ R A ε) u)
    map_add' := fun u₁ u₂ ↦ by
      apply LinearMap.ext; intro z
      change phiHom (mu1 R A ε (ModZ₁ R A ε) (u₁ + u₂) z) =
        phiHom (mu1 R A ε (ModZ₁ R A ε) u₁ z) + phiHom (mu1 R A ε (ModZ₁ R A ε) u₂ z)
      rw [map_add, LinearMap.add_apply, map_add]
    map_smul' := fun a₀ u ↦ by
      apply LinearMap.ext; intro z
      change phiHom (mu1 R A ε (ModZ₁ R A ε) (a₀ • u) z) =
        a₀ • phiHom (mu1 R A ε (ModZ₁ R A ε) u z)
      rw [map_smul, LinearMap.smul_apply, map_smul] }

lemma mu1C_balanced (u : BimodU₁ R A ε) (a₁ : AlgA₁ R A ε) (z : ModZ₁ R A ε) :
    mu1C R A ε (op a₁ • u) z = mu1C R A ε u (a₁ • z) :=
  congrArg (gluePhi R A ε).hom (mu1_balanced R A ε (ModZ₁ R A ε) u a₁ z)

/-- Helper constructors/projections for `(indI₁ R A ε).obj N` hiding the internal `Module.compHom`. -/
def indI₁Mk {N : ModuleCat.{u} (AlgA₁ R A ε)} (x₁ : N) (x₀ : F1Obj R A ε N) :
    (indI₁ R A ε).obj N :=
  let : Module R N := Module.compHom N (algebraMap R (AlgA₁ R A ε))
  let : IsScalarTower R (AlgA₁ R A ε) N := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  (⟨x₁, PUnit.unit, x₀⟩ : TriMod3 R (AlgA₁ R A ε) (AlgA₂ R A) (AlgA₀ R A)
    (BimodU₁ R A ε) (BimodU₂ R A ε) N PUnit.{u + 1} (F1Obj R A ε N)
    (mu1 R A ε N) 0 (mu1_balanced R A ε N) (fun _ _ _ ↦ rfl))

def indI₁X₁ {N : ModuleCat.{u} (AlgA₁ R A ε)} (x : (indI₁ R A ε).obj N) : N :=
  let : Module R N := Module.compHom N (algebraMap R (AlgA₁ R A ε))
  let : IsScalarTower R (AlgA₁ R A ε) N := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let x' : TriMod3 R (AlgA₁ R A ε) (AlgA₂ R A) (AlgA₀ R A)
      (BimodU₁ R A ε) (BimodU₂ R A ε) N PUnit.{u + 1} (F1Obj R A ε N)
      (mu1 R A ε N) 0 (mu1_balanced R A ε N) (fun _ _ _ ↦ rfl) := x
  x'.x₁

def indI₁X₀ {N : ModuleCat.{u} (AlgA₁ R A ε)} (x : (indI₁ R A ε).obj N) : F1Obj R A ε N :=
  let : Module R N := Module.compHom N (algebraMap R (AlgA₁ R A ε))
  let : IsScalarTower R (AlgA₁ R A ε) N := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let x' : TriMod3 R (AlgA₁ R A ε) (AlgA₂ R A) (AlgA₀ R A)
      (BimodU₁ R A ε) (BimodU₂ R A ε) N PUnit.{u + 1} (F1Obj R A ε N)
      (mu1 R A ε N) 0 (mu1_balanced R A ε N) (fun _ _ _ ↦ rfl) := x
  x'.x₀

omit [Module.Free R A] [Module.Finite R A] in
lemma indI₁_ext {N : ModuleCat.{u} (AlgA₁ R A ε)} {x y : (indI₁ R A ε).obj N}
    (h₁ : indI₁X₁ R A ε x = indI₁X₁ R A ε y) (h₀ : indI₁X₀ R A ε x = indI₁X₀ R A ε y) : x = y := by
  let : Module R N := Module.compHom N (algebraMap R (AlgA₁ R A ε))
  let : IsScalarTower R (AlgA₁ R A ε) N := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  exact TriMod3.ext h₁ rfl h₀

/-- Helper constructors/projections for `(indI₂ R A ε).obj N` hiding the internal `Module.compHom`. -/
def indI₂Mk {N : ModuleCat.{u} (AlgA₂ R A)} (x₂ : N) (x₀ : F2Obj R A ε N) :
    (indI₂ R A ε).obj N :=
  let : Module R N := Module.compHom N (algebraMap R (AlgA₂ R A))
  let : IsScalarTower R (AlgA₂ R A) N := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  (⟨PUnit.unit, x₂, x₀⟩ : TriMod3 R (AlgA₁ R A ε) (AlgA₂ R A) (AlgA₀ R A)
    (BimodU₁ R A ε) (BimodU₂ R A ε) PUnit.{u + 1} N (F2Obj R A ε N)
    0 (mu2 R A ε N) (fun _ _ _ ↦ rfl) (mu2_balanced R A ε N))

def indI₂X₂ {N : ModuleCat.{u} (AlgA₂ R A)} (x : (indI₂ R A ε).obj N) : N :=
  let : Module R N := Module.compHom N (algebraMap R (AlgA₂ R A))
  let : IsScalarTower R (AlgA₂ R A) N := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let x' : TriMod3 R (AlgA₁ R A ε) (AlgA₂ R A) (AlgA₀ R A)
      (BimodU₁ R A ε) (BimodU₂ R A ε) PUnit.{u + 1} N (F2Obj R A ε N)
      0 (mu2 R A ε N) (fun _ _ _ ↦ rfl) (mu2_balanced R A ε N) := x
  x'.x₂

def indI₂X₀ {N : ModuleCat.{u} (AlgA₂ R A)} (x : (indI₂ R A ε).obj N) : F2Obj R A ε N :=
  let : Module R N := Module.compHom N (algebraMap R (AlgA₂ R A))
  let : IsScalarTower R (AlgA₂ R A) N := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let x' : TriMod3 R (AlgA₁ R A ε) (AlgA₂ R A) (AlgA₀ R A)
      (BimodU₁ R A ε) (BimodU₂ R A ε) PUnit.{u + 1} N (F2Obj R A ε N)
      0 (mu2 R A ε N) (fun _ _ _ ↦ rfl) (mu2_balanced R A ε N) := x
  x'.x₀

omit [Module.Free R A] [Module.Finite R A] in
lemma indI₂_ext {N : ModuleCat.{u} (AlgA₂ R A)} {x y : (indI₂ R A ε).obj N}
    (h₂ : indI₂X₂ R A ε x = indI₂X₂ R A ε y) (h₀ : indI₂X₀ R A ε x = indI₂X₀ R A ε y) : x = y := by
  let : Module R N := Module.compHom N (algebraMap R (AlgA₂ R A))
  let : IsScalarTower R (AlgA₂ R A) N := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  exact TriMod3.ext rfl h₂ h₀

/-- `ModZ₁` and `ModZ₂` are finite free over `R` (via `boxModCompHomEquiv`). -/
instance instModZ₁Free : Module.Free R (ModZ₁ R A ε) :=
  Module.Free.of_equiv ((boxModCompHomEquiv R A (AlgJ₁ R A ε)
    (AugModR R A ε) (ModL₁ R A ε)).restrictScalars R)

instance instModZ₁Finite : Module.Finite R (ModZ₁ R A ε) :=
  Module.Finite.equiv ((boxModCompHomEquiv R A (AlgJ₁ R A ε)
    (AugModR R A ε) (ModL₁ R A ε)).restrictScalars R)

instance instModZ₂Free : Module.Free R (ModZ₂ R A ε) :=
  Module.Free.of_equiv ((boxModCompHomEquiv R A (AlgJ₂ R A)
    (AugModR R A ε) (ModL₂ R A)).restrictScalars R)

instance instModZ₂Finite : Module.Finite R (ModZ₂ R A ε) :=
  Module.Finite.equiv ((boxModCompHomEquiv R A (AlgJ₂ R A)
    (AugModR R A ε) (ModL₂ R A)).restrictScalars R)

/-- The pushout `Ξ`-module `C = TriMod3 (Z₁, Z₂, F₂(Z₂))`. -/
abbrev ModC : Type u :=
  TriMod3 R (AlgA₁ R A ε) (AlgA₂ R A) (AlgA₀ R A) (BimodU₁ R A ε) (BimodU₂ R A ε)
    (ModZ₁ R A ε) (ModZ₂ R A ε) (F2Obj R A ε (ModZ₂ R A ε))
    (mu1C R A ε) (mu2 R A ε (ModZ₂ R A ε))
    (mu1C_balanced R A ε) (mu2_balanced R A ε (ModZ₂ R A ε))

/-- `F2Obj R A ε (ModZ₂ R A ε)` is finite free over `R` (via `natIsoF₂` and `boxModCompHomEquiv`). -/
def f2ModZ₂REquiv :
    F2Obj R A ε (ModZ₂ R A ε) ≃ₗ[R]
      BoxMod R (WedgeAlg R A) A (Arm2Obj R A ε (AugModR R A ε)) (CoindRegular R A) :=
  let iso : (functorF₂ R A ε).obj (modZ₂Cat R A ε) ≅
      ModuleCat.of (AlgA₀ R A) (BoxMod R (WedgeAlg R A) A (Arm2Obj R A ε (AugModR R A ε)) (CoindRegular R A)) :=
    (natIsoF₂ R A ε).app (ModuleCat.of A (AugModR R A ε)) ≪≫
      LinearEquiv.toModuleIso (boxModCompHomEquiv R (WedgeAlg R A) A
        (Arm2Obj R A ε (AugModR R A ε)) (CoindRegular R A)).symm
  let eA₀ : F2Obj R A ε (ModZ₂ R A ε) ≃ₗ[AlgA₀ R A]
      BoxMod R (WedgeAlg R A) A (Arm2Obj R A ε (AugModR R A ε)) (CoindRegular R A) :=
    { toFun := iso.hom.hom
      invFun := iso.inv.hom
      left_inv := fun x ↦ by
        change (iso.hom ≫ iso.inv).hom x = x
        rw [Iso.hom_inv_id]; rfl
      right_inv := fun y ↦ by
        change (iso.inv ≫ iso.hom).hom y = y
        rw [Iso.inv_hom_id]; rfl
      map_add' := map_add iso.hom.hom
      map_smul' := map_smul iso.hom.hom }
  eA₀.restrictScalars R

instance instF2Z₂Free : Module.Free R (F2Obj R A ε (ModZ₂ R A ε)) :=
  Module.Free.of_equiv (f2ModZ₂REquiv R A ε).symm

instance instF2Z₂Finite : Module.Finite R (F2Obj R A ε (ModZ₂ R A ε)) :=
  Module.Finite.equiv (f2ModZ₂REquiv R A ε).symm

/-- Corner evaluation isomorphisms `eval₁ C ≅ Z₁`, `eval₂ C ≅ Z₂`, `eval₀ C ≅ F₂(Z₂)`. -/
def eval₁CIso :
    (TriAlg3.eval₁ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
      (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε)).obj
      (ModuleCat.of (AlgΞ R A ε) (ModC R A ε)) ≅
    modZ₁Cat R A ε :=
  LinearEquiv.toModuleIso
    ({ toFun := fun x ↦ x.1.x₁
       invFun := fun z₁ ↦ ⟨⟨z₁, 0, 0⟩, TriMod3.ext (one_smul _ z₁) (zero_smul _ 0) (by
         change mu1C R A ε 0 z₁ + mu2 R A ε _ 0 0 + (0 : AlgA₀ R A) • 0 = 0
         simp only [map_zero, LinearMap.zero_apply, zero_smul, add_zero])⟩
       left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
         have h : x = (TriAlg3.e₁ : AlgΞ R A ε) • x := hx.symm
         change (⟨x.x₁, 0, 0⟩ : ModC R A ε) = x
         conv_rhs => rw [h]
         apply TriMod3.ext
         · exact (one_smul _ x.x₁).symm
         · exact (zero_smul _ x.x₂).symm
         · change (0 : F2Obj R A ε (ModZ₂ R A ε)) = mu1C R A ε 0 x.x₁ + mu2 R A ε _ 0 x.x₂ + (0 : AlgA₀ R A) • x.x₀
           simp only [map_zero, LinearMap.zero_apply, zero_smul, add_zero])
       right_inv := fun _ ↦ rfl
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : _ ≃ₗ[AlgA₁ R A ε] ModZ₁ R A ε)

def eval₂CIso :
    (TriAlg3.eval₂ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
      (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε)).obj
      (ModuleCat.of (AlgΞ R A ε) (ModC R A ε)) ≅
    modZ₂Cat R A ε :=
  LinearEquiv.toModuleIso
    ({ toFun := fun x ↦ x.1.x₂
       invFun := fun z₂ ↦ ⟨⟨0, z₂, 0⟩, TriMod3.ext (zero_smul _ 0) (one_smul _ z₂) (by
         change mu1C R A ε 0 0 + mu2 R A ε _ 0 z₂ + (0 : AlgA₀ R A) • 0 = 0
         simp only [map_zero, LinearMap.zero_apply, zero_smul, add_zero])⟩
       left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
         have h : x = (TriAlg3.e₂ : AlgΞ R A ε) • x := hx.symm
         change (⟨0, x.x₂, 0⟩ : ModC R A ε) = x
         conv_rhs => rw [h]
         apply TriMod3.ext
         · exact (zero_smul _ x.x₁).symm
         · exact (one_smul _ x.x₂).symm
         · change (0 : F2Obj R A ε (ModZ₂ R A ε)) = mu1C R A ε 0 x.x₁ + mu2 R A ε _ 0 x.x₂ + (0 : AlgA₀ R A) • x.x₀
           simp only [map_zero, LinearMap.zero_apply, zero_smul, add_zero])
       right_inv := fun _ ↦ rfl
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : _ ≃ₗ[AlgA₂ R A] ModZ₂ R A ε)

def eval₀CIso :
    (TriAlg3.eval₀ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
      (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε)).obj
      (ModuleCat.of (AlgΞ R A ε) (ModC R A ε)) ≅
    (functorF₂ R A ε).obj (modZ₂Cat R A ε) :=
  let e : idemSubgroup (TriAlg3.e₀ : AlgΞ R A ε) (ModC R A ε) ≃ₗ[AlgA₀ R A]
      F2Obj R A ε (ModZ₂ R A ε) :=
    { toFun := fun x ↦ x.1.x₀
      invFun := fun x₀ ↦ ⟨⟨0, 0, x₀⟩, TriMod3.ext (zero_smul _ 0) (zero_smul _ 0) (by
        change mu1C R A ε 0 0 + mu2 R A ε _ 0 0 + (1 : AlgA₀ R A) • x₀ = x₀
        simp only [map_zero, add_zero, zero_add, one_smul])⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        have h : x = (TriAlg3.e₀ : AlgΞ R A ε) • x := hx.symm
        change (⟨0, 0, x.x₀⟩ : ModC R A ε) = x
        conv_rhs => rw [h]
        apply TriMod3.ext
        · exact (zero_smul _ x.x₁).symm
        · exact (zero_smul _ x.x₂).symm
        · change x.x₀ = mu1C R A ε 0 x.x₁ + mu2 R A ε _ 0 x.x₂ + (1 : AlgA₀ R A) • x.x₀
          simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add, one_smul])
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a₀ x ↦ by
        change mu1C R A ε 0 x.1.x₁ + mu2 R A ε _ 0 x.1.x₂ + a₀ • x.1.x₀ = a₀ • x.1.x₀
        simp only [map_zero, LinearMap.zero_apply, zero_add] }
  LinearEquiv.toModuleIso e

/-- Natural isomorphism `indI₁ ⋙ TriAlg3.eval₀ ≅ functorF₁`. -/
def eval₀IndI₁NatIso :
    indI₁ R A ε ⋙
      TriAlg3.eval₀ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
        (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε) ≅
    functorF₁ R A ε :=
  NatIso.ofComponents
    (fun N ↦
      let : Module R N := Module.compHom N (algebraMap R (AlgA₁ R A ε))
      let : IsScalarTower R (AlgA₁ R A ε) N := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
      let e : idemSubgroup (TriAlg3.e₀ : AlgΞ R A ε) ((indI₁ R A ε).obj N) ≃ₗ[AlgA₀ R A]
          F1Obj R A ε N :=
        { toFun := fun x ↦ x.1.x₀
          invFun := fun y ↦ ⟨⟨0, PUnit.unit, y⟩, TriMod3.ext (zero_smul _ 0) rfl (by
            change mu1 R A ε N 0 0 + 0 + (1 : AlgA₀ R A) • y = y
            simp only [map_zero, add_zero, zero_add, one_smul])⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
            have h : x = (TriAlg3.e₀ : AlgΞ R A ε) • x := hx.symm
            change (⟨0, PUnit.unit, x.x₀⟩ : (indI₁ R A ε).obj N) = x
            conv_rhs => rw [h]
            apply TriMod3.ext
            · exact (zero_smul _ x.x₁).symm
            · rfl
            · change x.x₀ = mu1 R A ε N 0 x.x₁ + 0 + (1 : AlgA₀ R A) • x.x₀
              simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add, one_smul])
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun a₀ x ↦ by
            change mu1 R A ε N 0 x.1.x₁ + 0 + a₀ • x.1.x₀ = a₀ • x.1.x₀
            simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add] }
      LinearEquiv.toModuleIso e)
    (fun _ ↦ rfl)

/-- Natural isomorphism `indI₂ ⋙ TriAlg3.eval₀ ≅ functorF₂`. -/
def eval₀IndI₂NatIso :
    indI₂ R A ε ⋙
      TriAlg3.eval₀ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
        (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε) ≅
    functorF₂ R A ε :=
  NatIso.ofComponents
    (fun N ↦
      let : Module R N := Module.compHom N (algebraMap R (AlgA₂ R A))
      let : IsScalarTower R (AlgA₂ R A) N := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
      let e : idemSubgroup (TriAlg3.e₀ : AlgΞ R A ε) ((indI₂ R A ε).obj N) ≃ₗ[AlgA₀ R A]
          F2Obj R A ε N :=
        { toFun := fun x ↦ x.1.x₀
          invFun := fun y ↦ ⟨⟨PUnit.unit, 0, y⟩, TriMod3.ext rfl (zero_smul _ 0) (by
            change 0 + mu2 R A ε N 0 0 + (1 : AlgA₀ R A) • y = y
            simp only [map_zero, add_zero, zero_add, one_smul])⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
            have h : x = (TriAlg3.e₀ : AlgΞ R A ε) • x := hx.symm
            change (⟨PUnit.unit, 0, x.x₀⟩ : (indI₂ R A ε).obj N) = x
            conv_rhs => rw [h]
            apply TriMod3.ext
            · rfl
            · exact (zero_smul _ x.x₂).symm
            · change x.x₀ = 0 + mu2 R A ε N 0 x.x₂ + (1 : AlgA₀ R A) • x.x₀
              simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add, one_smul])
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun a₀ x ↦ by
            change 0 + mu2 R A ε N 0 x.1.x₂ + a₀ • x.1.x₀ = a₀ • x.1.x₀
            simp only [map_zero, LinearMap.zero_apply, zero_add] }
      LinearEquiv.toModuleIso e)
    (fun _ ↦ rfl)

end NaturalIsos

end Core

end IntegralARC.Endomorphism.Wedge
