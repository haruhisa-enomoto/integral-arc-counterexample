module

public import IntegralARC.Endomorphism.WedgeRestriction

/-! # Exact induction from the two outer corners

Induction from corner i places N at that corner and Fᵢ(N) at the centre.
A morphism from it is determined by the component on N. The adjunctions
with corner evaluation will compute both restrictions on Ext.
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

/-- Helper: `PUnit` as the zero `R`-module and `A₁, A₂, A₀`-module. -/
instance instPUnitModuleR : Module R PUnit.{u + 1} where
  smul _ _ := PUnit.unit
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

instance instPUnitModuleA₁ : Module (AlgA₁ R A ε) PUnit.{u + 1} where
  smul _ _ := PUnit.unit
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

instance instPUnitModuleA₂ : Module (AlgA₂ R A) PUnit.{u + 1} where
  smul _ _ := PUnit.unit
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

instance instPUnitModuleA₀ : Module (AlgA₀ R A) PUnit.{u + 1} where
  smul _ _ := PUnit.unit
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

instance instPUnitScalarTowerA₁ : IsScalarTower R (AlgA₁ R A ε) PUnit.{u + 1} := ⟨fun _ _ _ ↦ rfl⟩
instance instPUnitScalarTowerA₂ : IsScalarTower R (AlgA₂ R A) PUnit.{u + 1} := ⟨fun _ _ _ ↦ rfl⟩
instance instPUnitScalarTowerA₀ : IsScalarTower R (AlgA₀ R A) PUnit.{u + 1} := ⟨fun _ _ _ ↦ rfl⟩

/-- Exact induction functor `I₁ : Mod A₁ ⥤ Mod Ξ`. -/
def indI₁ : ModuleCat.{u} (AlgA₁ R A ε) ⥤ ModuleCat.{u} (AlgΞ R A ε) where
  obj N :=
    let : Module R N := Module.compHom N (algebraMap R (AlgA₁ R A ε))
    let : IsScalarTower R (AlgA₁ R A ε) N := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    ModuleCat.of (AlgΞ R A ε) (TriMod3 R (AlgA₁ R A ε) (AlgA₂ R A) (AlgA₀ R A)
      (BimodU₁ R A ε) (BimodU₂ R A ε) N PUnit.{u + 1} (F1Obj R A ε N)
      (mu1 R A ε N) 0 (mu1_balanced R A ε N) (fun _ _ _ ↦ rfl))
  map {N₁ N₂} f :=
    let : Module R N₁ := Module.compHom N₁ (algebraMap R (AlgA₁ R A ε))
    let : IsScalarTower R (AlgA₁ R A ε) N₁ := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    let : Module R N₂ := Module.compHom N₂ (algebraMap R (AlgA₁ R A ε))
    let : IsScalarTower R (AlgA₁ R A ε) N₂ := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    let mapF : F1Obj R A ε N₁ →ₗ[AlgA₀ R A] F1Obj R A ε N₂ := ((functorF₁ R A ε).map f).hom
    ModuleCat.ofHom
    { toFun := fun x ↦ ⟨f.hom x.x₁, PUnit.unit, mapF x.x₀⟩
      map_add' := fun x y ↦ TriMod3.ext (map_add f.hom _ _) rfl (map_add mapF _ _)
      map_smul' := fun ξ x ↦ by
        apply TriMod3.ext
        · exact map_smul f.hom ξ.s₁ x.x₁
        · rfl
        · have hmu : ∀ u : BimodU₁ R A ε,
              mapF (mu1 R A ε N₁ u x.x₁) = mu1 R A ε N₂ u (f.hom x.x₁) := by
            intro ⟨v⟩
            induction v using TensorProduct.inductionOn with
            | add v₁ v₂ h₁ h₂ =>
              have hv : (⟨v₁ + v₂⟩ : BimodU₁ R A ε) = ⟨v₁⟩ + ⟨v₂⟩ := rfl
              rw [hv, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, h₁, h₂]
            | tmul y b =>
              rw [mu1_tmul, mu1_tmul]
              exact F1Obj.ext (ArmObj.ext
                (CornerMod.ext (map_smul f.hom _ _))
                (CornerMod.ext (map_smul f.hom _ _))
                (CornerMod.ext (map_smul f.hom _ _)))
          change mapF (mu1 R A ε N₁ ξ.u₁ x.x₁ + 0 + ξ.s₀ • x.x₀) =
            mu1 R A ε N₂ ξ.u₁ (f.hom x.x₁) + 0 + ξ.s₀ • mapF x.x₀
          rw [add_zero, add_zero, map_add, hmu ξ.u₁, map_smul] }
  map_id _ := rfl
  map_comp _ _ := rfl

instance instIndI₁Additive : (indI₁ R A ε).Additive where
  map_add := fun {_ _ _ _} ↦ rfl

lemma indI₁_map_exact (K : ShortComplex (ModuleCat.{u} (AlgA₁ R A ε))) (hK : K.Exact) :
    (K.map (indI₁ R A ε)).Exact := by
  let : Module R K.X₁ := Module.compHom K.X₁ (algebraMap R (AlgA₁ R A ε))
  let : IsScalarTower R (AlgA₁ R A ε) K.X₁ := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let : Module R K.X₂ := Module.compHom K.X₂ (algebraMap R (AlgA₁ R A ε))
  let : IsScalarTower R (AlgA₁ R A ε) K.X₂ := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let : Module R K.X₃ := Module.compHom K.X₃ (algebraMap R (AlgA₁ R A ε))
  let : IsScalarTower R (AlgA₁ R A ε) K.X₃ := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have hF := functorF₁_map_exact R A ε K hK
  rw [ShortComplex.moduleCat_exact_iff] at hK hF ⊢
  intro y hy
  let y' : TriMod3 R (AlgA₁ R A ε) (AlgA₂ R A) (AlgA₀ R A) (BimodU₁ R A ε) (BimodU₂ R A ε)
      K.X₂ PUnit.{u + 1} (F1Obj R A ε K.X₂) (mu1 R A ε K.X₂) 0
      (mu1_balanced R A ε K.X₂) (fun _ _ _ ↦ rfl) := y
  obtain ⟨x₁, hx₁⟩ := hK y'.x₁ (congrArg TriMod3.x₁ hy)
  obtain ⟨x₀, hx₀⟩ := hF y'.x₀ (congrArg TriMod3.x₀ hy)
  exact ⟨⟨x₁, PUnit.unit, x₀⟩, TriMod3.ext hx₁ rfl hx₀⟩

instance instIndI₁PreservesFiniteLimits : Limits.PreservesFiniteLimits (indI₁ R A ε) := by
  have h := ((Functor.exact_tfae (indI₁ R A ε)).out 2 4).mp (indI₁_map_exact R A ε)
  exact h.1

instance instIndI₁PreservesFiniteColimits : Limits.PreservesFiniteColimits (indI₁ R A ε) := by
  have h := ((Functor.exact_tfae (indI₁ R A ε)).out 2 4).mp (indI₁_map_exact R A ε)
  exact h.2

/-- Exact induction functor `I₂ : Mod A₂ ⥤ Mod Ξ`. -/
def indI₂ : ModuleCat.{u} (AlgA₂ R A) ⥤ ModuleCat.{u} (AlgΞ R A ε) where
  obj N :=
    let : Module R N := Module.compHom N (algebraMap R (AlgA₂ R A))
    let : IsScalarTower R (AlgA₂ R A) N := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    ModuleCat.of (AlgΞ R A ε) (TriMod3 R (AlgA₁ R A ε) (AlgA₂ R A) (AlgA₀ R A)
      (BimodU₁ R A ε) (BimodU₂ R A ε) PUnit.{u + 1} N (F2Obj R A ε N)
      0 (mu2 R A ε N) (fun _ _ _ ↦ rfl) (mu2_balanced R A ε N))
  map {N₁ N₂} f :=
    let : Module R N₁ := Module.compHom N₁ (algebraMap R (AlgA₂ R A))
    let : IsScalarTower R (AlgA₂ R A) N₁ := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    let : Module R N₂ := Module.compHom N₂ (algebraMap R (AlgA₂ R A))
    let : IsScalarTower R (AlgA₂ R A) N₂ := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    let mapF : F2Obj R A ε N₁ →ₗ[AlgA₀ R A] F2Obj R A ε N₂ := ((functorF₂ R A ε).map f).hom
    ModuleCat.ofHom
    { toFun := fun x ↦ ⟨PUnit.unit, f.hom x.x₂, mapF x.x₀⟩
      map_add' := fun x y ↦ TriMod3.ext rfl (map_add f.hom _ _) (map_add mapF _ _)
      map_smul' := fun ξ x ↦ by
        apply TriMod3.ext
        · rfl
        · exact map_smul f.hom ξ.s₂ x.x₂
        · have hmu : ∀ u : BimodU₂ R A ε,
              mapF (mu2 R A ε N₁ u x.x₂) = mu2 R A ε N₂ u (f.hom x.x₂) := by
            intro ⟨v⟩
            induction v using TensorProduct.inductionOn with
            | add v₁ v₂ h₁ h₂ =>
              have hv : (⟨v₁ + v₂⟩ : BimodU₂ R A ε) = ⟨v₁⟩ + ⟨v₂⟩ := rfl
              rw [hv, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, h₁, h₂]
            | tmul y b =>
              rw [mu2_tmul, mu2_tmul]
              exact F2Obj.ext (ArmObj.ext
                (CornerMod.ext (map_smul f.hom _ _))
                (CornerMod.ext (map_smul f.hom _ _))
                (CornerMod.ext (map_smul f.hom _ _)))
          change mapF (0 + mu2 R A ε N₁ ξ.u₂ x.x₂ + ξ.s₀ • x.x₀) =
            0 + mu2 R A ε N₂ ξ.u₂ (f.hom x.x₂) + ξ.s₀ • mapF x.x₀
          rw [zero_add, zero_add, map_add, hmu ξ.u₂, map_smul] }
  map_id _ := rfl
  map_comp _ _ := rfl

instance instIndI₂Additive : (indI₂ R A ε).Additive where
  map_add := fun {_ _ _ _} ↦ rfl

lemma indI₂_map_exact (K : ShortComplex (ModuleCat.{u} (AlgA₂ R A))) (hK : K.Exact) :
    (K.map (indI₂ R A ε)).Exact := by
  let : Module R K.X₁ := Module.compHom K.X₁ (algebraMap R (AlgA₂ R A))
  let : IsScalarTower R (AlgA₂ R A) K.X₁ := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let : Module R K.X₂ := Module.compHom K.X₂ (algebraMap R (AlgA₂ R A))
  let : IsScalarTower R (AlgA₂ R A) K.X₂ := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let : Module R K.X₃ := Module.compHom K.X₃ (algebraMap R (AlgA₂ R A))
  let : IsScalarTower R (AlgA₂ R A) K.X₃ := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have hF := functorF₂_map_exact R A ε K hK
  rw [ShortComplex.moduleCat_exact_iff] at hK hF ⊢
  intro y hy
  let y' : TriMod3 R (AlgA₁ R A ε) (AlgA₂ R A) (AlgA₀ R A) (BimodU₁ R A ε) (BimodU₂ R A ε)
      PUnit.{u + 1} K.X₂ (F2Obj R A ε K.X₂) 0 (mu2 R A ε K.X₂)
      (fun _ _ _ ↦ rfl) (mu2_balanced R A ε K.X₂) := y
  obtain ⟨x₂, hx₂⟩ := hK y'.x₂ (congrArg TriMod3.x₂ hy)
  obtain ⟨x₀, hx₀⟩ := hF y'.x₀ (congrArg TriMod3.x₀ hy)
  exact ⟨⟨PUnit.unit, x₂, x₀⟩, TriMod3.ext rfl hx₂ hx₀⟩

instance instIndI₂PreservesFiniteLimits : Limits.PreservesFiniteLimits (indI₂ R A ε) := by
  have h := ((Functor.exact_tfae (indI₂ R A ε)).out 2 4).mp (indI₂_map_exact R A ε)
  exact h.1

instance instIndI₂PreservesFiniteColimits : Limits.PreservesFiniteColimits (indI₂ R A ε) := by
  have h := ((Functor.exact_tfae (indI₂ R A ε)).out 2 4).mp (indI₂_map_exact R A ε)
  exact h.2

/-- Three basis elements of `U₁` as right `A₁`-generators: `(1,0,0)⊗1`, `(0,1,0)⊗1`, `(0,0,1)⊗1`. -/
def u1Gen1 : BimodU₁ R A ε := ⟨⟨1, 0, 0⟩ ⊗ₜ[R] 1⟩
def u1Gen2 : BimodU₁ R A ε := ⟨⟨0, 1, 0⟩ ⊗ₜ[R] 1⟩
def u1Gen0 : BimodU₁ R A ε := ⟨⟨0, 0, 1⟩ ⊗ₜ[R] 1⟩

lemma bimodU₁_decomp (x : Arm1Obj R A ε A) (b : A) :
    (⟨x ⊗ₜ[R] b⟩ : BimodU₁ R A ε) =
      op (x.x₁ ⊗ₜ[R] (auxCorner1 b : AlgJ₁ R A ε)) • u1Gen1 R A ε +
      op (x.x₂ ⊗ₜ[R] (auxCorner1 b : AlgJ₁ R A ε)) • u1Gen2 R A ε +
      op (x.x₀ ⊗ₜ[R] (auxCorner1 b : AlgJ₁ R A ε)) • u1Gen0 R A ε := by
  rw [u1Gen1, u1Gen2, u1Gen0, bimodU₁_right_tmul, bimodU₁_right_tmul, bimodU₁_right_tmul]
  apply BoxMod.ext
  change x ⊗ₜ[R] b = (⟨1 * x.x₁, 0 * x.x₁, 0 * x.x₁⟩ : Arm1Obj R A ε A) ⊗ₜ[R] (1 * b) +
    (⟨0 * x.x₂, 1 * x.x₂, 0 * x.x₂⟩ : Arm1Obj R A ε A) ⊗ₜ[R] (1 * b) +
    (⟨0 * x.x₀, 0 * x.x₀, 1 * x.x₀⟩ : Arm1Obj R A ε A) ⊗ₜ[R] (1 * b)
  simp only [one_mul, zero_mul, ← TensorProduct.add_tmul]
  congr 1; apply ArmObj.ext <;> simp

/-- Three basis elements of `U₂` as right `A₂`-generators. -/
def u2Gen1 : BimodU₂ R A ε := ⟨⟨1, 0, 0⟩ ⊗ₜ[R] 1⟩
def u2Gen2 : BimodU₂ R A ε := ⟨⟨0, 1, 0⟩ ⊗ₜ[R] 1⟩
def u2Gen0 : BimodU₂ R A ε := ⟨⟨0, 0, 1⟩ ⊗ₜ[R] 1⟩

lemma bimodU₂_decomp (x : Arm2Obj R A ε A) (b : A) :
    (⟨x ⊗ₜ[R] b⟩ : BimodU₂ R A ε) =
      op (x.x₁ ⊗ₜ[R] (auxCorner1 b : AlgJ₂ R A)) • u2Gen1 R A ε +
      op (x.x₂ ⊗ₜ[R] (auxCorner1 b : AlgJ₂ R A)) • u2Gen2 R A ε +
      op (x.x₀ ⊗ₜ[R] (auxCorner1 b : AlgJ₂ R A)) • u2Gen0 R A ε := by
  rw [u2Gen1, u2Gen2, u2Gen0, bimodU₂_right_tmul, bimodU₂_right_tmul, bimodU₂_right_tmul]
  apply BoxMod.ext
  change x ⊗ₜ[R] b = (⟨1 * x.x₁, 0 * x.x₁, 0 * x.x₁⟩ : Arm2Obj R A ε A) ⊗ₜ[R] (1 * b) +
    (⟨0 * x.x₂, 1 * x.x₂, 0 * x.x₂⟩ : Arm2Obj R A ε A) ⊗ₜ[R] (1 * b) +
    (⟨0 * x.x₀, 0 * x.x₀, 1 * x.x₀⟩ : Arm2Obj R A ε A) ⊗ₜ[R] (1 * b)
  simp only [one_mul, zero_mul, ← TensorProduct.add_tmul]
  congr 1; apply ArmObj.ext <;> simp

/-- Forward map of `adjIndI₁ : indI₁ ⊣ TriAlg3.eval₁`. -/
def adjIndI₁ToFun {N : ModuleCat.{u} (AlgA₁ R A ε)} {Y : ModuleCat.{u} (AlgΞ R A ε)}
    (f : (indI₁ R A ε).obj N ⟶ Y) :
    N ⟶ (TriAlg3.eval₁ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
      (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε)).obj Y :=
  let : Module R N := Module.compHom N (algebraMap R (AlgA₁ R A ε))
  let : IsScalarTower R (AlgA₁ R A ε) N := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let fHom : TriMod3 R (AlgA₁ R A ε) (AlgA₂ R A) (AlgA₀ R A)
      (BimodU₁ R A ε) (BimodU₂ R A ε) N PUnit.{u + 1} (F1Obj R A ε N)
      (mu1 R A ε N) 0 (mu1_balanced R A ε N) (fun _ _ _ ↦ rfl) →ₗ[AlgΞ R A ε] Y := f.hom
  ModuleCat.ofHom
    { toFun := fun n ↦ ⟨fHom ⟨n, PUnit.unit, 0⟩, by
        change (TriAlg3.e₁ : AlgΞ R A ε) • fHom ⟨n, PUnit.unit, 0⟩ = fHom ⟨n, PUnit.unit, 0⟩
        rw [← map_smul]; congr 1
        apply TriMod3.ext
        · exact one_smul _ n
        · rfl
        · change mu1 R A ε N 0 n + 0 + (0 : AlgA₀ R A) • (0 : F1Obj R A ε N) = 0
          rw [map_zero, LinearMap.zero_apply, zero_add, zero_smul, add_zero]⟩
      map_add' := fun n₁ n₂ ↦ Subtype.ext (by
        have h : (⟨n₁ + n₂, PUnit.unit, 0⟩ : TriMod3 R (AlgA₁ R A ε) (AlgA₂ R A) (AlgA₀ R A)
            (BimodU₁ R A ε) (BimodU₂ R A ε) N PUnit.{u + 1} (F1Obj R A ε N)
            (mu1 R A ε N) 0 (mu1_balanced R A ε N) (fun _ _ _ ↦ rfl)) =
            ⟨n₁, PUnit.unit, 0⟩ + ⟨n₂, PUnit.unit, 0⟩ :=
          TriMod3.ext rfl rfl (add_zero 0).symm
        change fHom ⟨n₁ + n₂, PUnit.unit, 0⟩ = fHom ⟨n₁, PUnit.unit, 0⟩ + fHom ⟨n₂, PUnit.unit, 0⟩
        rw [h, map_add])
      map_smul' := fun a₁ n ↦ Subtype.ext (by
        have h : (⟨a₁ • n, PUnit.unit, 0⟩ : TriMod3 R (AlgA₁ R A ε) (AlgA₂ R A) (AlgA₀ R A)
            (BimodU₁ R A ε) (BimodU₂ R A ε) N PUnit.{u + 1} (F1Obj R A ε N)
            (mu1 R A ε N) 0 (mu1_balanced R A ε N) (fun _ _ _ ↦ rfl)) =
            (⟨a₁, 0, 0, 0, 0⟩ : AlgΞ R A ε) • ⟨n, PUnit.unit, 0⟩ := by
          apply TriMod3.ext
          · rfl
          · rfl
          · change (0 : F1Obj R A ε N) = mu1 R A ε N 0 n + 0 + (0 : AlgA₀ R A) • 0
            rw [map_zero, LinearMap.zero_apply, zero_add, zero_smul, add_zero]
        change fHom ⟨a₁ • n, PUnit.unit, 0⟩ = (⟨a₁, 0, 0, 0, 0⟩ : AlgΞ R A ε) • fHom ⟨n, PUnit.unit, 0⟩
        rw [h, map_smul]) }

/-- Inverse map of `adjIndI₁ : indI₁ ⊣ TriAlg3.eval₁`. -/
def adjIndI₁InvFun {N : ModuleCat.{u} (AlgA₁ R A ε)} {Y : ModuleCat.{u} (AlgΞ R A ε)}
    (g : N ⟶ (TriAlg3.eval₁ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
      (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε)).obj Y) :
    (indI₁ R A ε).obj N ⟶ Y :=
  let : Module R N := Module.compHom N (algebraMap R (AlgA₁ R A ε))
  let : IsScalarTower R (AlgA₁ R A ε) N := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let eU₁ : BimodU₁ R A ε → AlgΞ R A ε := fun u ↦ ⟨0, 0, 0, u, 0⟩
  let gFun : N → Y := fun n ↦ (g.hom n).1
  have hg_add : ∀ n₁ n₂ : N, gFun (n₁ + n₂) = gFun n₁ + gFun n₂ := fun n₁ n₂ ↦
    congrArg Subtype.val (map_add g.hom n₁ n₂)
  have hg_smul : ∀ (a₁ : AlgA₁ R A ε) (n : N),
      gFun (a₁ • n) = (⟨a₁, 0, 0, 0, 0⟩ : AlgΞ R A ε) • gFun n := fun a₁ n ↦
    congrArg Subtype.val (map_smul g.hom a₁ n)
  let evalF : F1Obj R A ε N → Y := fun y ↦
    eU₁ (u1Gen1 R A ε) • gFun y.val.x₁.val +
    eU₁ (u1Gen2 R A ε) • gFun y.val.x₂.val +
    eU₁ (u1Gen0 R A ε) • gFun y.val.x₀.val
  have hevalF_add : ∀ y₁ y₂ : F1Obj R A ε N, evalF (y₁ + y₂) = evalF y₁ + evalF y₂ := fun y₁ y₂ ↦ by
    change eU₁ (u1Gen1 R A ε) • gFun (y₁.val.x₁.val + y₂.val.x₁.val) +
      eU₁ (u1Gen2 R A ε) • gFun (y₁.val.x₂.val + y₂.val.x₂.val) +
      eU₁ (u1Gen0 R A ε) • gFun (y₁.val.x₀.val + y₂.val.x₀.val) = _
    simp only [hg_add, smul_add, evalF]; abel
  have hevalF_mu : ∀ (u : BimodU₁ R A ε) (n : N),
      evalF (mu1 R A ε N u n) = eU₁ u • gFun n := fun ⟨v⟩ n ↦ by
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ =>
      have hv : (⟨v₁ + v₂⟩ : BimodU₁ R A ε) = ⟨v₁⟩ + ⟨v₂⟩ := rfl
      have he : eU₁ (⟨v₁⟩ + ⟨v₂⟩) = eU₁ ⟨v₁⟩ + eU₁ ⟨v₂⟩ :=
        TriAlg3.ext (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm rfl (add_zero 0).symm
      rw [hv, map_add, LinearMap.add_apply, hevalF_add, he, add_smul, h₁, h₂]
    | tmul x b =>
      rw [mu1_tmul, bimodU₁_decomp R A ε x b]
      have hterm : ∀ (u₀ : BimodU₁ R A ε) (a : A),
          eU₁ u₀ • gFun ((a ⊗ₜ[R] (auxCorner1 b : AlgJ₁ R A ε)) • n) =
          eU₁ (op (a ⊗ₜ[R] auxCorner1 b) • u₀) • gFun n := fun u₀ a ↦ by
        rw [hg_smul, ← mul_smul]
        congr 1
        apply TriAlg3.ext <;> simp [eU₁]; rfl
      change eU₁ (u1Gen1 R A ε) • gFun ((x.x₁ ⊗ₜ[R] auxCorner1 b) • n) +
        eU₁ (u1Gen2 R A ε) • gFun ((x.x₂ ⊗ₜ[R] auxCorner1 b) • n) +
        eU₁ (u1Gen0 R A ε) • gFun ((x.x₀ ⊗ₜ[R] auxCorner1 b) • n) = _
      rw [hterm, hterm, hterm]
      have he : ∀ p q r : BimodU₁ R A ε, eU₁ (p + q + r) = eU₁ p + eU₁ q + eU₁ r := fun p q r ↦
        TriAlg3.ext (by simp [eU₁]) (by simp [eU₁]) (by simp [eU₁]) rfl (by simp [eU₁])
      rw [he, add_smul, add_smul]
  have hevalF_smul : ∀ (a₀ : AlgA₀ R A) (y : F1Obj R A ε N),
      evalF (a₀ • y) = (⟨0, 0, a₀, 0, 0⟩ : AlgΞ R A ε) • evalF y := fun a₀ y ↦ by
    have hy : y = mu1 R A ε N (u1Gen1 R A ε) y.val.x₁.val +
        mu1 R A ε N (u1Gen2 R A ε) y.val.x₂.val +
        mu1 R A ε N (u1Gen0 R A ε) y.val.x₀.val := by
      rw [u1Gen1, u1Gen2, u1Gen0, mu1_tmul, mu1_tmul, mu1_tmul]
      apply F1Obj.ext; apply ArmObj.ext
      · change y.val.x₁ = CornerMod.projElem 1 1 y.val.x₁.val +
          CornerMod.projElem 0 1 y.val.x₂.val + CornerMod.projElem 0 1 y.val.x₀.val
        rw [CornerMod.projElem_one_one]
        apply CornerMod.ext
        change y.val.x₁.val = y.val.x₁.val + ((0 : A) ⊗ₜ[R] auxCorner1 1) • y.val.x₂.val +
          ((0 : A) ⊗ₜ[R] auxCorner1 1) • y.val.x₀.val
        simp [TensorProduct.zero_tmul]
      · change y.val.x₂ = CornerMod.projElem 0 1 y.val.x₁.val +
          CornerMod.projElem 1 1 y.val.x₂.val + CornerMod.projElem 0 1 y.val.x₀.val
        rw [CornerMod.projElem_one_one]
        apply CornerMod.ext
        change y.val.x₂.val = ((0 : A) ⊗ₜ[R] auxCorner1 1) • y.val.x₁.val + y.val.x₂.val +
          ((0 : A) ⊗ₜ[R] auxCorner1 1) • y.val.x₀.val
        simp [TensorProduct.zero_tmul]
      · change y.val.x₀ = CornerMod.projElem 0 1 y.val.x₁.val +
          CornerMod.projElem 0 1 y.val.x₂.val + CornerMod.projElem 1 1 y.val.x₀.val
        rw [CornerMod.projElem_one_one]
        apply CornerMod.ext
        change y.val.x₀.val = ((0 : A) ⊗ₜ[R] auxCorner1 1) • y.val.x₁.val +
          ((0 : A) ⊗ₜ[R] auxCorner1 1) • y.val.x₂.val + y.val.x₀.val
        simp [TensorProduct.zero_tmul]
    have hsm : ∀ (u : BimodU₁ R A ε) (m : N),
        a₀ • mu1 R A ε N u m = mu1 R A ε N (a₀ • u) m := fun u m ↦
      (congrArg (fun l ↦ l m) (map_smul (mu1 R A ε N) a₀ u)).symm
    conv_lhs => rw [hy]
    rw [smul_add, smul_add, hsm, hsm, hsm,
      hevalF_add, hevalF_add, hevalF_mu, hevalF_mu, hevalF_mu]
    have hmul : ∀ u : BimodU₁ R A ε,
        eU₁ (a₀ • u) = (⟨0, 0, a₀, 0, 0⟩ : AlgΞ R A ε) * eU₁ u := fun u ↦
      TriAlg3.ext (by simp [eU₁]) (by simp [eU₁]) (by simp [eU₁]) (by simp [eU₁]) (by simp [eU₁])
    rw [hmul, hmul, hmul, mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add]
  ModuleCat.ofHom
    { toFun := fun x ↦ gFun x.x₁ + evalF x.x₀
      map_add' := fun x y ↦ by
        change gFun (x.x₁ + y.x₁) + evalF (x.x₀ + y.x₀) = _
        rw [hg_add, hevalF_add]; abel
      map_smul' := fun ξ x ↦ by
        change gFun (ξ.s₁ • x.x₁) + evalF (mu1 R A ε N ξ.u₁ x.x₁ + 0 + ξ.s₀ • x.x₀) =
          ξ • (gFun x.x₁ + evalF x.x₀)
        rw [add_zero, hevalF_add, hg_smul, hevalF_mu, hevalF_smul]
        have hξ1 : ξ • gFun x.x₁ =
            (⟨ξ.s₁, 0, 0, 0, 0⟩ : AlgΞ R A ε) • gFun x.x₁ + eU₁ ξ.u₁ • gFun x.x₁ := by
          have he₁ : (TriAlg3.e₁ : AlgΞ R A ε) • gFun x.x₁ = gFun x.x₁ := (g.hom x.x₁).2
          conv_lhs => rw [← he₁]
          rw [← mul_smul, ← add_smul]
          congr 1
          apply TriAlg3.ext <;> simp [TriAlg3.e₁, eU₁]
        have hξ0 : ξ • evalF x.x₀ = (⟨0, 0, ξ.s₀, 0, 0⟩ : AlgΞ R A ε) • evalF x.x₀ := by
          have he₀ : ∀ u : BimodU₁ R A ε,
              ξ * eU₁ u = (⟨0, 0, ξ.s₀, 0, 0⟩ : AlgΞ R A ε) * eU₁ u := fun u ↦
            TriAlg3.ext (by simp [eU₁]) (by simp [eU₁]) (by simp [eU₁])
              (by simp [eU₁]) (by simp [eU₁])
          simp only [evalF, smul_add, ← mul_smul, he₀]
        conv_rhs => rw [smul_add, hξ1, hξ0]
        abel }

/-- Left inverse for `adjIndI₁`. -/
lemma adjIndI₁_left_inv {N : ModuleCat.{u} (AlgA₁ R A ε)} {Y : ModuleCat.{u} (AlgΞ R A ε)}
    (f : (indI₁ R A ε).obj N ⟶ Y) :
    adjIndI₁InvFun R A ε (adjIndI₁ToFun R A ε f) = f := by
  let : Module R N := Module.compHom N (algebraMap R (AlgA₁ R A ε))
  let : IsScalarTower R (AlgA₁ R A ε) N := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let M₁ := TriMod3 R (AlgA₁ R A ε) (AlgA₂ R A) (AlgA₀ R A)
    (BimodU₁ R A ε) (BimodU₂ R A ε) N PUnit.{u + 1} (F1Obj R A ε N)
    (mu1 R A ε N) 0 (mu1_balanced R A ε N) (fun _ _ _ ↦ rfl)
  let fHom : M₁ →ₗ[AlgΞ R A ε] Y := f.hom
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  let x' : M₁ := x
  have hx : x' = (⟨x'.x₁, PUnit.unit, 0⟩ : M₁) +
      (⟨0, 0, 0, u1Gen1 R A ε, 0⟩ : AlgΞ R A ε) • (⟨x'.x₀.val.x₁.val, PUnit.unit, 0⟩ : M₁) +
      (⟨0, 0, 0, u1Gen2 R A ε, 0⟩ : AlgΞ R A ε) • (⟨x'.x₀.val.x₂.val, PUnit.unit, 0⟩ : M₁) +
      (⟨0, 0, 0, u1Gen0 R A ε, 0⟩ : AlgΞ R A ε) • (⟨x'.x₀.val.x₀.val, PUnit.unit, 0⟩ : M₁) := by
    apply TriMod3.ext
    · change x'.x₁ = x'.x₁ + (0 : AlgA₁ R A ε) • _ + (0 : AlgA₁ R A ε) • _ + (0 : AlgA₁ R A ε) • _
      simp
    · rfl
    · apply F1Obj.ext; apply ArmObj.ext
      · change x'.x₀.val.x₁ = 0 + (CornerMod.projElem 1 1 x'.x₀.val.x₁.val + 0 + 0) +
          (CornerMod.projElem 0 1 x'.x₀.val.x₂.val + 0 + 0) +
          (CornerMod.projElem 0 1 x'.x₀.val.x₀.val + 0 + 0)
        rw [CornerMod.projElem_one_one]
        apply CornerMod.ext
        change x'.x₀.val.x₁.val = 0 + (x'.x₀.val.x₁.val + 0 + 0) +
          (((0 : A) ⊗ₜ[R] auxCorner1 1) • x'.x₀.val.x₂.val + 0 + 0) +
          (((0 : A) ⊗ₜ[R] auxCorner1 1) • x'.x₀.val.x₀.val + 0 + 0)
        simp [TensorProduct.zero_tmul]
      · change x'.x₀.val.x₂ = 0 + (CornerMod.projElem 0 1 x'.x₀.val.x₁.val + 0 + 0) +
          (CornerMod.projElem 1 1 x'.x₀.val.x₂.val + 0 + 0) +
          (CornerMod.projElem 0 1 x'.x₀.val.x₀.val + 0 + 0)
        rw [CornerMod.projElem_one_one]
        apply CornerMod.ext
        change x'.x₀.val.x₂.val = 0 + (((0 : A) ⊗ₜ[R] auxCorner1 1) • x'.x₀.val.x₁.val + 0 + 0) +
          (x'.x₀.val.x₂.val + 0 + 0) +
          (((0 : A) ⊗ₜ[R] auxCorner1 1) • x'.x₀.val.x₀.val + 0 + 0)
        simp [TensorProduct.zero_tmul]
      · change x'.x₀.val.x₀ = 0 + (CornerMod.projElem 0 1 x'.x₀.val.x₁.val + 0 + 0) +
          (CornerMod.projElem 0 1 x'.x₀.val.x₂.val + 0 + 0) +
          (CornerMod.projElem 1 1 x'.x₀.val.x₀.val + 0 + 0)
        rw [CornerMod.projElem_one_one]
        apply CornerMod.ext
        change x'.x₀.val.x₀.val = 0 + (((0 : A) ⊗ₜ[R] auxCorner1 1) • x'.x₀.val.x₁.val + 0 + 0) +
          (((0 : A) ⊗ₜ[R] auxCorner1 1) • x'.x₀.val.x₂.val + 0 + 0) +
          (x'.x₀.val.x₀.val + 0 + 0)
        simp [TensorProduct.zero_tmul]
  have hfa : ∀ p q : M₁, fHom (p + q) = fHom p + fHom q := map_add fHom
  have hfs : ∀ (ξ : AlgΞ R A ε) (p : M₁), fHom (ξ • p) = ξ • fHom p := map_smul fHom
  change fHom ⟨x'.x₁, PUnit.unit, 0⟩ +
    (((⟨0, 0, 0, u1Gen1 R A ε, 0⟩ : AlgΞ R A ε) • fHom ⟨x'.x₀.val.x₁.val, PUnit.unit, 0⟩ +
      (⟨0, 0, 0, u1Gen2 R A ε, 0⟩ : AlgΞ R A ε) • fHom ⟨x'.x₀.val.x₂.val, PUnit.unit, 0⟩) +
      (⟨0, 0, 0, u1Gen0 R A ε, 0⟩ : AlgΞ R A ε) • fHom ⟨x'.x₀.val.x₀.val, PUnit.unit, 0⟩) = fHom x'
  conv_rhs => rw [hx]
  rw [hfa, hfa, hfa, hfs, hfs, hfs]
  abel

/-- Exact adjunction `indI₁ ⊣ TriAlg3.eval₁`. -/
def adjIndI₁ :
    indI₁ R A ε ⊣ TriAlg3.eval₁ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
      (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N Y ↦
        { toFun := adjIndI₁ToFun R A ε
          invFun := adjIndI₁InvFun R A ε
          left_inv := adjIndI₁_left_inv R A ε
          right_inv := fun g ↦ by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro n
            apply Subtype.ext
            change (g.hom n).1 +
              (((⟨0, 0, 0, u1Gen1 R A ε, 0⟩ : AlgΞ R A ε) • (g.hom 0).1 +
                (⟨0, 0, 0, u1Gen2 R A ε, 0⟩ : AlgΞ R A ε) • (g.hom 0).1) +
                (⟨0, 0, 0, u1Gen0 R A ε, 0⟩ : AlgΞ R A ε) • (g.hom 0).1) = (g.hom n).1
            have h0 : (g.hom 0).1 = 0 := congrArg Subtype.val (map_zero g.hom)
            rw [h0, smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero] }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- Forward map of `adjIndI₂ : indI₂ ⊣ TriAlg3.eval₂`. -/
def adjIndI₂ToFun {N : ModuleCat.{u} (AlgA₂ R A)} {Y : ModuleCat.{u} (AlgΞ R A ε)}
    (f : (indI₂ R A ε).obj N ⟶ Y) :
    N ⟶ (TriAlg3.eval₂ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
      (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε)).obj Y :=
  let : Module R N := Module.compHom N (algebraMap R (AlgA₂ R A))
  let : IsScalarTower R (AlgA₂ R A) N := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let fHom : TriMod3 R (AlgA₁ R A ε) (AlgA₂ R A) (AlgA₀ R A)
      (BimodU₁ R A ε) (BimodU₂ R A ε) PUnit.{u + 1} N (F2Obj R A ε N)
      0 (mu2 R A ε N) (fun _ _ _ ↦ rfl) (mu2_balanced R A ε N) →ₗ[AlgΞ R A ε] Y := f.hom
  ModuleCat.ofHom
    { toFun := fun n ↦ ⟨fHom ⟨PUnit.unit, n, 0⟩, by
        change (TriAlg3.e₂ : AlgΞ R A ε) • fHom ⟨PUnit.unit, n, 0⟩ = fHom ⟨PUnit.unit, n, 0⟩
        rw [← map_smul]; congr 1
        apply TriMod3.ext
        · rfl
        · exact one_smul _ n
        · change 0 + mu2 R A ε N 0 n + (0 : AlgA₀ R A) • (0 : F2Obj R A ε N) = 0
          rw [map_zero, LinearMap.zero_apply, add_zero, zero_smul, add_zero]⟩
      map_add' := fun n₁ n₂ ↦ Subtype.ext (by
        have h : (⟨PUnit.unit, n₁ + n₂, 0⟩ : TriMod3 R (AlgA₁ R A ε) (AlgA₂ R A) (AlgA₀ R A)
            (BimodU₁ R A ε) (BimodU₂ R A ε) PUnit.{u + 1} N (F2Obj R A ε N)
            0 (mu2 R A ε N) (fun _ _ _ ↦ rfl) (mu2_balanced R A ε N)) =
            ⟨PUnit.unit, n₁, 0⟩ + ⟨PUnit.unit, n₂, 0⟩ :=
          TriMod3.ext rfl rfl (add_zero 0).symm
        change fHom ⟨PUnit.unit, n₁ + n₂, 0⟩ = fHom ⟨PUnit.unit, n₁, 0⟩ + fHom ⟨PUnit.unit, n₂, 0⟩
        rw [h, map_add])
      map_smul' := fun a₂ n ↦ Subtype.ext (by
        have h : (⟨PUnit.unit, a₂ • n, 0⟩ : TriMod3 R (AlgA₁ R A ε) (AlgA₂ R A) (AlgA₀ R A)
            (BimodU₁ R A ε) (BimodU₂ R A ε) PUnit.{u + 1} N (F2Obj R A ε N)
            0 (mu2 R A ε N) (fun _ _ _ ↦ rfl) (mu2_balanced R A ε N)) =
            (⟨0, a₂, 0, 0, 0⟩ : AlgΞ R A ε) • ⟨PUnit.unit, n, 0⟩ := by
          apply TriMod3.ext
          · rfl
          · rfl
          · change (0 : F2Obj R A ε N) = 0 + mu2 R A ε N 0 n + (0 : AlgA₀ R A) • 0
            rw [map_zero, LinearMap.zero_apply, add_zero, zero_smul, add_zero]
        change fHom ⟨PUnit.unit, a₂ • n, 0⟩ = (⟨0, a₂, 0, 0, 0⟩ : AlgΞ R A ε) • fHom ⟨PUnit.unit, n, 0⟩
        rw [h, map_smul]) }

set_option maxHeartbeats 400000 in
/-- Inverse map of `adjIndI₂ : indI₂ ⊣ TriAlg3.eval₂`. -/
def adjIndI₂InvFun {N : ModuleCat.{u} (AlgA₂ R A)} {Y : ModuleCat.{u} (AlgΞ R A ε)}
    (g : N ⟶ (TriAlg3.eval₂ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
      (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε)).obj Y) :
    (indI₂ R A ε).obj N ⟶ Y :=
  let : Module R N := Module.compHom N (algebraMap R (AlgA₂ R A))
  let : IsScalarTower R (AlgA₂ R A) N := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let eU₂ : BimodU₂ R A ε → AlgΞ R A ε := fun u ↦ ⟨0, 0, 0, 0, u⟩
  let gFun : N → Y := fun n ↦ (g.hom n).1
  have hg_add : ∀ n₁ n₂ : N, gFun (n₁ + n₂) = gFun n₁ + gFun n₂ := fun n₁ n₂ ↦
    congrArg Subtype.val (map_add g.hom n₁ n₂)
  have hg_smul : ∀ (a₂ : AlgA₂ R A) (n : N),
      gFun (a₂ • n) = (⟨0, a₂, 0, 0, 0⟩ : AlgΞ R A ε) • gFun n := fun a₂ n ↦
    congrArg Subtype.val (map_smul g.hom a₂ n)
  let evalF : F2Obj R A ε N → Y := fun y ↦
    eU₂ (u2Gen1 R A ε) • gFun y.val.x₁.val +
    eU₂ (u2Gen2 R A ε) • gFun y.val.x₂.val +
    eU₂ (u2Gen0 R A ε) • gFun y.val.x₀.val
  have hevalF_add : ∀ y₁ y₂ : F2Obj R A ε N, evalF (y₁ + y₂) = evalF y₁ + evalF y₂ := fun y₁ y₂ ↦ by
    change eU₂ (u2Gen1 R A ε) • gFun (y₁.val.x₁.val + y₂.val.x₁.val) +
      eU₂ (u2Gen2 R A ε) • gFun (y₁.val.x₂.val + y₂.val.x₂.val) +
      eU₂ (u2Gen0 R A ε) • gFun (y₁.val.x₀.val + y₂.val.x₀.val) = _
    simp only [hg_add, smul_add, evalF]; abel
  have hevalF_mu : ∀ (u : BimodU₂ R A ε) (n : N),
      evalF (mu2 R A ε N u n) = eU₂ u • gFun n := fun ⟨v⟩ n ↦ by
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ =>
      have hv : (⟨v₁ + v₂⟩ : BimodU₂ R A ε) = ⟨v₁⟩ + ⟨v₂⟩ := rfl
      have he : eU₂ (⟨v₁⟩ + ⟨v₂⟩) = eU₂ ⟨v₁⟩ + eU₂ ⟨v₂⟩ :=
        TriAlg3.ext (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm rfl
      rw [hv, map_add, LinearMap.add_apply, hevalF_add, he, add_smul, h₁, h₂]
    | tmul x b =>
      rw [mu2_tmul, bimodU₂_decomp R A ε x b]
      have hterm : ∀ (u₀ : BimodU₂ R A ε) (a : A),
          eU₂ u₀ • gFun ((a ⊗ₜ[R] (auxCorner1 b : AlgJ₂ R A)) • n) =
          eU₂ (op (a ⊗ₜ[R] auxCorner1 b) • u₀) • gFun n := fun u₀ a ↦ by
        rw [hg_smul, ← mul_smul]
        congr 1
        apply TriAlg3.ext <;> simp [eU₂]; rfl
      change eU₂ (u2Gen1 R A ε) • gFun ((x.x₁ ⊗ₜ[R] auxCorner1 b) • n) +
        eU₂ (u2Gen2 R A ε) • gFun ((x.x₂ ⊗ₜ[R] auxCorner1 b) • n) +
        eU₂ (u2Gen0 R A ε) • gFun ((x.x₀ ⊗ₜ[R] auxCorner1 b) • n) = _
      rw [hterm, hterm, hterm]
      have he : ∀ p q r : BimodU₂ R A ε, eU₂ (p + q + r) = eU₂ p + eU₂ q + eU₂ r := fun p q r ↦
        TriAlg3.ext (by simp [eU₂]) (by simp [eU₂]) (by simp [eU₂]) (by simp [eU₂]) rfl
      rw [he, add_smul, add_smul]
  have hevalF_smul : ∀ (a₀ : AlgA₀ R A) (y : F2Obj R A ε N),
      evalF (a₀ • y) = (⟨0, 0, a₀, 0, 0⟩ : AlgΞ R A ε) • evalF y := fun a₀ y ↦ by
    have hy : y = mu2 R A ε N (u2Gen1 R A ε) y.val.x₁.val +
        mu2 R A ε N (u2Gen2 R A ε) y.val.x₂.val +
        mu2 R A ε N (u2Gen0 R A ε) y.val.x₀.val := by
      rw [u2Gen1, u2Gen2, u2Gen0, mu2_tmul, mu2_tmul, mu2_tmul]
      apply F2Obj.ext; apply ArmObj.ext
      · change y.val.x₁ = CornerMod.projElem 1 1 y.val.x₁.val +
          CornerMod.projElem 0 1 y.val.x₂.val + CornerMod.projElem 0 1 y.val.x₀.val
        rw [CornerMod.projElem_one_one]
        apply CornerMod.ext
        change y.val.x₁.val = y.val.x₁.val + ((0 : A) ⊗ₜ[R] auxCorner1 1) • y.val.x₂.val +
          ((0 : A) ⊗ₜ[R] auxCorner1 1) • y.val.x₀.val
        simp [TensorProduct.zero_tmul]
      · change y.val.x₂ = CornerMod.projElem 0 1 y.val.x₁.val +
          CornerMod.projElem 1 1 y.val.x₂.val + CornerMod.projElem 0 1 y.val.x₀.val
        rw [CornerMod.projElem_one_one]
        apply CornerMod.ext
        change y.val.x₂.val = ((0 : A) ⊗ₜ[R] auxCorner1 1) • y.val.x₁.val + y.val.x₂.val +
          ((0 : A) ⊗ₜ[R] auxCorner1 1) • y.val.x₀.val
        simp [TensorProduct.zero_tmul]
      · change y.val.x₀ = CornerMod.projElem 0 1 y.val.x₁.val +
          CornerMod.projElem 0 1 y.val.x₂.val + CornerMod.projElem 1 1 y.val.x₀.val
        rw [CornerMod.projElem_one_one]
        apply CornerMod.ext
        change y.val.x₀.val = ((0 : A) ⊗ₜ[R] auxCorner1 1) • y.val.x₁.val +
          ((0 : A) ⊗ₜ[R] auxCorner1 1) • y.val.x₂.val + y.val.x₀.val
        simp [TensorProduct.zero_tmul]
    have hsm : ∀ (u : BimodU₂ R A ε) (m : N),
        a₀ • mu2 R A ε N u m = mu2 R A ε N (a₀ • u) m := fun u m ↦
      (congrArg (fun l ↦ l m) (map_smul (mu2 R A ε N) a₀ u)).symm
    conv_lhs => rw [hy]
    rw [smul_add, smul_add, hsm, hsm, hsm,
      hevalF_add, hevalF_add, hevalF_mu, hevalF_mu, hevalF_mu]
    have hmul : ∀ u : BimodU₂ R A ε,
        eU₂ (a₀ • u) = (⟨0, 0, a₀, 0, 0⟩ : AlgΞ R A ε) * eU₂ u := fun u ↦
      TriAlg3.ext (by simp [eU₂]) (by simp [eU₂]) (by simp [eU₂]) (by simp [eU₂]) (by simp [eU₂])
    rw [hmul, hmul, hmul, mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add]
  ModuleCat.ofHom
    { toFun := fun x ↦ gFun x.x₂ + evalF x.x₀
      map_add' := fun x y ↦ by
        change gFun (x.x₂ + y.x₂) + evalF (x.x₀ + y.x₀) = _
        rw [hg_add, hevalF_add]; abel
      map_smul' := fun ξ x ↦ by
        change gFun (ξ.s₂ • x.x₂) + evalF (0 + mu2 R A ε N ξ.u₂ x.x₂ + ξ.s₀ • x.x₀) =
          ξ • (gFun x.x₂ + evalF x.x₀)
        rw [zero_add, hevalF_add, hg_smul, hevalF_mu, hevalF_smul]
        have hξ2 : ξ • gFun x.x₂ =
            (⟨0, ξ.s₂, 0, 0, 0⟩ : AlgΞ R A ε) • gFun x.x₂ + eU₂ ξ.u₂ • gFun x.x₂ := by
          have he₂ : (TriAlg3.e₂ : AlgΞ R A ε) • gFun x.x₂ = gFun x.x₂ := (g.hom x.x₂).2
          conv_lhs => rw [← he₂]
          rw [← mul_smul, ← add_smul]
          congr 1
          apply TriAlg3.ext <;> simp [TriAlg3.e₂, eU₂]
        have hξ0 : ξ • evalF x.x₀ = (⟨0, 0, ξ.s₀, 0, 0⟩ : AlgΞ R A ε) • evalF x.x₀ := by
          have he₀ : ∀ u : BimodU₂ R A ε,
              ξ * eU₂ u = (⟨0, 0, ξ.s₀, 0, 0⟩ : AlgΞ R A ε) * eU₂ u := fun u ↦
            TriAlg3.ext (by simp [eU₂]) (by simp [eU₂]) (by simp [eU₂])
              (by simp [eU₂]) (by simp [eU₂])
          simp only [evalF, smul_add, ← mul_smul, he₀]
        conv_rhs => rw [smul_add, hξ2, hξ0]
        abel }

/-- Left inverse for `adjIndI₂`. -/
lemma adjIndI₂_left_inv {N : ModuleCat.{u} (AlgA₂ R A)} {Y : ModuleCat.{u} (AlgΞ R A ε)}
    (f : (indI₂ R A ε).obj N ⟶ Y) :
    adjIndI₂InvFun R A ε (adjIndI₂ToFun R A ε f) = f := by
  let : Module R N := Module.compHom N (algebraMap R (AlgA₂ R A))
  let : IsScalarTower R (AlgA₂ R A) N := ⟨fun r a n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let M₂ := TriMod3 R (AlgA₁ R A ε) (AlgA₂ R A) (AlgA₀ R A)
    (BimodU₁ R A ε) (BimodU₂ R A ε) PUnit.{u + 1} N (F2Obj R A ε N)
    0 (mu2 R A ε N) (fun _ _ _ ↦ rfl) (mu2_balanced R A ε N)
  let fHom : M₂ →ₗ[AlgΞ R A ε] Y := f.hom
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  let x' : M₂ := x
  have hx : x' = (⟨PUnit.unit, x'.x₂, 0⟩ : M₂) +
      (⟨0, 0, 0, 0, u2Gen1 R A ε⟩ : AlgΞ R A ε) • (⟨PUnit.unit, x'.x₀.val.x₁.val, 0⟩ : M₂) +
      (⟨0, 0, 0, 0, u2Gen2 R A ε⟩ : AlgΞ R A ε) • (⟨PUnit.unit, x'.x₀.val.x₂.val, 0⟩ : M₂) +
      (⟨0, 0, 0, 0, u2Gen0 R A ε⟩ : AlgΞ R A ε) • (⟨PUnit.unit, x'.x₀.val.x₀.val, 0⟩ : M₂) := by
    apply TriMod3.ext
    · rfl
    · change x'.x₂ = x'.x₂ + (0 : AlgA₂ R A) • _ + (0 : AlgA₂ R A) • _ + (0 : AlgA₂ R A) • _
      simp
    · apply F2Obj.ext; apply ArmObj.ext
      · change x'.x₀.val.x₁ = 0 + (0 + CornerMod.projElem 1 1 x'.x₀.val.x₁.val + 0) +
          (0 + CornerMod.projElem 0 1 x'.x₀.val.x₂.val + 0) +
          (0 + CornerMod.projElem 0 1 x'.x₀.val.x₀.val + 0)
        rw [CornerMod.projElem_one_one]
        apply CornerMod.ext
        change x'.x₀.val.x₁.val = 0 + (0 + x'.x₀.val.x₁.val + 0) +
          (0 + ((0 : A) ⊗ₜ[R] auxCorner1 1) • x'.x₀.val.x₂.val + 0) +
          (0 + ((0 : A) ⊗ₜ[R] auxCorner1 1) • x'.x₀.val.x₀.val + 0)
        simp [TensorProduct.zero_tmul]
      · change x'.x₀.val.x₂ = 0 + (0 + CornerMod.projElem 0 1 x'.x₀.val.x₁.val + 0) +
          (0 + CornerMod.projElem 1 1 x'.x₀.val.x₂.val + 0) +
          (0 + CornerMod.projElem 0 1 x'.x₀.val.x₀.val + 0)
        rw [CornerMod.projElem_one_one]
        apply CornerMod.ext
        change x'.x₀.val.x₂.val = 0 + (0 + ((0 : A) ⊗ₜ[R] auxCorner1 1) • x'.x₀.val.x₁.val + 0) +
          (0 + x'.x₀.val.x₂.val + 0) +
          (0 + ((0 : A) ⊗ₜ[R] auxCorner1 1) • x'.x₀.val.x₀.val + 0)
        simp [TensorProduct.zero_tmul]
      · change x'.x₀.val.x₀ = 0 + (0 + CornerMod.projElem 0 1 x'.x₀.val.x₁.val + 0) +
          (0 + CornerMod.projElem 0 1 x'.x₀.val.x₂.val + 0) +
          (0 + CornerMod.projElem 1 1 x'.x₀.val.x₀.val + 0)
        rw [CornerMod.projElem_one_one]
        apply CornerMod.ext
        change x'.x₀.val.x₀.val = 0 + (0 + ((0 : A) ⊗ₜ[R] auxCorner1 1) • x'.x₀.val.x₁.val + 0) +
          (0 + ((0 : A) ⊗ₜ[R] auxCorner1 1) • x'.x₀.val.x₂.val + 0) +
          (0 + x'.x₀.val.x₀.val + 0)
        simp [TensorProduct.zero_tmul]
  have hfa : ∀ p q : M₂, fHom (p + q) = fHom p + fHom q := map_add fHom
  have hfs : ∀ (ξ : AlgΞ R A ε) (p : M₂), fHom (ξ • p) = ξ • fHom p := map_smul fHom
  change fHom ⟨PUnit.unit, x'.x₂, 0⟩ +
    (((⟨0, 0, 0, 0, u2Gen1 R A ε⟩ : AlgΞ R A ε) • fHom ⟨PUnit.unit, x'.x₀.val.x₁.val, 0⟩ +
      (⟨0, 0, 0, 0, u2Gen2 R A ε⟩ : AlgΞ R A ε) • fHom ⟨PUnit.unit, x'.x₀.val.x₂.val, 0⟩) +
      (⟨0, 0, 0, 0, u2Gen0 R A ε⟩ : AlgΞ R A ε) • fHom ⟨PUnit.unit, x'.x₀.val.x₀.val, 0⟩) = fHom x'
  conv_rhs => rw [hx]
  rw [hfa, hfa, hfa, hfs, hfs, hfs]
  abel

/-- Exact adjunction `indI₂ ⊣ TriAlg3.eval₂`. -/
def adjIndI₂ :
    indI₂ R A ε ⊣ TriAlg3.eval₂ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
      (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N Y ↦
        { toFun := adjIndI₂ToFun R A ε
          invFun := adjIndI₂InvFun R A ε
          left_inv := adjIndI₂_left_inv R A ε
          right_inv := fun g ↦ by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro n
            apply Subtype.ext
            change (g.hom n).1 +
              (((⟨0, 0, 0, 0, u2Gen1 R A ε⟩ : AlgΞ R A ε) • (g.hom 0).1 +
                (⟨0, 0, 0, 0, u2Gen2 R A ε⟩ : AlgΞ R A ε) • (g.hom 0).1) +
                (⟨0, 0, 0, 0, u2Gen0 R A ε⟩ : AlgΞ R A ε) • (g.hom 0).1) = (g.hom n).1
            have h0 : (g.hom 0).1 = 0 := congrArg Subtype.val (map_zero g.hom)
            rw [h0, smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero] }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

end Core

end IntegralARC.Endomorphism.Wedge
