module

public import IntegralARC.Applications.SymmetricAlgebra
public import IntegralARC.Endomorphism.Augmentation

/-! # Lifting lattices to the symmetric trivial extension

The lift sends a lattice `Z` to `Z ⊕ D Hom_Δ(Z, Δ)`. It sends finite free
modules to finite free modules of the same rank. For a lattice with zero
dual the lift is simply the module inflated along the projection.
-/

@[expose] public noncomputable section

namespace IntegralARC.Applications

open CategoryTheory CategoryTheory.Abelian IntegralARC.BaseChange IntegralARC.Endomorphism
open scoped TensorProduct

/-- The `SymTrivExt Δ`-module `TildeMod Δ Z = Z × Module.Dual ℤ (Z →ₗ[Δ] Δ)` associated to any
left `Δ`-module `Z`, with action `(a, f) • (z, ψ) = (a • z, φ ↦ ψ (φ · a) + f (φ z))`. -/
@[ext]
structure TildeMod (Δ : Type) [Ring Δ] (Z : Type) [AddCommGroup Z] [Module Δ Z] where
  z : Z
  ψ : Module.Dual ℤ (Z →ₗ[Δ] Δ)

namespace TildeMod

variable {Δ : Type} [Ring Δ] {Z Z₁ Z₂ : Type}
  [AddCommGroup Z] [Module Δ Z]
  [AddCommGroup Z₁] [Module Δ Z₁]
  [AddCommGroup Z₂] [Module Δ Z₂]

/-- Right `Δ`-action on `Z →ₗ[Δ] Δ`: `(φ · a)(z) = φ(z) * a`. -/
def dualRightAct (φ : Z →ₗ[Δ] Δ) (a : Δ) : Z →ₗ[Δ] Δ where
  toFun z := φ z * a
  map_add' x y := by rw [map_add, add_mul]
  map_smul' c x := by
    change φ (c • x) * a = c * (φ x * a)
    rw [map_smul, smul_eq_mul, mul_assoc]

@[simp] lemma dualRightAct_apply (φ : Z →ₗ[Δ] Δ) (a : Δ) (z : Z) :
    dualRightAct φ a z = φ z * a := rfl

instance instAddCommGroup : AddCommGroup (TildeMod Δ Z) :=
  Equiv.addCommGroup
    { toFun := fun x ↦ (x.z, x.ψ)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp] lemma zero_z : (0 : TildeMod Δ Z).z = 0 := rfl
@[simp] lemma zero_ψ : (0 : TildeMod Δ Z).ψ = 0 := rfl
@[simp] lemma add_z (x y : TildeMod Δ Z) : (x + y).z = x.z + y.z := rfl
@[simp] lemma add_ψ (x y : TildeMod Δ Z) : (x + y).ψ = x.ψ + y.ψ := rfl

def toProdEquiv : TildeMod Δ Z ≃ₗ[ℤ] Z × Module.Dual ℤ (Z →ₗ[Δ] Δ) where
  toFun x := (x.z, x.ψ)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFree [Module.Free ℤ Δ] [Module.Finite ℤ Δ] [Module.Free ℤ Z] [Module.Finite ℤ Z] :
    Module.Free ℤ (TildeMod Δ Z) := by
  have ⟨_, _⟩ := hom_finite_free_int (Γ := Δ) (M := Z) (N := Δ)
  exact Module.Free.of_equiv toProdEquiv.symm

instance instFinite [Module.Free ℤ Δ] [Module.Finite ℤ Δ] [Module.Free ℤ Z] [Module.Finite ℤ Z] :
    Module.Finite ℤ (TildeMod Δ Z) := by
  have ⟨_, _⟩ := hom_finite_free_int (Γ := Δ) (M := Z) (N := Δ)
  exact Module.Finite.equiv toProdEquiv.symm

instance instModuleSym : Module (SymTrivExt Δ) (TildeMod Δ Z) where
  smul s x :=
    ⟨s.a • x.z,
      { toFun := fun φ ↦ x.ψ (dualRightAct φ s.a) + s.f (φ x.z)
        map_add' := fun φ₁ φ₂ ↦ by
          have h1 : dualRightAct (φ₁ + φ₂) s.a = dualRightAct φ₁ s.a + dualRightAct φ₂ s.a := by
            ext z; exact add_mul _ _ _
          rw [h1, map_add, LinearMap.add_apply, map_add]; abel
        map_smul' := fun n φ ↦ by
          have h1 : dualRightAct (n • φ) s.a = n • dualRightAct φ s.a := by
            ext z; change (n • φ z) * s.a = n • (φ z * s.a); rw [smul_mul_assoc]
          rw [h1, map_zsmul, LinearMap.smul_apply, map_zsmul, smul_add]; rfl }⟩
  one_smul x := by
    apply TildeMod.ext
    · exact one_smul Δ x.z
    · ext φ
      change x.ψ (dualRightAct φ 1) + (0 : Module.Dual ℤ Δ) (φ x.z) = x.ψ φ
      have h1 : dualRightAct φ 1 = φ := by ext z; exact mul_one _
      rw [h1, LinearMap.zero_apply, add_zero]
  mul_smul s₁ s₂ x := by
    apply TildeMod.ext
    · exact mul_smul s₁.a s₂.a x.z
    · ext φ
      change x.ψ (dualRightAct φ (s₁.a * s₂.a)) +
          (s₂.f (φ x.z * s₁.a) + s₁.f (s₂.a * φ x.z)) =
        (x.ψ (dualRightAct (dualRightAct φ s₁.a) s₂.a) + s₂.f (dualRightAct φ s₁.a x.z)) +
          s₁.f (φ (s₂.a • x.z))
      have h1 : dualRightAct φ (s₁.a * s₂.a) = dualRightAct (dualRightAct φ s₁.a) s₂.a := by
        ext z; exact (mul_assoc _ _ _).symm
      rw [h1, dualRightAct_apply, map_smul, smul_eq_mul, add_assoc]
  smul_zero s := by
    apply TildeMod.ext
    · exact smul_zero s.a
    · ext φ
      change (0 : Module.Dual ℤ (Z →ₗ[Δ] Δ)) _ + s.f (φ 0) = 0
      rw [LinearMap.zero_apply, map_zero, map_zero, add_zero]
  smul_add s x y := by
    apply TildeMod.ext
    · exact smul_add s.a x.z y.z
    · ext φ
      change (x.ψ + y.ψ) (dualRightAct φ s.a) + s.f (φ (x.z + y.z)) =
        (x.ψ (dualRightAct φ s.a) + s.f (φ x.z)) + (y.ψ (dualRightAct φ s.a) + s.f (φ y.z))
      rw [LinearMap.add_apply, map_add, map_add]; abel
  add_smul s₁ s₂ x := by
    apply TildeMod.ext
    · exact add_smul s₁.a s₂.a x.z
    · ext φ
      change x.ψ (dualRightAct φ (s₁.a + s₂.a)) + (s₁.f + s₂.f) (φ x.z) =
        (x.ψ (dualRightAct φ s₁.a) + s₁.f (φ x.z)) + (x.ψ (dualRightAct φ s₂.a) + s₂.f (φ x.z))
      have h1 : dualRightAct φ (s₁.a + s₂.a) = dualRightAct φ s₁.a + dualRightAct φ s₂.a := by
        ext z; exact mul_add _ _ _
      rw [h1, map_add, LinearMap.add_apply]; abel
  zero_smul x := by
    apply TildeMod.ext
    · exact zero_smul Δ x.z
    · ext φ
      change x.ψ (dualRightAct φ 0) + (0 : Module.Dual ℤ Δ) (φ x.z) = 0
      have h1 : dualRightAct φ 0 = 0 := by ext z; exact mul_zero _
      rw [h1, map_zero, LinearMap.zero_apply, add_zero]

/-- Functorial action of `u : Z₁ →ₗ[Δ] Z₂` on `TildeMod`. -/
def map (u : Z₁ →ₗ[Δ] Z₂) : TildeMod Δ Z₁ →ₗ[SymTrivExt Δ] TildeMod Δ Z₂ where
  toFun x :=
    ⟨u x.z,
      { toFun := fun φ ↦ x.ψ (φ.comp u)
        map_add' := fun φ₁ φ₂ ↦ by rw [LinearMap.add_comp, map_add]
        map_smul' := fun n φ ↦ by rw [LinearMap.smul_comp, map_zsmul]; rfl }⟩
  map_add' _ _ := TildeMod.ext (map_add u _ _) (LinearMap.ext fun _ ↦ rfl)
  map_smul' s x :=
    TildeMod.ext (map_smul u s.a x.z) (LinearMap.ext fun _ ↦ rfl)

@[simp] lemma map_z (u : Z₁ →ₗ[Δ] Z₂) (x : TildeMod Δ Z₁) : (map u x).z = u x.z := rfl
@[simp] lemma map_ψ (u : Z₁ →ₗ[Δ] Z₂) (x : TildeMod Δ Z₁) (φ : Z₂ →ₗ[Δ] Δ) :
    (map u x).ψ φ = x.ψ (φ.comp u) := rfl

/-- For `Fin r → Δ`, `TildeMod Δ (Fin r → Δ) ≃ₗ[SymTrivExt Δ] (Fin r → SymTrivExt Δ)`. -/
def freeEquiv (r : ℕ) :
    TildeMod Δ (Fin r → Δ) ≃ₗ[SymTrivExt Δ] (Fin r → SymTrivExt Δ) := by
  let e_i (i : Fin r) : Fin r → Δ := fun j ↦ if j = i then 1 else 0
  let evalAt (i : Fin r) : (Fin r → Δ) →ₗ[Δ] Δ :=
    { toFun := fun v ↦ v i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let toDual (i : Fin r) (a : Δ) : (Fin r → Δ) →ₗ[Δ] Δ :=
    dualRightAct (evalAt i) a
  refine
    { toFun := fun x i ↦
        ⟨x.z i,
          { toFun := fun a ↦ x.ψ (toDual i a)
            map_add' := fun a₁ a₂ ↦ by
              have h : toDual i (a₁ + a₂) = toDual i a₁ + toDual i a₂ :=
                LinearMap.ext fun v ↦ mul_add _ _ _
              rw [h, map_add]
            map_smul' := fun n a ↦ by
              have h : toDual i (n • a) = n • toDual i a :=
                LinearMap.ext fun v ↦ by change v i * (n • a) = n • (v i * a); rw [mul_smul_comm]
              rw [h, map_zsmul]; rfl }⟩
      invFun := fun v ↦
        ⟨fun i ↦ (v i).a,
          { toFun := fun φ ↦ ∑ i : Fin r, (v i).f (φ (e_i i))
            map_add' := fun φ₁ φ₂ ↦ by
              simp only [LinearMap.add_apply, map_add, Finset.sum_add_distrib]
            map_smul' := fun n φ ↦ by
              simp only [LinearMap.smul_apply, map_zsmul, Finset.smul_sum]; rfl }⟩
      left_inv := fun x ↦ by
        apply TildeMod.ext
        · rfl
        · apply LinearMap.ext; intro φ
          change ∑ i : Fin r, x.ψ (toDual i (φ (e_i i))) = x.ψ φ
          rw [← map_sum]
          congr 1
          apply LinearMap.ext; intro v
          rw [LinearMap.sum_apply]
          change ∑ i : Fin r, v i * φ (e_i i) = φ v
          have hv : v = ∑ i : Fin r, v i • e_i i := by
            ext j
            simp [e_i, Finset.sum_apply, Pi.smul_apply]
          conv_rhs => rw [hv]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul]
      right_inv := fun v ↦ by
        funext i
        apply SymTrivExt.ext
        · rfl
        · apply LinearMap.ext; intro a
          change ∑ j : Fin r, (v j).f (e_i j i * a) = (v i).f a
          rw [Finset.sum_eq_single i]
          · simp [e_i]
          · intro j _ hji
            have : e_i j i = 0 := by simp [e_i, Ne.symm hji]
            rw [this, zero_mul, map_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun s x ↦ by
        funext i
        apply SymTrivExt.ext
        · rfl
        · apply LinearMap.ext; intro a
          change x.ψ (dualRightAct (toDual i a) s.a) + s.f (toDual i a x.z) =
            x.ψ (toDual i (a * s.a)) + s.f (x.z i * a)
          have h : dualRightAct (toDual i a) s.a = toDual i (a * s.a) :=
            LinearMap.ext fun v ↦ mul_assoc (v i) a s.a
          rw [h]; rfl }

/-- When `Z →ₗ[Δ] Δ` is subsingleton, `TildeMod Δ Z ≃ₗ[SymTrivExt Δ] Z` (inflated via `proj`). -/
def equivOfDualSubsingleton (hsub : Subsingleton (Z →ₗ[Δ] Δ)) :
    letI : Module (SymTrivExt Δ) Z := Module.compHom Z SymTrivExt.proj
    TildeMod Δ Z ≃ₗ[SymTrivExt Δ] Z :=
  letI : Module (SymTrivExt Δ) Z := Module.compHom Z SymTrivExt.proj
  { toFun := fun x ↦ x.z
    invFun := fun z ↦ ⟨z, 0⟩
    left_inv := fun x ↦ TildeMod.ext rfl (LinearMap.ext fun φ ↦ by
      rw [hsub.elim φ 0]; exact (map_zero x.ψ).symm)
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

end TildeMod

end IntegralARC.Applications
