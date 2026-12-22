module

public import IntegralARC.Endomorphism.StableCharacter
public import IntegralARC.Endomorphism.AugmentationDescent

/-! # The scalar corner of an endomorphism ring

Suppose `Hom_A(M,A) = 0` and the endomorphisms of `M` are precisely the
integer scalars. Every endomorphism of `A ⊕ M` preserves `M`. Restriction to
this summand gives a character on the opposite endomorphism ring, split
on the right by projection onto `M`.

If `M` is self-orthogonal and of infinite grade, the corner adjunction
gives infinite grade for the new augmentation. The right splitting gives
injectivity over every field, hence self-orthogonality over the integers.
-/

@[expose] public noncomputable section

namespace IntegralARC.Endomorphism

open CategoryTheory CategoryTheory.Abelian MulOpposite

universe u

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M]

local notation "B" => EndOp A M
local notation "X" => ModuleCat.of A M

/-- Restriction to the scalar summand, split on the right by its projection. -/
theorem exists_scalar_corner
    (h₀ : Subsingleton (Ext X (ModuleCat.of A A) 0))
    (hEnd : Function.Bijective (fun z : ℤ ↦ z • (LinearMap.id : Module.End A M))) :
    ∃ ε : B →+* ℤ, ε (EndOp.idemE A M) = 0 ∧
      ∃ q : B, ε q = 1 ∧ ∀ b : B, q * b = ε b • q := by
  let scalar := Equiv.ofBijective _ hEnd
  let χ (b : B) := scalar.symm (cornerMM A M b)
  have restrict (b : B) (x : M) : b.val.unop (0, x) = (0, χ b • x) := by
    let g := (LinearMap.fst A A M).comp (b.val.unop.comp (LinearMap.inr A A M))
    have hg := hom_eq_zero_of_ext_zero_subsingleton h₀ (ModuleCat.ofHom g)
    exact Prod.ext (congrArg (fun f ↦ f.hom x) hg)
      (LinearMap.congr_fun (scalar.apply_symm_apply (cornerMM A M b)).symm x)
  have unique (b : B) (z : ℤ) (h : ∀ x : M, b.val.unop (0, x) = (0, z • x)) : χ b = z := by
    apply hEnd.1
    exact LinearMap.ext fun x ↦ congrArg Prod.snd ((restrict b x).symm.trans (h x))
  let ε : B →+* ℤ :=
    { toFun := χ
      map_zero' := unique 0 0 fun x ↦ Prod.ext rfl (zero_smul ℤ x).symm
      map_one' := unique 1 1 fun x ↦ Prod.ext rfl (one_smul ℤ x).symm
      map_add' := fun b c ↦ unique (b + c) (χ b + χ c) fun x ↦ by
        change b.val.unop (0, x) + c.val.unop (0, x) = _
        rw [restrict, restrict, add_smul]
        exact Prod.ext (zero_add _) rfl
      map_mul' := fun b c ↦ unique (b * c) (χ b * χ c) fun x ↦ by
        change c.val.unop (b.val.unop (0, x)) = _
        rw [restrict, restrict, ← mul_smul, mul_comm] }
  let q : B := ⟨op ((LinearMap.inr A A M).comp (LinearMap.snd A A M))⟩
  refine ⟨ε, unique _ 0 (fun x ↦ Prod.ext rfl (zero_smul ℤ x).symm), q,
    unique _ 1 (fun x ↦ Prod.ext rfl (one_smul ℤ x).symm), fun b ↦ ?_⟩
  apply EndOp.ext
  apply unop_injective
  apply LinearMap.ext
  intro v
  change b.val.unop (0, v.2) = χ b • ((0, v.2) : A × M)
  rw [restrict]
  exact Prod.ext (show (0 : A) = χ b • (0 : A) from (smul_zero (χ b)).symm) rfl

/-- A self-orthogonal scalar module of infinite grade gives the integral
counterexample via the same corner adjunction as the stable character. -/
theorem integralAugmentedRefutation_of_scalar_module
    [Module.Free ℤ A] [Module.Finite ℤ A] [Module.Free ℤ M] [Module.Finite ℤ M]
    (hEnd : Function.Bijective (fun z : ℤ ↦ z • (LinearMap.id : Module.End A M)))
    (hself : ∀ n, Subsingleton (Ext X X (n + 1)))
    (hgrade : InfiniteGrade A X) : IntegralAugmentedRefutation.{u} := by
  obtain ⟨ε, hε, q, hq, hmul⟩ := exists_scalar_corner (hgrade 0) hEnd
  obtain ⟨_, _⟩ := endOp_finite_free_int (Λ := A) (M := M)
  refine integralAugmentedRefutation_of_split_augmentation ε ?_ q hq hmul
  apply CornerE.infiniteGrade_of_idemE_smul_zero
    (fun m ↦ ext_prod_subsingleton m (hself m) (hgrade (m + 1)))
  intro x
  apply AugModR.ext
  change ε (EndOp.idemE A M) * x.val = 0
  rw [hε, zero_mul]

end IntegralARC.Endomorphism
