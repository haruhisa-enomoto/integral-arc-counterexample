module

public import IntegralARC.Endomorphism.BuchweitzGrade
public import IntegralARC.BaseChange.IntegralBaseChange
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction

/-! # Integral stable character and rank-one augmentation of infinite grade

The Hom comparison in `BaseChange.ExtDescent` gives base change for
the endomorphism ring. This file applies it to the following result.

**Proposition 5.2 (Integral stable character):** If `Λ` and `M` are finite-free over `ℤ`,
   `V = Λ × M` satisfies `Ext^{m+1}_{Λ_p}(V_p, V_p) = 0` for every prime `p` and `m : ℕ`,
   and the stable endomorphism quotient `Module.End Λ_k M_k ⧸ stableIdeal Λ_k M_k` is generated
   by `1` of rank `1` over `ℚ` and every `ZMod p`, then `B = EndOp Λ M` is finite-free over `ℤ`,
   admits an augmentation `ε : B →+* ℤ` with kernel `projIdeal Λ M` (so `ε (idemE Λ M) = 0`),
   and for every commutative ring `R : Type u`, the augmentation module `AugMod ε R` has
   `InfiniteGrade (BaseAlg R B) (ModuleCat.of (BaseAlg R B) (AugMod ε R))`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Endomorphism

open TensorProduct CategoryTheory CategoryTheory.Abelian MulOpposite
open IntegralARC.BaseChange

universe u v

/-! ## Base change of `EndOp Λ M` -/

section EndOpBaseChange

variable {Λ : Type 0} [Ring Λ] {M : Type 0} [AddCommGroup M] [Module Λ M]

/-- Base change commutes with finite products: `BaseMod R Λ (Λ × M) ≃ BaseAlg R Λ × BaseMod R Λ M`. -/
def prodBaseEquiv (R : Type u) [CommRing R] :
    BaseMod R Λ (Λ × M) ≃ₗ[BaseAlg R Λ] (BaseAlg R Λ × BaseMod R Λ M) where
  toFun x :=
    ((BaseMod.regularEquiv (R := R) (Γ := Λ)) (BaseMod.map R (LinearMap.fst Λ Λ M) x),
      BaseMod.map R (LinearMap.snd Λ Λ M) x)
  invFun p :=
    BaseMod.map R (LinearMap.inl Λ Λ M) ((BaseMod.regularEquiv (R := R) (Γ := Λ)).symm p.1) +
      BaseMod.map R (LinearMap.inr Λ Λ M) p.2
  left_inv x := by
    have hid : (LinearMap.inl Λ Λ M).comp (LinearMap.fst Λ Λ M) +
        (LinearMap.inr Λ Λ M).comp (LinearMap.snd Λ Λ M) = LinearMap.id := by
      apply LinearMap.ext; rintro ⟨a, m⟩; simp
    have hmap : BaseMod.map R ((LinearMap.inl Λ Λ M).comp (LinearMap.fst Λ Λ M) +
        (LinearMap.inr Λ Λ M).comp (LinearMap.snd Λ Λ M)) x = x := by
      rw [hid, BaseMod.map_id, LinearMap.id_apply]
    simpa [baseMod_map_add, BaseMod.map_comp] using hmap
  right_inv p := by
    rcases p with ⟨a, m⟩
    ext
    · change (BaseMod.regularEquiv (R := R) (Γ := Λ))
        (BaseMod.map R (LinearMap.fst Λ Λ M)
          (BaseMod.map R (LinearMap.inl Λ Λ M) ((BaseMod.regularEquiv (R := R) (Γ := Λ)).symm a) +
            BaseMod.map R (LinearMap.inr Λ Λ M) m)) = a
      rw [map_add, ← LinearMap.comp_apply, ← BaseMod.map_comp,
        ← LinearMap.comp_apply, ← BaseMod.map_comp]
      have h1 : (LinearMap.fst Λ Λ M).comp (LinearMap.inl Λ Λ M) = LinearMap.id := by
        apply LinearMap.ext; intro _; rfl
      have h2 : (LinearMap.fst Λ Λ M).comp (LinearMap.inr Λ Λ M) = 0 := by
        apply LinearMap.ext; intro _; rfl
      rw [h1, h2, BaseMod.map_id, LinearMap.id_apply]
      have hzero : BaseMod.map R (0 : M →ₗ[Λ] Λ) m = 0 := BaseMod.ext <| by
        change ((0 : M →ₗ[ℤ] Λ).lTensor R) m.val = 0
        rw [LinearMap.lTensor_zero, LinearMap.zero_apply]
      rw [hzero, add_zero, LinearEquiv.apply_symm_apply]
    · change (BaseMod.map R (LinearMap.snd Λ Λ M)
        (BaseMod.map R (LinearMap.inl Λ Λ M) ((BaseMod.regularEquiv (R := R) (Γ := Λ)).symm a) +
          BaseMod.map R (LinearMap.inr Λ Λ M) m)).val = m.val
      rw [map_add, ← LinearMap.comp_apply, ← BaseMod.map_comp,
        ← LinearMap.comp_apply, ← BaseMod.map_comp]
      have h1 : (LinearMap.snd Λ Λ M).comp (LinearMap.inl Λ Λ M) = 0 := by
        apply LinearMap.ext; intro _; rfl
      have h2 : (LinearMap.snd Λ Λ M).comp (LinearMap.inr Λ Λ M) = LinearMap.id := by
        apply LinearMap.ext; intro _; rfl
      rw [h1, h2, BaseMod.map_id, LinearMap.id_apply]
      have hzero : BaseMod.map R (0 : Λ →ₗ[Λ] M) ((BaseMod.regularEquiv (R := R) (Γ := Λ)).symm a) = 0 :=
        BaseMod.ext <| by
          change ((0 : Λ →ₗ[ℤ] M).lTensor R) _ = 0
          rw [LinearMap.lTensor_zero, LinearMap.zero_apply]
      rw [hzero, zero_add]
  map_add' x y := by simp
  map_smul' a x := by simp

/-- `EndOp Λ M` is finite-free over `ℤ` whenever `Λ` and `M` are. -/
theorem endOp_finite_free_int [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    [Module.Free ℤ M] [Module.Finite ℤ M] :
    Module.Finite ℤ (EndOp Λ M) ∧ Module.Free ℤ (EndOp Λ M) := by
  let e : EndOp Λ M ≃ₗ[ℤ] Module.End Λ (Λ × M) :=
    { toFun := fun b ↦ unop b.val
      invFun := fun f ↦ ⟨op f⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have ⟨hfin, hfree⟩ := hom_finite_free_int (Γ := Λ) (M := Λ × M) (N := Λ × M)
  exact ⟨Module.Finite.equiv e.symm, Module.Free.of_equiv e.symm⟩

/-- `R`-algebra structure on `EndOp A M'` when `A` is an `R`-algebra and `IsScalarTower R A M'`. -/
instance instAlgebraEndOp {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
    {M' : Type u} [AddCommGroup M'] [Module A M'] [Module R M'] [IsScalarTower R A M'] :
    Algebra R (EndOp A M') where
  algebraMap :=
    { toFun := fun r ↦ ⟨op (r • (LinearMap.id : Module.End A (A × M')))⟩
      map_one' := EndOp.ext (congrArg op (LinearMap.ext fun _ ↦ one_smul R _))
      map_mul' := fun r s ↦ EndOp.ext (congrArg op (LinearMap.ext fun v ↦ by
        change (r * s) • v = s • (r • v)
        rw [mul_comm, mul_smul]))
      map_zero' := EndOp.ext (congrArg op (LinearMap.ext fun _ ↦ zero_smul R _))
      map_add' := fun r s ↦ EndOp.ext (congrArg op (LinearMap.ext fun _ ↦ add_smul r s _)) }
  commutes' := fun r x ↦ EndOp.ext (congrArg op (by
    apply LinearMap.ext; intro v
    change (unop x.val) (r • v) = r • (unop x.val) v
    have hr : r • v = (algebraMap R A r) • v := by rw [algebraMap_smul]
    rw [hr, map_smul, ← algebraMap_smul A r]))
  smul := fun r x ↦ ⟨op (r • unop x.val)⟩
  smul_def' := fun r x ↦ EndOp.ext (congrArg op (by
    apply LinearMap.ext; intro v
    change r • (unop x.val) v = (unop x.val) (r • v)
    have hr : r • v = (algebraMap R A r) • v := by rw [algebraMap_smul]
    rw [hr, map_smul, ← algebraMap_smul A r]))

/-- Canonical `R`-algebra map `BaseAlg R (EndOp Λ M) →ₐ[R] EndOp (BaseAlg R Λ) (BaseMod R Λ M)`. -/
def endOpBaseChange (R : Type u) [CommRing R] :
    BaseAlg R (EndOp Λ M) →ₐ[R] EndOp (BaseAlg R Λ) (BaseMod R Λ M) :=
  let e := prodBaseEquiv (Λ := Λ) (M := M) R
  let fB : EndOp Λ M →ₐ[ℤ] EndOp (BaseAlg R Λ) (BaseMod R Λ M) :=
    { toFun := fun b ↦ ⟨op (e.toLinearMap.comp ((BaseMod.map R (unop b.val)).comp e.symm.toLinearMap))⟩
      map_one' := EndOp.ext (congrArg op (by
        apply LinearMap.ext; intro p
        change e (BaseMod.map R LinearMap.id (e.symm p)) = p
        rw [BaseMod.map_id, LinearMap.id_apply, LinearEquiv.apply_symm_apply]))
      map_mul' := fun b₁ b₂ ↦ EndOp.ext (congrArg op (by
        apply LinearMap.ext; intro p
        change e (BaseMod.map R ((unop b₂.val).comp (unop b₁.val)) (e.symm p)) =
          e (BaseMod.map R (unop b₂.val) (e.symm (e (BaseMod.map R (unop b₁.val) (e.symm p)))))
        rw [LinearEquiv.symm_apply_apply, BaseMod.map_comp, LinearMap.comp_apply]))
      map_zero' := EndOp.ext (congrArg op (by
        apply LinearMap.ext; intro p
        have h0 : BaseMod.map R (0 : (Λ × M) →ₗ[Λ] (Λ × M)) (e.symm p) = 0 := BaseMod.ext <| by
          change ((0 : (Λ × M) →ₗ[ℤ] (Λ × M)).lTensor R) _ = 0
          rw [LinearMap.lTensor_zero, LinearMap.zero_apply]
        change e (BaseMod.map R (0 : (Λ × M) →ₗ[Λ] (Λ × M)) (e.symm p)) = 0
        rw [h0, map_zero]))
      map_add' := fun b₁ b₂ ↦ EndOp.ext (congrArg op (by
        apply LinearMap.ext; intro p
        change e (BaseMod.map R (unop b₁.val + unop b₂.val) (e.symm p)) =
          e (BaseMod.map R (unop b₁.val) (e.symm p)) + e (BaseMod.map R (unop b₂.val) (e.symm p))
        rw [baseMod_map_add, LinearMap.add_apply, map_add]))
      commutes' := fun n ↦ EndOp.ext (congrArg op (by
        apply LinearMap.ext; intro p
        have h : unop (algebraMap ℤ (EndOp Λ M) n).val = n • LinearMap.id := by
          apply LinearMap.ext; intro v
          change (n : Module.End Λ (Λ × M)) v = n • v
          rw [← zsmul_one, LinearMap.smul_apply]; rfl
        change e (BaseMod.map R (unop (algebraMap ℤ (EndOp Λ M) n).val) (e.symm p)) =
          (n : Module.End (BaseAlg R Λ) (BaseAlg R Λ × BaseMod R Λ M)) p
        rw [h]
        have hmap : BaseMod.map R (n • (LinearMap.id : Module.End Λ (Λ × M))) (e.symm p) =
            n • e.symm p := BaseMod.ext <| by
          change ((n • (LinearMap.id : (Λ × M) →ₗ[ℤ] (Λ × M))).lTensor R) (e.symm p).val =
            n • (e.symm p).val
          rw [LinearMap.lTensor_smul, LinearMap.lTensor_id]; rfl
        rw [hmap, map_zsmul, LinearEquiv.apply_symm_apply]
        change n • p = (n : Module.End (BaseAlg R Λ) (BaseAlg R Λ × BaseMod R Λ M)) p
        rw [← zsmul_one, LinearMap.smul_apply]
        rfl)) }
  Algebra.TensorProduct.lift (Algebra.ofId R _) fB fun r b ↦ Algebra.commutes r (fB b)

lemma endOpBaseChange_tmul (R : Type u) [CommRing R] (r : R) (b : EndOp Λ M) :
    endOpBaseChange (Λ := Λ) (M := M) R (r ⊗ₜ[ℤ] b) =
      ⟨op (r • ((prodBaseEquiv (Λ := Λ) (M := M) R).toLinearMap.comp
        ((BaseMod.map R (unop b.val)).comp (prodBaseEquiv (Λ := Λ) (M := M) R).symm.toLinearMap)))⟩ := by
  dsimp only [endOpBaseChange]
  erw [Algebra.TensorProduct.lift_tmul]
  apply EndOp.ext; apply congrArg op; apply LinearMap.ext; intro p
  change (prodBaseEquiv R) (BaseMod.map R (unop b.val) ((prodBaseEquiv R).symm (r • p))) =
    r • (prodBaseEquiv R) (BaseMod.map R (unop b.val) ((prodBaseEquiv R).symm p))
  have hr : r • p = (algebraMap R (BaseAlg R Λ) r) • p := by
    apply Prod.ext
    · exact (algebraMap_smul (BaseAlg R Λ) r p.1).symm
    · exact (algebraMap_smul (BaseAlg R Λ) r p.2).symm
  rw [hr, map_smul, map_smul, map_smul]
  apply Prod.ext
  · exact algebraMap_smul (BaseAlg R Λ) r _
  · exact algebraMap_smul (BaseAlg R Λ) r _

lemma endOpBaseChange_idemE (R : Type u) [CommRing R] :
    endOpBaseChange (Λ := Λ) (M := M) R ((1 : R) ⊗ₜ[ℤ] EndOp.idemE Λ M) =
      EndOp.idemE (BaseAlg R Λ) (BaseMod R Λ M) := by
  rw [endOpBaseChange_tmul, one_smul]
  apply EndOp.ext; apply congrArg op; apply LinearMap.ext
  rintro ⟨a, m⟩
  change prodBaseEquiv R (BaseMod.map R (EndOp.projA Λ M) ((prodBaseEquiv R).symm (a, m))) = (a, 0)
  have hproj : EndOp.projA Λ M = (LinearMap.inl Λ Λ M).comp (LinearMap.fst Λ Λ M) := by
    apply LinearMap.ext; rintro ⟨x, y⟩; rfl
  have h1 : (prodBaseEquiv R).symm (a, m) =
      BaseMod.map R (LinearMap.inl Λ Λ M) ((BaseMod.regularEquiv (R := R) (Γ := Λ)).symm a) +
        BaseMod.map R (LinearMap.inr Λ Λ M) m := rfl
  rw [h1, hproj, map_add, ← LinearMap.comp_apply, ← BaseMod.map_comp,
    ← LinearMap.comp_apply, ← BaseMod.map_comp]
  have hA : ((LinearMap.inl Λ Λ M).comp (LinearMap.fst Λ Λ M)).comp (LinearMap.inl Λ Λ M) =
      LinearMap.inl Λ Λ M := by apply LinearMap.ext; intro _; rfl
  have hM : ((LinearMap.inl Λ Λ M).comp (LinearMap.fst Λ Λ M)).comp (LinearMap.inr Λ Λ M) = 0 := by
    apply LinearMap.ext; intro _; rfl
  rw [hA, hM]
  have hzero : BaseMod.map R (0 : M →ₗ[Λ] (Λ × M)) m = 0 := BaseMod.ext <| by
    change ((0 : M →ₗ[ℤ] (Λ × M)).lTensor R) m.val = 0
    rw [LinearMap.lTensor_zero, LinearMap.zero_apply]
  rw [hzero, add_zero]
  have hrhs : BaseMod.map R (LinearMap.inl Λ Λ M) ((BaseMod.regularEquiv (R := R) (Γ := Λ)).symm a) =
      (prodBaseEquiv R).symm (a, 0) := by
    change _ = BaseMod.map R (LinearMap.inl Λ Λ M) ((BaseMod.regularEquiv (R := R) (Γ := Λ)).symm a) +
      BaseMod.map R (LinearMap.inr Λ Λ M) 0
    rw [map_zero, add_zero]
  rw [hrhs, LinearEquiv.apply_symm_apply]

/-- When `Ext¹_{Λ_p}(V_p, V_p) = 0` for all primes `p` (where `V = Λ × M`), `endOpBaseChange R`
is an `R`-algebra equivalence `BaseAlg R (EndOp Λ M) ≃ₐ[R] EndOp (BaseAlg R Λ) (BaseMod R Λ M)`. -/
def endOpBaseChangeEquiv [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    [Module.Free ℤ M] [Module.Finite ℤ M]
    (hext1 : ∀ (p : ℕ) [Fact p.Prime],
      Subsingleton (Ext (BaseMod.cat (ZMod p) Λ (Λ × M)) (BaseMod.cat (ZMod p) Λ (Λ × M)) 1))
    (R : Type u) [CommRing R] :
    BaseAlg R (EndOp Λ M) ≃ₐ[R] EndOp (BaseAlg R Λ) (BaseMod R Λ M) :=
  AlgEquiv.ofBijective (endOpBaseChange (Λ := Λ) (M := M) R) <| by
    let e := prodBaseEquiv (Λ := Λ) (M := M) R
    let eB : EndOp Λ M ≃ₗ[ℤ] Module.End Λ (Λ × M) :=
      { toFun := fun b ↦ unop b.val
        invFun := fun f ↦ ⟨op f⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let eT : Module.End (BaseAlg R Λ) (BaseMod R Λ (Λ × M)) ≃ₗ[R]
        EndOp (BaseAlg R Λ) (BaseMod R Λ M) :=
      { toFun := fun f ↦ ⟨op (e.toLinearMap.comp (f.comp e.symm.toLinearMap))⟩
        invFun := fun b ↦ e.symm.toLinearMap.comp ((unop b.val).comp e.toLinearMap)
        left_inv := fun f ↦ LinearMap.ext fun x ↦ by
          change e.symm (e (f (e.symm (e x)))) = f x
          rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
        right_inv := fun b ↦ EndOp.ext (congrArg op (LinearMap.ext fun p ↦ by
          change e (e.symm ((unop b.val) (e (e.symm p)))) = (unop b.val) p
          rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]))
        map_add' := fun f g ↦ EndOp.ext (congrArg op (LinearMap.ext fun p ↦ by
          change e (f (e.symm p) + g (e.symm p)) = e (f (e.symm p)) + e (g (e.symm p))
          exact map_add e _ _))
        map_smul' := fun r f ↦ EndOp.ext (congrArg op (LinearMap.ext fun p ↦ by
          change e (r • f (e.symm p)) = r • e (f (e.symm p))
          have hr : ∀ {X : Type u} [AddCommGroup X] [Module (BaseAlg R Λ) X] [Module R X]
              [IsScalarTower R (BaseAlg R Λ) X] (x : X),
              r • x = (algebraMap R (BaseAlg R Λ) r) • x := fun x ↦ (algebraMap_smul _ r x).symm
          rw [hr, map_smul, ← hr])) }
    let eL : BaseAlg R (EndOp Λ M) ≃ₗ[R] R ⊗[ℤ] Module.End Λ (Λ × M) :=
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R) eB
    have hcomp : (endOpBaseChange (Λ := Λ) (M := M) R : BaseAlg R (EndOp Λ M) → _) =
        (fun x ↦ eT (homBaseChangeEquiv hext1 R (eL x))) := by
      apply funext; intro z
      induction z using TensorProduct.inductionOn with
      | tmul r b =>
        rw [endOpBaseChange_tmul]
        change EndOp.mk (op (r • (e.toLinearMap.comp ((BaseMod.map R (unop b.val)).comp e.symm.toLinearMap)))) =
          eT (homBaseChange R (r ⊗ₜ[ℤ] unop b.val))
        rw [homBaseChange_tmul]
        apply EndOp.ext; apply congrArg op; apply LinearMap.ext; intro p
        change r • e (BaseMod.map R (unop b.val) (e.symm p)) =
          e (r • BaseMod.map R (unop b.val) (e.symm p))
        have hr : r • BaseMod.map R (unop b.val) (e.symm p) =
            (algebraMap R (BaseAlg R Λ) r) • BaseMod.map R (unop b.val) (e.symm p) :=
          (algebraMap_smul _ r _).symm
        rw [hr, map_smul]
        apply Prod.ext
        · exact (algebraMap_smul (BaseAlg R Λ) r _).symm
        · exact (algebraMap_smul (BaseAlg R Λ) r _).symm
      | add z₁ z₂ h₁ h₂ =>
        rw [map_add, map_add, map_add, map_add, h₁, h₂]
    rw [hcomp]
    exact eT.bijective.comp ((homBaseChangeEquiv hext1 R).bijective.comp eL.bijective)

end EndOpBaseChange

/-! ## Quotient by `projIdeal`, stable endomorphisms, and Proposition 5.2 -/

section StableCharacter

variable {A : Type u} [Ring A] {M : Type u} [AddCommGroup M] [Module A M]

/-- `EndOp.projIdeal A M` is closed under right multiplication as well as left multiplication. -/
lemma projIdeal_mul_right {x : EndOp A M} (hx : x ∈ EndOp.projIdeal A M) (c : EndOp A M) :
    x * c ∈ EndOp.projIdeal A M := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨d, rfl⟩
    rw [mul_assoc]
    exact Submodule.subset_span ⟨d * c, rfl⟩
  | zero =>
    rw [zero_mul]
    exact Submodule.zero_mem _
  | add y₁ y₂ _ _ h₁ h₂ =>
    rw [add_mul]
    exact Submodule.add_mem _ h₁ h₂
  | smul b y _ hy =>
    change (b * y) * c ∈ EndOp.projIdeal A M
    rw [mul_assoc]
    exact Submodule.smul_mem _ b hy

/-- `EndOp.projIdeal A M` equals the additive span of all triple products `a * e * c`. -/
lemma mem_projIdeal_iff (x : EndOp A M) :
    x ∈ EndOp.projIdeal A M ↔
      x ∈ AddSubgroup.closure {y | ∃ a c : EndOp A M, y = a * EndOp.idemE A M * c} := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨c, rfl⟩
      exact AddSubgroup.subset_closure ⟨1, c, by rw [one_mul]⟩
    | zero => exact AddSubgroup.zero_mem _
    | add y₁ y₂ _ _ h₁ h₂ => exact AddSubgroup.add_mem _ h₁ h₂
    | smul b y _ hy =>
      have hmul : ∀ z ∈ AddSubgroup.closure {w | ∃ a c : EndOp A M, w = a * EndOp.idemE A M * c},
          b * z ∈ AddSubgroup.closure {w | ∃ a c : EndOp A M, w = a * EndOp.idemE A M * c} := by
        intro z hz
        induction hz using AddSubgroup.closure_induction with
        | mem w hw =>
          rcases hw with ⟨a, c, rfl⟩
          exact AddSubgroup.subset_closure ⟨b * a, c, by rw [← mul_assoc, ← mul_assoc]⟩
        | zero => rw [mul_zero]; exact AddSubgroup.zero_mem _
        | add z₁ z₂ _ _ hz₁ hz₂ => rw [mul_add]; exact AddSubgroup.add_mem _ hz₁ hz₂
        | neg z _ hz => rw [mul_neg]; exact AddSubgroup.neg_mem _ hz
      exact hmul y hy
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨a, c, rfl⟩
      rw [mul_assoc]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨c, rfl⟩)
    | zero => exact Submodule.zero_mem _
    | add y₁ y₂ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
    | neg y _ hy => exact Submodule.neg_mem _ hy

/-- The additive span of composites through the regular module, equivalently
the maps factoring through a finite free module. -/
def throughRegular (A X Y : Type u) [Ring A] [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] : Submodule ℤ (X →ₗ[A] Y) :=
  Submodule.span ℤ {f : X →ₗ[A] Y | ∃ (g : X →ₗ[A] A) (h : A →ₗ[A] Y), f = h.comp g}

/-- The stable ideal inside the endomorphism ring. -/
def stableIdeal (A M : Type u) [Ring A] [AddCommGroup M] [Module A M] :
    Submodule ℤ (Module.End A M) := throughRegular A M M

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- Semilinear isomorphisms transport stable Hom. Conjugation carries
the two factors of each generator through the new regular module. -/
def stableHomCongr {B : Type v} [Ring B] {X Y : Type u} {X' Y' : Type v}
    [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    [AddCommGroup X'] [Module B X'] [AddCommGroup Y'] [Module B Y']
    (e : A ≃+* B) (i : X ≃ₛₗ[RingHomClass.toRingHom e] X')
    (j : Y ≃ₛₗ[RingHomClass.toRingHom e] Y') :
    ((X →ₗ[A] Y) ⧸ throughRegular A X Y) ≃ₗ[ℤ] ((X' →ₗ[B] Y') ⧸ throughRegular B X' Y') := by
  let a := e.toSemilinearEquiv
  let u : (X →ₗ[A] A) ≃+ (X' →ₗ[B] B) := i.arrowCongrAddEquiv a
  let v : (A →ₗ[A] Y) ≃+ (B →ₗ[B] Y') := a.arrowCongrAddEquiv j
  let w : (X →ₗ[A] Y) ≃+ (X' →ₗ[B] Y') := i.arrowCongrAddEquiv j
  have comp (g : X →ₗ[A] A) (h : A →ₗ[A] Y) : w (h.comp g) = (v h).comp (u g) := by
    ext x
    change j (h (g (i.symm x))) = j (h (a.symm (a (g (i.symm x)))))
    rw [a.symm_apply_apply]
  refine Submodule.Quotient.equiv _ _ w.toIntLinearEquiv ?_
  rw [throughRegular, throughRegular, Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨_, ⟨g, h, rfl⟩, rfl⟩
    exact ⟨u g, v h, comp g h⟩
  · rintro ⟨g, h, rfl⟩
    obtain ⟨g, rfl⟩ := u.surjective g
    obtain ⟨h, rfl⟩ := v.surjective h
    exact ⟨_, ⟨g, h, rfl⟩, comp g h⟩

/-- The bottom-right block projection `EndOp A M →ₗ[ℤ] Module.End A M`. -/
def cornerMM (A M : Type u) [Ring A] [AddCommGroup M] [Module A M] :
    EndOp A M →ₗ[ℤ] Module.End A M where
  toFun b := (LinearMap.snd A A M).comp ((unop b.val).comp (LinearMap.inr A A M))
  map_add' _ _ := by ext m; rfl
  map_smul' _ _ := by ext m; rfl

/-- `cornerMM` induces an additive equivalence
`(EndOp A M ⧸ projIdeal A M) ≃+ (Module.End A M ⧸ stableIdeal A M)` sending `mk 1` to `mk id`. -/
def quotProjIdealEquivStableEnd :
    (EndOp A M ⧸ EndOp.projIdeal A M) ≃+ (Module.End A M ⧸ stableIdeal A M) := by
  have hker : ∀ b : EndOp A M,
      b ∈ EndOp.projIdeal A M ↔ cornerMM A M b ∈ stableIdeal A M := by
    intro b
    constructor
    · intro hb
      rw [mem_projIdeal_iff] at hb
      induction hb using AddSubgroup.closure_induction with
      | mem y hy =>
        rcases hy with ⟨a, c, rfl⟩
        let g : M →ₗ[A] A := (LinearMap.fst A A M).comp ((unop a.val).comp (LinearMap.inr A A M))
        let h : A →ₗ[A] M := (LinearMap.snd A A M).comp ((unop c.val).comp (LinearMap.inl A A M))
        have heq : cornerMM A M (a * EndOp.idemE A M * c) = h.comp g := by
          apply LinearMap.ext; intro m; rfl
        rw [heq]
        exact Submodule.subset_span ⟨g, h, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add y₁ y₂ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
      | neg y _ hy => rw [map_neg]; exact Submodule.neg_mem _ hy
    · intro hb
      let embed : Module.End A M → EndOp A M := fun f ↦
        ⟨op ((LinearMap.inr A A M).comp (f.comp (LinearMap.snd A A M)))⟩
      have hdiff : b - embed (cornerMM A M b) ∈ EndOp.projIdeal A M := by
        have hdecomp : b - embed (cornerMM A M b) =
            b * EndOp.idemE A M + EndOp.idemE A M * b - EndOp.idemE A M * b * EndOp.idemE A M := by
          apply EndOp.ext; apply congrArg op; apply LinearMap.ext; rintro ⟨x, m⟩
          apply Prod.ext
          · change ((unop b.val) (x, m)).1 - 0 =
              ((unop b.val) (x, m)).1 + ((unop b.val) (x, 0)).1 - ((unop b.val) (x, 0)).1
            abel
          · change ((unop b.val) (x, m)).2 - ((unop b.val) (0, m)).2 =
              0 + ((unop b.val) (x, 0)).2 - 0
            have hlin : (unop b.val) (x, m) = (unop b.val) (x, 0) + (unop b.val) (0, m) := by
              rw [← map_add]; congr 1; ext <;> simp
            rw [hlin]; simp
        rw [hdecomp]
        have h1 : b * EndOp.idemE A M ∈ EndOp.projIdeal A M :=
          (mem_projIdeal_iff _).mpr (AddSubgroup.subset_closure ⟨b, 1, by rw [mul_one]⟩)
        have h2 : EndOp.idemE A M * b ∈ EndOp.projIdeal A M :=
          Submodule.subset_span ⟨b, rfl⟩
        have h3 : EndOp.idemE A M * b * EndOp.idemE A M ∈ EndOp.projIdeal A M :=
          projIdeal_mul_right h2 _
        exact Submodule.sub_mem _ (Submodule.add_mem _ h1 h2) h3
      have hembed : embed (cornerMM A M b) ∈ EndOp.projIdeal A M := by
        generalize cornerMM A M b = f at hb
        induction hb using Submodule.span_induction with
        | mem f hf =>
          rcases hf with ⟨g, h, rfl⟩
          let a : EndOp A M := ⟨op ((LinearMap.inl A A M).comp (g.comp (LinearMap.snd A A M)))⟩
          let c : EndOp A M := ⟨op ((LinearMap.inr A A M).comp (h.comp (LinearMap.fst A A M)))⟩
          have heq : embed (h.comp g) = a * EndOp.idemE A M * c := by
            apply EndOp.ext; apply congrArg op; apply LinearMap.ext; rintro ⟨x, m⟩; rfl
          rw [heq]
          exact (mem_projIdeal_iff _).mpr (AddSubgroup.subset_closure ⟨a, c, rfl⟩)
        | zero =>
          change embed 0 ∈ EndOp.projIdeal A M
          have h0 : embed 0 = 0 := EndOp.ext (congrArg op (LinearMap.ext fun _ ↦ Prod.ext rfl rfl))
          rw [h0]; exact Submodule.zero_mem _
        | add f₁ f₂ _ _ h₁ h₂ =>
          have hadd : embed (f₁ + f₂) = embed f₁ + embed f₂ :=
            EndOp.ext (congrArg op (LinearMap.ext fun ⟨_, m⟩ ↦ Prod.ext (add_zero 0).symm rfl))
          rw [hadd]; exact Submodule.add_mem _ h₁ h₂
        | smul n f _ hf =>
          have hsmul : embed (n • f) = n • embed f :=
            EndOp.ext (congrArg op (LinearMap.ext fun ⟨_, m⟩ ↦ Prod.ext (smul_zero n).symm rfl))
          rw [hsmul]; exact Submodule.smul_mem ((EndOp.projIdeal A M).restrictScalars ℤ) n hf
      have hsum := Submodule.add_mem _ hdiff hembed
      simpa using hsum
  let toF : (EndOp A M ⧸ EndOp.projIdeal A M) →+ (Module.End A M ⧸ stableIdeal A M) :=
    QuotientAddGroup.lift (EndOp.projIdeal A M).toAddSubgroup
      ((Submodule.mkQ (stableIdeal A M)).comp (cornerMM A M)).toAddMonoidHom fun b hb ↦ by
        change Submodule.Quotient.mk (cornerMM A M b) = (0 : Module.End A M ⧸ stableIdeal A M)
        rw [Submodule.Quotient.mk_eq_zero]
        exact (hker b).mp hb
  let embed : Module.End A M →+ EndOp A M :=
    { toFun := fun f ↦ ⟨op ((LinearMap.inr A A M).comp (f.comp (LinearMap.snd A A M)))⟩
      map_zero' := EndOp.ext (congrArg op (LinearMap.ext fun _ ↦ Prod.ext rfl rfl))
      map_add' := fun f₁ f₂ ↦ EndOp.ext (congrArg op (LinearMap.ext fun ⟨_, m⟩ ↦
        Prod.ext (add_zero 0).symm rfl)) }
  let invF : (Module.End A M ⧸ stableIdeal A M) →+ (EndOp A M ⧸ EndOp.projIdeal A M) :=
    QuotientAddGroup.lift (stableIdeal A M).toAddSubgroup
      ((Submodule.mkQ (EndOp.projIdeal A M)).toAddMonoidHom.comp embed) fun f hf ↦ by
        change Submodule.Quotient.mk (embed f) = (0 : EndOp A M ⧸ EndOp.projIdeal A M)
        rw [Submodule.Quotient.mk_eq_zero]
        exact (hker (embed f)).mpr (by
          have : cornerMM A M (embed f) = f := LinearMap.ext fun _ ↦ rfl
          rwa [this])
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun q ↦ by
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change Submodule.Quotient.mk (embed (cornerMM A M b)) = Submodule.Quotient.mk b
        rw [Submodule.Quotient.eq]
        exact (hker _).mpr (by
          have h : cornerMM A M (embed (cornerMM A M b) - b) = 0 := by
            rw [map_sub]; exact sub_self _
          rw [h]; exact Submodule.zero_mem _)
      right_inv := fun q ↦ by
        obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rfl
      map_add' := toF.map_add }

/-- Transport `InfiniteGrade` along a ring equivalence `e : R₁ ≃+* R₂`. -/
theorem infiniteGrade_of_ringEquiv {R₁ R₂ : Type u} [Ring R₁] [Ring R₂] (e : R₁ ≃+* R₂)
    {Q : Type u} [AddCommGroup Q] [Module R₁ Q] [Module R₂ Q]
    (hsmul : ∀ (r : R₁) (q : Q), (e r) • q = r • q)
    (h : InfiniteGrade R₂ (ModuleCat.of R₂ Q)) :
    InfiniteGrade R₁ (ModuleCat.of R₁ Q) := by
  exact fun n ↦ (ext_subsingleton_iff_of_ringEquiv e (AddEquiv.refl Q)
    (fun r q ↦ (hsmul r q).symm) e.toAddEquiv e.map_mul n).mpr (h n)

/-- **Proposition 5.2 (Integral stable character):**
Given finite-free `Λ` and `M` over `ℤ` such that:
- `Ext^{m+1}_{Λ_p}(V_p, V_p) = 0` for `V = Λ × M`, every prime `p`, and all `m : ℕ`;
- over `ℚ` and every `ZMod p`, the unit map `k → (Module.End Λ_k M_k ⧸ stableIdeal Λ_k M_k)`
  is bijective (equivalently `dim_k End_stable(M_k) = 1`),
there is an augmentation `ε : EndOp Λ M →+* ℤ` with `ε (EndOp.idemE Λ M) = 0`, such that for
every commutative ring `R : Type u`, the augmentation module `AugMod ε R` has
`InfiniteGrade (BaseAlg R (EndOp Λ M)) (ModuleCat.of (BaseAlg R (EndOp Λ M)) (AugMod ε R))`. -/
theorem exists_infiniteGrade_augmentation
    (Λ : Type 0) [Ring Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (M : Type 0) [AddCommGroup M] [Module Λ M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (hext : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ),
      Subsingleton (Ext (BaseMod.cat (ZMod p) Λ (Λ × M)) (BaseMod.cat (ZMod p) Λ (Λ × M)) (m + 1)))
    (hunit_rat : Function.Bijective (fun c : ℚ ↦
      Submodule.Quotient.mk (p := stableIdeal (BaseAlg ℚ Λ) (BaseMod ℚ Λ M))
        (c • (LinearMap.id : Module.End (BaseAlg ℚ Λ) (BaseMod ℚ Λ M)))))
    (hunit_zmod : ∀ (p : ℕ) [Fact p.Prime], Function.Bijective (fun c : ZMod p ↦
      Submodule.Quotient.mk (p := stableIdeal (BaseAlg (ZMod p) Λ) (BaseMod (ZMod p) Λ M))
        (c • (LinearMap.id : Module.End (BaseAlg (ZMod p) Λ) (BaseMod (ZMod p) Λ M))))) :
    ∃ (ε : EndOp Λ M →+* ℤ),
      ε (EndOp.idemE Λ M) = 0 ∧
      ∀ (R : Type u) [CommRing R],
        InfiniteGrade (BaseAlg R (EndOp Λ M))
          (ModuleCat.of (BaseAlg R (EndOp Λ M)) (AugMod ε R)) := by
  let B := EndOp Λ M
  obtain ⟨hB_fin, hB_free⟩ := endOp_finite_free_int (Λ := Λ) (M := M)
  have _ : Module.Finite ℤ B := hB_fin
  have _ : Module.Free ℤ B := hB_free
  let I : Submodule ℤ B := (EndOp.projIdeal Λ M).restrictScalars ℤ
  let Q := B ⧸ I
  let u : ℤ →ₗ[ℤ] Q :=
    { toFun := fun n ↦ Submodule.Quotient.mk (p := I) (n : B)
      map_add' := fun a b ↦ by push_cast; rfl
      map_smul' := fun n a ↦ by
        change Submodule.Quotient.mk (p := I) ((n * a : ℤ) : B) =
          n • Submodule.Quotient.mk (p := I) (a : B)
        rw [← Submodule.Quotient.mk_smul, Int.cast_mul, zsmul_eq_mul] }
  have hQ_base : ∀ (k : Type 0) [CommRing k],
      ∃ eQ : (k ⊗[ℤ] Q) ≃+ (EndOp (BaseAlg k Λ) (BaseMod k Λ M) ⧸
        EndOp.projIdeal (BaseAlg k Λ) (BaseMod k Λ M)),
      ∀ c : k, eQ ((u.lTensor k) (c ⊗ₜ[ℤ] (1 : ℤ))) =
        Submodule.Quotient.mk (algebraMap k (EndOp (BaseAlg k Λ) (BaseMod k Λ M)) c) := by
    intro k _
    let Φ := endOpBaseChangeEquiv (Λ := Λ) (M := M) (fun p _ ↦ hext p 0) k
    let qk : EndOp (BaseAlg k Λ) (BaseMod k Λ M) →+
        (EndOp (BaseAlg k Λ) (BaseMod k Λ M) ⧸ EndOp.projIdeal (BaseAlg k Λ) (BaseMod k Λ M)) :=
      (Submodule.mkQ _).toAddMonoidHom
    let toF : (k ⊗[ℤ] Q) →ₗ[ℤ]
        (EndOp (BaseAlg k Λ) (BaseMod k Λ M) ⧸ EndOp.projIdeal (BaseAlg k Λ) (BaseMod k Λ M)) :=
      TensorProduct.lift
        { toFun := fun c ↦
            Submodule.liftQ I
              { toFun := fun b ↦ qk (Φ (c ⊗ₜ[ℤ] b))
                map_add' := fun b₁ b₂ ↦ by rw [TensorProduct.tmul_add, map_add, map_add]
                map_smul' := fun n b ↦ by
                  change qk (Φ (c ⊗ₜ[ℤ] (n • b))) = n • qk (Φ (c ⊗ₜ[ℤ] b))
                  rw [TensorProduct.tmul_smul, map_zsmul, map_zsmul] }
              (fun b hb ↦ by
                change Submodule.Quotient.mk (Φ (c ⊗ₜ[ℤ] b)) = 0
                rw [Submodule.Quotient.mk_eq_zero]
                have hb' : b ∈ EndOp.projIdeal Λ M := hb
                clear hb
                rw [mem_projIdeal_iff] at hb'
                induction hb' using AddSubgroup.closure_induction with
                | mem y hy =>
                  rcases hy with ⟨a, d, rfl⟩
                  have htmul : (c ⊗ₜ[ℤ] (a * EndOp.idemE Λ M * d) : BaseAlg k B) =
                      (c ⊗ₜ[ℤ] a) * ((1 : k) ⊗ₜ[ℤ] EndOp.idemE Λ M) * ((1 : k) ⊗ₜ[ℤ] d) := by
                    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                      mul_one, mul_one]
                  rw [htmul, map_mul, map_mul]
                  have he : Φ ((1 : k) ⊗ₜ[ℤ] EndOp.idemE Λ M) =
                      EndOp.idemE (BaseAlg k Λ) (BaseMod k Λ M) :=
                    endOpBaseChange_idemE (Λ := Λ) (M := M) k
                  rw [he]
                  exact (mem_projIdeal_iff _).mpr (AddSubgroup.subset_closure ⟨_, _, rfl⟩)
                | zero => rw [TensorProduct.tmul_zero, map_zero]; exact Submodule.zero_mem _
                | add y₁ y₂ _ _ h₁ h₂ =>
                  rw [TensorProduct.tmul_add, map_add]
                  exact Submodule.add_mem _ h₁ h₂
                | neg y _ hy =>
                  rw [TensorProduct.tmul_neg, map_neg]
                  exact Submodule.neg_mem _ hy)
          map_add' := fun c₁ c₂ ↦ LinearMap.ext fun q ↦ by
            obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective I q
            change qk (Φ ((c₁ + c₂) ⊗ₜ[ℤ] b)) = qk (Φ (c₁ ⊗ₜ[ℤ] b)) + qk (Φ (c₂ ⊗ₜ[ℤ] b))
            rw [TensorProduct.add_tmul, map_add, map_add]
          map_smul' := fun n c ↦ LinearMap.ext fun q ↦ by
            obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective I q
            change qk (Φ ((n • c) ⊗ₜ[ℤ] b)) = n • qk (Φ (c ⊗ₜ[ℤ] b))
            rw [← TensorProduct.smul_tmul', map_zsmul, map_zsmul] }
    let invF : (EndOp (BaseAlg k Λ) (BaseMod k Λ M) ⧸
        EndOp.projIdeal (BaseAlg k Λ) (BaseMod k Λ M)) →+ (k ⊗[ℤ] Q) :=
      QuotientAddGroup.lift (EndOp.projIdeal (BaseAlg k Λ) (BaseMod k Λ M)).toAddSubgroup
        (((Submodule.mkQ I).lTensor k).toAddMonoidHom.comp Φ.symm.toRingHom.toAddMonoidHom)
        fun x hx ↦ by
          change ((Submodule.mkQ I).lTensor k) (Φ.symm x) = 0
          have hx' : x ∈ EndOp.projIdeal (BaseAlg k Λ) (BaseMod k Λ M) := hx
          clear hx
          rw [mem_projIdeal_iff] at hx'
          induction hx' using AddSubgroup.closure_induction with
          | mem y hy =>
            rcases hy with ⟨a, d, rfl⟩
            have he : Φ.symm (EndOp.idemE (BaseAlg k Λ) (BaseMod k Λ M)) =
                (1 : k) ⊗ₜ[ℤ] EndOp.idemE Λ M := by
              rw [← endOpBaseChange_idemE (Λ := Λ) (M := M) k]
              exact Φ.symm_apply_apply ((1 : k) ⊗ₜ[ℤ] EndOp.idemE Λ M)
            rw [map_mul Φ.symm, map_mul Φ.symm, he]
            generalize Φ.symm a = za
            generalize Φ.symm d = zd
            induction za using TensorProduct.inductionOn with
            | tmul ca ba =>
              induction zd using TensorProduct.inductionOn with
              | tmul cd bd =>
                rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                  mul_one, LinearMap.lTensor_tmul]
                have hmem : ba * EndOp.idemE Λ M * bd ∈ I :=
                  (mem_projIdeal_iff _).mpr (AddSubgroup.subset_closure ⟨ba, bd, rfl⟩)
                have h0 : Submodule.mkQ I (ba * EndOp.idemE Λ M * bd) = 0 :=
                  (Submodule.Quotient.mk_eq_zero I).mpr hmem
                rw [h0, TensorProduct.tmul_zero]
              | add z₁ z₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, add_zero]
            | add z₁ z₂ h₁ h₂ => rw [add_mul, add_mul, map_add, h₁, h₂, add_zero]
          | zero => rw [map_zero, map_zero]
          | add y₁ y₂ _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
          | neg y _ hy => rw [map_neg, map_neg, hy, neg_zero]
    have hleft : ∀ z : k ⊗[ℤ] Q, invF (toF z) = z := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul c q =>
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective I q
        change ((Submodule.mkQ I).lTensor k) (Φ.symm (Φ (c ⊗ₜ[ℤ] b))) =
          c ⊗ₜ[ℤ] Submodule.Quotient.mk b
        rw [Φ.symm_apply_apply, LinearMap.lTensor_tmul]; rfl
      | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    have hright : ∀ q, toF (invF q) = q := fun q ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change toF (((Submodule.mkQ I).lTensor k) (Φ.symm x)) = Submodule.Quotient.mk x
      have h : ∀ z : BaseAlg k B, toF (((Submodule.mkQ I).lTensor k) z) =
          Submodule.Quotient.mk (Φ z) := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul c b =>
          rw [LinearMap.lTensor_tmul]
          change qk (Φ (c ⊗ₜ[ℤ] b)) = Submodule.Quotient.mk (Φ (c ⊗ₜ[ℤ] b))
          rfl
        | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]; rfl
      rw [h (Φ.symm x), Φ.apply_symm_apply]
    let eQ : (k ⊗[ℤ] Q) ≃+ (EndOp (BaseAlg k Λ) (BaseMod k Λ M) ⧸
        EndOp.projIdeal (BaseAlg k Λ) (BaseMod k Λ M)) :=
      { toFun := toF
        invFun := invF
        left_inv := hleft
        right_inv := hright
        map_add' := toF.map_add }
    refine ⟨eQ, fun c ↦ ?_⟩
    dsimp only [eQ]
    rw [LinearMap.lTensor_tmul]
    have hu1 : u 1 = Submodule.Quotient.mk (p := I) (1 : B) := by
      change Submodule.Quotient.mk (p := I) ((1 : ℤ) : B) = Submodule.Quotient.mk (p := I) (1 : B)
      rw [Int.cast_one]
    rw [hu1]
    change qk (Φ (c ⊗ₜ[ℤ] (1 : B))) = Submodule.Quotient.mk (algebraMap k _ c)
    have h1 : Φ (c ⊗ₜ[ℤ] (1 : B)) = algebraMap k _ c := by
      change Φ (algebraMap k (BaseAlg k B) c) = algebraMap k _ c
      exact Φ.commutes c
    rw [h1]; rfl
  have hu_bij_field : ∀ (k : Type 0) [Field k],
      Function.Bijective (fun c : k ↦
        Submodule.Quotient.mk (p := stableIdeal (BaseAlg k Λ) (BaseMod k Λ M))
          (c • (LinearMap.id : Module.End (BaseAlg k Λ) (BaseMod k Λ M)))) →
      Function.Bijective (u.lTensor k) := by
    intro k _ hunit
    obtain ⟨eQ, heQ⟩ := hQ_base k
    let eS := quotProjIdealEquivStableEnd (A := BaseAlg k Λ) (M := BaseMod k Λ M)
    let lid : (k ⊗[ℤ] ℤ) ≃+ k := (TensorProduct.rid ℤ k).toAddEquiv
    have hcomp : (fun z : k ⊗[ℤ] ℤ ↦ eS (eQ ((u.lTensor k) z))) =
        (fun c : k ↦ Submodule.Quotient.mk (p := stableIdeal (BaseAlg k Λ) (BaseMod k Λ M))
          (c • (LinearMap.id : Module.End (BaseAlg k Λ) (BaseMod k Λ M)))) ∘ lid := by
      apply funext; intro z
      induction z using TensorProduct.inductionOn with
      | tmul c n =>
        have hcn : c ⊗ₜ[ℤ] n = (n • c) ⊗ₜ[ℤ] (1 : ℤ) := by
          rw [TensorProduct.smul_tmul, zsmul_eq_mul, mul_one]; rfl
        rw [hcn, heQ (n • c)]
        have hlid : lid ((n • c) ⊗ₜ[ℤ] (1 : ℤ)) = n • c := by
          change (1 : ℤ) • (n • c) = n • c; exact one_smul _ _
        change eS (Submodule.Quotient.mk (algebraMap k _ (n • c))) =
          Submodule.Quotient.mk ((lid ((n • c) ⊗ₜ[ℤ] (1 : ℤ))) • LinearMap.id)
        rw [hlid]
        change Submodule.Quotient.mk (cornerMM (BaseAlg k Λ) (BaseMod k Λ M)
          (algebraMap k (EndOp (BaseAlg k Λ) (BaseMod k Λ M)) (n • c))) =
          Submodule.Quotient.mk ((n • c) • LinearMap.id)
        rfl
      | add z₁ z₂ h₁ h₂ =>
        change eS (eQ ((u.lTensor k) (z₁ + z₂))) =
          Submodule.Quotient.mk ((lid (z₁ + z₂)) • LinearMap.id)
        rw [map_add, map_add, map_add, h₁, h₂, map_add, add_smul, Submodule.Quotient.mk_add]
        rfl
    have hbij : Function.Bijective ((fun x ↦ eS (eQ x)) ∘ (u.lTensor k)) := by
      change Function.Bijective (fun z : k ⊗[ℤ] ℤ ↦ eS (eQ ((u.lTensor k) z)))
      rw [hcomp]
      exact hunit.comp lid.bijective
    exact ((eS.bijective.comp eQ.bijective).of_comp_iff' (u.lTensor k)).mp hbij
  have hu_surj : Function.Surjective u := by
    let C := Q ⧸ LinearMap.range u
    have hC_sub : Subsingleton C := by
      refine subsingleton_of_zmod_tensor_subsingleton fun p hp ↦ ?_
      have _ : Fact p.Prime := ⟨hp⟩
      have hsurj_p : Function.Surjective (u.lTensor (ZMod p)) :=
        (hu_bij_field (ZMod p) (hunit_zmod p)).2
      have hsurj_q : Function.Surjective ((Submodule.mkQ (LinearMap.range u)).lTensor (ZMod p)) :=
        LinearMap.lTensor_surjective (ZMod p) (Submodule.mkQ_surjective _)
      refine subsingleton_of_forall_eq 0 fun y ↦ ?_
      obtain ⟨z, rfl⟩ := hsurj_q y
      obtain ⟨w, rfl⟩ := hsurj_p z
      rw [← LinearMap.lTensor_comp_apply]
      have h0 : (Submodule.mkQ (LinearMap.range u)).comp u = 0 := LinearMap.ext fun n ↦
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨n, rfl⟩
      rw [h0, LinearMap.lTensor_zero, LinearMap.zero_apply]
    intro q
    have h0 : (Submodule.Quotient.mk q : C) = 0 := hC_sub.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp h0
  have hu_inj : Function.Injective u := by
    rw [injective_iff_map_eq_zero]
    intro n hn
    have hrat := (hu_bij_field ℚ hunit_rat).1
    have h0 : (u.lTensor ℚ) ((1 : ℚ) ⊗ₜ[ℤ] n) = (u.lTensor ℚ) 0 := by
      rw [LinearMap.lTensor_tmul, hn, TensorProduct.tmul_zero, map_zero]
    have h1 := hrat h0
    have h2 : TensorProduct.rid ℤ ℚ ((1 : ℚ) ⊗ₜ[ℤ] n) = 0 := by rw [h1, map_zero]
    rw [TensorProduct.rid_tmul, zsmul_eq_mul, mul_one] at h2
    exact Int.cast_eq_zero.mp h2
  let eU : ℤ ≃ₗ[ℤ] Q := LinearEquiv.ofBijective u ⟨hu_inj, hu_surj⟩
  have hmem_sub : ∀ b : B, b - ((eU.symm (Submodule.Quotient.mk (p := I) b)) : B) ∈ EndOp.projIdeal Λ M := by
    intro b
    change b - ((eU.symm (Submodule.Quotient.mk (p := I) b)) : B) ∈ I
    rw [← Submodule.Quotient.mk_eq_zero I, Submodule.Quotient.mk_sub]
    have heq : Submodule.Quotient.mk (p := I) ((eU.symm (Submodule.Quotient.mk (p := I) b)) : B) =
        Submodule.Quotient.mk (p := I) b := eU.apply_symm_apply _
    rw [heq, sub_self]
  let ε : B →+* ℤ :=
    { toFun := fun b ↦ eU.symm (Submodule.Quotient.mk (p := I) b)
      map_one' := by
        apply eU.injective
        rw [eU.apply_symm_apply]
        change Submodule.Quotient.mk (p := I) (1 : B) = Submodule.Quotient.mk (p := I) ((1 : ℤ) : B)
        rw [Int.cast_one]
      map_zero' := by simp
      map_add' := fun b₁ b₂ ↦ by simp
      map_mul' := fun b₁ b₂ ↦ by
        apply eU.injective
        rw [eU.apply_symm_apply]
        change Submodule.Quotient.mk (p := I) (b₁ * b₂) =
          Submodule.Quotient.mk (p := I) (((eU.symm (Submodule.Quotient.mk b₁) *
            eU.symm (Submodule.Quotient.mk b₂) : ℤ) : B))
        rw [Submodule.Quotient.eq]
        let n₁ := eU.symm (Submodule.Quotient.mk (p := I) b₁)
        let n₂ := eU.symm (Submodule.Quotient.mk (p := I) b₂)
        have hdecomp : b₁ * b₂ - ((n₁ * n₂ : ℤ) : B) =
            (b₁ - (n₁ : B)) * b₂ + (n₁ : B) * (b₂ - (n₂ : B)) := by
          rw [sub_mul, mul_sub, Int.cast_mul]; abel
        change b₁ * b₂ - ((n₁ * n₂ : ℤ) : B) ∈ EndOp.projIdeal Λ M
        rw [hdecomp]
        exact Submodule.add_mem _ (projIdeal_mul_right (hmem_sub b₁) b₂)
          (Submodule.smul_mem _ (n₁ : B) (hmem_sub b₂)) }
  have hε_idem : ε (EndOp.idemE Λ M) = 0 := by
    change eU.symm (Submodule.Quotient.mk (p := I) (EndOp.idemE Λ M)) = 0
    have hmem : EndOp.idemE Λ M ∈ I := by
      change EndOp.idemE Λ M ∈ EndOp.projIdeal Λ M
      exact Submodule.subset_span ⟨1, (mul_one _).symm⟩
    rw [(Submodule.Quotient.mk_eq_zero I).mpr hmem, map_zero]
  refine ⟨ε, hε_idem, fun R _ ↦ ?_⟩
  let Φ := endOpBaseChangeEquiv (Λ := Λ) (M := M) (fun p _ ↦ hext p 0) R
  -- Define a wrapper for `AugMod ε R` with `EndOp (BaseAlg R Λ) (BaseMod R Λ M)` action via `Φ.symm`.
  let modEnd : Module (EndOp (BaseAlg R Λ) (BaseMod R Λ M)) (AugMod ε R) :=
    Module.compHom (AugMod ε R) Φ.symm.toRingHom
  have hgrade_end :
      InfiniteGrade (EndOp (BaseAlg R Λ) (BaseMod R Λ M))
        (@ModuleCat.of (EndOp (BaseAlg R Λ) (BaseMod R Λ M)) _ (AugMod ε R) _ modEnd) := by
    have hann : ∀ q : AugMod ε R, EndOp.idemE (BaseAlg R Λ) (BaseMod R Λ M) • q = 0 := by
      intro q
      change (Φ.symm (EndOp.idemE (BaseAlg R Λ) (BaseMod R Λ M))) • q = 0
      have he : Φ.symm (EndOp.idemE (BaseAlg R Λ) (BaseMod R Λ M)) =
          (1 : R) ⊗ₜ[ℤ] EndOp.idemE Λ M := by
        rw [← endOpBaseChange_idemE (Λ := Λ) (M := M) R]
        exact Φ.symm_apply_apply ((1 : R) ⊗ₜ[ℤ] EndOp.idemE Λ M)
      rw [he]
      let q' : R := q
      change baseChangeAug ε R ((1 : R) ⊗ₜ[ℤ] EndOp.idemE Λ M) * q' = 0
      dsimp only [baseChangeAug]
      erw [Algebra.TensorProduct.lift_tmul]
      change (1 : R) * (ε (EndOp.idemE Λ M) : R) * q' = 0
      rw [hε_idem, Int.cast_zero, mul_zero, zero_mul]
    have hV_ext : ∀ m : ℕ, Subsingleton (Ext
        (ModuleCat.of (BaseAlg R Λ) (BaseAlg R Λ × BaseMod R Λ M))
        (ModuleCat.of (BaseAlg R Λ) (BaseAlg R Λ × BaseMod R Λ M)) (m + 1)) := by
      intro m
      have hbase := BaseMod.ext_subsingleton_baseMod_of_zmod_fibers (Γ := Λ) (N := Λ × M) m (Λ × M)
        hext R
      let eP : BaseMod.cat R Λ (Λ × M) ≅
          ModuleCat.of (BaseAlg R Λ) (BaseAlg R Λ × BaseMod R Λ M) :=
        (prodBaseEquiv (Λ := Λ) (M := M) R).toModuleIso
      exact ext_subsingleton_of_iso eP.symm eP.symm (m + 1) hbase
    exact CornerE.infiniteGrade_of_idemE_smul_zero hV_ext hann
  exact infiniteGrade_of_ringEquiv Φ.toRingEquiv (fun b q ↦ by
    change (Φ.symm (Φ b)) • q = b • q
    rw [Φ.symm_apply_apply]) hgrade_end

end StableCharacter

end IntegralARC.Endomorphism
