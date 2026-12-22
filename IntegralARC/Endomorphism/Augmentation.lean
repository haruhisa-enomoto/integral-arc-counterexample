module

public import IntegralARC.BaseChange.ExtTransport
public import IntegralARC.BaseChange.IntegralBaseChange
public import IntegralARC.Endomorphism.InfiniteGrade
public import IntegralARC.Endomorphism.AugMod
public import Mathlib.RingTheory.SimpleModule.Basic

/-! # The rank-one augmentation module

For a ring map `ε : Δ → ℤ`, extension of scalars takes the augmentation lattice
to the base ring with action through the induced augmentation. Its endomorphisms
are scalars. Over a field it is simple, and it is injective if the augmentation
splits on the right.
-/

@[expose] public noncomputable section

namespace IntegralARC.Endomorphism

open CategoryTheory CategoryTheory.Abelian IntegralARC.BaseChange
open scoped TensorProduct

universe u

variable {Δ : Type} [Ring Δ] (ε : Δ →+* ℤ) (R : Type u) [CommRing R]

local notation "L" => AugModR ℤ Δ ε.toIntAlgHom

@[simp]
lemma baseChangeAug_tmul (r : R) (a : Δ) :
    baseChangeAug ε R (r ⊗ₜ[ℤ] a) = r * (ε a : R) := by
  dsimp only [baseChangeAug]
  erw [Algebra.TensorProduct.lift_tmul]
  rfl

/-- Extension of the augmentation lattice. The inverse sends `r` to `r ⊗ 1`. -/
def baseModAugEquiv : BaseMod R Δ L ≃ₗ[BaseAlg R Δ] AugMod ε R := by
  let e : R ≃ₗ[R] BaseMod R Δ L := (TensorProduct.AlgebraTensorModule.rid ℤ R R).symm.trans
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R)
      AugModR.toRLinearEquiv.symm).trans BaseMod.toTensorEquiv.symm)
  refine LinearEquiv.symm { __ := e.toAddEquiv, map_smul' := ?_ }
  intro a r
  let s : R := r
  change e (baseChangeAug ε R a * s) = a • e s
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, add_mul, map_add, add_smul, ha, hb]
  | tmul t d =>
    rw [baseChangeAug_tmul]
    change (⟨(t * (ε d : R) * s) ⊗ₜ[ℤ] (⟨1⟩ : L)⟩ : BaseMod R Δ L) =
      (t ⊗ₜ[ℤ] d) • (⟨s ⊗ₜ[ℤ] (⟨1⟩ : L)⟩ : BaseMod R Δ L)
    rw [BaseMod.smul_tmul, show d • (⟨1⟩ : L) = ε d • (⟨1⟩ : L) from rfl]
    apply BaseMod.ext
    change _ ⊗ₜ[ℤ] _ = (t * s) ⊗ₜ[ℤ] (ε d • (⟨1⟩ : L))
    rw [← TensorProduct.smul_tmul, zsmul_eq_mul]
    congr 1
    ring

/-- A change of notation from the lattice to the fibre over `ℤ`. -/
def augIntEquiv : L ≃+ AugMod ε ℤ := AugModR.toRLinearEquiv.toAddEquiv

lemma augIntEquiv_smul (a : Δ) (m : L) :
    augIntEquiv ε (a • m) =
      (Algebra.TensorProduct.lid ℤ Δ).symm a • augIntEquiv ε m := by
  change ε a * m.val = baseChangeAug ε ℤ (1 ⊗ₜ[ℤ] a) * m.val
  simp

lemma augGrade_int_iff :
    InfiniteGrade Δ (ModuleCat.of Δ L) ↔
      InfiniteGrade (BaseAlg ℤ Δ) (ModuleCat.of (BaseAlg ℤ Δ) (AugMod ε ℤ)) := by
  let e := (Algebra.TensorProduct.lid ℤ Δ).symm.toRingEquiv
  exact forall_congr' fun n ↦ ext_subsingleton_iff_of_ringEquiv e
    (augIntEquiv ε) (augIntEquiv_smul ε) e.toAddEquiv e.map_mul n

lemma augSelf_int_iff (n : ℕ) :
    Subsingleton (Ext (ModuleCat.of Δ L) (ModuleCat.of Δ L) n) ↔
    Subsingleton (Ext (ModuleCat.of (BaseAlg ℤ Δ) (AugMod ε ℤ))
      (ModuleCat.of (BaseAlg ℤ Δ) (AugMod ε ℤ)) n) :=
  ext_subsingleton_iff_of_ringEquiv (Algebra.TensorProduct.lid ℤ Δ).symm.toRingEquiv
    (augIntEquiv ε) (augIntEquiv_smul ε) (augIntEquiv ε) (augIntEquiv_smul ε) n

/-- Evaluation at one identifies every endomorphism with a scalar. -/
def endAugEquiv : Module.End (BaseAlg R Δ) (AugMod ε R) ≃+* R := by
  let val (x : AugMod ε R) : R := x
  let one : AugMod ε R := (1 : R)
  have h (f : Module.End (BaseAlg R Δ) (AugMod ε R)) (x : AugMod ε R) :
      val (f x) = val x * val (f one) := by
    have hx : val x • one = x := mul_one (val x)
    exact (congrArg (fun y ↦ val (f y)) hx.symm).trans
      (congrArg val (map_smul (f.restrictScalars R) (val x) one))
  exact
    { toFun f := val (f one)
      invFun r :=
        { toFun := fun x ↦ val x * r
          map_add' := fun x y ↦ add_mul (val x) (val y) r
          map_smul' := fun a x ↦ mul_assoc (baseChangeAug ε R a) (val x) r }
      left_inv f := LinearMap.ext fun x ↦ (h f x).symm
      right_inv r := one_mul r
      map_mul' f g := (h f (g one)).trans (mul_comm _ _)
      map_add' _ _ := rfl }

section Field

variable {k A M : Type u} [Field k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- Every line over the ground field is simple as an algebra module. -/
lemma simple_of_line (v : M ≃ₗ[k] k) : IsSimpleModule A M := by
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr
    ⟨v.surjective.nontrivial, fun x hx y ↦ ⟨algebraMap k A (v y / v x), ?_⟩⟩
  apply v.injective
  change v (algebraMap k A (v y / v x) • x) = v y
  rw [algebraMap_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ (v.map_ne_zero_iff.mpr hx)]

/-- If a right eigenvector for the augmentation acts as the identity on M,
every vector-space extension of a map into M can be made A-linear by
precomposing with this eigenvector. -/
lemma injective_of_right_splitting (ε : A →ₐ[k] k) (e : A)
    (he : ∀ a, e * a = ε a • e) (hm : ∀ m : M, e • m = m) : Module.Injective A M := by
  have action (a : A) (x : M) : a • x = ε a • x := by
    calc
      _ = e • (a • x) := (hm _).symm
      _ = _ := by rw [← mul_smul, he, smul_assoc, hm]
  refine ⟨fun {X Y} _ _ _ _ f hf g ↦ ?_⟩
  let _ : Module k X := Module.compHom X (algebraMap k A)
  let _ : Module k Y := Module.compHom Y (algebraMap k A)
  let _ : IsScalarTower k A X := ⟨fun c a x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let _ : IsScalarTower k A Y := ⟨fun c a y ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective
    (f.restrictScalars k) (LinearMap.ker_eq_bot.mpr hf)
  let h := (g.restrictScalars k).comp r
  refine ⟨{ toFun := fun y ↦ h (e • y)
            map_add' := fun a b ↦ by rw [smul_add, map_add]
            map_smul' := fun a y ↦ by
              change h (e • a • y) = a • h (e • y)
              rw [← mul_smul, he, smul_assoc, map_smul, action] }, ?_⟩
  intro x
  change h (e • f x) = g x
  rw [← map_smul]
  change (g.restrictScalars k) (r ((f.restrictScalars k) (e • x))) = g x
  rw [← LinearMap.comp_apply r, hr, LinearMap.id_apply]
  exact (map_smul g e x).trans (hm _)

end Field

variable (k : Type u) [Field k]

lemma isSimpleModule_augMod : IsSimpleModule (BaseAlg k Δ) (AugMod ε k) :=
  simple_of_line (k := k) (A := k ⊗[ℤ] Δ) (M := AugMod ε k) (LinearEquiv.refl k k)

/-- The right splitting of the augmentation extends to every field fibre. -/
lemma injective_augMod_of_right_idem (e : Δ) (hε : ε e = 1)
    (hmul : ∀ x : Δ, e * x = ε x • e) : Module.Injective (BaseAlg k Δ) (AugMod ε k) := by
  let u : BaseAlg k Δ := (1 : k) ⊗ₜ[ℤ] e
  have hu (a : BaseAlg k Δ) : u * a = baseChangeAug ε k a • u := by
    induction a using TensorProduct.inductionOn with
    | add a b ha hb => rw [mul_add, map_add, add_smul, ha, hb]
    | tmul r x =>
      dsimp only [u]
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hmul, baseChangeAug_tmul,
        ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        zsmul_eq_mul, mul_comm]
  apply injective_of_right_splitting (baseChangeAug ε k) u hu
  intro c
  let b : k := c
  change baseChangeAug ε k ((1 : k) ⊗ₜ[ℤ] e) * b = b
  simp [hε]

end IntegralARC.Endomorphism
