module

public import IntegralARC.Endomorphism.WedgeRestriction
public import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # The two arms commute with the external tensor construction

The corner of N ⊠ L(T) is N ⊠ T. Applying the arm Hᵢ on the first factor
identifies Fᵢ(N ⊠ L(T)) with Hᵢ(N) ⊠ T, naturally in N.

Construct the comparison from right to left. On a pure tensor it sends
(x₁,x₂,x₀) ⊗ y to the three tensors xᵢ ⊗ y, viewed in the corner.
This makes naturality immediate. The only compatibility to check is
that the two algebra actions on a corner act on the two tensor factors.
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

/-- `R`-linear projection `AuxMod R A T →ₗ[R] T` sending `l ↦ eval₁Equiv (e₁ • l)`. -/
def auxModProj {T : Type u} [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T]
    [Module.Free R T] [Module.Finite R T] :
    AuxMod R A T →ₗ[R] T :=
  let e₁ : AuxAlg R A T := TriAlg2.e₁
  { toFun := fun l ↦ AuxMod.eval₁Equiv ⟨e₁ • l, by
      change e₁ • (e₁ • l) = e₁ • l
      rw [← mul_smul, TriAlg2.e₁_mul_e₁]⟩
    map_add' := fun l₁ l₂ ↦ by
      have h : (⟨e₁ • (l₁ + l₂), by
          change e₁ • (e₁ • (l₁ + l₂)) = _; rw [← mul_smul, TriAlg2.e₁_mul_e₁]⟩ :
          idemSubgroup e₁ (AuxMod R A T)) =
        ⟨e₁ • l₁, by
          change e₁ • (e₁ • l₁) = _; rw [← mul_smul, TriAlg2.e₁_mul_e₁]⟩ +
        ⟨e₁ • l₂, by
          change e₁ • (e₁ • l₂) = _; rw [← mul_smul, TriAlg2.e₁_mul_e₁]⟩ :=
        Subtype.ext (smul_add e₁ l₁ l₂)
      exact (congrArg AuxMod.eval₁Equiv h).trans (map_add _ _ _)
    map_smul' := fun r l ↦ by
      have h : (⟨e₁ • (r • l), by
          change e₁ • (e₁ • (r • l)) = _; rw [← mul_smul, TriAlg2.e₁_mul_e₁]⟩ :
          idemSubgroup e₁ (AuxMod R A T)) =
        (algebraMap R A r) • ⟨e₁ • l, by
          change e₁ • (e₁ • l) = _; rw [← mul_smul, TriAlg2.e₁_mul_e₁]⟩ := by
        apply Subtype.ext
        change e₁ • (r • l) = (⟨algebraMap R A r, 0, 0⟩ : AuxAlg R A T) • (e₁ • l)
        rw [← mul_smul]
        have ha : (⟨algebraMap R A r, 0, 0⟩ : AuxAlg R A T) * e₁ = r • e₁ :=
          TriAlg2.ext (by change algebraMap R A r * 1 = r • (1 : A); rw [mul_one, Algebra.smul_def, mul_one])
            (by change (0 : R) * 0 = r • (0 : R); simp)
            (by change op (1 : A) • (0 : DualRightMod R A T) + (0 : R) • (0 : DualRightMod R A T) = r • 0; simp)
        rw [ha, smul_assoc, smul_comm]
      exact (congrArg AuxMod.eval₁Equiv h).trans (by
        rw [map_smul, algebraMap_smul]; rfl) }

/-- `R`-linear inclusion `T →ₗ[R] AuxMod R A T` sending `t ↦ (eval₁Equiv.symm t).1`. -/
def auxModIncl {T : Type u} [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T]
    [Module.Free R T] [Module.Finite R T] :
    T →ₗ[R] AuxMod R A T :=
  let e₁ : AuxAlg R A T := TriAlg2.e₁
  let ev := AuxMod.eval₁Equiv (R := R) (A := A) (T := T)
  { toFun := fun t ↦ (ev.symm t).1
    map_add' := fun t₁ t₂ ↦ congrArg Subtype.val (map_add ev.symm t₁ t₂)
    map_smul' := fun r t ↦ by
      have h : r • t = (algebraMap R A r) • t := (algebraMap_smul A r t).symm
      have h1 := congrArg Subtype.val (map_smul ev.symm (algebraMap R A r) t)
      rw [← h] at h1
      refine h1.trans ?_
      change (⟨algebraMap R A r, 0, 0⟩ : AuxAlg R A T) • (ev.symm t).1 = _
      have ha : (⟨algebraMap R A r, 0, 0⟩ : AuxAlg R A T) = r • e₁ :=
        TriAlg2.ext (by change algebraMap R A r = r • (1 : A); rw [Algebra.smul_def, mul_one])
          (smul_zero r).symm (smul_zero r).symm
      rw [ha, smul_assoc, (ev.symm t).2]; rfl }

omit [Module.Free R A] [Module.Finite R A] in
lemma auxModProj_auxModIncl {T : Type u} [AddCommGroup T] [Module R T] [Module A T]
    [IsScalarTower R A T] [Module.Free R T] [Module.Finite R T] (t : T) :
    auxModProj R A (auxModIncl R A t) = t := by
  let e₁ : AuxAlg R A T := TriAlg2.e₁
  let ev := AuxMod.eval₁Equiv (R := R) (A := A) (T := T)
  have h : (⟨e₁ • (ev.symm t).1, by
      change e₁ • (e₁ • _) = _; rw [← mul_smul, TriAlg2.e₁_mul_e₁]⟩ :
      idemSubgroup e₁ (AuxMod R A T)) = ev.symm t :=
    Subtype.ext (ev.symm t).2
  exact (congrArg ev h).trans (ev.apply_symm_apply t)

omit [Module.Free R A] [Module.Finite R A] in
lemma auxModIncl_auxModProj {T : Type u} [AddCommGroup T] [Module R T] [Module A T]
    [IsScalarTower R A T] [Module.Free R T] [Module.Finite R T] (l : AuxMod R A T) :
    auxModIncl R A (auxModProj R A l) = (TriAlg2.e₁ : AuxAlg R A T) • l := by
  let e₁ : AuxAlg R A T := TriAlg2.e₁
  let ev := AuxMod.eval₁Equiv (R := R) (A := A) (T := T)
  exact congrArg Subtype.val (ev.symm_apply_apply
    ⟨e₁ • l, by change e₁ • (e₁ • l) = _; rw [← mul_smul, TriAlg2.e₁_mul_e₁]⟩)

omit [Module.Free R A] [Module.Finite R A] in
lemma auxModProj_auxCorner1 {T : Type u} [AddCommGroup T] [Module R T] [Module A T]
    [IsScalarTower R A T] [Module.Free R T] [Module.Finite R T] (b : A) (l : AuxMod R A T) :
    auxModProj R A ((auxCorner1 b : AuxAlg R A T) • l) = b • auxModProj R A l := by
  let e₁ : AuxAlg R A T := TriAlg2.e₁
  let ev := AuxMod.eval₁Equiv (R := R) (A := A) (T := T)
  have h : (⟨e₁ • ((auxCorner1 b : AuxAlg R A T) • l), by
      change e₁ • (e₁ • _) = _; rw [← mul_smul, TriAlg2.e₁_mul_e₁]⟩ :
      idemSubgroup e₁ (AuxMod R A T)) =
    b • ⟨e₁ • l, by
      change e₁ • (e₁ • l) = _; rw [← mul_smul, TriAlg2.e₁_mul_e₁]⟩ := by
    apply Subtype.ext
    change e₁ • ((auxCorner1 b : AuxAlg R A T) • l) = (auxCorner1 b : AuxAlg R A T) • (e₁ • l)
    rw [← mul_smul, ← mul_smul, auxCorner1_e₁_mul, auxCorner1_mul_eq]
    simp [e₁, TriAlg2.e₁]
  exact (congrArg ev h).trans (map_smul ev b _)

/-- Canonical `R`-linear equivalence `CornerMod (N₁ ⊠ AuxMod T) ≃ₗ[R] N₁ ⊗[R] T` compatible with
both `A`-actions and natural in `N₁`. -/
def cornerBoxEquiv {T : Type u} [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T]
    [Module.Free R T] [Module.Finite R T]
    (N₁ : Type u) [AddCommGroup N₁] [Module R N₁] [Module A N₁] [IsScalarTower R A N₁] :
    CornerMod R A T (BoxMod R A (AuxAlg R A T) N₁ (AuxMod R A T)) ≃ₗ[R] (N₁ ⊗[R] T) where
  toFun x := (auxModProj R A).lTensor N₁ x.val.val
  invFun v := ⟨⟨(auxModIncl R A).lTensor N₁ v⟩, by
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ =>
      have hv : (⟨(auxModIncl R A).lTensor N₁ (v₁ + v₂)⟩ :
          BoxMod R A (AuxAlg R A T) N₁ (AuxMod R A T)) =
        ⟨(auxModIncl R A).lTensor N₁ v₁⟩ + ⟨(auxModIncl R A).lTensor N₁ v₂⟩ :=
        BoxMod.ext (map_add _ v₁ v₂)
      rw [hv, smul_add, h₁, h₂]
    | tmul n₁ t =>
      change ((1 : A) ⊗ₜ[R] (TriAlg2.e₁ : AuxAlg R A T)) •
        (⟨n₁ ⊗ₜ[R] ((AuxMod.eval₁Equiv (R := R) (A := A) (T := T)).symm t).1⟩ :
          BoxMod R A (AuxAlg R A T) N₁ (AuxMod R A T)) = _
      rw [BoxMod.smul_tmul, one_smul, ((AuxMod.eval₁Equiv (R := R) (A := A) (T := T)).symm t).2]
      rfl⟩
  left_inv x := by
    apply CornerMod.ext; apply BoxMod.ext
    have hcomp : ∀ w : N₁ ⊗[R] AuxMod R A T,
        (auxModIncl R A).lTensor N₁ ((auxModProj R A).lTensor N₁ w) =
          (((1 : A) ⊗ₜ[R] (TriAlg2.e₁ : AuxAlg R A T)) •
            (⟨w⟩ : BoxMod R A (AuxAlg R A T) N₁ (AuxMod R A T))).val := by
      intro w
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ h₁ h₂ =>
        have hw : (⟨w₁ + w₂⟩ : BoxMod R A (AuxAlg R A T) N₁ (AuxMod R A T)) = ⟨w₁⟩ + ⟨w₂⟩ := rfl
        rw [map_add, map_add, hw, smul_add]
        exact congrArg₂ (· + ·) h₁ h₂
      | tmul n₁ l =>
        rw [BoxMod.smul_tmul, one_smul]
        change n₁ ⊗ₜ[R] auxModIncl R A (auxModProj R A l) = n₁ ⊗ₜ[R] ((TriAlg2.e₁ : AuxAlg R A T) • l)
        rw [auxModIncl_auxModProj]
    exact (hcomp x.val.val).trans (congrArg BoxMod.val x.idem)
  right_inv v := by
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ =>
      change (auxModProj R A).lTensor N₁ ((auxModIncl R A).lTensor N₁ (v₁ + v₂)) = v₁ + v₂
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | tmul n₁ t =>
      change n₁ ⊗ₜ[R] auxModProj R A (auxModIncl R A t) = n₁ ⊗ₜ[R] t
      rw [auxModProj_auxModIncl]
  map_add' x y := map_add ((auxModProj R A).lTensor N₁) x.val.val y.val.val
  map_smul' r x := by
    have h : (r • x).val.val = r • x.val.val := by
      change (((algebraMap R A r) ⊗ₜ[R] TriAlg2.e₁) • x.val).val = r • x.val.val
      have ha : (algebraMap R A r : A) ⊗ₜ[R] (TriAlg2.e₁ : AuxAlg R A T) =
          r • ((1 : A) ⊗ₜ[R] (TriAlg2.e₁ : AuxAlg R A T)) := by
        rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
      rw [ha, smul_assoc, x.idem]; rfl
    change (auxModProj R A).lTensor N₁ (r • x).val.val = r • ((auxModProj R A).lTensor N₁ x.val.val)
    rw [h, map_smul]

/-- Left multiplication by `a : A` as an `R`-linear endomorphism of an `A`-module. -/
def leftMulLin {N₁ : Type u} [AddCommGroup N₁] [Module R N₁] [Module A N₁] [IsScalarTower R A N₁]
    (a : A) : N₁ →ₗ[R] N₁ where
  toFun n := a • n
  map_add' := smul_add a
  map_smul' r n := by
    rw [RingHom.id_apply, ← algebraMap_smul A r n, ← algebraMap_smul A r (a • n),
      ← mul_smul, ← mul_smul, Algebra.commutes]

omit [Module.Free R A] [Module.Finite R A] in
lemma cornerBoxEquiv_smul {T : Type u} [AddCommGroup T] [Module R T] [Module A T]
    [IsScalarTower R A T] [Module.Free R T] [Module.Finite R T]
    (N₁ : Type u) [AddCommGroup N₁] [Module R N₁] [Module A N₁] [IsScalarTower R A N₁]
    (a : A) (x : CornerMod R A T (BoxMod R A (AuxAlg R A T) N₁ (AuxMod R A T))) :
    cornerBoxEquiv R A N₁ (a • x) =
      LinearMap.rTensor T (leftMulLin R A a) (cornerBoxEquiv R A N₁ x) := by
  let e₁ : AuxAlg R A T := TriAlg2.e₁
  have hstep : ∀ w : N₁ ⊗[R] AuxMod R A T,
      (auxModProj R A).lTensor N₁ (((a ⊗ₜ[R] e₁) •
        (⟨w⟩ : BoxMod R A (AuxAlg R A T) N₁ (AuxMod R A T))).val) =
      LinearMap.rTensor T (leftMulLin R A a) ((auxModProj R A).lTensor N₁ w) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ hw₁ hw₂ =>
      have hw : (⟨w₁ + w₂⟩ : BoxMod R A (AuxAlg R A T) N₁ (AuxMod R A T)) = ⟨w₁⟩ + ⟨w₂⟩ := rfl
      rw [hw, smul_add]
      change (auxModProj R A).lTensor N₁
        (((a ⊗ₜ[R] e₁) • (⟨w₁⟩ : BoxMod R A (AuxAlg R A T) N₁ (AuxMod R A T))).val +
         ((a ⊗ₜ[R] e₁) • (⟨w₂⟩ : BoxMod R A (AuxAlg R A T) N₁ (AuxMod R A T))).val) =
        LinearMap.rTensor T (leftMulLin R A a) ((auxModProj R A).lTensor N₁ (w₁ + w₂))
      rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) hw₁ hw₂
    | tmul n₁ l =>
      rw [BoxMod.smul_tmul]
      change (a • n₁) ⊗ₜ[R] auxModProj R A (e₁ • l) =
        (a • n₁) ⊗ₜ[R] auxModProj R A l
      congr 1
      have h1 := auxModProj_auxCorner1 R A (T := T) 1 l
      rw [one_smul] at h1
      exact h1
  exact hstep x.val.val

omit [Module.Free R A] [Module.Finite R A] in
lemma cornerBoxEquiv_act2 {T : Type u} [AddCommGroup T] [Module R T] [Module A T]
    [IsScalarTower R A T] [Module.Free R T] [Module.Finite R T]
    (N₁ : Type u) [AddCommGroup N₁] [Module R N₁] [Module A N₁] [IsScalarTower R A N₁]
    (b : A) (x : CornerMod R A T (BoxMod R A (AuxAlg R A T) N₁ (AuxMod R A T))) :
    cornerBoxEquiv R A N₁ (CornerMod.act2 b x) =
      LinearMap.lTensor N₁ (leftMulLin R A b) (cornerBoxEquiv R A N₁ x) := by
  have hstep : ∀ w : N₁ ⊗[R] AuxMod R A T,
      (auxModProj R A).lTensor N₁ ((((1 : A) ⊗ₜ[R] (auxCorner1 b : AuxAlg R A T)) •
        (⟨w⟩ : BoxMod R A (AuxAlg R A T) N₁ (AuxMod R A T))).val) =
      LinearMap.lTensor N₁ (leftMulLin R A b) ((auxModProj R A).lTensor N₁ w) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ hw₁ hw₂ =>
      have hw : (⟨w₁ + w₂⟩ : BoxMod R A (AuxAlg R A T) N₁ (AuxMod R A T)) = ⟨w₁⟩ + ⟨w₂⟩ := rfl
      rw [hw, smul_add]
      change (auxModProj R A).lTensor N₁
        ((((1 : A) ⊗ₜ[R] (auxCorner1 b : AuxAlg R A T)) • (⟨w₁⟩ : BoxMod R A (AuxAlg R A T) N₁ (AuxMod R A T))).val +
         (((1 : A) ⊗ₜ[R] (auxCorner1 b : AuxAlg R A T)) • (⟨w₂⟩ : BoxMod R A (AuxAlg R A T) N₁ (AuxMod R A T))).val) =
        LinearMap.lTensor N₁ (leftMulLin R A b) ((auxModProj R A).lTensor N₁ (w₁ + w₂))
      rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) hw₁ hw₂
    | tmul n₁ l =>
      rw [BoxMod.smul_tmul, one_smul]
      change n₁ ⊗ₜ[R] auxModProj R A ((auxCorner1 b : AuxAlg R A T) • l) = n₁ ⊗ₜ[R] (b • auxModProj R A l)
      rw [auxModProj_auxCorner1]
  exact hstep x.val.val

/-- Distribute the tensor product over the three coordinates of an arm. -/
def armTensor {X N T Z : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup N] [Module R N] [AddCommGroup T] [Module R T] [AddCommGroup Z] [Module R Z]
    (e : X ≃ₗ[R] N × N × N) (f : N ⊗[R] T ≃ₗ[R] Z) :
    X ⊗[R] T ≃ₗ[R] Z × Z × Z :=
  e.rTensor T ≪≫ₗ TensorProduct.prodLeft R R N (N × N) T ≪≫ₗ
    f.prodCongr (TensorProduct.prodLeft R R N N T ≪≫ₗ f.prodCongr f)

omit [Module.Free R A] [Module.Finite R A] in
private lemma cornerBox_tmul {T : Type u} [AddCommGroup T] [Module R T] [Module A T]
    [IsScalarTower R A T] [Module.Free R T] [Module.Finite R T]
    {N : Type u} [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (a b : A) (n : N) (t : T) :
    (cornerBoxEquiv R A (T := T) N).symm ((a • n) ⊗ₜ[R] (b • t)) =
      a • CornerMod.act2 b ((cornerBoxEquiv R A (T := T) N).symm (n ⊗ₜ[R] t)) := by
  apply (cornerBoxEquiv R A (T := T) N).injective
  rw [cornerBoxEquiv_smul, cornerBoxEquiv_act2, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  rfl

/-- To check an additive identity on a box product, it suffices to check pure tensors. -/
private lemma box_induction {S B X T : Type u} [Ring S] [Algebra R S] [Ring B] [Algebra R B]
    [AddCommGroup X] [Module R X] [Module S X] [IsScalarTower R S X]
    [AddCommGroup T] [Module R T] [Module B T] [IsScalarTower R B T]
    {P : BoxMod R S B X T → Prop} (x : BoxMod R S B X T)
    (tmul : ∀ u v, P ⟨u ⊗ₜ[R] v⟩) (add : ∀ u v, P u → P v → P (u + v)) : P x := by
  obtain ⟨x⟩ := x
  induction x using TensorProduct.inductionOn with
  | tmul u v => exact tmul u v
  | add u v hu hv => exact add ⟨u⟩ ⟨v⟩ hu hv

section
variable (N : Type u) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

section FirstArm
omit [Module.Free R A] [Module.Finite R A]

/-- The comparison sends a pure tensor to its three corner coordinates. -/
def arm1BoxEquiv :
    BoxMod R (WedgeAlg R A) A (Arm1Obj R A ε N) (AugModR R A ε) ≃ₗ[R]
      F1Obj R A ε (BoxMod R A (AlgJ₁ R A ε) N (ModL₁ R A ε)) :=
  BoxMod.valLinearEquiv ≪≫ₗ
    armTensor R ArmObj.toProdEquiv (cornerBoxEquiv R A (T := AugModR R A ε) N).symm ≪≫ₗ
    ArmObj.toProdEquiv.symm ≪≫ₗ
    { toFun := fun x ↦ ⟨x⟩
      invFun := F1Obj.val
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

lemma arm1BoxEquiv_tmul (x : Arm1Obj R A ε N) (y : AugModR R A ε) :
    arm1BoxEquiv R A ε N ⟨x ⊗ₜ[R] y⟩ =
      let e := (cornerBoxEquiv R A (T := AugModR R A ε) N).symm
      ⟨⟨e (x.x₁ ⊗ₜ[R] y), e (x.x₂ ⊗ₜ[R] y), e (x.x₀ ⊗ₜ[R] y)⟩⟩ := by
  rfl

lemma arm1BoxEquiv_smul (a : AlgA₀ R A)
    (x : BoxMod R (WedgeAlg R A) A (Arm1Obj R A ε N) (AugModR R A ε)) :
    arm1BoxEquiv R A ε N (a • x) = a • arm1BoxEquiv R A ε N x := by
  induction a using TensorProduct.inductionOn with
  | add a a' ha ha' => rw [add_smul, map_add, ha, ha', add_smul]
  | tmul w b =>
    induction x using box_induction R with
    | add x x' hx hx' => rw [smul_add, map_add, hx, hx', map_add, smul_add]
    | tmul x y =>
      rw [BoxMod.smul_tmul, arm1BoxEquiv_tmul, arm1BoxEquiv_tmul]
      let e := (cornerBoxEquiv R A (T := AugModR R A ε) N).symm
      apply F1Obj.ext
      apply ArmObj.ext
      · exact cornerBox_tmul R A (w.s₁) b x.x₁ y
      · exact cornerBox_tmul R A (algebraMap R A (ε w.s₂)) b x.x₂ y
      · change e ((w.u₁.val • x.x₁ + algebraMap R A (ε w.u₂.val) • x.x₂ +
          algebraMap R A w.s₀ • x.x₀) ⊗ₜ[R] (b • y)) = _
        simp only [e, add_tmul, map_add, cornerBox_tmul]
        rfl

/-- The corner comparison is linear over the algebra of the common vertex. -/
def arm1BoxLinearEquiv :
    BoxMod R (WedgeAlg R A) A (Arm1Obj R A ε N) (AugModR R A ε) ≃ₗ[AlgA₀ R A]
      F1Obj R A ε (BoxMod R A (AlgJ₁ R A ε) N (ModL₁ R A ε)) where
  toAddEquiv := (arm1BoxEquiv R A ε N).toAddEquiv
  map_smul' := arm1BoxEquiv_smul R A ε N

/-- Component of the comparison on the module category. -/
def arm1Component (X : ModuleCat.{u} A) :
    (BoxMod.rightFunctor R A (AlgJ₁ R A ε) (ModL₁ R A ε) ⋙ functorF₁ R A ε).obj X ≅
      (armFunctor₁ R A ε ⋙ BoxMod.rightFunctor R (WedgeAlg R A) A (AugModR R A ε)).obj X := by
  let : Module R X := Module.compHom X (algebraMap R A)
  let : IsScalarTower R A X := ⟨fun r a x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let e := (arm1BoxLinearEquiv R A ε X).symm.trans
    (boxModCompHomEquiv R (WedgeAlg R A) A (Arm1Obj R A ε X) (AugModR R A ε))
  exact e.toModuleIso

/-- Tensoring the arm by the second factor is natural in the first module. -/
def natIsoF₁ :
    BoxMod.rightFunctor R A (AlgJ₁ R A ε) (ModL₁ R A ε) ⋙ functorF₁ R A ε ≅
      armFunctor₁ R A ε ⋙ BoxMod.rightFunctor R (WedgeAlg R A) A (AugModR R A ε) := by
  symm
  refine NatIso.ofComponents (fun X ↦ (arm1Component R A ε X).symm) ?_
  intro X Y f
  apply ModuleCat.hom_ext
  apply LinearMap.toAddMonoidHom_injective
  apply boxRight_ext_hom R (WedgeAlg R A) A ((armFunctor₁ R A ε).obj X) (AugModR R A ε)
  intro x y
  rfl

end FirstArm

/-- The comparison sends a pure tensor to its three corner coordinates. -/
def arm2BoxEquiv :
    BoxMod R (WedgeAlg R A) A (Arm2Obj R A ε N) (CoindRegular R A) ≃ₗ[R]
      F2Obj R A ε (BoxMod R A (AlgJ₂ R A) N (ModL₂ R A)) :=
  BoxMod.valLinearEquiv ≪≫ₗ
    armTensor R ArmObj.toProdEquiv (cornerBoxEquiv R A (T := CoindRegular R A) N).symm ≪≫ₗ
    ArmObj.toProdEquiv.symm ≪≫ₗ
    { toFun := fun x ↦ ⟨x⟩
      invFun := F2Obj.val
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

lemma arm2BoxEquiv_tmul (x : Arm2Obj R A ε N) (y : CoindRegular R A) :
    arm2BoxEquiv R A ε N ⟨x ⊗ₜ[R] y⟩ =
      let e := (cornerBoxEquiv R A (T := CoindRegular R A) N).symm
      ⟨⟨e (x.x₁ ⊗ₜ[R] y), e (x.x₂ ⊗ₜ[R] y), e (x.x₀ ⊗ₜ[R] y)⟩⟩ := by
  rfl

lemma arm2BoxEquiv_smul (a : AlgA₀ R A)
    (x : BoxMod R (WedgeAlg R A) A (Arm2Obj R A ε N) (CoindRegular R A)) :
    arm2BoxEquiv R A ε N (a • x) = a • arm2BoxEquiv R A ε N x := by
  induction a using TensorProduct.inductionOn with
  | add a a' ha ha' => rw [add_smul, map_add, ha, ha', add_smul]
  | tmul w b =>
    induction x using box_induction R with
    | add x x' hx hx' => rw [smul_add, map_add, hx, hx', map_add, smul_add]
    | tmul x y =>
      rw [BoxMod.smul_tmul, arm2BoxEquiv_tmul, arm2BoxEquiv_tmul]
      let e := (cornerBoxEquiv R A (T := CoindRegular R A) N).symm
      apply F2Obj.ext
      apply ArmObj.ext
      · exact cornerBox_tmul R A (algebraMap R A (ε w.s₁)) b x.x₁ y
      · exact cornerBox_tmul R A (w.s₂) b x.x₂ y
      · change e ((algebraMap R A (ε w.u₁.val) • x.x₁ + w.u₂.val • x.x₂ +
          algebraMap R A w.s₀ • x.x₀) ⊗ₜ[R] (b • y)) = _
        simp only [e, add_tmul, map_add, cornerBox_tmul]
        rfl

/-- The corner comparison is linear over the algebra of the common vertex. -/
def arm2BoxLinearEquiv :
    BoxMod R (WedgeAlg R A) A (Arm2Obj R A ε N) (CoindRegular R A) ≃ₗ[AlgA₀ R A]
      F2Obj R A ε (BoxMod R A (AlgJ₂ R A) N (ModL₂ R A)) where
  toAddEquiv := (arm2BoxEquiv R A ε N).toAddEquiv
  map_smul' := arm2BoxEquiv_smul R A ε N

/-- Component of the comparison on the module category. -/
def arm2Component (X : ModuleCat.{u} A) :
    (BoxMod.rightFunctor R A (AlgJ₂ R A) (ModL₂ R A) ⋙ functorF₂ R A ε).obj X ≅
      (armFunctor₂ R A ε ⋙ BoxMod.rightFunctor R (WedgeAlg R A) A (CoindRegular R A)).obj X := by
  let : Module R X := Module.compHom X (algebraMap R A)
  let : IsScalarTower R A X := ⟨fun r a x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let e := (arm2BoxLinearEquiv R A ε X).symm.trans
    (boxModCompHomEquiv R (WedgeAlg R A) A (Arm2Obj R A ε X) (CoindRegular R A))
  exact e.toModuleIso

/-- Tensoring the arm by the second factor is natural in the first module. -/
def natIsoF₂ :
    BoxMod.rightFunctor R A (AlgJ₂ R A) (ModL₂ R A) ⋙ functorF₂ R A ε ≅
      armFunctor₂ R A ε ⋙ BoxMod.rightFunctor R (WedgeAlg R A) A (CoindRegular R A) := by
  symm
  refine NatIso.ofComponents (fun X ↦ (arm2Component R A ε X).symm) ?_
  intro X Y f
  apply ModuleCat.hom_ext
  apply LinearMap.toAddMonoidHom_injective
  apply boxRight_ext_hom R (WedgeAlg R A) A ((armFunctor₂ R A ε).obj X) (CoindRegular R A)
  intro x y
  rfl

end

end NaturalIsos

end Core

end IntegralARC.Endomorphism.Wedge
