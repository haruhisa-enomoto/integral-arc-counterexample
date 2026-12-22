module

public import IntegralARC.Endomorphism.WedgeData

/-! # Restriction to the corner and the two exact functors

On A ⊗ J(T)-modules take the first corner of J(T) and apply an arm Hᵢ
to the first tensor factor. The residual A-action commutes with the W-action.
The balanced maps below give the action of each arrow in the triangular
algebra.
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

/-- Embedding `a ↦ ⟨a, 0, 0⟩` of `A` into the `(1,1)` corner of `AuxAlg R A T`. -/
def auxCorner1 {R A T : Type u} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T]
    (a : A) : AuxAlg R A T :=
  ⟨a, 0, 0⟩

lemma auxCorner1_mul_eq {R A T : Type u} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T]
    (b : A) (j : AuxAlg R A T) :
    (auxCorner1 b : AuxAlg R A T) * j = auxCorner1 (b * j.s) := by
  apply TriAlg2.ext
  · rfl
  · exact zero_mul j.t
  · change op j.s • (0 : DualRightMod R A T) + (0 : R) • j.u = 0
    rw [smul_zero, zero_smul, add_zero]

lemma auxCorner1_one {R A T : Type u} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T] :
    (auxCorner1 1 : AuxAlg R A T) = TriAlg2.e₁ := rfl

lemma auxCorner1_e₁_mul {R A T : Type u} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T]
    (b : A) :
    (TriAlg2.e₁ : AuxAlg R A T) * auxCorner1 b = auxCorner1 b := by
  rw [← auxCorner1_one, auxCorner1_mul_eq, one_mul]; rfl

/-- The `e₁`-corner subgroup `{v ∈ N | (1 ⊗ₜ e₁) • v = v}` of an `(A ⊗[R] AuxAlg R A T)`-module,
equipped with its first-factor `A`-module structure (`a ⊗ₜ e₁`). -/
structure CornerMod (T : Type u) [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T]
    (N : Type u) [AddCommGroup N] [Module (A ⊗[R] AuxAlg R A T) N] : Type u where
  val : N
  idem : ((1 : A) ⊗ₜ[R] (TriAlg2.e₁ : AuxAlg R A T)) • val = val

namespace CornerMod

variable {R A} {T : Type u} [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T]
variable {N : Type u} [AddCommGroup N] [Module (A ⊗[R] AuxAlg R A T) N]

@[ext]
lemma ext {x y : CornerMod R A T N} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance instAddCommGroup : AddCommGroup (CornerMod R A T N) where
  zero := ⟨0, smul_zero _⟩
  add x y := ⟨x.val + y.val, by rw [smul_add, x.idem, y.idem]⟩
  neg x := ⟨-x.val, by rw [smul_neg, x.idem]⟩
  sub x y := ⟨x.val - y.val, by rw [smul_sub, x.idem, y.idem]⟩
  nsmul n x := ⟨n • x.val, by rw [smul_comm, x.idem]⟩
  zsmul z x := ⟨z • x.val, by rw [smul_comm, x.idem]⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  add_comm _ _ := ext (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (by
    change Int.ofNat n.succ • x.val = Int.ofNat n • x.val + x.val
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n x := ext (by
    change Int.negSucc n • x.val = -(Int.ofNat n.succ • x.val)
    rw [Int.ofNat_eq_natCast, natCast_zsmul]; exact negSucc_zsmul _ _)

/-- First-factor `A`-module structure: `a • x = (a ⊗ₜ e₁) • x`. -/
instance instModuleA : Module A (CornerMod R A T N) where
  smul a x := ⟨(a ⊗ₜ[R] (TriAlg2.e₁ : AuxAlg R A T)) • x.val, by
    rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, TriAlg2.e₁_mul_e₁]⟩
  one_smul x := ext x.idem
  mul_smul a b x := ext (by
    change ((a * b) ⊗ₜ[R] (TriAlg2.e₁ : AuxAlg R A T)) • x.val =
      (a ⊗ₜ[R] (TriAlg2.e₁ : AuxAlg R A T)) • ((b ⊗ₜ[R] (TriAlg2.e₁ : AuxAlg R A T)) • x.val)
    rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, TriAlg2.e₁_mul_e₁])
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul a b x := ext (by
    change ((a + b) ⊗ₜ[R] (TriAlg2.e₁ : AuxAlg R A T)) • x.val = _
    rw [TensorProduct.add_tmul, add_smul]; rfl)
  zero_smul x := ext (by
    change ((0 : A) ⊗ₜ[R] (TriAlg2.e₁ : AuxAlg R A T)) • x.val = 0
    rw [TensorProduct.zero_tmul, zero_smul])

/-- `R`-module structure via `algebraMap R A`. -/
instance instModuleR : Module R (CornerMod R A T N) :=
  Module.compHom (CornerMod R A T N) (algebraMap R A)

instance instScalarTower : IsScalarTower R A (CornerMod R A T N) where
  smul_assoc r a x := ext (by
    change ((r • a) ⊗ₜ[R] (TriAlg2.e₁ : AuxAlg R A T)) • x.val =
      ((algebraMap R A r) ⊗ₜ[R] (TriAlg2.e₁ : AuxAlg R A T)) •
        ((a ⊗ₜ[R] (TriAlg2.e₁ : AuxAlg R A T)) • x.val)
    rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, TriAlg2.e₁_mul_e₁, Algebra.smul_def])

/-- Second-factor `A`-action `act2 b x := (1 ⊗ₜ ⟨b, 0, 0⟩) • x`. -/
def act2 (b : A) (x : CornerMod R A T N) : CornerMod R A T N :=
  ⟨((1 : A) ⊗ₜ[R] (auxCorner1 b : AuxAlg R A T)) • x.val, by
    rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, auxCorner1_e₁_mul]⟩

lemma act2_one (x : CornerMod R A T N) : act2 1 x = x := ext x.idem

lemma act2_mul (b₁ b₂ : A) (x : CornerMod R A T N) : act2 (b₁ * b₂) x = act2 b₁ (act2 b₂ x) := by
  apply ext
  change ((1 : A) ⊗ₜ[R] (auxCorner1 (b₁ * b₂) : AuxAlg R A T)) • x.val =
    ((1 : A) ⊗ₜ[R] (auxCorner1 b₁ : AuxAlg R A T)) •
      (((1 : A) ⊗ₜ[R] (auxCorner1 b₂ : AuxAlg R A T)) • x.val)
  rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, auxCorner1_mul_eq]; rfl

lemma act2_add (b₁ b₂ : A) (x : CornerMod R A T N) : act2 (b₁ + b₂) x = act2 b₁ x + act2 b₂ x := by
  apply ext
  change ((1 : A) ⊗ₜ[R] (auxCorner1 (b₁ + b₂) : AuxAlg R A T)) • x.val = _
  have h : (auxCorner1 (b₁ + b₂) : AuxAlg R A T) = auxCorner1 b₁ + auxCorner1 b₂ :=
    TriAlg2.ext rfl (add_zero 0).symm (add_zero 0).symm
  rw [h, TensorProduct.tmul_add, add_smul]; rfl

lemma act2_zero (x : CornerMod R A T N) : act2 0 x = 0 := by
  apply ext
  change ((1 : A) ⊗ₜ[R] (0 : AuxAlg R A T)) • x.val = 0
  rw [TensorProduct.tmul_zero, zero_smul]

lemma act2_map_add (b : A) (x y : CornerMod R A T N) : act2 b (x + y) = act2 b x + act2 b y :=
  ext (smul_add _ _ _)

lemma act2_comm_smul (a b : A) (x : CornerMod R A T N) : act2 b (a • x) = a • act2 b x := by
  apply ext
  change ((1 : A) ⊗ₜ[R] (auxCorner1 b : AuxAlg R A T)) • ((a ⊗ₜ[R] TriAlg2.e₁) • x.val) =
    (a ⊗ₜ[R] TriAlg2.e₁) • (((1 : A) ⊗ₜ[R] (auxCorner1 b : AuxAlg R A T)) • x.val)
  rw [← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    auxCorner1_mul_eq, auxCorner1_e₁_mul]
  simp [TriAlg2.e₁]

lemma act2_algebraMap (r : R) (x : CornerMod R A T N) : act2 (algebraMap R A r) x = r • x := by
  apply ext
  change ((1 : A) ⊗ₜ[R] (auxCorner1 (algebraMap R A r) : AuxAlg R A T)) • x.val =
    ((algebraMap R A r) ⊗ₜ[R] (TriAlg2.e₁ : AuxAlg R A T)) • x.val
  have h1 : (auxCorner1 (algebraMap R A r) : AuxAlg R A T) = r • (TriAlg2.e₁ : AuxAlg R A T) :=
    TriAlg2.ext (by change algebraMap R A r = r • (1 : A); rw [Algebra.smul_def, mul_one])
      (smul_zero r).symm (smul_zero r).symm
  have h2 : (algebraMap R A r) = r • (1 : A) := by rw [Algebra.smul_def, mul_one]
  rw [h1, h2, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- Project any `n : N` into `CornerMod R A T N` via `(a ⊗ₜ ⟨b, 0, 0⟩) • n`. -/
def projElem (a b : A) (n : N) : CornerMod R A T N :=
  ⟨(a ⊗ₜ[R] (auxCorner1 b : AuxAlg R A T)) • n, by
    rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, auxCorner1_e₁_mul]⟩

lemma projElem_smul (a b c : A) (j : AuxAlg R A T) (n : N) :
    projElem (R := R) (T := T) (a * c) (b * j.s) n =
      projElem (R := R) (T := T) a b ((c ⊗ₜ[R] j) • n) := by
  apply ext
  change ((a * c) ⊗ₜ[R] (auxCorner1 (b * j.s) : AuxAlg R A T)) • n =
    (a ⊗ₜ[R] (auxCorner1 b : AuxAlg R A T)) • ((c ⊗ₜ[R] j) • n)
  rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, auxCorner1_mul_eq]

lemma projElem_act2_smul (a' b' a b : A) (n : N) :
    act2 b' (a' • projElem (R := R) (T := T) a b n) =
      projElem (R := R) (T := T) (a' * a) (b' * b) n := by
  apply ext
  change ((1 : A) ⊗ₜ[R] (auxCorner1 b' : AuxAlg R A T)) • ((a' ⊗ₜ[R] TriAlg2.e₁) •
      ((a ⊗ₜ[R] (auxCorner1 b : AuxAlg R A T)) • n)) =
    ((a' * a) ⊗ₜ[R] (auxCorner1 (b' * b) : AuxAlg R A T)) • n
  rw [← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, auxCorner1_mul_eq, auxCorner1_mul_eq]
  simp [TriAlg2.e₁]; rfl

lemma projElem_one_one (x : CornerMod R A T N) :
    projElem (R := R) (T := T) 1 1 x.val = x := ext x.idem

lemma projElem_smul_R [Module R N] [IsScalarTower R (A ⊗[R] AuxAlg R A T) N]
    (a b : A) (r : R) (n : N) :
    projElem (R := R) (T := T) a b (r • n) = r • projElem (R := R) (T := T) a b n := by
  apply ext
  change (a ⊗ₜ[R] (auxCorner1 b : AuxAlg R A T)) • (r • n) =
    ((algebraMap R A r) ⊗ₜ[R] (TriAlg2.e₁ : AuxAlg R A T)) •
      ((a ⊗ₜ[R] (auxCorner1 b : AuxAlg R A T)) • n)
  rw [← algebraMap_smul (A ⊗[R] AuxAlg R A T) r n, ← mul_smul, ← mul_smul,
    Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.commutes, auxCorner1_mul_eq, auxCorner1_e₁_mul]
  simp

lemma projElem_add_right (a b₁ b₂ : A) (n : N) :
    projElem (R := R) (T := T) a (b₁ + b₂) n =
      projElem (R := R) (T := T) a b₁ n + projElem (R := R) (T := T) a b₂ n := by
  apply ext
  change (a ⊗ₜ[R] (auxCorner1 (b₁ + b₂) : AuxAlg R A T)) • n = _
  have h : (auxCorner1 (b₁ + b₂) : AuxAlg R A T) = auxCorner1 b₁ + auxCorner1 b₂ :=
    TriAlg2.ext rfl (add_zero 0).symm (add_zero 0).symm
  rw [h, TensorProduct.tmul_add, add_smul]; rfl

lemma projElem_smul_right (a : A) (r : R) (b : A) (n : N) :
    projElem (R := R) (T := T) a (r • b) n = r • projElem (R := R) (T := T) a b n := by
  apply ext
  change (a ⊗ₜ[R] (auxCorner1 (r • b) : AuxAlg R A T)) • n =
    ((algebraMap R A r) ⊗ₜ[R] (TriAlg2.e₁ : AuxAlg R A T)) •
      ((a ⊗ₜ[R] (auxCorner1 b : AuxAlg R A T)) • n)
  have h : (auxCorner1 (r • b) : AuxAlg R A T) = r • (auxCorner1 b : AuxAlg R A T) :=
    TriAlg2.ext rfl (smul_zero r).symm (smul_zero r).symm
  rw [h, TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← mul_smul,
    Algebra.TensorProduct.tmul_mul_tmul, auxCorner1_e₁_mul, Algebra.smul_def]

lemma projElem_add_left (a₁ a₂ b : A) (n : N) :
    projElem (R := R) (T := T) (a₁ + a₂) b n =
      projElem (R := R) (T := T) a₁ b n + projElem (R := R) (T := T) a₂ b n := by
  apply ext
  change ((a₁ + a₂) ⊗ₜ[R] (auxCorner1 b : AuxAlg R A T)) • n = _
  rw [TensorProduct.add_tmul, add_smul]; rfl

lemma projElem_smul_left (r : R) (a b : A) (n : N) :
    projElem (R := R) (T := T) (r • a) b n = r • projElem (R := R) (T := T) a b n := by
  apply ext
  change ((r • a) ⊗ₜ[R] (auxCorner1 b : AuxAlg R A T)) • n =
    ((algebraMap R A r) ⊗ₜ[R] (TriAlg2.e₁ : AuxAlg R A T)) •
      ((a ⊗ₜ[R] (auxCorner1 b : AuxAlg R A T)) • n)
  rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, auxCorner1_e₁_mul, Algebra.smul_def]

end CornerMod

/-- Helper: lift commuting `WedgeAlg R A` and `A`-actions on an `Arm1Obj` over
`CornerMod R A T N` to an `AlgA₀ R A`-module structure. -/
def arm1A₀AlgHom (T : Type u) [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T]
    (N : Type u) [AddCommGroup N] [Module (A ⊗[R] AuxAlg R A T) N] :
    AlgA₀ R A →ₐ[R] Module.End R (Arm1Obj R A ε (CornerMod R A T N)) :=
  let toEndW : WedgeAlg R A →ₐ[R] Module.End R (Arm1Obj R A ε (CornerMod R A T N)) :=
    { toFun := fun w ↦
        { toFun := fun x ↦ w • x
          map_add' := fun x y ↦ smul_add w x y
          map_smul' := fun r x ↦ by
            change w • (r • x) = r • (w • x)
            rw [smul_comm] }
      map_one' := by apply LinearMap.ext; intro x; exact one_smul (WedgeAlg R A) x
      map_mul' := fun w₁ w₂ ↦ by apply LinearMap.ext; intro x; exact mul_smul w₁ w₂ x
      map_zero' := by apply LinearMap.ext; intro x; exact zero_smul (WedgeAlg R A) x
      map_add' := fun w₁ w₂ ↦ by apply LinearMap.ext; intro x; exact add_smul w₁ w₂ x
      commutes' := fun r ↦ by
        apply LinearMap.ext; intro x
        change (algebraMap R (WedgeAlg R A) r) • x = r • x; rw [algebraMap_smul] }
  let toEndA : A →ₐ[R] Module.End R (Arm1Obj R A ε (CornerMod R A T N)) :=
    { toFun := fun b ↦
        { toFun := fun x ↦ ⟨CornerMod.act2 b x.x₁, CornerMod.act2 b x.x₂, CornerMod.act2 b x.x₀⟩
          map_add' := fun x y ↦ ArmObj.ext (CornerMod.act2_map_add b _ _)
            (CornerMod.act2_map_add b _ _) (CornerMod.act2_map_add b _ _)
          map_smul' := fun r x ↦ ArmObj.ext
            (by change CornerMod.act2 b ((algebraMap R A r) • x.x₁) = _; rw [CornerMod.act2_comm_smul]; rfl)
            (by change CornerMod.act2 b ((algebraMap R A r) • x.x₂) = _; rw [CornerMod.act2_comm_smul]; rfl)
            (by change CornerMod.act2 b ((algebraMap R A r) • x.x₀) = _; rw [CornerMod.act2_comm_smul]; rfl) }
      map_one' := by
        apply LinearMap.ext; intro x
        exact ArmObj.ext (CornerMod.act2_one _) (CornerMod.act2_one _) (CornerMod.act2_one _)
      map_mul' := fun b₁ b₂ ↦ by
        apply LinearMap.ext; intro x
        exact ArmObj.ext (CornerMod.act2_mul b₁ b₂ _) (CornerMod.act2_mul b₁ b₂ _)
          (CornerMod.act2_mul b₁ b₂ _)
      map_zero' := by
        apply LinearMap.ext; intro x
        exact ArmObj.ext (CornerMod.act2_zero _) (CornerMod.act2_zero _) (CornerMod.act2_zero _)
      map_add' := fun b₁ b₂ ↦ by
        apply LinearMap.ext; intro x
        exact ArmObj.ext (CornerMod.act2_add b₁ b₂ _) (CornerMod.act2_add b₁ b₂ _)
          (CornerMod.act2_add b₁ b₂ _)
      commutes' := fun r ↦ by
        apply LinearMap.ext; intro x
        exact ArmObj.ext (CornerMod.act2_algebraMap r _) (CornerMod.act2_algebraMap r _)
          (CornerMod.act2_algebraMap r _) }
  Algebra.TensorProduct.lift toEndW toEndA fun w b ↦ by
    apply LinearMap.ext; intro x
    apply ArmObj.ext
    · exact (CornerMod.act2_comm_smul w.s₁ b x.x₁).symm
    · exact (CornerMod.act2_comm_smul (algebraMap R A (ε w.s₂)) b x.x₂).symm
    · change w.u₁.val • CornerMod.act2 b x.x₁ +
          (algebraMap R A (ε w.u₂.val)) • CornerMod.act2 b x.x₂ +
          (algebraMap R A w.s₀) • CornerMod.act2 b x.x₀ =
        CornerMod.act2 b (w.u₁.val • x.x₁ + (algebraMap R A (ε w.u₂.val)) • x.x₂ +
          (algebraMap R A w.s₀) • x.x₀)
      rw [CornerMod.act2_map_add, CornerMod.act2_map_add,
        CornerMod.act2_comm_smul, CornerMod.act2_comm_smul, CornerMod.act2_comm_smul]

/-- Same lift for `Arm2Obj`. -/
def arm2A₀AlgHom (T : Type u) [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T]
    (N : Type u) [AddCommGroup N] [Module (A ⊗[R] AuxAlg R A T) N] :
    AlgA₀ R A →ₐ[R] Module.End R (Arm2Obj R A ε (CornerMod R A T N)) :=
  let toEndW : WedgeAlg R A →ₐ[R] Module.End R (Arm2Obj R A ε (CornerMod R A T N)) :=
    { toFun := fun w ↦
        { toFun := fun x ↦ w • x
          map_add' := fun x y ↦ smul_add w x y
          map_smul' := fun r x ↦ by
            change w • (r • x) = r • (w • x)
            rw [smul_comm] }
      map_one' := by apply LinearMap.ext; intro x; exact one_smul (WedgeAlg R A) x
      map_mul' := fun w₁ w₂ ↦ by apply LinearMap.ext; intro x; exact mul_smul w₁ w₂ x
      map_zero' := by apply LinearMap.ext; intro x; exact zero_smul (WedgeAlg R A) x
      map_add' := fun w₁ w₂ ↦ by apply LinearMap.ext; intro x; exact add_smul w₁ w₂ x
      commutes' := fun r ↦ by
        apply LinearMap.ext; intro x
        change (algebraMap R (WedgeAlg R A) r) • x = r • x; rw [algebraMap_smul] }
  let toEndA : A →ₐ[R] Module.End R (Arm2Obj R A ε (CornerMod R A T N)) :=
    { toFun := fun b ↦
        { toFun := fun x ↦ ⟨CornerMod.act2 b x.x₁, CornerMod.act2 b x.x₂, CornerMod.act2 b x.x₀⟩
          map_add' := fun x y ↦ ArmObj.ext (CornerMod.act2_map_add b _ _)
            (CornerMod.act2_map_add b _ _) (CornerMod.act2_map_add b _ _)
          map_smul' := fun r x ↦ ArmObj.ext
            (by change CornerMod.act2 b ((algebraMap R A r) • x.x₁) = _; rw [CornerMod.act2_comm_smul]; rfl)
            (by change CornerMod.act2 b ((algebraMap R A r) • x.x₂) = _; rw [CornerMod.act2_comm_smul]; rfl)
            (by change CornerMod.act2 b ((algebraMap R A r) • x.x₀) = _; rw [CornerMod.act2_comm_smul]; rfl) }
      map_one' := by
        apply LinearMap.ext; intro x
        exact ArmObj.ext (CornerMod.act2_one _) (CornerMod.act2_one _) (CornerMod.act2_one _)
      map_mul' := fun b₁ b₂ ↦ by
        apply LinearMap.ext; intro x
        exact ArmObj.ext (CornerMod.act2_mul b₁ b₂ _) (CornerMod.act2_mul b₁ b₂ _)
          (CornerMod.act2_mul b₁ b₂ _)
      map_zero' := by
        apply LinearMap.ext; intro x
        exact ArmObj.ext (CornerMod.act2_zero _) (CornerMod.act2_zero _) (CornerMod.act2_zero _)
      map_add' := fun b₁ b₂ ↦ by
        apply LinearMap.ext; intro x
        exact ArmObj.ext (CornerMod.act2_add b₁ b₂ _) (CornerMod.act2_add b₁ b₂ _)
          (CornerMod.act2_add b₁ b₂ _)
      commutes' := fun r ↦ by
        apply LinearMap.ext; intro x
        exact ArmObj.ext (CornerMod.act2_algebraMap r _) (CornerMod.act2_algebraMap r _)
          (CornerMod.act2_algebraMap r _) }
  Algebra.TensorProduct.lift toEndW toEndA fun w b ↦ by
    apply LinearMap.ext; intro x
    apply ArmObj.ext
    · exact (CornerMod.act2_comm_smul (algebraMap R A (ε w.s₁)) b x.x₁).symm
    · exact (CornerMod.act2_comm_smul w.s₂ b x.x₂).symm
    · change (algebraMap R A (ε w.u₁.val)) • CornerMod.act2 b x.x₁ +
          w.u₂.val • CornerMod.act2 b x.x₂ +
          (algebraMap R A w.s₀) • CornerMod.act2 b x.x₀ =
        CornerMod.act2 b ((algebraMap R A (ε w.u₁.val)) • x.x₁ + w.u₂.val • x.x₂ +
          (algebraMap R A w.s₀) • x.x₀)
      rw [CornerMod.act2_map_add, CornerMod.act2_map_add,
        CornerMod.act2_comm_smul, CornerMod.act2_comm_smul, CornerMod.act2_comm_smul]

/-- Wrapper for `F₁(N)` as a left `AlgA₀ R A`-module. -/
structure F1Obj (N : Type u) [AddCommGroup N] [Module (AlgA₁ R A ε) N] : Type u where
  val : Arm1Obj R A ε (CornerMod R A (AugModR R A ε) N)

namespace F1Obj

variable {R A ε} {N : Type u} [AddCommGroup N] [Module (AlgA₁ R A ε) N]

@[ext] lemma ext {x y : F1Obj R A ε N} (h : x.val = y.val) : x = y := by cases x; cases y; congr

instance instAddCommGroup : AddCommGroup (F1Obj R A ε N) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  add_comm _ _ := ext (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (by
    change Int.ofNat n.succ • x.val = Int.ofNat n • x.val + x.val
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n x := ext (by
    change Int.negSucc n • x.val = -(Int.ofNat n.succ • x.val)
    rw [Int.ofNat_eq_natCast, natCast_zsmul]; exact negSucc_zsmul _ _)

instance instModuleR : Module R (F1Obj R A ε N) where
  smul r x := ⟨r • x.val⟩
  one_smul x := ext (one_smul R x.val)
  mul_smul r s x := ext (mul_smul r s x.val)
  smul_zero r := ext (smul_zero r)
  smul_add r x y := ext (smul_add r x.val y.val)
  add_smul r s x := ext (add_smul r s x.val)
  zero_smul x := ext (zero_smul R x.val)

instance instModuleA₀ : Module (AlgA₀ R A) (F1Obj R A ε N) where
  smul a₀ x := ⟨arm1A₀AlgHom R A ε (AugModR R A ε) N a₀ x.val⟩
  one_smul x := ext (by change arm1A₀AlgHom R A ε (AugModR R A ε) N 1 x.val = x.val; rw [map_one]; rfl)
  mul_smul a b x := ext (by
    change arm1A₀AlgHom R A ε (AugModR R A ε) N (a * b) x.val =
      arm1A₀AlgHom R A ε (AugModR R A ε) N a (arm1A₀AlgHom R A ε (AugModR R A ε) N b x.val)
    rw [map_mul]; rfl)
  smul_zero a := ext (map_zero (arm1A₀AlgHom R A ε (AugModR R A ε) N a))
  smul_add a x y := ext (map_add (arm1A₀AlgHom R A ε (AugModR R A ε) N a) x.val y.val)
  add_smul a b x := ext (by
    change arm1A₀AlgHom R A ε (AugModR R A ε) N (a + b) x.val = _
    rw [map_add]; rfl)
  zero_smul x := ext (by
    change arm1A₀AlgHom R A ε (AugModR R A ε) N 0 x.val = 0
    rw [map_zero]; rfl)

instance instScalarTower : IsScalarTower R (AlgA₀ R A) (F1Obj R A ε N) where
  smul_assoc r a x := by
    apply ext
    change arm1A₀AlgHom R A ε (AugModR R A ε) N (r • a) x.val =
      r • arm1A₀AlgHom R A ε (AugModR R A ε) N a x.val
    rw [map_smul]; rfl

lemma smul_tmul (w : WedgeAlg R A) (b : A) (x : F1Obj R A ε N) :
    ((w ⊗ₜ[R] b : AlgA₀ R A) • x).val =
      w • ⟨CornerMod.act2 b x.val.x₁, CornerMod.act2 b x.val.x₂, CornerMod.act2 b x.val.x₀⟩ := rfl

end F1Obj

/-- Wrapper for `F₂(N)` as a left `AlgA₀ R A`-module. -/
structure F2Obj (N : Type u) [AddCommGroup N] [Module (AlgA₂ R A) N] : Type u where
  val : Arm2Obj R A ε (CornerMod R A (CoindRegular R A) N)

namespace F2Obj

variable {R A ε} {N : Type u} [AddCommGroup N] [Module (AlgA₂ R A) N]

@[ext] lemma ext {x y : F2Obj R A ε N} (h : x.val = y.val) : x = y := by cases x; cases y; congr

instance instAddCommGroup : AddCommGroup (F2Obj R A ε N) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  add_comm _ _ := ext (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (by
    change Int.ofNat n.succ • x.val = Int.ofNat n • x.val + x.val
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n x := ext (by
    change Int.negSucc n • x.val = -(Int.ofNat n.succ • x.val)
    rw [Int.ofNat_eq_natCast, natCast_zsmul]; exact negSucc_zsmul _ _)

instance instModuleR : Module R (F2Obj R A ε N) where
  smul r x := ⟨r • x.val⟩
  one_smul x := ext (one_smul R x.val)
  mul_smul r s x := ext (mul_smul r s x.val)
  smul_zero r := ext (smul_zero r)
  smul_add r x y := ext (smul_add r x.val y.val)
  add_smul r s x := ext (add_smul r s x.val)
  zero_smul x := ext (zero_smul R x.val)

instance instModuleA₀ : Module (AlgA₀ R A) (F2Obj R A ε N) where
  smul a₀ x := ⟨arm2A₀AlgHom R A ε (CoindRegular R A) N a₀ x.val⟩
  one_smul x := ext (by change arm2A₀AlgHom R A ε (CoindRegular R A) N 1 x.val = x.val; rw [map_one]; rfl)
  mul_smul a b x := ext (by
    change arm2A₀AlgHom R A ε (CoindRegular R A) N (a * b) x.val =
      arm2A₀AlgHom R A ε (CoindRegular R A) N a (arm2A₀AlgHom R A ε (CoindRegular R A) N b x.val)
    rw [map_mul]; rfl)
  smul_zero a := ext (map_zero (arm2A₀AlgHom R A ε (CoindRegular R A) N a))
  smul_add a x y := ext (map_add (arm2A₀AlgHom R A ε (CoindRegular R A) N a) x.val y.val)
  add_smul a b x := ext (by
    change arm2A₀AlgHom R A ε (CoindRegular R A) N (a + b) x.val = _
    rw [map_add]; rfl)
  zero_smul x := ext (by
    change arm2A₀AlgHom R A ε (CoindRegular R A) N 0 x.val = 0
    rw [map_zero]; rfl)

instance instScalarTower : IsScalarTower R (AlgA₀ R A) (F2Obj R A ε N) where
  smul_assoc r a x := by
    apply ext
    change arm2A₀AlgHom R A ε (CoindRegular R A) N (r • a) x.val =
      r • arm2A₀AlgHom R A ε (CoindRegular R A) N a x.val
    rw [map_smul]; rfl

lemma smul_tmul (w : WedgeAlg R A) (b : A) (x : F2Obj R A ε N) :
    ((w ⊗ₜ[R] b : AlgA₀ R A) • x).val =
      w • ⟨CornerMod.act2 b x.val.x₁, CornerMod.act2 b x.val.x₂, CornerMod.act2 b x.val.x₀⟩ := rfl

end F2Obj

/-- Bilinear action map `(x, b) ↦ (n ↦ (projElem x₁ b n, projElem x₂ b n, projElem x₀ b n))`. -/
def mu1Pair (N : Type u) [AddCommGroup N] [Module R N] [Module (AlgA₁ R A ε) N]
    [IsScalarTower R (AlgA₁ R A ε) N] (x : Arm1Obj R A ε A) (b : A) :
    N →ₗ[R] F1Obj R A ε N where
  toFun n := ⟨⟨CornerMod.projElem x.x₁ b n, CornerMod.projElem x.x₂ b n,
    CornerMod.projElem x.x₀ b n⟩⟩
  map_add' _ _ := F1Obj.ext (ArmObj.ext
    (CornerMod.ext (smul_add _ _ _))
    (CornerMod.ext (smul_add _ _ _))
    (CornerMod.ext (smul_add _ _ _)))
  map_smul' r n := F1Obj.ext (ArmObj.ext
    (CornerMod.projElem_smul_R x.x₁ b r n)
    (CornerMod.projElem_smul_R x.x₂ b r n)
    (CornerMod.projElem_smul_R x.x₀ b r n))

/-- The `A₀`-linear action map `μ₁ : U₁ →ₗ[A₀] N →ₗ[R] F1Obj N` (bilinear over `A₁`). -/
def mu1 (N : Type u) [AddCommGroup N] [Module R N] [Module (AlgA₁ R A ε) N]
    [IsScalarTower R (AlgA₁ R A ε) N] :
    BimodU₁ R A ε →ₗ[AlgA₀ R A] N →ₗ[R] F1Obj R A ε N :=
  let toL : BimodU₁ R A ε →ₗ[R] (N →ₗ[R] F1Obj R A ε N) :=
    (TensorProduct.lift
      { toFun := fun x : Arm1Obj R A ε A ↦
          { toFun := fun b : A ↦ mu1Pair R A ε N x b
            map_add' := fun b₁ b₂ ↦ LinearMap.ext fun n ↦ F1Obj.ext (ArmObj.ext
              (CornerMod.projElem_add_right x.x₁ b₁ b₂ n)
              (CornerMod.projElem_add_right x.x₂ b₁ b₂ n)
              (CornerMod.projElem_add_right x.x₀ b₁ b₂ n))
            map_smul' := fun r b ↦ LinearMap.ext fun n ↦ by
              rw [RingHom.id_apply]
              exact F1Obj.ext (ArmObj.ext
                (CornerMod.projElem_smul_right x.x₁ r b n)
                (CornerMod.projElem_smul_right x.x₂ r b n)
                (CornerMod.projElem_smul_right x.x₀ r b n)) }
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun b ↦ LinearMap.ext fun n ↦ F1Obj.ext (ArmObj.ext
          (CornerMod.projElem_add_left x₁.x₁ x₂.x₁ b n)
          (CornerMod.projElem_add_left x₁.x₂ x₂.x₂ b n)
          (CornerMod.projElem_add_left x₁.x₀ x₂.x₀ b n))
        map_smul' := fun r x ↦ LinearMap.ext fun b ↦ LinearMap.ext fun n ↦ by
          rw [RingHom.id_apply]
          apply F1Obj.ext; apply ArmObj.ext
          · change CornerMod.projElem (R := R) (T := AugModR R A ε) ((algebraMap R A r) * x.x₁) b n =
              r • CornerMod.projElem (R := R) (T := AugModR R A ε) x.x₁ b n
            rw [← Algebra.smul_def]; exact CornerMod.projElem_smul_left r x.x₁ b n
          · change CornerMod.projElem (R := R) (T := AugModR R A ε) ((algebraMap R A r) * x.x₂) b n =
              r • CornerMod.projElem (R := R) (T := AugModR R A ε) x.x₂ b n
            rw [← Algebra.smul_def]; exact CornerMod.projElem_smul_left r x.x₂ b n
          · change CornerMod.projElem (R := R) (T := AugModR R A ε) ((algebraMap R A r) * x.x₀) b n =
              r • CornerMod.projElem (R := R) (T := AugModR R A ε) x.x₀ b n
            rw [← Algebra.smul_def]; exact CornerMod.projElem_smul_left r x.x₀ b n }).comp
      (BoxMod.valLinearEquiv).toLinearMap
  { toFun := fun u ↦ toL u
    map_add' := fun u₁ u₂ ↦ map_add toL u₁ u₂
    map_smul' := fun a₀ u ↦ by
      apply LinearMap.ext; intro n
      induction a₀ using TensorProduct.inductionOn with
      | add p₁ p₂ h₁ h₂ =>
        simp only [RingHom.id_apply, add_smul, map_add, LinearMap.add_apply] at h₁ h₂ ⊢
        exact congrArg₂ (· + ·) h₁ h₂
      | tmul w c =>
        rcases u with ⟨v⟩
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ =>
          have hv : (⟨v₁ + v₂⟩ : BimodU₁ R A ε) = ⟨v₁⟩ + ⟨v₂⟩ := rfl
          rw [hv, smul_add, map_add, map_add, LinearMap.add_apply, RingHom.id_apply,
            smul_add, LinearMap.add_apply]
          exact congrArg₂ (· + ·) h₁ h₂
        | tmul x b =>
          rw [BoxMod.smul_tmul, RingHom.id_apply]
          apply F1Obj.ext
          change (mu1Pair R A ε N (w • x) (c * b) n).val = ((w ⊗ₜ[R] c : AlgA₀ R A) • mu1Pair R A ε N x b n).val
          rw [F1Obj.smul_tmul]
          apply ArmObj.ext
          · change CornerMod.projElem (w.s₁ * x.x₁) (c * b) n =
              w.s₁ • CornerMod.act2 c (CornerMod.projElem x.x₁ b n)
            rw [← CornerMod.act2_comm_smul, CornerMod.projElem_act2_smul]
          · change CornerMod.projElem (algebraMap R A (ε w.s₂) * x.x₂) (c * b) n =
              (algebraMap R A (ε w.s₂)) • CornerMod.act2 c (CornerMod.projElem x.x₂ b n)
            rw [← CornerMod.act2_comm_smul, CornerMod.projElem_act2_smul]
          · change CornerMod.projElem (w.u₁.val * x.x₁ + algebraMap R A (ε w.u₂.val) * x.x₂ +
                algebraMap R A w.s₀ * x.x₀) (c * b) n =
              w.u₁.val • CornerMod.act2 c (CornerMod.projElem x.x₁ b n) +
                (algebraMap R A (ε w.u₂.val)) • CornerMod.act2 c (CornerMod.projElem x.x₂ b n) +
                (algebraMap R A w.s₀) • CornerMod.act2 c (CornerMod.projElem x.x₀ b n)
            rw [← CornerMod.act2_comm_smul, ← CornerMod.act2_comm_smul, ← CornerMod.act2_comm_smul,
              CornerMod.projElem_act2_smul, CornerMod.projElem_act2_smul,
              CornerMod.projElem_act2_smul]
            apply CornerMod.ext
            change ((w.u₁.val * x.x₁ + algebraMap R A (ε w.u₂.val) * x.x₂ +
              algebraMap R A w.s₀ * x.x₀) ⊗ₜ[R] (auxCorner1 (c * b) : AlgJ₁ R A ε)) • n = _
            simp only [TensorProduct.add_tmul, add_smul]; rfl }

lemma mu1_tmul (N : Type u) [AddCommGroup N] [Module R N] [Module (AlgA₁ R A ε) N]
    [IsScalarTower R (AlgA₁ R A ε) N]
    (x : Arm1Obj R A ε A) (b : A) (n : N) :
    mu1 R A ε N ⟨x ⊗ₜ[R] b⟩ n =
      ⟨⟨CornerMod.projElem x.x₁ b n, CornerMod.projElem x.x₂ b n,
        CornerMod.projElem x.x₀ b n⟩⟩ := rfl

lemma mu1_balanced (N : Type u) [AddCommGroup N] [Module R N] [Module (AlgA₁ R A ε) N]
    [IsScalarTower R (AlgA₁ R A ε) N]
    (u : BimodU₁ R A ε) (a₁ : AlgA₁ R A ε) (n : N) :
    mu1 R A ε N (op a₁ • u) n = mu1 R A ε N u (a₁ • n) := by
  induction a₁ using TensorProduct.inductionOn with
  | add q₁ q₂ h₁ h₂ =>
    have ha : op (q₁ + q₂) = op q₁ + op q₂ := rfl
    rw [ha, add_smul, add_smul, map_add, map_add, LinearMap.add_apply, h₁, h₂]
  | tmul c j =>
    rcases u with ⟨v⟩
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ =>
      have hv : (⟨v₁ + v₂⟩ : BimodU₁ R A ε) = ⟨v₁⟩ + ⟨v₂⟩ := rfl
      rw [hv, smul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h₁, h₂]
    | tmul x b =>
      rw [bimodU₁_right_tmul, mu1_tmul, mu1_tmul]
      exact F1Obj.ext (ArmObj.ext (CornerMod.projElem_smul _ _ _ _ _)
        (CornerMod.projElem_smul _ _ _ _ _) (CornerMod.projElem_smul _ _ _ _ _))

/-- Bilinear action map `(x, b) ↦ (n ↦ (projElem x₁ b n, projElem x₂ b n, projElem x₀ b n))` for `U₂`. -/
def mu2Pair (N : Type u) [AddCommGroup N] [Module R N] [Module (AlgA₂ R A) N]
    [IsScalarTower R (AlgA₂ R A) N] (x : Arm2Obj R A ε A) (b : A) :
    N →ₗ[R] F2Obj R A ε N where
  toFun n := ⟨⟨CornerMod.projElem x.x₁ b n, CornerMod.projElem x.x₂ b n,
    CornerMod.projElem x.x₀ b n⟩⟩
  map_add' _ _ := F2Obj.ext (ArmObj.ext
    (CornerMod.ext (smul_add _ _ _))
    (CornerMod.ext (smul_add _ _ _))
    (CornerMod.ext (smul_add _ _ _)))
  map_smul' r n := F2Obj.ext (ArmObj.ext
    (CornerMod.projElem_smul_R x.x₁ b r n)
    (CornerMod.projElem_smul_R x.x₂ b r n)
    (CornerMod.projElem_smul_R x.x₀ b r n))

/-- The `A₀`-linear action map `μ₂ : U₂ →ₗ[A₀] N →ₗ[R] F2Obj N` (bilinear over `A₂`). -/
def mu2 (N : Type u) [AddCommGroup N] [Module R N] [Module (AlgA₂ R A) N]
    [IsScalarTower R (AlgA₂ R A) N] :
    BimodU₂ R A ε →ₗ[AlgA₀ R A] N →ₗ[R] F2Obj R A ε N :=
  let toL : BimodU₂ R A ε →ₗ[R] (N →ₗ[R] F2Obj R A ε N) :=
    (TensorProduct.lift
      { toFun := fun x : Arm2Obj R A ε A ↦
          { toFun := fun b : A ↦ mu2Pair R A ε N x b
            map_add' := fun b₁ b₂ ↦ LinearMap.ext fun n ↦ F2Obj.ext (ArmObj.ext
              (CornerMod.projElem_add_right x.x₁ b₁ b₂ n)
              (CornerMod.projElem_add_right x.x₂ b₁ b₂ n)
              (CornerMod.projElem_add_right x.x₀ b₁ b₂ n))
            map_smul' := fun r b ↦ LinearMap.ext fun n ↦ by
              rw [RingHom.id_apply]
              exact F2Obj.ext (ArmObj.ext
                (CornerMod.projElem_smul_right x.x₁ r b n)
                (CornerMod.projElem_smul_right x.x₂ r b n)
                (CornerMod.projElem_smul_right x.x₀ r b n)) }
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun b ↦ LinearMap.ext fun n ↦ F2Obj.ext (ArmObj.ext
          (CornerMod.projElem_add_left x₁.x₁ x₂.x₁ b n)
          (CornerMod.projElem_add_left x₁.x₂ x₂.x₂ b n)
          (CornerMod.projElem_add_left x₁.x₀ x₂.x₀ b n))
        map_smul' := fun r x ↦ LinearMap.ext fun b ↦ LinearMap.ext fun n ↦ by
          rw [RingHom.id_apply]
          apply F2Obj.ext; apply ArmObj.ext
          · change CornerMod.projElem (R := R) (T := CoindRegular R A) ((algebraMap R A r) * x.x₁) b n =
              r • CornerMod.projElem (R := R) (T := CoindRegular R A) x.x₁ b n
            rw [← Algebra.smul_def]; exact CornerMod.projElem_smul_left r x.x₁ b n
          · change CornerMod.projElem (R := R) (T := CoindRegular R A) ((algebraMap R A r) * x.x₂) b n =
              r • CornerMod.projElem (R := R) (T := CoindRegular R A) x.x₂ b n
            rw [← Algebra.smul_def]; exact CornerMod.projElem_smul_left r x.x₂ b n
          · change CornerMod.projElem (R := R) (T := CoindRegular R A) ((algebraMap R A r) * x.x₀) b n =
              r • CornerMod.projElem (R := R) (T := CoindRegular R A) x.x₀ b n
            rw [← Algebra.smul_def]; exact CornerMod.projElem_smul_left r x.x₀ b n }).comp
      (BoxMod.valLinearEquiv).toLinearMap
  { toFun := fun u ↦ toL u
    map_add' := fun u₁ u₂ ↦ map_add toL u₁ u₂
    map_smul' := fun a₀ u ↦ by
      apply LinearMap.ext; intro n
      induction a₀ using TensorProduct.inductionOn with
      | add p₁ p₂ h₁ h₂ =>
        simp only [RingHom.id_apply, add_smul, map_add, LinearMap.add_apply] at h₁ h₂ ⊢
        exact congrArg₂ (· + ·) h₁ h₂
      | tmul w c =>
        rcases u with ⟨v⟩
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ =>
          have hv : (⟨v₁ + v₂⟩ : BimodU₂ R A ε) = ⟨v₁⟩ + ⟨v₂⟩ := rfl
          rw [hv, smul_add, map_add, map_add, LinearMap.add_apply, RingHom.id_apply,
            smul_add, LinearMap.add_apply]
          exact congrArg₂ (· + ·) h₁ h₂
        | tmul x b =>
          rw [BoxMod.smul_tmul, RingHom.id_apply]
          apply F2Obj.ext
          change (mu2Pair R A ε N (w • x) (c * b) n).val = ((w ⊗ₜ[R] c : AlgA₀ R A) • mu2Pair R A ε N x b n).val
          rw [F2Obj.smul_tmul]
          apply ArmObj.ext
          · change CornerMod.projElem (algebraMap R A (ε w.s₁) * x.x₁) (c * b) n =
              (algebraMap R A (ε w.s₁)) • CornerMod.act2 c (CornerMod.projElem x.x₁ b n)
            rw [← CornerMod.act2_comm_smul, CornerMod.projElem_act2_smul]
          · change CornerMod.projElem (w.s₂ * x.x₂) (c * b) n =
              w.s₂ • CornerMod.act2 c (CornerMod.projElem x.x₂ b n)
            rw [← CornerMod.act2_comm_smul, CornerMod.projElem_act2_smul]
          · change CornerMod.projElem (algebraMap R A (ε w.u₁.val) * x.x₁ + w.u₂.val * x.x₂ +
                algebraMap R A w.s₀ * x.x₀) (c * b) n =
              (algebraMap R A (ε w.u₁.val)) • CornerMod.act2 c (CornerMod.projElem x.x₁ b n) +
                w.u₂.val • CornerMod.act2 c (CornerMod.projElem x.x₂ b n) +
                (algebraMap R A w.s₀) • CornerMod.act2 c (CornerMod.projElem x.x₀ b n)
            rw [← CornerMod.act2_comm_smul, ← CornerMod.act2_comm_smul, ← CornerMod.act2_comm_smul,
              CornerMod.projElem_act2_smul, CornerMod.projElem_act2_smul,
              CornerMod.projElem_act2_smul]
            apply CornerMod.ext
            change ((algebraMap R A (ε w.u₁.val) * x.x₁ + w.u₂.val * x.x₂ +
              algebraMap R A w.s₀ * x.x₀) ⊗ₜ[R] (auxCorner1 (c * b) : AlgJ₂ R A)) • n = _
            simp only [TensorProduct.add_tmul, add_smul]; rfl }

lemma mu2_tmul (N : Type u) [AddCommGroup N] [Module R N] [Module (AlgA₂ R A) N]
    [IsScalarTower R (AlgA₂ R A) N]
    (x : Arm2Obj R A ε A) (b : A) (n : N) :
    mu2 R A ε N ⟨x ⊗ₜ[R] b⟩ n =
      ⟨⟨CornerMod.projElem x.x₁ b n, CornerMod.projElem x.x₂ b n,
        CornerMod.projElem x.x₀ b n⟩⟩ := rfl

lemma mu2_balanced (N : Type u) [AddCommGroup N] [Module R N] [Module (AlgA₂ R A) N]
    [IsScalarTower R (AlgA₂ R A) N]
    (u : BimodU₂ R A ε) (a₂ : AlgA₂ R A) (n : N) :
    mu2 R A ε N (op a₂ • u) n = mu2 R A ε N u (a₂ • n) := by
  induction a₂ using TensorProduct.inductionOn with
  | add q₁ q₂ h₁ h₂ =>
    have ha : op (q₁ + q₂) = op q₁ + op q₂ := rfl
    rw [ha, add_smul, add_smul, map_add, map_add, LinearMap.add_apply, h₁, h₂]
  | tmul c j =>
    rcases u with ⟨v⟩
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ =>
      have hv : (⟨v₁ + v₂⟩ : BimodU₂ R A ε) = ⟨v₁⟩ + ⟨v₂⟩ := rfl
      rw [hv, smul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h₁, h₂]
    | tmul x b =>
      rw [bimodU₂_right_tmul, mu2_tmul, mu2_tmul]
      exact F2Obj.ext (ArmObj.ext (CornerMod.projElem_smul _ _ _ _ _)
        (CornerMod.projElem_smul _ _ _ _ _) (CornerMod.projElem_smul _ _ _ _ _))

/-- Exact functor `F₁ : Mod A₁ ⥤ Mod A₀`. -/
def functorF₁ : ModuleCat.{u} (AlgA₁ R A ε) ⥤ ModuleCat.{u} (AlgA₀ R A) where
  obj N := ModuleCat.of (AlgA₀ R A) (F1Obj R A ε N)
  map {N₁ N₂} f := ModuleCat.ofHom
    { toFun := fun x ↦
        ⟨⟨⟨f.hom x.val.x₁.val, by rw [← map_smul, x.val.x₁.idem]⟩,
          ⟨f.hom x.val.x₂.val, by rw [← map_smul, x.val.x₂.idem]⟩,
          ⟨f.hom x.val.x₀.val, by rw [← map_smul, x.val.x₀.idem]⟩⟩⟩
      map_add' := fun x y ↦ F1Obj.ext (ArmObj.ext
        (CornerMod.ext (map_add f.hom _ _))
        (CornerMod.ext (map_add f.hom _ _))
        (CornerMod.ext (map_add f.hom _ _)))
      map_smul' := fun a₀ x ↦ by
        induction a₀ using TensorProduct.inductionOn with
        | add p₁ p₂ h₁ h₂ =>
          simp only [RingHom.id_apply, add_smul] at h₁ h₂ ⊢
          exact (F1Obj.ext (ArmObj.ext (CornerMod.ext (map_add f.hom _ _))
            (CornerMod.ext (map_add f.hom _ _)) (CornerMod.ext (map_add f.hom _ _)))).trans
            (congrArg₂ (· + ·) h₁ h₂)
        | tmul w b =>
          apply F1Obj.ext
          apply ArmObj.ext
          · apply CornerMod.ext
            change f.hom ((w.s₁ ⊗ₜ[R] TriAlg2.e₁) • (((1 : A) ⊗ₜ[R] (auxCorner1 b : AlgJ₁ R A ε)) • x.val.x₁.val)) = _
            exact (map_smul f.hom _ _).trans (congrArg _ (map_smul f.hom _ _))
          · apply CornerMod.ext
            change f.hom ((algebraMap R A (ε w.s₂) ⊗ₜ[R] TriAlg2.e₁) •
              (((1 : A) ⊗ₜ[R] (auxCorner1 b : AlgJ₁ R A ε)) • x.val.x₂.val)) = _
            exact (map_smul f.hom _ _).trans (congrArg _ (map_smul f.hom _ _))
          · apply CornerMod.ext
            change f.hom ((w.u₁.val ⊗ₜ[R] TriAlg2.e₁) • (((1 : A) ⊗ₜ[R] (auxCorner1 b : AlgJ₁ R A ε)) • x.val.x₁.val) +
              (algebraMap R A (ε w.u₂.val) ⊗ₜ[R] TriAlg2.e₁) • (((1 : A) ⊗ₜ[R] (auxCorner1 b : AlgJ₁ R A ε)) • x.val.x₂.val) +
              (algebraMap R A w.s₀ ⊗ₜ[R] TriAlg2.e₁) • (((1 : A) ⊗ₜ[R] (auxCorner1 b : AlgJ₁ R A ε)) • x.val.x₀.val)) = _
            simp only [map_add, map_smul]; rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

instance instFunctorF₁Additive : (functorF₁ R A ε).Additive where
  map_add := fun {_ _ _ _} ↦ rfl

lemma functorF₁_map_exact (K : ShortComplex (ModuleCat.{u} (AlgA₁ R A ε))) (hK : K.Exact) :
    (K.map (functorF₁ R A ε)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff] at hK ⊢
  intro y hy
  have h1 : ∀ z : CornerMod R A (AugModR R A ε) K.X₂, K.g.hom z.val = 0 →
      ∃ w : CornerMod R A (AugModR R A ε) K.X₁, K.f.hom w.val = z.val := fun z hz ↦ by
    obtain ⟨w, hw⟩ := hK z.val hz
    refine ⟨⟨((1 : A) ⊗ₜ[R] (TriAlg2.e₁ : AlgJ₁ R A ε)) • w, ?_⟩, ?_⟩
    · rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, TriAlg2.e₁_mul_e₁]
    · rw [map_smul, hw, z.idem]
  obtain ⟨w₁, hw₁⟩ := h1 y.val.x₁ (congrArg (fun p : F1Obj R A ε K.X₃ ↦ p.val.x₁.val) hy)
  obtain ⟨w₂, hw₂⟩ := h1 y.val.x₂ (congrArg (fun p : F1Obj R A ε K.X₃ ↦ p.val.x₂.val) hy)
  obtain ⟨w₀, hw₀⟩ := h1 y.val.x₀ (congrArg (fun p : F1Obj R A ε K.X₃ ↦ p.val.x₀.val) hy)
  exact ⟨⟨⟨w₁, w₂, w₀⟩⟩, F1Obj.ext (ArmObj.ext (CornerMod.ext hw₁) (CornerMod.ext hw₂) (CornerMod.ext hw₀))⟩

instance instFunctorF₁PreservesFiniteLimits : Limits.PreservesFiniteLimits (functorF₁ R A ε) := by
  have h := ((Functor.exact_tfae (functorF₁ R A ε)).out 2 4).mp (functorF₁_map_exact R A ε)
  exact h.1

instance instFunctorF₁PreservesFiniteColimits : Limits.PreservesFiniteColimits (functorF₁ R A ε) := by
  have h := ((Functor.exact_tfae (functorF₁ R A ε)).out 2 4).mp (functorF₁_map_exact R A ε)
  exact h.2

/-- Exact functor `F₂ : Mod A₂ ⥤ Mod A₀`. -/
def functorF₂ : ModuleCat.{u} (AlgA₂ R A) ⥤ ModuleCat.{u} (AlgA₀ R A) where
  obj N := ModuleCat.of (AlgA₀ R A) (F2Obj R A ε N)
  map {N₁ N₂} f := ModuleCat.ofHom
    { toFun := fun x ↦
        ⟨⟨⟨f.hom x.val.x₁.val, by rw [← map_smul, x.val.x₁.idem]⟩,
          ⟨f.hom x.val.x₂.val, by rw [← map_smul, x.val.x₂.idem]⟩,
          ⟨f.hom x.val.x₀.val, by rw [← map_smul, x.val.x₀.idem]⟩⟩⟩
      map_add' := fun x y ↦ F2Obj.ext (ArmObj.ext
        (CornerMod.ext (map_add f.hom _ _))
        (CornerMod.ext (map_add f.hom _ _))
        (CornerMod.ext (map_add f.hom _ _)))
      map_smul' := fun a₀ x ↦ by
        induction a₀ using TensorProduct.inductionOn with
        | add p₁ p₂ h₁ h₂ =>
          simp only [RingHom.id_apply, add_smul] at h₁ h₂ ⊢
          exact (F2Obj.ext (ArmObj.ext (CornerMod.ext (map_add f.hom _ _))
            (CornerMod.ext (map_add f.hom _ _)) (CornerMod.ext (map_add f.hom _ _)))).trans
            (congrArg₂ (· + ·) h₁ h₂)
        | tmul w b =>
          apply F2Obj.ext
          apply ArmObj.ext
          · apply CornerMod.ext
            change f.hom ((algebraMap R A (ε w.s₁) ⊗ₜ[R] TriAlg2.e₁) •
              (((1 : A) ⊗ₜ[R] (auxCorner1 b : AlgJ₂ R A)) • x.val.x₁.val)) = _
            exact (map_smul f.hom _ _).trans (congrArg _ (map_smul f.hom _ _))
          · apply CornerMod.ext
            change f.hom ((w.s₂ ⊗ₜ[R] TriAlg2.e₁) • (((1 : A) ⊗ₜ[R] (auxCorner1 b : AlgJ₂ R A)) • x.val.x₂.val)) = _
            exact (map_smul f.hom _ _).trans (congrArg _ (map_smul f.hom _ _))
          · apply CornerMod.ext
            change f.hom ((algebraMap R A (ε w.u₁.val) ⊗ₜ[R] TriAlg2.e₁) •
                (((1 : A) ⊗ₜ[R] (auxCorner1 b : AlgJ₂ R A)) • x.val.x₁.val) +
              (w.u₂.val ⊗ₜ[R] TriAlg2.e₁) • (((1 : A) ⊗ₜ[R] (auxCorner1 b : AlgJ₂ R A)) • x.val.x₂.val) +
              (algebraMap R A w.s₀ ⊗ₜ[R] TriAlg2.e₁) • (((1 : A) ⊗ₜ[R] (auxCorner1 b : AlgJ₂ R A)) • x.val.x₀.val)) = _
            simp only [map_add, map_smul]; rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

instance instFunctorF₂Additive : (functorF₂ R A ε).Additive where
  map_add := fun {_ _ _ _} ↦ rfl

lemma functorF₂_map_exact (K : ShortComplex (ModuleCat.{u} (AlgA₂ R A))) (hK : K.Exact) :
    (K.map (functorF₂ R A ε)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff] at hK ⊢
  intro y hy
  have h1 : ∀ z : CornerMod R A (CoindRegular R A) K.X₂, K.g.hom z.val = 0 →
      ∃ w : CornerMod R A (CoindRegular R A) K.X₁, K.f.hom w.val = z.val := fun z hz ↦ by
    obtain ⟨w, hw⟩ := hK z.val hz
    refine ⟨⟨((1 : A) ⊗ₜ[R] (TriAlg2.e₁ : AlgJ₂ R A)) • w, ?_⟩, ?_⟩
    · rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, TriAlg2.e₁_mul_e₁]
    · rw [map_smul, hw, z.idem]
  obtain ⟨w₁, hw₁⟩ := h1 y.val.x₁ (congrArg (fun p : F2Obj R A ε K.X₃ ↦ p.val.x₁.val) hy)
  obtain ⟨w₂, hw₂⟩ := h1 y.val.x₂ (congrArg (fun p : F2Obj R A ε K.X₃ ↦ p.val.x₂.val) hy)
  obtain ⟨w₀, hw₀⟩ := h1 y.val.x₀ (congrArg (fun p : F2Obj R A ε K.X₃ ↦ p.val.x₀.val) hy)
  exact ⟨⟨⟨w₁, w₂, w₀⟩⟩, F2Obj.ext (ArmObj.ext (CornerMod.ext hw₁) (CornerMod.ext hw₂) (CornerMod.ext hw₀))⟩

instance instFunctorF₂PreservesFiniteLimits : Limits.PreservesFiniteLimits (functorF₂ R A ε) := by
  have h := ((Functor.exact_tfae (functorF₂ R A ε)).out 2 4).mp (functorF₂_map_exact R A ε)
  exact h.1

instance instFunctorF₂PreservesFiniteColimits : Limits.PreservesFiniteColimits (functorF₂ R A ε) := by
  have h := ((Functor.exact_tfae (functorF₂ R A ε)).out 2 4).mp (functorF₂_map_exact R A ε)
  exact h.2

end Core

end IntegralARC.Endomorphism.Wedge
