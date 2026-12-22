module

public import IntegralARC.Endomorphism.InfiniteGrade
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-! # The idempotent of a generator

Write `V = A × M`, `B = End_A(V)ᵒᵖ`, and let `e` project onto the regular summand.
The exact functor `X ↦ eX` has a fully faithful right adjoint `Y ↦ Hom_A(V,Y)`.
Evaluation at `(1,0)` gives both the adjunction and its invertible counit.
-/

@[expose] public noncomputable section

namespace IntegralARC.Endomorphism

open CategoryTheory CategoryTheory.Abelian MulOpposite

universe u

/-- The opposite endomorphism ring `B = (End_A (A × M))ᵐᵒᵖ`, wrapped as a structure so its
`Ring` and `Algebra` instances are unique and diamond-free. -/
structure EndOp (A M : Type u) [Ring A] [AddCommGroup M] [Module A M] : Type u where
  val : (Module.End A (A × M))ᵐᵒᵖ

namespace EndOp

variable {A : Type u} [Ring A] {M : Type u} [AddCommGroup M] [Module A M]

@[ext] lemma ext {x y : EndOp A M} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg mk h

instance : Ring (EndOp A M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  one := ⟨1⟩
  mul x y := ⟨x.val * y.val⟩
  npow n x := ⟨x.val ^ n⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  neg_add_cancel a := ext (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _)
  nsmul_zero a := ext (zero_nsmul _)
  nsmul_succ n a := ext (succ_nsmul _ _)
  zsmul_zero' a := ext (zero_zsmul _)
  zsmul_succ' n a := ext (by
    change ((n + 1 : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
    push_cast; rw [add_smul, one_smul])
  zsmul_neg' n a := ext (by
    change Int.negSucc n • a.val = -(((n + 1 : ℕ) : ℤ) • a.val)
    rw [negSucc_zsmul, natCast_zsmul])
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _)
  mul_assoc a b c := ext (mul_assoc _ _ _)
  one_mul a := ext (one_mul _)
  mul_one a := ext (mul_one _)
  left_distrib a b c := ext (left_distrib _ _ _)
  right_distrib a b c := ext (right_distrib _ _ _)
  zero_mul a := ext (zero_mul _)
  mul_zero a := ext (mul_zero _)
  npow_zero a := ext (pow_zero _)
  npow_succ n a := ext (pow_succ _ _)
  natCast_zero := ext Nat.cast_zero
  natCast_succ n := ext (Nat.cast_succ n)
  intCast_ofNat n := ext (Int.cast_natCast n)
  intCast_negSucc n := ext (Int.cast_negSucc n)

@[simp] lemma val_zero : (0 : EndOp A M).val = 0 := rfl
@[simp] lemma val_one : (1 : EndOp A M).val = 1 := rfl
@[simp] lemma val_add (x y : EndOp A M) : (x + y).val = x.val + y.val := rfl
@[simp] lemma val_mul (x y : EndOp A M) : (x * y).val = x.val * y.val := rfl
@[simp] lemma val_neg (x : EndOp A M) : (-x).val = -x.val := rfl
@[simp] lemma val_sub (x y : EndOp A M) : (x - y).val = x.val - y.val := rfl

/-- The ring equivalence `EndOp A M ≃+* (Module.End A (A × M))ᵐᵒᵖ`. -/
def toOpEquiv : EndOp A M ≃+* (Module.End A (A × M))ᵐᵒᵖ where
  toFun := EndOp.val
  invFun := EndOp.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Projection `A × M → A × M` onto the regular summand `A`. -/
def projA (A M : Type u) [Ring A] [AddCommGroup M] [Module A M] :
    Module.End A (A × M) where
  toFun v := (v.1, 0)
  map_add' _ _ := Prod.ext rfl (add_zero 0).symm
  map_smul' _ _ := Prod.ext rfl (smul_zero _).symm

/-- The idempotent `e = op (projA) ∈ EndOp A M`. -/
def idemE (A M : Type u) [Ring A] [AddCommGroup M] [Module A M] : EndOp A M :=
  ⟨op (projA A M)⟩

lemma idemE_mul_idemE : idemE A M * idemE A M = idemE A M := by
  apply ext; apply MulOpposite.unop_injective; apply LinearMap.ext; intro v; rfl

/-- The two-sided ideal `B e B` as a left `B`-submodule of `B = EndOp A M`. -/
def projIdeal (A M : Type u) [Ring A] [AddCommGroup M] [Module A M] :
    Submodule (EndOp A M) (EndOp A M) :=
  Submodule.span (EndOp A M) {x | ∃ c : EndOp A M, x = idemE A M * c}

lemma idemE_smul_mkQ_eq_zero (b : EndOp A M) :
    idemE A M • Submodule.Quotient.mk (p := projIdeal A M) b = 0 := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨b, rfl⟩

/-- Embedding of `A` into `e B e` via right-multiplication on the `A` factor. -/
def fromA (a : A) : EndOp A M :=
  ⟨op
    { toFun := fun v ↦ (v.1 * a, 0)
      map_add' := fun _ _ ↦ Prod.ext (add_mul _ _ _) (add_zero 0).symm
      map_smul' := fun c v ↦ Prod.ext (mul_assoc c v.1 a) (smul_zero c).symm }⟩

lemma fromA_one : fromA (A := A) (M := M) 1 = idemE A M := by
  apply ext; apply MulOpposite.unop_injective; apply LinearMap.ext; intro v
  exact Prod.ext (mul_one v.1) rfl

lemma fromA_mul (a b : A) :
    fromA (A := A) (M := M) (a * b) = fromA a * fromA b := by
  apply ext; apply MulOpposite.unop_injective; apply LinearMap.ext; intro v
  exact Prod.ext (mul_assoc v.1 a b).symm rfl

lemma fromA_add (a b : A) :
    fromA (A := A) (M := M) (a + b) = fromA a + fromA b := by
  apply ext; apply MulOpposite.unop_injective; apply LinearMap.ext; intro v
  exact Prod.ext (mul_add v.1 a b) (add_zero 0).symm

lemma fromA_zero : fromA (A := A) (M := M) 0 = 0 := by
  apply ext; apply MulOpposite.unop_injective; apply LinearMap.ext; intro v
  exact Prod.ext (mul_zero v.1) rfl

lemma idemE_mul_fromA (a : A) : idemE A M * fromA (A := A) (M := M) a = fromA a := by
  rw [← fromA_one, ← fromA_mul, one_mul]

end EndOp

/-- For any left `B`-module `X`, the corner subgroup `e X = {x ∈ X | e • x = x}`. -/
def cornerSubgroup {B : Type u} [Ring B] (e : B) (X : Type u) [AddCommGroup X] [Module B X] :
    AddSubgroup X where
  carrier := {x : X | e • x = x}
  add_mem' {x y} hx hy := by show e • (x + y) = x + y; rw [smul_add, hx, hy]
  zero_mem' := smul_zero e
  neg_mem' {x} hx := by show e • (-x) = -x; rw [smul_neg, hx]

/-- Type of elements of the corner `e X`. -/
abbrev cornerE {B : Type u} [Ring B] (e : B) (X : Type u) [AddCommGroup X] [Module B X] :
    Type u :=
  cornerSubgroup e X

namespace CornerE

variable {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
  {M : Type u} [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- The left `A`-module structure on `cornerE (EndOp.idemE A M) X` via `EndOp.fromA`. -/
instance instModuleA (X : Type u) [AddCommGroup X] [Module (EndOp A M) X] :
    Module A (cornerE (EndOp.idemE A M) X) where
  smul a x := ⟨EndOp.fromA a • x.1, by
    show EndOp.idemE A M • (EndOp.fromA a • x.1) = EndOp.fromA a • x.1
    rw [← mul_smul, EndOp.idemE_mul_fromA]⟩
  one_smul x := Subtype.ext (by
    change EndOp.fromA 1 • x.1 = x.1
    rw [EndOp.fromA_one]; exact x.2)
  mul_smul a b x := Subtype.ext (by
    change EndOp.fromA (a * b) • x.1 = EndOp.fromA a • (EndOp.fromA b • x.1)
    rw [EndOp.fromA_mul, mul_smul])
  smul_zero a := Subtype.ext (smul_zero _)
  smul_add a x y := Subtype.ext (smul_add _ _ _)
  add_smul a b x := Subtype.ext (by
    change EndOp.fromA (a + b) • x.1 = EndOp.fromA a • x.1 + EndOp.fromA b • x.1
    rw [EndOp.fromA_add, add_smul])
  zero_smul x := Subtype.ext (show EndOp.fromA (A := A) (M := M) 0 • x.1 = 0 by
    rw [EndOp.fromA_zero, zero_smul])

/-- Action of a `B`-linear map on `cornerE`. -/
def map {X Y : Type u} [AddCommGroup X] [Module (EndOp A M) X]
    [AddCommGroup Y] [Module (EndOp A M) Y]
    (f : X →ₗ[EndOp A M] Y) : cornerE (EndOp.idemE A M) X →ₗ[A] cornerE (EndOp.idemE A M) Y where
  toFun x := ⟨f x.1, by show EndOp.idemE A M • f x.1 = f x.1; rw [← map_smul, x.2]⟩
  map_add' x y := Subtype.ext (map_add f x.1 y.1)
  map_smul' a x := Subtype.ext (map_smul f (EndOp.fromA a) x.1)

@[simp] lemma map_id (X : Type u) [AddCommGroup X] [Module (EndOp A M) X] :
    map (A := A) (M := M) (LinearMap.id : X →ₗ[EndOp A M] X) = LinearMap.id := by
  ext x; rfl

lemma map_comp {X Y Z : Type u} [AddCommGroup X] [Module (EndOp A M) X]
    [AddCommGroup Y] [Module (EndOp A M) Y] [AddCommGroup Z] [Module (EndOp A M) Z]
    (g : Y →ₗ[EndOp A M] Z) (f : X →ₗ[EndOp A M] Y) :
    map (g.comp f) = (map g).comp (map f) := by
  ext x; rfl

/-- The `A`-linear equivalence `cornerE (idemE A M) (EndOp A M) ≃ₗ[A] (A × M)` sending
`op f` (with `f ∘ projA = f`) to `f (1, 0)`. -/
def regularEquiv : cornerE (EndOp.idemE A M) (EndOp A M) ≃ₗ[A] (A × M) where
  toFun x := (unop x.1.val) (1, 0)
  invFun v :=
    ⟨⟨op
      { toFun := fun w ↦ w.1 • v
        map_add' := fun w₁ w₂ ↦ add_smul w₁.1 w₂.1 v
        map_smul' := fun c w ↦ mul_smul c w.1 v }⟩,
      by
        apply EndOp.ext; apply MulOpposite.unop_injective; apply LinearMap.ext; intro w; rfl⟩
  left_inv x := by
    apply Subtype.ext; apply EndOp.ext; apply MulOpposite.unop_injective
    apply LinearMap.ext; intro w
    have hx := congrArg (fun u : EndOp A M ↦ (unop u.val) w) x.2
    change (unop x.1.val) (w.1, 0) = (unop x.1.val) w at hx
    change w.1 • (unop x.1.val) (1, 0) = (unop x.1.val) w
    rw [← hx]
    have hw : (w.1, (0 : M)) = w.1 • ((1 : A), (0 : M)) := by
      apply Prod.ext
      · change w.1 = w.1 * 1; rw [mul_one]
      · change (0 : M) = w.1 • 0; rw [smul_zero]
    rw [hw, map_smul]
  right_inv v := one_smul A v
  map_add' _ _ := rfl
  map_smul' a x := by
    change (unop (EndOp.fromA a * x.1).val) (1, 0) = a • (unop x.1.val) (1, 0)
    change (unop x.1.val) (1 * a, 0) = a • (unop x.1.val) (1, 0)
    rw [one_mul]
    have ha : (a, (0 : M)) = a • ((1 : A), (0 : M)) := by
      apply Prod.ext
      · change a = a * 1; rw [mul_one]
      · change (0 : M) = a • 0; rw [smul_zero]
    rw [ha, map_smul]
end CornerE

/-- Left `EndOp A L`-module structure on `Hom_A(A × L, X)` via `(b • g)(v) = g(b.val.unop v)`. -/
structure EndOpHomMod {A L : Type u} [Ring A] [AddCommGroup L] [Module A L]
    (X : Type u) [AddCommGroup X] [Module A X] where
  val : (A × L) →ₗ[A] X

namespace EndOpHomMod

variable {A L X Y : Type u} [Ring A] [AddCommGroup L] [Module A L]
  [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]

@[ext] lemma ext {f g : EndOpHomMod (A := A) (L := L) X} (h : f.val = g.val) : f = g := by
  cases f; cases g; exact congrArg mk h

instance instAddCommGroup : AddCommGroup (EndOpHomMod (A := A) (L := L) X) :=
  Equiv.addCommGroup
    { toFun := EndOpHomMod.val
      invFun := EndOpHomMod.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instModuleEndOp : Module (EndOp A L) (EndOpHomMod (A := A) (L := L) X) where
  smul b g := ⟨g.val.comp b.val.unop⟩
  one_smul _ := ext (LinearMap.ext fun _ ↦ rfl)
  mul_smul _ _ _ := ext (LinearMap.ext fun _ ↦ rfl)
  smul_zero _ := ext (LinearMap.ext fun _ ↦ rfl)
  smul_add _ _ _ := ext (LinearMap.ext fun _ ↦ rfl)
  add_smul b₁ b₂ g := ext (LinearMap.ext fun x ↦ by
    change g.val ((b₁.val.unop + b₂.val.unop) x) = g.val (b₁.val.unop x) + g.val (b₂.val.unop x)
    rw [LinearMap.add_apply, map_add])
  zero_smul g := ext (LinearMap.ext fun _ ↦ map_zero g.val)

/-- Functorial action of `u : X →ₗ[A] Y` on `EndOpHomMod`. -/
def map (u : X →ₗ[A] Y) :
    EndOpHomMod (A := A) (L := L) X →ₗ[EndOp A L] EndOpHomMod (A := A) (L := L) Y where
  toFun g := ⟨u.comp g.val⟩
  map_add' _ _ := ext (LinearMap.ext fun _ ↦ map_add u _ _)
  map_smul' _ _ := by dsimp only [RingHom.id_apply]; exact ext (LinearMap.ext fun _ ↦ rfl)

/-- Identification `EndOpHomMod (A × L) ≃ₗ[EndOp A L] EndOp A L`. -/
def regularEquiv : EndOpHomMod (A := A) (L := L) (A × L) ≃ₗ[EndOp A L] EndOp A L where
  toFun g := ⟨op g.val⟩
  invFun b := ⟨b.val.unop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := by
    dsimp only [RingHom.id_apply]
    exact EndOp.ext (MulOpposite.unop_injective (LinearMap.ext fun _ ↦ rfl))

/-- Identification `EndOpHomMod (Fin r → X) ≃ₗ[EndOp A L] (Fin r → EndOpHomMod X)`. -/
def piEquiv (r : ℕ) :
    EndOpHomMod (A := A) (L := L) (Fin r → X) ≃ₗ[EndOp A L]
      (Fin r → EndOpHomMod (A := A) (L := L) X) where
  toFun g i := ⟨{
    toFun := fun v ↦ g.val v i
    map_add' := fun v₁ v₂ ↦ congrFun (map_add g.val v₁ v₂) i
    map_smul' := fun a v ↦ congrFun (map_smul g.val a v) i }⟩
  invFun f := ⟨{
    toFun := fun v i ↦ (f i).val v
    map_add' := fun v₁ v₂ ↦ by ext i; exact map_add (f i).val v₁ v₂
    map_smul' := fun a v ↦ by ext i; exact map_smul (f i).val a v }⟩
  left_inv _ := ext (LinearMap.ext fun _ ↦ rfl)
  right_inv _ := funext fun _ ↦ ext (LinearMap.ext fun _ ↦ rfl)
  map_add' _ _ := funext fun _ ↦ ext (LinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := by
    dsimp only [RingHom.id_apply]
    exact funext fun _ ↦ ext (LinearMap.ext fun _ ↦ rfl)

end EndOpHomMod

namespace CornerE

open EndOp

variable {A M : Type u} [Ring A] [AddCommGroup M] [Module A M]

local notation "B" => EndOp A M
local notation "e" => idemE A M
local notation "F" => EndOpHomMod (A := A) (L := M)

/-- The counit `e Hom_A(V,Y) ≃ Y` of the corner adjunction. -/
def eval (Y : Type u) [AddCommGroup Y] [Module A Y] : cornerE e (F Y) ≃ₗ[A] Y where
  toFun f := f.1.val (1, 0)
  invFun y := ⟨⟨(LinearMap.fst A A M).smulRight y⟩, EndOpHomMod.ext (LinearMap.ext fun _ ↦ rfl)⟩
  left_inv f := by
    apply Subtype.ext
    apply EndOpHomMod.ext
    apply LinearMap.ext
    intro v
    change v.1 • f.1.val (1, 0) = f.1.val v
    rw [← map_smul]
    have h : v.1 • ((1 : A), (0 : M)) = (v.1, 0) := Prod.ext (mul_one _) (smul_zero _)
    rw [h]
    exact congrArg (fun g : F Y ↦ g.val v) f.2
  right_inv y := one_smul A y
  map_add' _ _ := rfl
  map_smul' a f := by
    change f.1.val (1 * a, 0) = a • f.1.val (1, 0)
    rw [one_mul, ← map_smul]
    exact congrArg f.1.val (Prod.ext (mul_one a).symm (smul_zero a).symm)

variable {X : Type u} [AddCommGroup X] [Module (EndOp A M) X]
  {Y : Type u} [AddCommGroup Y] [Module A Y]

/-- For `v ∈ V`, the endomorphism `(a,m) ↦ a • v` takes `x ∈ X` to the corner.
This is the action of `eB ≃ V` on `X`. -/
def orbit (x : X) : (A × M) →ₗ[A] cornerE e X :=
  (map (LinearMap.toSpanSingleton B X x)).comp regularEquiv.symm.toLinearMap

/-- The corner adjunction. Its inverse sends `g : eX → Y` to `x ↦ (v ↦ g(vx))`. -/
def homEquiv : (X →ₗ[B] F Y) ≃ (cornerE e X →ₗ[A] Y) where
  toFun f := (eval Y).toLinearMap.comp (map f)
  invFun g :=
    { toFun x := ⟨g.comp (orbit x)⟩
      map_add' x y := EndOpHomMod.ext (LinearMap.ext fun v ↦ by
        change g (orbit (x + y) v) = g (orbit x v) + g (orbit y v)
        rw [← map_add]
        exact congrArg g (Subtype.ext (smul_add _ _ _)))
      map_smul' b x := EndOpHomMod.ext (LinearMap.ext fun v ↦ by
        change g (orbit (b • x) v) = g (orbit x (b.val.unop v))
        apply congrArg g
        apply Subtype.ext
        change (regularEquiv.symm v).1 • (b • x) = (regularEquiv.symm (b.val.unop v)).1 • x
        rw [← mul_smul]
        exact congrArg (· • x) (EndOp.ext (unop_injective (LinearMap.ext fun w ↦
          map_smul b.val.unop w.1 v)))) }
  left_inv f := by
    apply LinearMap.ext
    intro x
    apply EndOpHomMod.ext
    apply LinearMap.ext
    intro v
    change (f ((regularEquiv.symm v).1 • x)).val (1, 0) = (f x).val v
    rw [map_smul]
    exact congrArg (f x).val (one_smul A v)
  right_inv g := by
    apply LinearMap.ext
    intro x
    change g (orbit x.1 (1, 0)) = g x
    apply congrArg g
    apply Subtype.ext
    change (regularEquiv.symm ((1 : A), (0 : M))).1 • x.1 = x.1
    have h : (regularEquiv.symm ((1 : A), (0 : M))).1 = e := by
      apply EndOp.ext
      apply unop_injective
      exact LinearMap.ext fun w ↦ Prod.ext (mul_one _) (smul_zero _)
    rw [h]
    exact x.2

variable (A M)

/-- Restrict a module to its corner at the regular summand. -/
def restrict : ModuleCat.{u} B ⥤ ModuleCat.{u} A where
  obj X := ModuleCat.of A (cornerE e X)
  map f := ModuleCat.ofHom (map f.hom)

/-- The right adjoint to restriction, given by `Hom_A(A × M, -)`. -/
def coind : ModuleCat.{u} A ⥤ ModuleCat.{u} B where
  obj Y := ModuleCat.of B (F Y)
  map f := ModuleCat.ofHom (EndOpHomMod.map f.hom)

instance : (coind A M).Additive where
  map_add := rfl

instance : (restrict A M).PreservesMonomorphisms where
  preserves f hf := (ModuleCat.mono_iff_injective _).mpr fun _ _ h ↦
    Subtype.ext ((ModuleCat.mono_iff_injective f).mp hf (congrArg Subtype.val h))

/-- The corner adjunction on module categories. -/
def adj : restrict A M ⊣ coind A M :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦ (ModuleCat.homEquiv (M := (restrict A M).obj X) (N := Y)).trans
        ((homEquiv (X := X) (Y := Y) (A := A) (M := M)).symm.trans
          (ModuleCat.homEquiv (M := X) (N := (coind A M).obj Y)).symm)
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

instance : IsIso (adj A M).counit := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro Y
  change IsIso (eval (A := A) (M := M) Y).toModuleIso.hom
  infer_instance

/-- Coinduction is fully faithful since its counit is evaluation at the generator. -/
def fullyFaithful : (coind A M).FullyFaithful := (adj A M).fullyFaithfulROfIsIsoCounit

instance : (coind A M).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (adj A M)

end CornerE

end IntegralARC.Endomorphism
