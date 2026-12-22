module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! # The module of an augmentation

Restrict the regular module of the ground ring along the augmentation.
Evaluation at one identifies the endomorphism group with the scalars.
-/

@[expose] public noncomputable section

namespace IntegralARC.Endomorphism

open CategoryTheory

universe u

/-- Rank-one left `A`-module associated to an `R`-algebra augmentation `ε : A →ₐ[R] R`. -/
structure AugModR (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]
    (_ε : A →ₐ[R] R) : Type u where
  val : R

namespace AugModR

variable {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A] {ε : A →ₐ[R] R}

@[ext]
lemma ext {x y : AugModR R A ε} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

abbrev valEquiv : AugModR R A ε ≃ R where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (AugModR R A ε) := valEquiv.addCommGroup

abbrev valAddEquiv : AugModR R A ε ≃+ R where
  toEquiv := valEquiv
  map_add' _ _ := rfl

instance instModuleR : Module R (AugModR R A ε) := valAddEquiv.module R

instance instModuleA : Module A (AugModR R A ε) := Module.compHom _ ε.toRingHom

instance instScalarTower : IsScalarTower R A (AugModR R A ε) where
  smul_assoc r a x := ext (by
    change ε (r • a) * x.val = r * (ε a * x.val)
    rw [map_smul, smul_eq_mul, mul_assoc])

def toRLinearEquiv : AugModR R A ε ≃ₗ[R] R where
  toEquiv := valEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFree : Module.Free R (AugModR R A ε) :=
  Module.Free.of_equiv toRLinearEquiv.symm

instance instFinite : Module.Finite R (AugModR R A ε) :=
  Module.Finite.equiv toRLinearEquiv.symm

instance instNontrivial [Nontrivial R] : Nontrivial (AugModR R A ε) :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg AugModR.val h)⟩⟩

@[simp] lemma zero_val : (0 : AugModR R A ε).val = 0 := rfl
@[simp] lemma add_val (x y : AugModR R A ε) : (x + y).val = x.val + y.val := rfl
@[simp] lemma smul_R_val (r : R) (x : AugModR R A ε) : (r • x).val = r * x.val := rfl
@[simp] lemma smul_A_val (a : A) (x : AugModR R A ε) : (a • x).val = ε a * x.val := rfl

/-- `End_A(AugModR R A ε) ≃+ R` via evaluation at `⟨1⟩`. -/
def endEquiv (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A] (ε : A →ₐ[R] R) :
    (ModuleCat.of A (AugModR R A ε) ⟶ ModuleCat.of A (AugModR R A ε)) ≃+ R where
  toFun f := (f.hom ⟨1⟩).val
  invFun r := ModuleCat.ofHom
    { toFun := fun x ↦ ⟨r * x.val⟩
      map_add' := fun a b ↦ ext (mul_add r a.val b.val)
      map_smul' := fun a x ↦ ext (by
        change r * (ε a * x.val) = ε a * (r * x.val); ring) }
  left_inv f := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    apply ext
    have h1 : x = (algebraMap R A x.val) • (⟨1⟩ : AugModR R A ε) :=
      ext (by change x.val = ε (algebraMap R A x.val) * 1; rw [AlgHom.commutes, mul_one]; rfl)
    conv_rhs => rw [h1]
    rw [map_smul]
    change (f.hom ⟨1⟩).val * x.val = ε (algebraMap R A x.val) * (f.hom ⟨1⟩).val
    rw [AlgHom.commutes]; change _ = x.val * _; exact mul_comm _ _
  right_inv r := mul_one r
  map_add' _ _ := rfl

end AugModR

end IntegralARC.Endomorphism
