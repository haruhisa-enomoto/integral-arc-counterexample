module

public import IntegralARC.Endomorphism.AugMod
public import IntegralARC.Endomorphism.InfiniteGrade
public import IntegralARC.Endomorphism.TriangularAlgebra
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-! # Induction and the two arms of the wedge

A module over the wedge W is a pair of A-modules mapping to a common
R-module. Induction from either outer vertex is exact and left adjoint
to evaluation. The functor Hᵢ puts the given module at vertex i and
uses its underlying R-module, inflated along the augmentation, at the
other vertex.
-/

@[expose] public noncomputable section

namespace IntegralARC.Endomorphism

open TensorProduct CategoryTheory CategoryTheory.Abelian MulOpposite

universe u

/-- Diamond-free wrapper giving any `R`-module `N` the inflated left `A`-module structure via `ε`. -/
structure InflateAug (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]
    (_ε : A →ₐ[R] R) (N : Type u) : Type u where
  val : N

namespace InflateAug

@[ext]
lemma ext {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A] {ε : A →ₐ[R] R}
    {N : Type u} {x y : InflateAug R A ε N} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

variable {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A] {ε : A →ₐ[R] R}
  {N : Type u} [AddCommGroup N] [Module R N]

def valEquiv : InflateAug R A ε N ≃ N where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (InflateAug R A ε N) := valEquiv.addCommGroup

def valAddEquiv : InflateAug R A ε N ≃+ N where
  toEquiv := valEquiv
  map_add' _ _ := rfl

instance instModuleR : Module R (InflateAug R A ε N) := valAddEquiv.module R

instance instModuleA : Module A (InflateAug R A ε N) := Module.compHom _ ε.toRingHom

instance instScalarTower : IsScalarTower R A (InflateAug R A ε N) where
  smul_assoc r a x := ext (by
    change (ε (r • a)) • x.val = r • ((ε a) • x.val)
    rw [map_smul, smul_eq_mul, mul_smul])

def toRLinearEquiv : InflateAug R A ε N ≃ₗ[R] N where
  toEquiv := valEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFree [Module.Free R N] : Module.Free R (InflateAug R A ε N) :=
  Module.Free.of_equiv toRLinearEquiv.symm

instance instFinite [Module.Finite R N] : Module.Finite R (InflateAug R A ε N) :=
  Module.Finite.equiv toRLinearEquiv.symm

/-- Exact inflation functor `ModuleCat R ⥤ ModuleCat A` along `ε : A →ₐ[R] R`. -/
def functor (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A] (ε : A →ₐ[R] R) :
    ModuleCat.{u} R ⥤ ModuleCat.{u} A :=
  ModuleCat.restrictScalars ε.toRingHom

instance functor_additive (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]
    (ε : A →ₐ[R] R) : (functor R A ε).Additive :=
  inferInstanceAs (ModuleCat.restrictScalars ε.toRingHom).Additive

instance functor_preservesFiniteLimits (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]
    (ε : A →ₐ[R] R) : Limits.PreservesFiniteLimits (functor R A ε) :=
  inferInstanceAs (Limits.PreservesFiniteLimits (ModuleCat.restrictScalars ε.toRingHom))

instance functor_preservesFiniteColimits (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]
    (ε : A →ₐ[R] R) : Limits.PreservesFiniteColimits (functor R A ε) :=
  inferInstanceAs (Limits.PreservesFiniteColimits (ModuleCat.restrictScalars ε.toRingHom))

/-- Exact forgetful functor `ModuleCat A ⥤ ModuleCat R` along `algebraMap R A`. -/
def forgetToR (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A] :
    ModuleCat.{u} A ⥤ ModuleCat.{u} R :=
  ModuleCat.restrictScalars (algebraMap R A)

instance forgetToR_additive (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A] :
    (forgetToR R A).Additive :=
  inferInstanceAs (ModuleCat.restrictScalars (algebraMap R A)).Additive

instance forgetToR_preservesFiniteLimits (R : Type u) [CommRing R] (A : Type u) [Ring A]
    [Algebra R A] : Limits.PreservesFiniteLimits (forgetToR R A) :=
  inferInstanceAs (Limits.PreservesFiniteLimits (ModuleCat.restrictScalars (algebraMap R A)))

instance forgetToR_preservesFiniteColimits (R : Type u) [CommRing R] (A : Type u) [Ring A]
    [Algebra R A] : Limits.PreservesFiniteColimits (forgetToR R A) :=
  inferInstanceAs (Limits.PreservesFiniteColimits (ModuleCat.restrictScalars (algebraMap R A)))

end InflateAug

/-- Diamond-free wrapper around `A` as an `(R, A)`-bimodule (left `R`-module, right `A`-module). -/
structure RightReg (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A] : Type u where
  val : A

namespace RightReg

variable {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A]

@[ext]
lemma ext {x y : RightReg R A} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

def valEquiv : RightReg R A ≃ A where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (RightReg R A) := valEquiv.addCommGroup

def valAddEquiv : RightReg R A ≃+ A where
  toEquiv := valEquiv
  map_add' _ _ := rfl

instance instModuleR : Module R (RightReg R A) := valAddEquiv.module R

instance instModuleAop : Module Aᵐᵒᵖ (RightReg R A) := valAddEquiv.module Aᵐᵒᵖ

instance instScalarTowerR : IsScalarTower R R (RightReg R A) := inferInstance

instance instScalarTowerAop : IsScalarTower R Aᵐᵒᵖ (RightReg R A) where
  smul_assoc r a x := ext (by
    change x.val * (r • a.unop) = r • (x.val * a.unop)
    exact mul_smul_comm r x.val a.unop)

instance instSMulCommClass : SMulCommClass R Aᵐᵒᵖ (RightReg R A) where
  smul_comm r a x := ext (by
    change r • (x.val * a.unop) = (r • x.val) * a.unop
    exact (smul_mul_assoc r x.val a.unop).symm)

def toRLinearEquiv : RightReg R A ≃ₗ[R] A where
  toEquiv := valEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFree [Module.Free R A] : Module.Free R (RightReg R A) :=
  Module.Free.of_equiv toRLinearEquiv.symm

instance instFinite [Module.Finite R A] : Module.Finite R (RightReg R A) :=
  Module.Finite.equiv toRLinearEquiv.symm

@[simp] lemma zero_val : (0 : RightReg R A).val = 0 := rfl
@[simp] lemma add_val (x y : RightReg R A) : (x + y).val = x.val + y.val := rfl
@[simp] lemma smul_R_val (r : R) (x : RightReg R A) : (r • x).val = r • x.val := rfl
@[simp] lemma smul_Aop_val (a : Aᵐᵒᵖ) (x : RightReg R A) : (a • x).val = x.val * a.unop := rfl

end RightReg

/-! ## The wedge algebra and its two arms -/

/-- The triangular wedge algebra `W = TriAlg3 R A A R A A` of Lemma 5.4. -/
abbrev WedgeAlg (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A] : Type u :=
  TriAlg3 R A A R (RightReg R A) (RightReg R A)

namespace WedgeAlg

section Functors

variable (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]

/-! ## Induction along one arrow

For either outer vertex i, the column Weᵢ has two copies of the
right regular module, generated by eᵢ and by the arrow tᵢ to the
centre. Thus induction sends N to N → N with the identity arrow.
The two multiplication formulas for the column give the counit.
-/

inductive Outer
  | first
  | second

namespace Outer

variable {R A} (i : Outer)

def diagonal (w : WedgeAlg R A) : A :=
  match i with
  | first => w.s₁
  | second => w.s₂

def entry (w : WedgeAlg R A) : A :=
  match i with
  | first => w.u₁.val
  | second => w.u₂.val

def corner (a : A) : WedgeAlg R A :=
  match i with
  | first => ⟨a, 0, 0, 0, 0⟩
  | second => ⟨0, a, 0, 0, 0⟩

def arrow : WedgeAlg R A :=
  match i with
  | first => ⟨0, 0, 0, ⟨1⟩, 0⟩
  | second => ⟨0, 0, 0, 0, ⟨1⟩⟩

lemma mul_corner (w : WedgeAlg R A) :
    w * i.corner 1 = i.corner (i.diagonal w) + i.arrow * i.corner (i.entry w) := by
  cases i <;> ext <;> simp [corner, diagonal, arrow, entry]

lemma mul_arrow (w : WedgeAlg R A) :
    w * i.arrow = i.arrow * i.corner (algebraMap R A w.s₀) := by
  cases i <;> ext <;> simp [corner, arrow, Algebra.algebraMap_eq_smul_one]

end Outer

/-- The nonzero components of the diagram induced from i. -/
structure IndObj (_i : Outer) (N : Type u) where
  outer : N
  centre : N

namespace IndObj

variable {R A} {i : Outer} {N : Type u}

@[ext]
lemma ext {x y : IndObj i N} (h : x.outer = y.outer) (k : x.centre = y.centre) :
    x = y := by cases x; cases y; cases h; cases k; rfl

variable [AddCommGroup N] [Module A N]

instance : AddCommGroup (IndObj i N) :=
  Equiv.addCommGroup
    { toFun := fun x ↦ (x.outer, x.centre)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance : SMul (WedgeAlg R A) (IndObj i N) where
  smul w x := ⟨i.diagonal w • x.outer,
    i.entry w • x.outer + algebraMap R A w.s₀ • x.centre⟩

@[simp] lemma zero_outer : (0 : IndObj i N).outer = 0 := rfl
@[simp] lemma zero_centre : (0 : IndObj i N).centre = 0 := rfl
@[simp] lemma add_outer (x y : IndObj i N) : (x+y).outer = x.outer + y.outer := rfl
@[simp] lemma add_centre (x y : IndObj i N) : (x+y).centre = x.centre + y.centre := rfl
@[simp] lemma smul_outer (w : WedgeAlg R A) (x : IndObj i N) :
    (w • x).outer = i.diagonal w • x.outer := rfl
@[simp] lemma smul_centre (w : WedgeAlg R A) (x : IndObj i N) :
    (w • x).centre = i.entry w • x.outer + algebraMap R A w.s₀ • x.centre := rfl

open Outer in
instance : Module (WedgeAlg R A) (IndObj i N) where
  one_smul x := by cases i <;> apply ext <;> simp [diagonal, entry]
  mul_smul v w x := by
    cases i <;> apply ext <;>
      simp [diagonal, entry, add_smul, Algebra.smul_def, mul_smul, smul_add] <;> abel
  smul_zero w := by apply ext <;> simp
  smul_add w x y := by apply ext <;> simp [smul_add]; abel
  add_smul v w x := by
    cases i <;> apply ext <;> simp [diagonal, entry, add_smul] <;> abel
  zero_smul x := by cases i <;> apply ext <;> simp [diagonal, entry]

end IndObj

namespace Outer

variable (i : Outer)

/-- Induction at either outer vertex. -/
def induce : ModuleCat.{u} A ⥤ ModuleCat.{u} (WedgeAlg R A) where
  obj N := ModuleCat.of (WedgeAlg R A) (IndObj i N)
  map f := ModuleCat.ofHom
    { toFun := fun x ↦ ⟨f.hom x.outer, f.hom x.centre⟩
      map_add' := fun _ _ ↦ IndObj.ext (map_add f.hom _ _) (map_add f.hom _ _)
      map_smul' := fun _ _ ↦ IndObj.ext (map_smul f.hom _ _) (by
        simp only [IndObj.smul_centre, map_add, map_smul, RingHom.id_apply]) }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (i.induce R A).Additive where
  map_add := fun {_ _ _ _} ↦ rfl

lemma induce_exact (K : ShortComplex (ModuleCat.{u} A)) (hK : K.Exact) :
    (K.map (i.induce R A)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff] at hK ⊢
  intro y hy
  obtain ⟨a, ha⟩ := hK y.outer (congrArg IndObj.outer hy)
  obtain ⟨b, hb⟩ := hK y.centre (congrArg IndObj.centre hy)
  exact ⟨⟨a,b⟩, IndObj.ext ha hb⟩

instance : Limits.PreservesFiniteLimits (i.induce R A) := by
  have h := ((Functor.exact_tfae (i.induce R A)).out 2 4).mp (i.induce_exact R A)
  exact h.1

instance : Limits.PreservesFiniteColimits (i.induce R A) := by
  have h := ((Functor.exact_tfae (i.induce R A)).out 2 4).mp (i.induce_exact R A)
  exact h.2

abbrev eval : ModuleCat.{u} (WedgeAlg R A) ⥤ ModuleCat.{u} A :=
  match i with
  | first => TriAlg3.eval₁
  | second => TriAlg3.eval₂

/-- The inclusion eᵢY → Y. -/
def incl (Y : ModuleCat.{u} (WedgeAlg R A)) : (i.eval R A).obj Y →+ Y := by
  cases i <;> exact { toFun := fun x ↦ x.1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

variable {R A} {Y : ModuleCat.{u} (WedgeAlg R A)}

lemma incl_smul (a : A) (x : (i.eval R A).obj Y) :
    i.incl R A Y (a • x) = (i.corner a : WedgeAlg R A) • i.incl R A Y x := by cases i <;> rfl

lemma corner_fix (x : (i.eval R A).obj Y) :
    (i.corner 1 : WedgeAlg R A) • i.incl R A Y x = i.incl R A Y x := by
  rw [← incl_smul, one_smul]

variable (R A)

lemma corner_smul (N : ModuleCat.{u} A) (a : A) (x : N) :
    (i.corner a : WedgeAlg R A) • (⟨x, 0⟩ : IndObj i N) = ⟨a • x, 0⟩ := by
  cases i <;> apply IndObj.ext <;> simp [corner, diagonal, entry]

lemma corner_one (N : ModuleCat.{u} A) (x : N) :
    (i.corner 1 : WedgeAlg R A) • (⟨x, 0⟩ : IndObj i N) = ⟨x, 0⟩ := by
  rw [corner_smul, one_smul]

/-- Each element of N starts at vertex i. -/
def unit : 𝟭 (ModuleCat.{u} A) ⟶ i.induce R A ⋙ i.eval R A where
  app N := by
    cases i
    · exact ModuleCat.ofHom
        { toFun := fun x ↦ ⟨⟨x, 0⟩, first.corner_one R A N x⟩
          map_add' := fun _ _ ↦ Subtype.ext (IndObj.ext rfl (add_zero 0).symm)
          map_smul' := fun a x ↦ Subtype.ext (first.corner_smul R A N a x).symm }
    · exact ModuleCat.ofHom
        { toFun := fun x ↦ ⟨⟨x, 0⟩, second.corner_one R A N x⟩
          map_add' := fun _ _ ↦ Subtype.ext (IndObj.ext rfl (add_zero 0).symm)
          map_smul' := fun a x ↦ Subtype.ext (second.corner_smul R A N a x).symm }
  naturality _ _ f := by
    cases i <;> apply ModuleCat.hom_ext <;> apply LinearMap.ext <;> intro n <;>
      exact Subtype.ext (IndObj.ext rfl (map_zero f.hom).symm)

lemma incl_map {X Y : ModuleCat.{u} (WedgeAlg R A)} (f : X ⟶ Y) (x : (i.eval R A).obj X) :
    i.incl R A Y (((i.eval R A).map f).hom x) = f.hom (i.incl R A X x) := by cases i <;> rfl

/-- The two generators of the column act by the inclusion and the arrow. -/
def counit : i.eval R A ⋙ i.induce R A ⟶ 𝟭 (ModuleCat.{u} (WedgeAlg R A)) where
  app Y := ModuleCat.ofHom
    { toFun := fun x ↦ i.incl R A Y x.outer + (i.arrow : WedgeAlg R A) • i.incl R A Y x.centre
      map_add' := fun _ _ ↦ by simp only [IndObj.add_outer, IndObj.add_centre, map_add, smul_add]; abel
      map_smul' := fun w x ↦ by
        simp only [IndObj.smul_outer, IndObj.smul_centre, map_add, incl_smul, smul_add,
          RingHom.id_apply]
        rw [← add_assoc, ← mul_smul, ← add_smul, ← mul_corner, mul_smul, corner_fix,
          ← mul_smul, ← mul_arrow, mul_smul] }
  naturality X Y f := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change i.incl R A Y (((i.eval R A).map f).hom x.outer) +
      (i.arrow : WedgeAlg R A) • i.incl R A Y (((i.eval R A).map f).hom x.centre) =
      f.hom (i.incl R A X x.outer + (i.arrow : WedgeAlg R A) • i.incl R A X x.centre)
    rw [incl_map, incl_map, map_add, map_smul]

/-- Induction along either arrow is left adjoint to evaluation at its source. -/
def adj : i.induce R A ⊣ i.eval R A where
  unit := i.unit R A
  counit := i.counit R A
  left_triangle_components N := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    have h (j : Outer) (p : IndObj j N) :
        (⟨p.outer, 0⟩ : IndObj j N) + (j.arrow : WedgeAlg R A) • (⟨p.centre, 0⟩ : IndObj j N) = p := by
      cases j <;> apply IndObj.ext <;> simp [diagonal, entry, arrow]
    cases i <;> exact h _ x
  right_triangle_components Y := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    have h (j : Outer) (y : Y) : y + (j.arrow : WedgeAlg R A) • (0 : Y) = y := by simp
    cases i
    · exact Subtype.ext (h first x.1)
    · exact Subtype.ext (h second x.1)

end Outer

abbrev ind₁ := Outer.first.induce R A
abbrev ind₂ := Outer.second.induce R A
abbrev adjInd₁ := Outer.first.adj R A
abbrev adjInd₂ := Outer.second.adj R A

/-! ## A single diagram for both arms

For algebra endomorphisms φ and ψ of A, restrict N along φ and ψ at
the two outer vertices. The arrows to the centre are the identity on the
underlying R-module. Taking one endomorphism to be the identity and the
other to be the projection onto the scalars gives the two arms.
-/

/-- The diagram φ*N → N ← ψ*N. The coordinates are in vertex order 1, 2, 0. -/
structure ArmObj (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]
    (_φ _ψ : A →ₐ[R] A) (N : Type u) : Type u where
  x₁ : N
  x₂ : N
  x₀ : N

namespace ArmObj

variable {R A} {φ ψ : A →ₐ[R] A} {N : Type u}

@[ext]
lemma ext {a b : ArmObj R A φ ψ N} (h₁ : a.x₁ = b.x₁) (h₂ : a.x₂ = b.x₂)
    (h₀ : a.x₀ = b.x₀) : a = b := by
  cases a; cases b; cases h₁; cases h₂; cases h₀; rfl

variable [AddCommGroup N] [Module A N]

def coordinates : ArmObj R A φ ψ N ≃ N × N × N where
  toFun x := (x.x₁, x.x₂, x.x₀)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (ArmObj R A φ ψ N) := coordinates.addCommGroup

def coordinatesAdd : ArmObj R A φ ψ N ≃+ N × N × N where
  toEquiv := coordinates
  map_add' _ _ := rfl

instance instModuleR : Module R (ArmObj R A φ ψ N) :=
  let _ : Module R N := Module.compHom N (algebraMap R A)
  coordinatesAdd.module R

omit [Module A N] in
@[simp] lemma zero_x₁ : (0 : ArmObj R A φ ψ N).x₁ = 0 := rfl
omit [Module A N] in
@[simp] lemma zero_x₂ : (0 : ArmObj R A φ ψ N).x₂ = 0 := rfl
omit [Module A N] in
@[simp] lemma zero_x₀ : (0 : ArmObj R A φ ψ N).x₀ = 0 := rfl
omit [Module A N] in
@[simp] lemma add_x₁ (a b : ArmObj R A φ ψ N) : (a + b).x₁ = a.x₁ + b.x₁ := rfl
omit [Module A N] in
@[simp] lemma add_x₂ (a b : ArmObj R A φ ψ N) : (a + b).x₂ = a.x₂ + b.x₂ := rfl
omit [Module A N] in
@[simp] lemma add_x₀ (a b : ArmObj R A φ ψ N) : (a + b).x₀ = a.x₀ + b.x₀ := rfl
instance instSMulW : SMul (WedgeAlg R A) (ArmObj R A φ ψ N) where
  smul w x := ⟨φ w.s₁ • x.x₁, ψ w.s₂ • x.x₂,
    φ w.u₁.val • x.x₁ + ψ w.u₂.val • x.x₂ + algebraMap R A w.s₀ • x.x₀⟩

@[simp] lemma smul_W_x₁ (w : WedgeAlg R A) (x : ArmObj R A φ ψ N) :
    (w • x).x₁ = φ w.s₁ • x.x₁ := rfl
@[simp] lemma smul_W_x₂ (w : WedgeAlg R A) (x : ArmObj R A φ ψ N) :
    (w • x).x₂ = ψ w.s₂ • x.x₂ := rfl
@[simp] lemma smul_W_x₀ (w : WedgeAlg R A) (x : ArmObj R A φ ψ N) :
    (w • x).x₀ =
      φ w.u₁.val • x.x₁ + ψ w.u₂.val • x.x₂ + algebraMap R A w.s₀ • x.x₀ := rfl

instance instModuleW : Module (WedgeAlg R A) (ArmObj R A φ ψ N) where
  one_smul x := by apply ext <;> simp
  mul_smul v w x := by
    apply ext <;> simp [add_smul, Algebra.smul_def, mul_smul, smul_add]
    abel
  smul_zero w := by apply ext <;> simp
  smul_add w x y := by apply ext <;> simp [smul_add]; abel
  add_smul v w x := by apply ext <;> simp [add_smul]; abel
  zero_smul x := by apply ext <;> simp

instance instScalarTower : IsScalarTower R (WedgeAlg R A) (ArmObj R A φ ψ N) where
  smul_assoc r w x := by
    apply ext
    · change φ (r • w.s₁) • x.x₁ = algebraMap R A r • (φ w.s₁ • x.x₁)
      rw [map_smul, Algebra.smul_def, mul_smul]
    · change ψ (r • w.s₂) • x.x₂ = algebraMap R A r • (ψ w.s₂ • x.x₂)
      rw [map_smul, Algebra.smul_def, mul_smul]
    · change φ (r • w.u₁.val) • x.x₁ + ψ (r • w.u₂.val) • x.x₂ +
          algebraMap R A (r * w.s₀) • x.x₀ =
        algebraMap R A r • (φ w.u₁.val • x.x₁ + ψ w.u₂.val • x.x₂ +
          algebraMap R A w.s₀ • x.x₀)
      simp only [Algebra.smul_def, mul_smul, map_mul, smul_add, AlgHom.commutes]

def toProdEquiv [Module R N] [IsScalarTower R A N] : ArmObj R A φ ψ N ≃ₗ[R] N × N × N where
  toAddEquiv := coordinatesAdd
  map_smul' r x := by
    change ((algebraMap R A r) • x.x₁, (algebraMap R A r) • x.x₂, (algebraMap R A r) • x.x₀) =
      (r • x.x₁, r • x.x₂, r • x.x₀)
    simp [algebraMap_smul]

instance instFree [Module R N] [IsScalarTower R A N] [Module.Free R N] :
    Module.Free R (ArmObj R A φ ψ N) :=
  Module.Free.of_equiv toProdEquiv.symm

instance instFinite [Module R N] [IsScalarTower R A N] [Module.Finite R N] :
    Module.Finite R (ArmObj R A φ ψ N) :=
  Module.Finite.equiv toProdEquiv.symm

/-- The diagram on the regular module has a commuting right action. -/
instance instArmRightA : Module Aᵐᵒᵖ (ArmObj R A φ ψ A) where
  smul a x := ⟨x.x₁ * a.unop, x.x₂ * a.unop, x.x₀ * a.unop⟩
  one_smul _ := ArmObj.ext (mul_one _) (mul_one _) (mul_one _)
  mul_smul _ _ _ := ArmObj.ext (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm
  smul_zero _ := ArmObj.ext (zero_mul _) (zero_mul _) (zero_mul _)
  smul_add _ _ _ := ArmObj.ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
  add_smul _ _ _ := ArmObj.ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
  zero_smul _ := ArmObj.ext (mul_zero _) (mul_zero _) (mul_zero _)

instance instArmSMulCommWA : SMulCommClass (WedgeAlg R A) Aᵐᵒᵖ (ArmObj R A φ ψ A) where
  smul_comm w a x := ArmObj.ext
    (mul_assoc _ _ _).symm
    (mul_assoc _ _ _).symm
    (by
      change φ w.u₁.val * (x.x₁ * a.unop) + ψ w.u₂.val * (x.x₂ * a.unop) +
          algebraMap R A w.s₀ * (x.x₀ * a.unop) =
        (φ w.u₁.val * x.x₁ + ψ w.u₂.val * x.x₂ +
          algebraMap R A w.s₀ * x.x₀) * a.unop
      simp only [add_mul, mul_assoc])

instance instArmSMulCommRA : SMulCommClass R Aᵐᵒᵖ (ArmObj R A φ ψ A) where
  smul_comm r a x := ArmObj.ext
    (by change algebraMap R A r * (x.x₁ * a.unop) = (algebraMap R A r * x.x₁) * a.unop; rw [mul_assoc])
    (by change algebraMap R A r * (x.x₂ * a.unop) = (algebraMap R A r * x.x₂) * a.unop; rw [mul_assoc])
    (by change algebraMap R A r * (x.x₀ * a.unop) = (algebraMap R A r * x.x₀) * a.unop; rw [mul_assoc])

lemma op_algebraMap_smul (r : R) (x : ArmObj R A φ ψ A) :
    op (algebraMap R A r) • x = r • x :=
  ArmObj.ext
    (by change x.x₁ * algebraMap R A r = algebraMap R A r * x.x₁; exact (Algebra.commutes r x.x₁).symm)
    (by change x.x₂ * algebraMap R A r = algebraMap R A r * x.x₂; exact (Algebra.commutes r x.x₂).symm)
    (by change x.x₀ * algebraMap R A r = algebraMap R A r * x.x₀; exact (Algebra.commutes r x.x₀).symm)

end ArmObj

/-- Restriction along two endomorphisms, with identity arrows. -/
def armFunctor (φ ψ : A →ₐ[R] A) : ModuleCat.{u} A ⥤ ModuleCat.{u} (WedgeAlg R A) where
  obj N := ModuleCat.of (WedgeAlg R A) (ArmObj R A φ ψ N)
  map f := ModuleCat.ofHom
    { toFun := fun x ↦ ⟨f.hom x.x₁, f.hom x.x₂, f.hom x.x₀⟩
      map_add' := fun _ _ ↦ ArmObj.ext (map_add f.hom _ _) (map_add f.hom _ _) (map_add f.hom _ _)
      map_smul' := fun w x ↦ ArmObj.ext (map_smul f.hom _ _) (map_smul f.hom _ _) (by
        simp only [ArmObj.smul_W_x₀, map_add, map_smul, RingHom.id_apply]) }
  map_id _ := rfl
  map_comp _ _ := rfl

instance instArmFunctorAdditive (φ ψ : A →ₐ[R] A) : (armFunctor R A φ ψ).Additive where
  map_add := fun {_ _ _ _} ↦ rfl

lemma armFunctor_map_exact (φ ψ : A →ₐ[R] A) (K : ShortComplex (ModuleCat.{u} A)) (hK : K.Exact) :
    (K.map (armFunctor R A φ ψ)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff] at hK ⊢
  intro y hy
  obtain ⟨x₁, hx₁⟩ := hK y.x₁ (congrArg ArmObj.x₁ hy)
  obtain ⟨x₂, hx₂⟩ := hK y.x₂ (congrArg ArmObj.x₂ hy)
  obtain ⟨x₀, hx₀⟩ := hK y.x₀ (congrArg ArmObj.x₀ hy)
  exact ⟨⟨x₁, x₂, x₀⟩, ArmObj.ext hx₁ hx₂ hx₀⟩

instance instArmFunctorPreservesFiniteLimits (φ ψ : A →ₐ[R] A) :
    Limits.PreservesFiniteLimits (armFunctor R A φ ψ) := by
  have h := ((Functor.exact_tfae (armFunctor R A φ ψ)).out 2 4).mp (armFunctor_map_exact R A φ ψ)
  exact h.1

instance instArmFunctorPreservesFiniteColimits (φ ψ : A →ₐ[R] A) :
    Limits.PreservesFiniteColimits (armFunctor R A φ ψ) := by
  have h := ((Functor.exact_tfae (armFunctor R A φ ψ)).out 2 4).mp (armFunctor_map_exact R A φ ψ)
  exact h.2

/-- The endomorphism of A projecting onto the scalar subalgebra. -/
abbrev scalarProjection (ε : A →ₐ[R] R) : A →ₐ[R] A := (Algebra.ofId R A).comp ε

/-- The first arm restricts the action at vertex 2 to scalars. -/
abbrev Arm1Obj (ε : A →ₐ[R] R) := ArmObj R A (AlgHom.id R A) (scalarProjection R A ε)

/-- The second arm restricts the action at vertex 1 to scalars. -/
abbrev Arm2Obj (ε : A →ₐ[R] R) := ArmObj R A (scalarProjection R A ε) (AlgHom.id R A)

abbrev armFunctor₁ (ε : A →ₐ[R] R) := armFunctor R A (AlgHom.id R A) (scalarProjection R A ε)
abbrev armFunctor₂ (ε : A →ₐ[R] R) := armFunctor R A (scalarProjection R A ε) (AlgHom.id R A)

end Functors

end WedgeAlg

end IntegralARC.Endomorphism
