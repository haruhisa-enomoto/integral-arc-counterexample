/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Endomorphism.TriangularAlgebra
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Duals of principal right ideals

For an idempotent e in S, the left module D(eS) represents linear forms
on the e-corner. With e = 1 we obtain the dual regular module. For the
auxiliary triangular algebra J(T), evaluation of D(e₂J(T)) at the two
corners gives T and the base ring.
-/

@[expose] public section

universe u

open CategoryTheory Abelian Limits IntegralARC.Endomorphism
open scoped TensorProduct

namespace IntegralARC

section CoindIdem

variable (R : Type u) [CommRing R] (S : Type u) [Ring S] [Algebra R S]

/-- The `R`-submodule `{ x : X | e • x = x }` of a left `S`-module `X` (diamond-free). -/
def idemSubmodule (R : Type u) [CommRing R] {S : Type u} [Ring S] [Algebra R S]
    (e : S) (X : Type u) [AddCommGroup X] [Module R X] [Module S X] [IsScalarTower R S X] :
    Submodule R X where
  carrier := { x : X | e • x = x }
  add_mem' {a b} ha hb := by change e • (a + b) = a + b; rw [smul_add, ha, hb]
  zero_mem' := smul_zero e
  smul_mem' r a ha := by
    change e • (r • a) = r • a
    have hcomm : e • (r • a) = r • (e • a) := by
      rw [← smul_one_smul S r a, ← mul_smul, ← smul_one_smul S r (e • a), ← mul_smul]
      congr 1; rw [← Algebra.algebraMap_eq_smul_one, Algebra.commutes]
    rw [hcomm, ha]

/-- The right ideal `e • S = { b : S | e * b = b }` as an `R`-submodule of `S`. -/
def RightIdemSub (e : S) : Submodule R S where
  carrier := { b : S | e * b = b }
  add_mem' {a b} ha hb := by change e * (a + b) = a + b; rw [mul_add, ha, hb]
  zero_mem' := mul_zero e
  smul_mem' r a ha := by change e * (r • a) = r • a; rw [mul_smul_comm, ha]

namespace RightIdemSub

variable {R S}

/-- Right multiplication on `RightIdemSub R S e`. -/
def mulRight {e : S} (q : RightIdemSub R S e) (s : S) : RightIdemSub R S e :=
  ⟨q.1 * s, by change e * (q.1 * s) = q.1 * s; rw [← mul_assoc, q.2]⟩

@[simp]
lemma mulRight_val {e : S} (q : RightIdemSub R S e) (s : S) :
    (RightIdemSub.mulRight q s).1 = q.1 * s := rfl

/-- `RightIdemSub R S 1 ≃ₗ[R] S`. -/
def equivSelf (R : Type u) [CommRing R] (S : Type u) [Ring S] [Algebra R S] :
    RightIdemSub R S (1 : S) ≃ₗ[R] S where
  toFun q := q.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun s := ⟨s, one_mul s⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFreeOne [Module.Free R S] : Module.Free R (RightIdemSub R S (1 : S)) :=
  Module.Free.of_equiv (equivSelf R S).symm

instance instFiniteOne [Module.Finite R S] : Module.Finite R (RightIdemSub R S (1 : S)) :=
  Module.Finite.equiv (equivSelf R S).symm

/-- For `TriAlg2 R S R U`, `RightIdemSub R (TriAlg2 R S R U) e₂ ≃ₗ[R] U × R`. -/
def triAlg2Equiv (R : Type u) [CommRing R]
    (S : Type u) [Ring S] [Algebra R S]
    (U : Type u) [AddCommGroup U] [Module R U] [Module Sᵐᵒᵖ U]
    [IsScalarTower R Sᵐᵒᵖ U] [SMulCommClass R Sᵐᵒᵖ U] :
    RightIdemSub R (TriAlg2 R S R U) (TriAlg2.e₂ (R := R) (S := S) (T := R) (U := U)) ≃ₗ[R]
      U × R where
  toFun q := (q.1.u, q.1.t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨⟨0, p.2, p.1⟩, by
    change TriAlg2.e₂ * (⟨0, p.2, p.1⟩ : TriAlg2 R S R U) = ⟨0, p.2, p.1⟩
    ext
    · exact zero_mul 0
    · exact one_mul p.2
    · change MulOpposite.op (0 : S) • (0 : U) + (1 : R) • p.1 = p.1
      rw [smul_zero, zero_add, one_smul]⟩
  left_inv q := by
    apply Subtype.ext
    have hq : TriAlg2.e₂ * q.1 = q.1 := q.2
    ext
    · have := congrArg TriAlg2.s hq
      simpa [TriAlg2.e₂] using this
    · rfl
    · rfl
  right_inv _ := rfl

instance instFreeTriAlg2 {U : Type u} [AddCommGroup U] [Module R U] [Module Sᵐᵒᵖ U]
    [IsScalarTower R Sᵐᵒᵖ U] [SMulCommClass R Sᵐᵒᵖ U] [Module.Free R U] :
    Module.Free R
      (RightIdemSub R (TriAlg2 R S R U) (TriAlg2.e₂ (R := R) (S := S) (T := R) (U := U))) :=
  Module.Free.of_equiv (triAlg2Equiv R S U).symm

instance instFiniteTriAlg2 {U : Type u} [AddCommGroup U] [Module R U] [Module Sᵐᵒᵖ U]
    [IsScalarTower R Sᵐᵒᵖ U] [SMulCommClass R Sᵐᵒᵖ U] [Module.Finite R U] :
    Module.Finite R
      (RightIdemSub R (TriAlg2 R S R U) (TriAlg2.e₂ (R := R) (S := S) (T := R) (U := U))) :=
  Module.Finite.equiv (triAlg2Equiv R S U).symm

end RightIdemSub

/-- The coinduced left `S`-module `Hom_R(e • S, R)` for an idempotent `e : S`,
with left `S`-action `(s • φ)(q) = φ(q * s)`. -/
structure CoindIdem (e : S) where
  toDual : Module.Dual R (RightIdemSub R S e)

namespace CoindIdem

variable {R S}

@[ext]
lemma ext {e : S} {φ ψ : CoindIdem R S e} (h : φ.toDual = ψ.toDual) : φ = ψ := by
  cases φ; cases ψ; congr

/-- Underlying equivalence `CoindIdem R S e ≃ Module.Dual R (RightIdemSub R S e)`. -/
def toDualEquiv (e : S) : CoindIdem R S e ≃ Module.Dual R (RightIdemSub R S e) where
  toFun := toDual
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup (e : S) : AddCommGroup (CoindIdem R S e) :=
  (toDualEquiv e).addCommGroup

instance instModuleR (e : S) : Module R (CoindIdem R S e) where
  smul r φ := ⟨r • φ.toDual⟩
  one_smul φ := ext (one_smul R φ.toDual)
  mul_smul r₁ r₂ φ := ext (mul_smul r₁ r₂ φ.toDual)
  smul_zero r := ext (smul_zero r)
  smul_add r φ ψ := ext (smul_add r φ.toDual ψ.toDual)
  add_smul r₁ r₂ φ := ext (add_smul r₁ r₂ φ.toDual)
  zero_smul φ := ext (zero_smul R φ.toDual)

/-- Linear equivalence `CoindIdem R S e ≃ₗ[R] Module.Dual R (RightIdemSub R S e)`. -/
def toDualLinearEquiv (e : S) : CoindIdem R S e ≃ₗ[R] Module.Dual R (RightIdemSub R S e) where
  toEquiv := toDualEquiv e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFree (e : S) [Module.Free R (RightIdemSub R S e)]
    [Module.Finite R (RightIdemSub R S e)] : Module.Free R (CoindIdem R S e) :=
  Module.Free.of_equiv (toDualLinearEquiv e).symm

instance instFinite (e : S) [Module.Free R (RightIdemSub R S e)]
    [Module.Finite R (RightIdemSub R S e)] : Module.Finite R (CoindIdem R S e) :=
  Module.Finite.equiv (toDualLinearEquiv e).symm

instance instModuleS (e : S) : Module S (CoindIdem R S e) where
  smul s φ := ⟨{
    toFun := fun q ↦ φ.toDual (RightIdemSub.mulRight q s)
    map_add' := fun q₁ q₂ ↦ by
      have : RightIdemSub.mulRight (q₁ + q₂) s =
          RightIdemSub.mulRight q₁ s + RightIdemSub.mulRight q₂ s :=
        Subtype.ext (add_mul q₁.1 q₂.1 s)
      rw [this, map_add]
    map_smul' := fun r q ↦ by
      have : RightIdemSub.mulRight (r • q) s = r • RightIdemSub.mulRight q s :=
        Subtype.ext (smul_mul_assoc r q.1 s)
      rw [this, map_smul]; rfl }⟩
  one_smul φ := by
    ext q; exact congrArg φ.toDual (Subtype.ext (mul_one q.1))
  mul_smul s₁ s₂ φ := by
    ext q; exact congrArg φ.toDual (Subtype.ext (mul_assoc q.1 s₁ s₂).symm)
  smul_zero s := by ext q; rfl
  smul_add s φ ψ := by ext q; rfl
  add_smul s₁ s₂ φ := by
    ext q
    have : RightIdemSub.mulRight q (s₁ + s₂) =
        RightIdemSub.mulRight q s₁ + RightIdemSub.mulRight q s₂ :=
      Subtype.ext (mul_add q.1 s₁ s₂)
    exact (congrArg φ.toDual this).trans (map_add φ.toDual _ _)
  zero_smul φ := by
    ext q
    have : RightIdemSub.mulRight q 0 = 0 := Subtype.ext (mul_zero q.1)
    exact (congrArg φ.toDual this).trans (map_zero φ.toDual)

@[simp]
lemma smul_toDual {e : S} (s : S) (φ : CoindIdem R S e) (q : RightIdemSub R S e) :
    (s • φ).toDual q = φ.toDual (RightIdemSub.mulRight q s) := rfl

instance instIsScalarTower (e : S) : IsScalarTower R S (CoindIdem R S e) where
  smul_assoc r s φ := by
    ext q
    change φ.toDual (RightIdemSub.mulRight q (r • s)) = r * φ.toDual (RightIdemSub.mulRight q s)
    have : RightIdemSub.mulRight q (r • s) = r • RightIdemSub.mulRight q s :=
      Subtype.ext (mul_smul_comm r q.1 s)
    rw [this, map_smul]; rfl

/-- Evaluation at `e` on `idemSubmodule R e (CoindIdem R S e)`. -/
def evalAtIdem {e : S} (he : e * e = e) :
    idemSubmodule R e (CoindIdem R S e) →ₗ[R] R where
  toFun φ := φ.1.toDual ⟨e, he⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end CoindIdem

/-- The `R`-dual of the regular module `A`, realized as `CoindIdem R A 1`. -/
abbrev CoindRegular (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A] : Type u :=
  CoindIdem R A (1 : A)

/-- Given an `R`-linear map `μ : M →ₗ[R] R` from a left `A`-module `M`, the canonical
`A`-linear map `M →ₗ[A] CoindRegular R A` sending `m ↦ (a ↦ μ (a • m))`. -/
def toCoindRegular {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
    {M : Type u} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (μ : M →ₗ[R] R) : M →ₗ[A] CoindRegular R A where
  toFun m := ⟨{
    toFun := fun q ↦ μ (q.1 • m)
    map_add' := fun q₁ q₂ ↦ by change μ ((q₁.1 + q₂.1) • m) = _; rw [add_smul, map_add]
    map_smul' := fun r q ↦ by
      change μ ((r • q.1) • m) = r * μ (q.1 • m)
      rw [smul_assoc, map_smul]; rfl }⟩
  map_add' m₁ m₂ := by
    ext q; change μ (q.1 • (m₁ + m₂)) = μ (q.1 • m₁) + μ (q.1 • m₂)
    rw [smul_add, map_add]
  map_smul' a m := by
    ext q; change μ (q.1 • (a • m)) = μ ((q.1 * a) • m)
    rw [mul_smul]

@[simp]
lemma toCoindRegular_apply {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
    {M : Type u} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (μ : M →ₗ[R] R) (m : M) (q : RightIdemSub R A (1 : A)) :
    (toCoindRegular μ m).toDual q = μ (q.1 • m) := rfl

/-- Wrapper giving `Module.Dual R T` its right `A`-module (`Module Aᵐᵒᵖ`) structure
`(op a • u)(t) = u(a • t)` for a left `A`-module `T`. -/
structure DualRightMod (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]
    (T : Type u) [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T] where
  toDual : Module.Dual R T

namespace DualRightMod

variable {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
  {T : Type u} [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T]

@[ext]
lemma ext {u v : DualRightMod R A T} (h : u.toDual = v.toDual) : u = v := by
  cases u; cases v; congr

/-- Underlying equivalence `DualRightMod R A T ≃ Module.Dual R T`. -/
def toDualEquiv : DualRightMod R A T ≃ Module.Dual R T where
  toFun := toDual
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (DualRightMod R A T) :=
  toDualEquiv.addCommGroup

instance instModuleR : Module R (DualRightMod R A T) where
  smul r u := ⟨r • u.toDual⟩
  one_smul u := ext (one_smul R u.toDual)
  mul_smul r₁ r₂ u := ext (mul_smul r₁ r₂ u.toDual)
  smul_zero r := ext (smul_zero r)
  smul_add r u v := ext (smul_add r u.toDual v.toDual)
  add_smul r₁ r₂ u := ext (add_smul r₁ r₂ u.toDual)
  zero_smul u := ext (zero_smul R u.toDual)

/-- Linear equivalence `DualRightMod R A T ≃ₗ[R] Module.Dual R T`. -/
def toDualLinearEquiv : DualRightMod R A T ≃ₗ[R] Module.Dual R T where
  toEquiv := toDualEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFree [Module.Free R T] [Module.Finite R T] :
    Module.Free R (DualRightMod R A T) :=
  Module.Free.of_equiv toDualLinearEquiv.symm

instance instFinite [Module.Free R T] [Module.Finite R T] :
    Module.Finite R (DualRightMod R A T) :=
  Module.Finite.equiv toDualLinearEquiv.symm

instance instModuleAOp : Module Aᵐᵒᵖ (DualRightMod R A T) where
  smul a u := ⟨{
    toFun := fun t ↦ u.toDual (a.unop • t)
    map_add' := fun t₁ t₂ ↦ by rw [smul_add, map_add]
    map_smul' := fun r t ↦ by
      have hcomm : a.unop • (r • t) = r • (a.unop • t) := by
        rw [← smul_one_smul A r t, ← mul_smul, ← smul_one_smul A r (a.unop • t), ← mul_smul]
        congr 1
        rw [← Algebra.algebraMap_eq_smul_one, Algebra.commutes]
      rw [hcomm, map_smul]; rfl }⟩
  one_smul u := by ext t; exact congrArg u.toDual (one_smul A t)
  mul_smul a b u := by
    ext t
    change u.toDual ((b.unop * a.unop) • t) = u.toDual (b.unop • (a.unop • t))
    rw [mul_smul]
  smul_zero _ := by ext _; rfl
  smul_add _ _ _ := by ext _; rfl
  add_smul a b u := by
    ext t
    change u.toDual ((a.unop + b.unop) • t) = u.toDual (a.unop • t) + u.toDual (b.unop • t)
    rw [add_smul, map_add]
  zero_smul u := by
    ext t
    change u.toDual ((0 : A) • t) = 0
    rw [zero_smul, map_zero]

@[simp]
lemma smul_toDual (a : Aᵐᵒᵖ) (u : DualRightMod R A T) (t : T) :
    (a • u).toDual t = u.toDual (a.unop • t) := rfl

instance instIsScalarTower : IsScalarTower R Aᵐᵒᵖ (DualRightMod R A T) where
  smul_assoc r a u := by
    ext t
    change u.toDual ((r • a.unop) • t) = r * u.toDual (a.unop • t)
    rw [smul_assoc, map_smul]; rfl

instance instSMulCommClass : SMulCommClass R Aᵐᵒᵖ (DualRightMod R A T) where
  smul_comm r a u := by
    ext t
    change r * u.toDual (a.unop • t) = r * u.toDual (a.unop • t)
    rfl

end DualRightMod

/-- The auxiliary 2-by-2 triangular algebra `J_T = [[A, 0], [D(T), R]]` of Lemma 5.5. -/
abbrev AuxAlg (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]
    (T : Type u) [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T] : Type u :=
  TriAlg2 R A R (DualRightMod R A T)

/-- The coinduced auxiliary `J_T`-module `L_T = CoindIdem R J_T e₂` of Lemma 5.5. -/
abbrev AuxMod (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]
    (T : Type u) [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T] : Type u :=
  CoindIdem R (AuxAlg R A T) TriAlg2.e₂

namespace AuxMod

variable {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
  {T : Type u} [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T]

/-- `eval₂ (AuxMod R A T) ≃ₗ[R] R`, given by evaluation at `e₂`. -/
def eval₂Equiv :
    idemSubmodule R (TriAlg2.e₂ (R := R) (S := A) (T := R) (U := DualRightMod R A T))
      (AuxMod R A T) ≃ₗ[R] R where
  toLinearMap := CoindIdem.evalAtIdem TriAlg2.e₂_mul_e₂
  invFun r := ⟨⟨{
    toFun := fun q ↦ q.1.t * r
    map_add' := fun _ _ ↦ add_mul _ _ _
    map_smul' := fun c q ↦ by
      change (c * q.1.t) * r = c * (q.1.t * r); exact mul_assoc c q.1.t r }⟩, by
    change TriAlg2.e₂ • _ = _
    ext q
    change (q.1 * TriAlg2.e₂).t * r = q.1.t * r
    simp [TriAlg2.e₂]⟩
  left_inv φ := by
    apply Subtype.ext
    ext q
    have hφ : TriAlg2.e₂ • φ.1 = φ.1 := φ.2
    have hq : RightIdemSub.mulRight q TriAlg2.e₂ =
        q.1.t • ⟨TriAlg2.e₂, TriAlg2.e₂_mul_e₂⟩ := by
      apply Subtype.ext
      have hqs : q.1.s = 0 := (congrArg TriAlg2.s q.2).symm.trans (zero_mul q.1.s)
      apply TriAlg2.ext
      · change q.1.s * 0 = q.1.t • (0 : A); simp
      · change q.1.t * 1 = q.1.t * 1; rfl
      · change MulOpposite.op (0 : A) • q.1.u + q.1.t • (0 : DualRightMod R A T) =
          q.1.t • (0 : DualRightMod R A T)
        rw [MulOpposite.op_zero, zero_smul, zero_add]
    calc
      q.1.t * φ.1.toDual ⟨TriAlg2.e₂, TriAlg2.e₂_mul_e₂⟩
          = φ.1.toDual (q.1.t • ⟨TriAlg2.e₂, TriAlg2.e₂_mul_e₂⟩) := by
            rw [map_smul]; rfl
      _ = φ.1.toDual (RightIdemSub.mulRight q TriAlg2.e₂) := by rw [← hq]
      _ = (TriAlg2.e₂ • φ.1).toDual q := rfl
      _ = φ.1.toDual q := by rw [hφ]
  right_inv r := by
    change (TriAlg2.e₂ : AuxAlg R A T).t * r = r
    exact one_mul r

/-- `eval₁ (AuxMod R A T) ≃ₗ[A] T` when `T` is finite free over `R`. -/
noncomputable def eval₁Equiv [Module.Free R T] [Module.Finite R T] :
    idemSubgroup (TriAlg2.e₁ (R := R) (S := A) (T := R) (U := DualRightMod R A T))
      (AuxMod R A T) ≃ₗ[A] T := by
  let mkElem : Module.Dual R T → RightIdemSub R (AuxAlg R A T) TriAlg2.e₂ := fun u ↦
    ⟨⟨0, 0, ⟨u⟩⟩, by
      change TriAlg2.e₂ * (⟨0, 0, ⟨u⟩⟩ : AuxAlg R A T) = ⟨0, 0, ⟨u⟩⟩
      apply TriAlg2.ext
      · exact zero_mul 0
      · exact mul_zero 1
      · change MulOpposite.op (0 : A) • (0 : DualRightMod R A T) +
            (1 : R) • (⟨u⟩ : DualRightMod R A T) = ⟨u⟩
        rw [smul_zero, zero_add, one_smul]⟩
  let fwd : idemSubgroup (TriAlg2.e₁ (R := R) (S := A) (T := R) (U := DualRightMod R A T))
      (AuxMod R A T) →+ Module.Dual R (Module.Dual R T) :=
    { toFun := fun φ ↦
        { toFun := fun u ↦ φ.1.toDual (mkElem u)
          map_add' := fun u₁ u₂ ↦ by
            have : mkElem (u₁ + u₂) = mkElem u₁ + mkElem u₂ := by
              apply Subtype.ext; apply TriAlg2.ext
              · exact (add_zero (0 : A)).symm
              · exact (add_zero (0 : R)).symm
              · rfl
            exact (congrArg φ.1.toDual this).trans (map_add φ.1.toDual _ _)
          map_smul' := fun r u ↦ by
            have : mkElem (r • u) = r • mkElem u := by
              apply Subtype.ext; apply TriAlg2.ext
              · exact (smul_zero r).symm
              · exact (smul_zero r).symm
              · rfl
            exact (congrArg φ.1.toDual this).trans (map_smul φ.1.toDual r _) }
      map_zero' := by ext u; rfl
      map_add' := fun _ _ ↦ rfl }
  let bwd : T → idemSubgroup (TriAlg2.e₁ (R := R) (S := A) (T := R) (U := DualRightMod R A T))
      (AuxMod R A T) := fun t ↦ ⟨⟨{
    toFun := fun q ↦ q.1.u.toDual t
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }⟩, by
    change TriAlg2.e₁ • _ = _
    ext q
    change (q.1 * TriAlg2.e₁).u.toDual t = q.1.u.toDual t
    have : (q.1 * TriAlg2.e₁).u = q.1.u := by
      change MulOpposite.op (1 : A) • q.1.u + q.1.t • (0 : DualRightMod R A T) = q.1.u
      rw [MulOpposite.op_one, one_smul, smul_zero, add_zero]
    rw [this]⟩
  refine
    { toFun := fun φ ↦ (Module.evalEquiv R T).symm (fwd φ)
      map_add' := fun φ₁ φ₂ ↦ by rw [map_add, map_add]
      map_smul' := fun a φ ↦ by
        apply (Module.evalEquiv R T).injective
        rw [(Module.evalEquiv R T).apply_symm_apply]
        ext u
        change (a • φ).1.toDual (mkElem u) = u (a • (Module.evalEquiv R T).symm (fwd φ))
        have h1 : (a • φ).1.toDual (mkElem u) =
            φ.1.toDual (mkElem (MulOpposite.op a • (⟨u⟩ : DualRightMod R A T)).toDual) := by
          change φ.1.toDual (RightIdemSub.mulRight (mkElem u) (⟨a, 0, 0⟩ : AuxAlg R A T)) = _
          congr 1; apply Subtype.ext; apply TriAlg2.ext
          · exact zero_mul a
          · exact mul_zero 0
          · change MulOpposite.op a • (⟨u⟩ : DualRightMod R A T) + (0 : R) • 0 =
              MulOpposite.op a • ⟨u⟩
            rw [zero_smul, add_zero]
        rw [h1]
        have h2 : (MulOpposite.op a • (⟨u⟩ : DualRightMod R A T)).toDual
            ((Module.evalEquiv R T).symm (fwd φ)) =
            fwd φ (MulOpposite.op a • (⟨u⟩ : DualRightMod R A T)).toDual :=
          Module.apply_evalEquiv_symm_apply R T _ (fwd φ)
        exact h2.symm
      invFun := bwd
      left_inv := fun φ ↦ by
        apply Subtype.ext; ext q
        have hφ : TriAlg2.e₁ • φ.1 = φ.1 := φ.2
        have hqs : q.1.s = 0 := (congrArg TriAlg2.s q.2).symm.trans (zero_mul q.1.s)
        have hq : RightIdemSub.mulRight q TriAlg2.e₁ = mkElem q.1.u.toDual := by
          apply Subtype.ext; apply TriAlg2.ext
          · change q.1.s * 1 = 0; rw [mul_one, hqs]
          · exact mul_zero q.1.t
          · change MulOpposite.op (1 : A) • q.1.u + q.1.t • (0 : DualRightMod R A T) = q.1.u
            rw [MulOpposite.op_one, one_smul, smul_zero, add_zero]
        calc
          q.1.u.toDual ((Module.evalEquiv R T).symm (fwd φ))
              = fwd φ q.1.u.toDual := Module.apply_evalEquiv_symm_apply R T q.1.u.toDual (fwd φ)
          _ = φ.1.toDual (RightIdemSub.mulRight q TriAlg2.e₁) := congrArg φ.1.toDual hq.symm
          _ = (TriAlg2.e₁ • φ.1).toDual q := rfl
          _ = φ.1.toDual q := by rw [hφ]
      right_inv := fun t ↦ by
        apply (Module.evalEquiv R T).injective
        rw [(Module.evalEquiv R T).apply_symm_apply]
        ext u; rfl }

end AuxMod

end CoindIdem

end IntegralARC
