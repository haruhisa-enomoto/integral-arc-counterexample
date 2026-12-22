module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! # Lower-triangular matrix algebras and exact corner adjunctions

For a triangular algebra, extension by zero at the terminal vertex is
left adjoint to evaluation there. Both functors are exact, so the same
adjunction computes Ext. We use this with two vertices to adjoin the
augmentation and with three vertices for the wedge and its pushout.
-/

@[expose] public noncomputable section

namespace IntegralARC.Endomorphism

open TensorProduct CategoryTheory CategoryTheory.Abelian MulOpposite

universe u

/-! ## Exactness of idempotent corner evaluation -/

section CornerEval

variable {A : Type u} [Ring A] (e : A)

/-- The abelian subgroup `{x : X | e • x = x}` of an `A`-module `X` for an idempotent `e ∈ A`. -/
def idemSubgroup (X : Type u) [AddCommGroup X] [Module A X] : AddSubgroup X where
  carrier := {x : X | e • x = x}
  zero_mem' := smul_zero e
  add_mem' {x y} hx hy := by
    change e • (x + y) = x + y
    rw [smul_add, hx, hy]
  neg_mem' {x} hx := by
    change e • (-x) = -x
    rw [smul_neg, hx]

lemma idemSubgroup_exact (he : e * e = e) {X Y Z : Type u}
    [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y]
    [AddCommGroup Z] [Module A Z]
    (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z)
    (hex : ∀ y : Y, g y = 0 → ∃ x : X, f x = y)
    (y : idemSubgroup e Y) (hy : g y.1 = 0) :
    ∃ x : idemSubgroup e X, f x.1 = y.1 := by
  obtain ⟨x, hx⟩ := hex y.1 hy
  refine ⟨⟨e • x, ?_⟩, ?_⟩
  · change e • (e • x) = e • x
    rw [← mul_smul, he]
  · rw [map_smul, hx, y.2]

end CornerEval

/-! ## 2×2 lower-triangular `R`-algebra `TriAlg2 R S T U` -/

/-- Elements of the 2×2 lower-triangular `R`-algebra `[[S, 0], [U, T]]`, where `U` is a
`(T, S)`-bimodule (`Module T U` and `Module Sᵐᵒᵖ U`). -/
@[ext]
structure TriAlg2 (R : Type u) [CommRing R]
    (S : Type u) [Ring S] [Algebra R S]
    (T : Type u) [Ring T] [Algebra R T]
    (U : Type u) [AddCommGroup U] [Module R U] [Module T U] [Module Sᵐᵒᵖ U]
    [IsScalarTower R T U] [IsScalarTower R Sᵐᵒᵖ U] [SMulCommClass T Sᵐᵒᵖ U] : Type u where
  s : S
  t : T
  u : U

namespace TriAlg2

variable {R : Type u} [CommRing R]
variable {S : Type u} [Ring S] [Algebra R S]
variable {T : Type u} [Ring T] [Algebra R T]
variable {U : Type u} [AddCommGroup U] [Module R U] [Module T U] [Module Sᵐᵒᵖ U]
  [IsScalarTower R T U] [IsScalarTower R Sᵐᵒᵖ U] [SMulCommClass T Sᵐᵒᵖ U]

instance : Ring (TriAlg2 R S T U) where
  add x y := ⟨x.s + y.s, x.t + y.t, x.u + y.u⟩
  zero := ⟨0, 0, 0⟩
  neg x := ⟨-x.s, -x.t, -x.u⟩
  sub x y := ⟨x.s - y.s, x.t - y.t, x.u - y.u⟩
  nsmul n x := ⟨n • x.s, n • x.t, n • x.u⟩
  zsmul n x := ⟨n • x.s, n • x.t, n • x.u⟩
  one := ⟨1, 1, 0⟩
  mul x y := ⟨x.s * y.s, x.t * y.t, op y.s • x.u + x.t • y.u⟩
  natCast n := ⟨n, n, 0⟩
  intCast n := ⟨n, n, 0⟩
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by
    ext
    · change ((n + 1 : ℕ) : ℤ) • a.s = (n : ℤ) • a.s + a.s; push_cast; rw [add_smul, one_smul]
    · change ((n + 1 : ℕ) : ℤ) • a.t = (n : ℤ) • a.t + a.t; push_cast; rw [add_smul, one_smul]
    · change ((n + 1 : ℕ) : ℤ) • a.u = (n : ℤ) • a.u + a.u; push_cast; rw [add_smul, one_smul]
  zsmul_neg' n a := by
    ext
    · change Int.negSucc n • a.s = -(((n + 1 : ℕ) : ℤ) • a.s); rw [negSucc_zsmul, natCast_zsmul]
    · change Int.negSucc n • a.t = -(((n + 1 : ℕ) : ℤ) • a.t); rw [negSucc_zsmul, natCast_zsmul]
    · change Int.negSucc n • a.u = -(((n + 1 : ℕ) : ℤ) • a.u); rw [negSucc_zsmul, natCast_zsmul]
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  mul_assoc a b c := by
    ext
    · exact mul_assoc _ _ _
    · exact mul_assoc _ _ _
    · change op c.s • (op b.s • a.u + a.t • b.u) + (a.t * b.t) • c.u =
        op (b.s * c.s) • a.u + a.t • (op c.s • b.u + b.t • c.u)
      rw [smul_add, smul_add, ← mul_smul, ← MulOpposite.op_mul, mul_smul a.t b.t c.u,
        (smul_comm a.t (op c.s) b.u).symm, add_assoc]
  one_mul a := by
    ext
    · exact one_mul _
    · exact one_mul _
    · change op a.s • (0 : U) + (1 : T) • a.u = a.u
      rw [smul_zero, zero_add, one_smul]
  mul_one a := by
    ext
    · exact mul_one _
    · exact mul_one _
    · change op (1 : S) • a.u + a.t • (0 : U) = a.u
      rw [smul_zero, add_zero, MulOpposite.op_one, one_smul]
  left_distrib a b c := by
    ext
    · exact left_distrib _ _ _
    · exact left_distrib _ _ _
    · change op (b.s + c.s) • a.u + a.t • (b.u + c.u) =
        (op b.s • a.u + a.t • b.u) + (op c.s • a.u + a.t • c.u)
      rw [MulOpposite.op_add, add_smul, smul_add]; abel
  right_distrib a b c := by
    ext
    · exact right_distrib _ _ _
    · exact right_distrib _ _ _
    · change op c.s • (a.u + b.u) + (a.t + b.t) • c.u =
        (op c.s • a.u + a.t • c.u) + (op c.s • b.u + b.t • c.u)
      rw [smul_add, add_smul]; abel
  zero_mul a := by
    ext
    · exact zero_mul _
    · exact zero_mul _
    · change op a.s • (0 : U) + (0 : T) • a.u = 0
      rw [smul_zero, zero_smul, add_zero]
  mul_zero a := by
    ext
    · exact mul_zero _
    · exact mul_zero _
    · change op (0 : S) • a.u + a.t • (0 : U) = 0
      rw [MulOpposite.op_zero, zero_smul, smul_zero, add_zero]
  natCast_zero := by ext <;> first | exact Nat.cast_zero | rfl
  natCast_succ n := by
    ext
    · exact Nat.cast_succ n
    · exact Nat.cast_succ n
    · exact (add_zero (0 : U)).symm
  intCast_ofNat n := by ext <;> first | exact Int.cast_natCast n | rfl
  intCast_negSucc n := by
    ext
    · exact Int.cast_negSucc n
    · exact Int.cast_negSucc n
    · exact (neg_zero : -(0 : U) = 0).symm

instance : Algebra R (TriAlg2 R S T U) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap R S r, algebraMap R T r, 0⟩
      map_one' := by ext <;> first | exact map_one _ | rfl
      map_mul' := fun r₁ r₂ ↦ by
        ext
        · exact map_mul _ _ _
        · exact map_mul _ _ _
        · change (0 : U) = op _ • (0 : U) + _ • (0 : U)
          rw [smul_zero, smul_zero, add_zero]
      map_zero' := by ext <;> first | exact map_zero _ | rfl
      map_add' := fun r₁ r₂ ↦ by
        ext
        · exact map_add _ _ _
        · exact map_add _ _ _
        · exact (add_zero (0 : U)).symm }
  commutes' := fun r x ↦ by
    ext
    · exact Algebra.commutes r x.s
    · exact Algebra.commutes r x.t
    · change op x.s • (0 : U) + (algebraMap R T r) • x.u =
        op (algebraMap R S r) • x.u + x.t • (0 : U)
      rw [smul_zero, zero_add, smul_zero, add_zero, algebraMap_smul]
      have h : op (algebraMap R S r) = algebraMap R Sᵐᵒᵖ r := rfl
      rw [h, algebraMap_smul]
  smul := fun r x ↦ ⟨r • x.s, r • x.t, r • x.u⟩
  smul_def' := fun r x ↦ by
    ext
    · exact Algebra.smul_def r x.s
    · exact Algebra.smul_def r x.t
    · change r • x.u = op x.s • (0 : U) + (algebraMap R T r) • x.u
      rw [smul_zero, zero_add, algebraMap_smul]

@[simp] lemma zero_s : (0 : TriAlg2 R S T U).s = 0 := rfl
@[simp] lemma zero_t : (0 : TriAlg2 R S T U).t = 0 := rfl
@[simp] lemma zero_u : (0 : TriAlg2 R S T U).u = 0 := rfl
@[simp] lemma one_s : (1 : TriAlg2 R S T U).s = 1 := rfl
@[simp] lemma one_t : (1 : TriAlg2 R S T U).t = 1 := rfl
@[simp] lemma one_u : (1 : TriAlg2 R S T U).u = 0 := rfl
@[simp] lemma add_s (x y : TriAlg2 R S T U) : (x + y).s = x.s + y.s := rfl
@[simp] lemma add_t (x y : TriAlg2 R S T U) : (x + y).t = x.t + y.t := rfl
@[simp] lemma add_u (x y : TriAlg2 R S T U) : (x + y).u = x.u + y.u := rfl
@[simp] lemma mul_s (x y : TriAlg2 R S T U) : (x * y).s = x.s * y.s := rfl
@[simp] lemma mul_t (x y : TriAlg2 R S T U) : (x * y).t = x.t * y.t := rfl
@[simp] lemma mul_u (x y : TriAlg2 R S T U) : (x * y).u = op y.s • x.u + x.t • y.u := rfl

def toProdEquiv : TriAlg2 R S T U ≃ₗ[R] S × T × U where
  toFun x := (x.s, x.t, x.u)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Module.Free R S] [Module.Free R T] [Module.Free R U] :
    Module.Free R (TriAlg2 R S T U) :=
  Module.Free.of_equiv toProdEquiv.symm

instance [Module.Finite R S] [Module.Finite R T] [Module.Finite R U] :
    Module.Finite R (TriAlg2 R S T U) :=
  Module.Finite.equiv toProdEquiv.symm

def e₁ : TriAlg2 R S T U := ⟨1, 0, 0⟩
def e₂ : TriAlg2 R S T U := ⟨0, 1, 0⟩

lemma e₁_mul_e₁ : (e₁ : TriAlg2 R S T U) * e₁ = e₁ := by ext <;> simp [e₁]
lemma e₂_mul_e₂ : (e₂ : TriAlg2 R S T U) * e₂ = e₂ := by ext <;> simp [e₂]
lemma e₁_mul_e₂ : (e₁ : TriAlg2 R S T U) * e₂ = 0 := by ext <;> simp [e₁, e₂]
lemma e₂_mul_e₁ : (e₂ : TriAlg2 R S T U) * e₁ = 0 := by ext <;> simp [e₁, e₂]
lemma e₁_add_e₂ : (e₁ : TriAlg2 R S T U) + e₂ = 1 := by ext <;> simp [e₁, e₂]

def proj₁ : TriAlg2 R S T U →+* S where
  toFun x := x.s
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def proj₂ : TriAlg2 R S T U →+* T where
  toFun x := x.t
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The `S`-module `e₁ X` for a left `TriAlg2 R S T U`-module `X`. -/
instance instModuleEval₁ (X : Type u) [AddCommGroup X] [Module (TriAlg2 R S T U) X] :
    Module S (idemSubgroup (e₁ : TriAlg2 R S T U) X) where
  smul s x := ⟨(⟨s, 0, 0⟩ : TriAlg2 R S T U) • x.1, by
    change e₁ • ((⟨s, 0, 0⟩ : TriAlg2 R S T U) • x.1) = _
    rw [← mul_smul]; congr 1; ext <;> simp [e₁]⟩
  one_smul x := Subtype.ext x.2
  mul_smul s₁ s₂ x := Subtype.ext (by
    change (⟨s₁ * s₂, 0, 0⟩ : TriAlg2 R S T U) • x.1 =
      (⟨s₁, 0, 0⟩ : TriAlg2 R S T U) • ((⟨s₂, 0, 0⟩ : TriAlg2 R S T U) • x.1)
    rw [← mul_smul]; congr 1; ext <;> simp)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul s₁ s₂ x := Subtype.ext (by
    change (⟨s₁ + s₂, 0, 0⟩ : TriAlg2 R S T U) • x.1 =
      (⟨s₁, 0, 0⟩ : TriAlg2 R S T U) • x.1 + (⟨s₂, 0, 0⟩ : TriAlg2 R S T U) • x.1
    rw [← add_smul]; congr 1; ext <;> simp)
  zero_smul _ := Subtype.ext (zero_smul _ _)

/-- The `T`-module `e₂ X` for a left `TriAlg2 R S T U`-module `X`. -/
instance instModuleEval₂ (X : Type u) [AddCommGroup X] [Module (TriAlg2 R S T U) X] :
    Module T (idemSubgroup (e₂ : TriAlg2 R S T U) X) where
  smul t x := ⟨(⟨0, t, 0⟩ : TriAlg2 R S T U) • x.1, by
    change e₂ • ((⟨0, t, 0⟩ : TriAlg2 R S T U) • x.1) = _
    rw [← mul_smul]; congr 1; ext <;> simp [e₂]⟩
  one_smul x := Subtype.ext x.2
  mul_smul t₁ t₂ x := Subtype.ext (by
    change (⟨0, t₁ * t₂, 0⟩ : TriAlg2 R S T U) • x.1 =
      (⟨0, t₁, 0⟩ : TriAlg2 R S T U) • ((⟨0, t₂, 0⟩ : TriAlg2 R S T U) • x.1)
    rw [← mul_smul]; congr 1; ext <;> simp)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul t₁ t₂ x := Subtype.ext (by
    change (⟨0, t₁ + t₂, 0⟩ : TriAlg2 R S T U) • x.1 =
      (⟨0, t₁, 0⟩ : TriAlg2 R S T U) • x.1 + (⟨0, t₂, 0⟩ : TriAlg2 R S T U) • x.1
    rw [← add_smul]; congr 1; ext <;> simp)
  zero_smul _ := Subtype.ext (zero_smul _ _)

/-- Exact corner evaluation functor at vertex 2: `X ↦ e₂ X`. -/
def eval₂ : ModuleCat.{u} (TriAlg2 R S T U) ⥤ ModuleCat.{u} T where
  obj X := ModuleCat.of T (idemSubgroup (e₂ : TriAlg2 R S T U) X)
  map {X Y} f := ModuleCat.ofHom
    { toFun := fun x ↦ ⟨f x.1, by change e₂ • f.hom x.1 = f.hom x.1; rw [← map_smul, x.2]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add f.hom x.1 y.1)
      map_smul' := fun t x ↦ Subtype.ext (map_smul f.hom (⟨0, t, 0⟩ : TriAlg2 R S T U) x.1) }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (eval₂ (R := R) (S := S) (T := T) (U := U)).Additive where
  map_add := fun {_ _ _ _} ↦ rfl

lemma eval₂_map_exact (K : ShortComplex (ModuleCat.{u} (TriAlg2 R S T U))) (hK : K.Exact) :
    (K.map (eval₂ (R := R) (S := S) (T := T) (U := U))).Exact := by
  rw [ShortComplex.moduleCat_exact_iff] at hK ⊢
  intro y hy
  obtain ⟨x, hx⟩ := idemSubgroup_exact e₂ e₂_mul_e₂ K.f.hom K.g.hom hK y (congrArg Subtype.val hy)
  exact ⟨x, Subtype.ext hx⟩

instance : Limits.PreservesFiniteLimits (eval₂ (R := R) (S := S) (T := T) (U := U)) := by
  have h := ((Functor.exact_tfae (eval₂ (R := R) (S := S) (T := T) (U := U))).out 2 4).mp
    eval₂_map_exact
  exact h.1

instance : Limits.PreservesFiniteColimits (eval₂ (R := R) (S := S) (T := T) (U := U)) := by
  have h := ((Functor.exact_tfae (eval₂ (R := R) (S := S) (T := T) (U := U))).out 2 4).mp
    eval₂_map_exact
  exact h.2

/-- Extension by zero at vertex 2 (`ModuleCat.restrictScalars proj₂`), left adjoint to `eval₂`. -/
abbrev extZero₂ : ModuleCat.{u} T ⥤ ModuleCat.{u} (TriAlg2 R S T U) :=
  ModuleCat.restrictScalars (proj₂ (R := R) (S := S) (T := T) (U := U))

/-- Exact adjunction `extZero₂ ⊣ eval₂`. -/
def adjExtZero₂ :
    extZero₂ (R := R) (S := S) (T := T) (U := U) ⊣ eval₂ (R := R) (S := S) (T := T) (U := U) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N X ↦
        { toFun := fun φ ↦ ModuleCat.ofHom
            { toFun := fun n ↦ ⟨φ.hom n, by
                let n' : extZero₂ (R := R) (S := S) (T := T) (U := U) |>.obj N := n
                change e₂ • φ.hom n' = φ.hom n'
                have h1 := map_smul φ.hom (e₂ : TriAlg2 R S T U) n'
                rw [← h1]; exact congrArg φ.hom (one_smul T n)⟩
              map_add' := fun n₁ n₂ ↦ Subtype.ext (map_add φ.hom n₁ n₂)
              map_smul' := fun t n ↦ Subtype.ext (by
                let n' : extZero₂ (R := R) (S := S) (T := T) (U := U) |>.obj N := n
                exact map_smul φ.hom (⟨0, t, 0⟩ : TriAlg2 R S T U) n') }
          invFun := fun ψ ↦ ModuleCat.homMk
            (AddCommGrpCat.ofHom
              { toFun := fun n ↦ (ψ.hom n).1
                map_zero' := congrArg Subtype.val (map_zero ψ.hom)
                map_add' := fun n₁ n₂ ↦ congrArg Subtype.val (map_add ψ.hom n₁ n₂) })
            fun x ↦ by
              ext n
              let n' : N := n
              change x • (ψ.hom n').1 = (ψ.hom (x.t • n')).1
              have h1 : x * e₂ = ⟨0, x.t, 0⟩ := by ext <;> simp [e₂]
              have h2 : x • (ψ.hom n').1 = (⟨0, x.t, 0⟩ : TriAlg2 R S T U) • (ψ.hom n').1 := by
                conv_lhs => rw [← (ψ.hom n').2, ← mul_smul, h1]
              rw [h2]
              exact (congrArg Subtype.val (map_smul ψ.hom x.t n')).symm
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
      homEquiv_naturality_right := fun _ _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl) }

end TriAlg2

/-! ## 3×3 lower-triangular `R`-algebra `TriAlg3 R S₁ S₂ S₀ U₁ U₂` -/

/-- Elements of the 3×3 lower-triangular `R`-algebra `[[S₁, 0, 0], [0, S₂, 0], [U₁, U₂, S₀]]`,
where `Uᵢ` is an `(S₀, Sᵢ)`-bimodule. -/
@[ext]
structure TriAlg3 (R : Type u) [CommRing R]
    (S₁ : Type u) [Ring S₁] [Algebra R S₁]
    (S₂ : Type u) [Ring S₂] [Algebra R S₂]
    (S₀ : Type u) [Ring S₀] [Algebra R S₀]
    (U₁ : Type u) [AddCommGroup U₁] [Module R U₁] [Module S₀ U₁] [Module S₁ᵐᵒᵖ U₁]
    [IsScalarTower R S₀ U₁] [IsScalarTower R S₁ᵐᵒᵖ U₁] [SMulCommClass S₀ S₁ᵐᵒᵖ U₁]
    (U₂ : Type u) [AddCommGroup U₂] [Module R U₂] [Module S₀ U₂] [Module S₂ᵐᵒᵖ U₂]
    [IsScalarTower R S₀ U₂] [IsScalarTower R S₂ᵐᵒᵖ U₂] [SMulCommClass S₀ S₂ᵐᵒᵖ U₂] : Type u where
  s₁ : S₁
  s₂ : S₂
  s₀ : S₀
  u₁ : U₁
  u₂ : U₂

namespace TriAlg3

variable {R : Type u} [CommRing R]
variable {S₁ : Type u} [Ring S₁] [Algebra R S₁]
variable {S₂ : Type u} [Ring S₂] [Algebra R S₂]
variable {S₀ : Type u} [Ring S₀] [Algebra R S₀]
variable {U₁ : Type u} [AddCommGroup U₁] [Module R U₁] [Module S₀ U₁] [Module S₁ᵐᵒᵖ U₁]
  [IsScalarTower R S₀ U₁] [IsScalarTower R S₁ᵐᵒᵖ U₁] [SMulCommClass S₀ S₁ᵐᵒᵖ U₁]
variable {U₂ : Type u} [AddCommGroup U₂] [Module R U₂] [Module S₀ U₂] [Module S₂ᵐᵒᵖ U₂]
  [IsScalarTower R S₀ U₂] [IsScalarTower R S₂ᵐᵒᵖ U₂] [SMulCommClass S₀ S₂ᵐᵒᵖ U₂]

instance : Ring (TriAlg3 R S₁ S₂ S₀ U₁ U₂) where
  add x y := ⟨x.s₁ + y.s₁, x.s₂ + y.s₂, x.s₀ + y.s₀, x.u₁ + y.u₁, x.u₂ + y.u₂⟩
  zero := ⟨0, 0, 0, 0, 0⟩
  neg x := ⟨-x.s₁, -x.s₂, -x.s₀, -x.u₁, -x.u₂⟩
  sub x y := ⟨x.s₁ - y.s₁, x.s₂ - y.s₂, x.s₀ - y.s₀, x.u₁ - y.u₁, x.u₂ - y.u₂⟩
  nsmul n x := ⟨n • x.s₁, n • x.s₂, n • x.s₀, n • x.u₁, n • x.u₂⟩
  zsmul n x := ⟨n • x.s₁, n • x.s₂, n • x.s₀, n • x.u₁, n • x.u₂⟩
  one := ⟨1, 1, 1, 0, 0⟩
  mul x y :=
    ⟨x.s₁ * y.s₁, x.s₂ * y.s₂, x.s₀ * y.s₀,
      op y.s₁ • x.u₁ + x.s₀ • y.u₁,
      op y.s₂ • x.u₂ + x.s₀ • y.u₂⟩
  natCast n := ⟨n, n, n, 0, 0⟩
  intCast n := ⟨n, n, n, 0, 0⟩
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by
    ext
    · change ((n + 1 : ℕ) : ℤ) • a.s₁ = (n : ℤ) • a.s₁ + a.s₁; push_cast; rw [add_smul, one_smul]
    · change ((n + 1 : ℕ) : ℤ) • a.s₂ = (n : ℤ) • a.s₂ + a.s₂; push_cast; rw [add_smul, one_smul]
    · change ((n + 1 : ℕ) : ℤ) • a.s₀ = (n : ℤ) • a.s₀ + a.s₀; push_cast; rw [add_smul, one_smul]
    · change ((n + 1 : ℕ) : ℤ) • a.u₁ = (n : ℤ) • a.u₁ + a.u₁; push_cast; rw [add_smul, one_smul]
    · change ((n + 1 : ℕ) : ℤ) • a.u₂ = (n : ℤ) • a.u₂ + a.u₂; push_cast; rw [add_smul, one_smul]
  zsmul_neg' n a := by
    ext
    · change Int.negSucc n • a.s₁ = -(((n + 1 : ℕ) : ℤ) • a.s₁); rw [negSucc_zsmul, natCast_zsmul]
    · change Int.negSucc n • a.s₂ = -(((n + 1 : ℕ) : ℤ) • a.s₂); rw [negSucc_zsmul, natCast_zsmul]
    · change Int.negSucc n • a.s₀ = -(((n + 1 : ℕ) : ℤ) • a.s₀); rw [negSucc_zsmul, natCast_zsmul]
    · change Int.negSucc n • a.u₁ = -(((n + 1 : ℕ) : ℤ) • a.u₁); rw [negSucc_zsmul, natCast_zsmul]
    · change Int.negSucc n • a.u₂ = -(((n + 1 : ℕ) : ℤ) • a.u₂); rw [negSucc_zsmul, natCast_zsmul]
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  mul_assoc a b c := by
    ext
    · exact mul_assoc _ _ _
    · exact mul_assoc _ _ _
    · exact mul_assoc _ _ _
    · change op c.s₁ • (op b.s₁ • a.u₁ + a.s₀ • b.u₁) + (a.s₀ * b.s₀) • c.u₁ =
        op (b.s₁ * c.s₁) • a.u₁ + a.s₀ • (op c.s₁ • b.u₁ + b.s₀ • c.u₁)
      rw [smul_add, smul_add, ← mul_smul, ← MulOpposite.op_mul, mul_smul a.s₀ b.s₀ c.u₁,
        (smul_comm a.s₀ (op c.s₁) b.u₁).symm, add_assoc]
    · change op c.s₂ • (op b.s₂ • a.u₂ + a.s₀ • b.u₂) + (a.s₀ * b.s₀) • c.u₂ =
        op (b.s₂ * c.s₂) • a.u₂ + a.s₀ • (op c.s₂ • b.u₂ + b.s₀ • c.u₂)
      rw [smul_add, smul_add, ← mul_smul, ← MulOpposite.op_mul, mul_smul a.s₀ b.s₀ c.u₂,
        (smul_comm a.s₀ (op c.s₂) b.u₂).symm, add_assoc]
  one_mul a := by
    ext
    · exact one_mul _
    · exact one_mul _
    · exact one_mul _
    · change op a.s₁ • (0 : U₁) + (1 : S₀) • a.u₁ = a.u₁
      rw [smul_zero, zero_add, one_smul]
    · change op a.s₂ • (0 : U₂) + (1 : S₀) • a.u₂ = a.u₂
      rw [smul_zero, zero_add, one_smul]
  mul_one a := by
    ext
    · exact mul_one _
    · exact mul_one _
    · exact mul_one _
    · change op (1 : S₁) • a.u₁ + a.s₀ • (0 : U₁) = a.u₁
      rw [smul_zero, add_zero, MulOpposite.op_one, one_smul]
    · change op (1 : S₂) • a.u₂ + a.s₀ • (0 : U₂) = a.u₂
      rw [smul_zero, add_zero, MulOpposite.op_one, one_smul]
  left_distrib a b c := by
    ext
    · exact left_distrib _ _ _
    · exact left_distrib _ _ _
    · exact left_distrib _ _ _
    · change op (b.s₁ + c.s₁) • a.u₁ + a.s₀ • (b.u₁ + c.u₁) =
        (op b.s₁ • a.u₁ + a.s₀ • b.u₁) + (op c.s₁ • a.u₁ + a.s₀ • c.u₁)
      rw [MulOpposite.op_add, add_smul, smul_add]; abel
    · change op (b.s₂ + c.s₂) • a.u₂ + a.s₀ • (b.u₂ + c.u₂) =
        (op b.s₂ • a.u₂ + a.s₀ • b.u₂) + (op c.s₂ • a.u₂ + a.s₀ • c.u₂)
      rw [MulOpposite.op_add, add_smul, smul_add]; abel
  right_distrib a b c := by
    ext
    · exact right_distrib _ _ _
    · exact right_distrib _ _ _
    · exact right_distrib _ _ _
    · change op c.s₁ • (a.u₁ + b.u₁) + (a.s₀ + b.s₀) • c.u₁ =
        (op c.s₁ • a.u₁ + a.s₀ • c.u₁) + (op c.s₁ • b.u₁ + b.s₀ • c.u₁)
      rw [smul_add, add_smul]; abel
    · change op c.s₂ • (a.u₂ + b.u₂) + (a.s₀ + b.s₀) • c.u₂ =
        (op c.s₂ • a.u₂ + a.s₀ • c.u₂) + (op c.s₂ • b.u₂ + b.s₀ • c.u₂)
      rw [smul_add, add_smul]; abel
  zero_mul a := by
    ext
    · exact zero_mul _
    · exact zero_mul _
    · exact zero_mul _
    · change op a.s₁ • (0 : U₁) + (0 : S₀) • a.u₁ = 0; rw [smul_zero, zero_smul, add_zero]
    · change op a.s₂ • (0 : U₂) + (0 : S₀) • a.u₂ = 0; rw [smul_zero, zero_smul, add_zero]
  mul_zero a := by
    ext
    · exact mul_zero _
    · exact mul_zero _
    · exact mul_zero _
    · change op (0 : S₁) • a.u₁ + a.s₀ • (0 : U₁) = 0; rw [MulOpposite.op_zero, zero_smul, smul_zero, add_zero]
    · change op (0 : S₂) • a.u₂ + a.s₀ • (0 : U₂) = 0; rw [MulOpposite.op_zero, zero_smul, smul_zero, add_zero]
  natCast_zero := by ext <;> first | exact Nat.cast_zero | rfl
  natCast_succ n := by
    ext
    · exact Nat.cast_succ n
    · exact Nat.cast_succ n
    · exact Nat.cast_succ n
    · exact (add_zero (0 : U₁)).symm
    · exact (add_zero (0 : U₂)).symm
  intCast_ofNat n := by ext <;> first | exact Int.cast_natCast n | rfl
  intCast_negSucc n := by
    ext
    · exact Int.cast_negSucc n
    · exact Int.cast_negSucc n
    · exact Int.cast_negSucc n
    · exact (neg_zero : -(0 : U₁) = 0).symm
    · exact (neg_zero : -(0 : U₂) = 0).symm

instance : Algebra R (TriAlg3 R S₁ S₂ S₀ U₁ U₂) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap R S₁ r, algebraMap R S₂ r, algebraMap R S₀ r, 0, 0⟩
      map_one' := by ext <;> first | exact map_one _ | rfl
      map_mul' := fun r₁ r₂ ↦ by
        ext
        · exact map_mul _ _ _
        · exact map_mul _ _ _
        · exact map_mul _ _ _
        · change (0 : U₁) = op _ • (0 : U₁) + _ • (0 : U₁); rw [smul_zero, smul_zero, add_zero]
        · change (0 : U₂) = op _ • (0 : U₂) + _ • (0 : U₂); rw [smul_zero, smul_zero, add_zero]
      map_zero' := by ext <;> first | exact map_zero _ | rfl
      map_add' := fun r₁ r₂ ↦ by
        ext
        · exact map_add _ _ _
        · exact map_add _ _ _
        · exact map_add _ _ _
        · exact (add_zero (0 : U₁)).symm
        · exact (add_zero (0 : U₂)).symm }
  commutes' := fun r x ↦ by
    ext
    · exact Algebra.commutes r x.s₁
    · exact Algebra.commutes r x.s₂
    · exact Algebra.commutes r x.s₀
    · change op x.s₁ • (0 : U₁) + (algebraMap R S₀ r) • x.u₁ =
        op (algebraMap R S₁ r) • x.u₁ + x.s₀ • (0 : U₁)
      rw [smul_zero, zero_add, smul_zero, add_zero, algebraMap_smul]
      have h : op (algebraMap R S₁ r) = algebraMap R S₁ᵐᵒᵖ r := rfl
      rw [h, algebraMap_smul]
    · change op x.s₂ • (0 : U₂) + (algebraMap R S₀ r) • x.u₂ =
        op (algebraMap R S₂ r) • x.u₂ + x.s₀ • (0 : U₂)
      rw [smul_zero, zero_add, smul_zero, add_zero, algebraMap_smul]
      have h : op (algebraMap R S₂ r) = algebraMap R S₂ᵐᵒᵖ r := rfl
      rw [h, algebraMap_smul]
  smul := fun r x ↦ ⟨r • x.s₁, r • x.s₂, r • x.s₀, r • x.u₁, r • x.u₂⟩
  smul_def' := fun r x ↦ by
    ext
    · exact Algebra.smul_def r x.s₁
    · exact Algebra.smul_def r x.s₂
    · exact Algebra.smul_def r x.s₀
    · change r • x.u₁ = op x.s₁ • (0 : U₁) + (algebraMap R S₀ r) • x.u₁
      rw [smul_zero, zero_add, algebraMap_smul]
    · change r • x.u₂ = op x.s₂ • (0 : U₂) + (algebraMap R S₀ r) • x.u₂
      rw [smul_zero, zero_add, algebraMap_smul]

@[simp] lemma zero_s₁ : (0 : TriAlg3 R S₁ S₂ S₀ U₁ U₂).s₁ = 0 := rfl
@[simp] lemma zero_s₂ : (0 : TriAlg3 R S₁ S₂ S₀ U₁ U₂).s₂ = 0 := rfl
@[simp] lemma zero_s₀ : (0 : TriAlg3 R S₁ S₂ S₀ U₁ U₂).s₀ = 0 := rfl
@[simp] lemma zero_u₁ : (0 : TriAlg3 R S₁ S₂ S₀ U₁ U₂).u₁ = 0 := rfl
@[simp] lemma zero_u₂ : (0 : TriAlg3 R S₁ S₂ S₀ U₁ U₂).u₂ = 0 := rfl
@[simp] lemma one_s₁ : (1 : TriAlg3 R S₁ S₂ S₀ U₁ U₂).s₁ = 1 := rfl
@[simp] lemma one_s₂ : (1 : TriAlg3 R S₁ S₂ S₀ U₁ U₂).s₂ = 1 := rfl
@[simp] lemma one_s₀ : (1 : TriAlg3 R S₁ S₂ S₀ U₁ U₂).s₀ = 1 := rfl
@[simp] lemma one_u₁ : (1 : TriAlg3 R S₁ S₂ S₀ U₁ U₂).u₁ = 0 := rfl
@[simp] lemma one_u₂ : (1 : TriAlg3 R S₁ S₂ S₀ U₁ U₂).u₂ = 0 := rfl
@[simp] lemma add_s₁ (x y : TriAlg3 R S₁ S₂ S₀ U₁ U₂) : (x + y).s₁ = x.s₁ + y.s₁ := rfl
@[simp] lemma add_s₂ (x y : TriAlg3 R S₁ S₂ S₀ U₁ U₂) : (x + y).s₂ = x.s₂ + y.s₂ := rfl
@[simp] lemma add_s₀ (x y : TriAlg3 R S₁ S₂ S₀ U₁ U₂) : (x + y).s₀ = x.s₀ + y.s₀ := rfl
@[simp] lemma add_u₁ (x y : TriAlg3 R S₁ S₂ S₀ U₁ U₂) : (x + y).u₁ = x.u₁ + y.u₁ := rfl
@[simp] lemma add_u₂ (x y : TriAlg3 R S₁ S₂ S₀ U₁ U₂) : (x + y).u₂ = x.u₂ + y.u₂ := rfl
@[simp] lemma mul_s₁ (x y : TriAlg3 R S₁ S₂ S₀ U₁ U₂) : (x * y).s₁ = x.s₁ * y.s₁ := rfl
@[simp] lemma mul_s₂ (x y : TriAlg3 R S₁ S₂ S₀ U₁ U₂) : (x * y).s₂ = x.s₂ * y.s₂ := rfl
@[simp] lemma mul_s₀ (x y : TriAlg3 R S₁ S₂ S₀ U₁ U₂) : (x * y).s₀ = x.s₀ * y.s₀ := rfl
@[simp] lemma mul_u₁ (x y : TriAlg3 R S₁ S₂ S₀ U₁ U₂) :
    (x * y).u₁ = op y.s₁ • x.u₁ + x.s₀ • y.u₁ := rfl
@[simp] lemma mul_u₂ (x y : TriAlg3 R S₁ S₂ S₀ U₁ U₂) :
    (x * y).u₂ = op y.s₂ • x.u₂ + x.s₀ • y.u₂ := rfl

def toProdEquiv : TriAlg3 R S₁ S₂ S₀ U₁ U₂ ≃ₗ[R] S₁ × S₂ × S₀ × U₁ × U₂ where
  toFun x := (x.s₁, x.s₂, x.s₀, x.u₁, x.u₂)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Module.Free R S₁] [Module.Free R S₂] [Module.Free R S₀]
    [Module.Free R U₁] [Module.Free R U₂] : Module.Free R (TriAlg3 R S₁ S₂ S₀ U₁ U₂) :=
  Module.Free.of_equiv toProdEquiv.symm

instance [Module.Finite R S₁] [Module.Finite R S₂] [Module.Finite R S₀]
    [Module.Finite R U₁] [Module.Finite R U₂] : Module.Finite R (TriAlg3 R S₁ S₂ S₀ U₁ U₂) :=
  Module.Finite.equiv toProdEquiv.symm

def e₁ : TriAlg3 R S₁ S₂ S₀ U₁ U₂ := ⟨1, 0, 0, 0, 0⟩
def e₂ : TriAlg3 R S₁ S₂ S₀ U₁ U₂ := ⟨0, 1, 0, 0, 0⟩
def e₀ : TriAlg3 R S₁ S₂ S₀ U₁ U₂ := ⟨0, 0, 1, 0, 0⟩

lemma e₁_mul_e₁ : (e₁ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) * e₁ = e₁ := by ext <;> simp [e₁]
lemma e₂_mul_e₂ : (e₂ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) * e₂ = e₂ := by ext <;> simp [e₂]
lemma e₀_mul_e₀ : (e₀ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) * e₀ = e₀ := by ext <;> simp [e₀]

def proj₀ : TriAlg3 R S₁ S₂ S₀ U₁ U₂ →+* S₀ where
  toFun x := x.s₀
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance instModuleEval₁ (X : Type u) [AddCommGroup X] [Module (TriAlg3 R S₁ S₂ S₀ U₁ U₂) X] :
    Module S₁ (idemSubgroup (e₁ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) X) where
  smul s x := ⟨(⟨s, 0, 0, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1, by
    change e₁ • ((⟨s, 0, 0, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1) = _
    rw [← mul_smul]; congr 1; ext <;> simp [e₁]⟩
  one_smul x := Subtype.ext x.2
  mul_smul s₁ s₂ x := Subtype.ext (by
    change (⟨s₁ * s₂, 0, 0, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1 =
      (⟨s₁, 0, 0, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • ((⟨s₂, 0, 0, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1)
    rw [← mul_smul]; congr 1; ext <;> simp)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul s₁ s₂ x := Subtype.ext (by
    change (⟨s₁ + s₂, 0, 0, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1 =
      (⟨s₁, 0, 0, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1 +
      (⟨s₂, 0, 0, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1
    rw [← add_smul]; congr 1; ext <;> simp)
  zero_smul _ := Subtype.ext (zero_smul _ _)

def eval₁ : ModuleCat.{u} (TriAlg3 R S₁ S₂ S₀ U₁ U₂) ⥤ ModuleCat.{u} S₁ where
  obj X := ModuleCat.of S₁ (idemSubgroup (e₁ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) X)
  map f := ModuleCat.ofHom
    { toFun := fun x ↦ ⟨f x.1, by change e₁ • f.hom x.1 = f.hom x.1; rw [← map_smul, x.2]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add f.hom x.1 y.1)
      map_smul' := fun s x ↦ Subtype.ext (map_smul f.hom (⟨s, 0, 0, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) x.1) }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (eval₁ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂)).Additive where
  map_add := fun {_ _ _ _} ↦ rfl

lemma eval₁_map_exact (K : ShortComplex (ModuleCat.{u} (TriAlg3 R S₁ S₂ S₀ U₁ U₂))) (hK : K.Exact) :
    (K.map (eval₁ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂))).Exact := by
  rw [ShortComplex.moduleCat_exact_iff] at hK ⊢
  intro y hy
  obtain ⟨x, hx⟩ := idemSubgroup_exact e₁ e₁_mul_e₁ K.f.hom K.g.hom hK y (congrArg Subtype.val hy)
  exact ⟨x, Subtype.ext hx⟩

instance : Limits.PreservesFiniteLimits
    (eval₁ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂)) := by
  have h := ((Functor.exact_tfae
    (eval₁ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂))).out 2 4).mp
    eval₁_map_exact
  exact h.1

instance : Limits.PreservesFiniteColimits
    (eval₁ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂)) := by
  have h := ((Functor.exact_tfae
    (eval₁ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂))).out 2 4).mp
    eval₁_map_exact
  exact h.2

instance instModuleEval₂ (X : Type u) [AddCommGroup X] [Module (TriAlg3 R S₁ S₂ S₀ U₁ U₂) X] :
    Module S₂ (idemSubgroup (e₂ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) X) where
  smul s x := ⟨(⟨0, s, 0, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1, by
    change e₂ • ((⟨0, s, 0, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1) = _
    rw [← mul_smul]; congr 1; ext <;> simp [e₂]⟩
  one_smul x := Subtype.ext x.2
  mul_smul s₁ s₂ x := Subtype.ext (by
    change (⟨0, s₁ * s₂, 0, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1 =
      (⟨0, s₁, 0, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • ((⟨0, s₂, 0, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1)
    rw [← mul_smul]; congr 1; ext <;> simp)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul s₁ s₂ x := Subtype.ext (by
    change (⟨0, s₁ + s₂, 0, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1 =
      (⟨0, s₁, 0, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1 +
      (⟨0, s₂, 0, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1
    rw [← add_smul]; congr 1; ext <;> simp)
  zero_smul _ := Subtype.ext (zero_smul _ _)

def eval₂ : ModuleCat.{u} (TriAlg3 R S₁ S₂ S₀ U₁ U₂) ⥤ ModuleCat.{u} S₂ where
  obj X := ModuleCat.of S₂ (idemSubgroup (e₂ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) X)
  map f := ModuleCat.ofHom
    { toFun := fun x ↦ ⟨f x.1, by change e₂ • f.hom x.1 = f.hom x.1; rw [← map_smul, x.2]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add f.hom x.1 y.1)
      map_smul' := fun s x ↦ Subtype.ext (map_smul f.hom (⟨0, s, 0, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) x.1) }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (eval₂ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂)).Additive where
  map_add := fun {_ _ _ _} ↦ rfl

lemma eval₂_map_exact (K : ShortComplex (ModuleCat.{u} (TriAlg3 R S₁ S₂ S₀ U₁ U₂))) (hK : K.Exact) :
    (K.map (eval₂ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂))).Exact := by
  rw [ShortComplex.moduleCat_exact_iff] at hK ⊢
  intro y hy
  obtain ⟨x, hx⟩ := idemSubgroup_exact e₂ e₂_mul_e₂ K.f.hom K.g.hom hK y (congrArg Subtype.val hy)
  exact ⟨x, Subtype.ext hx⟩

instance : Limits.PreservesFiniteLimits
    (eval₂ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂)) := by
  have h := ((Functor.exact_tfae
    (eval₂ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂))).out 2 4).mp
    eval₂_map_exact
  exact h.1

instance : Limits.PreservesFiniteColimits
    (eval₂ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂)) := by
  have h := ((Functor.exact_tfae
    (eval₂ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂))).out 2 4).mp
    eval₂_map_exact
  exact h.2

instance instModuleEval₀ (X : Type u) [AddCommGroup X] [Module (TriAlg3 R S₁ S₂ S₀ U₁ U₂) X] :
    Module S₀ (idemSubgroup (e₀ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) X) where
  smul s x := ⟨(⟨0, 0, s, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1, by
    change e₀ • ((⟨0, 0, s, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1) = _
    rw [← mul_smul]; congr 1; ext <;> simp [e₀]⟩
  one_smul x := Subtype.ext x.2
  mul_smul s₁ s₂ x := Subtype.ext (by
    change (⟨0, 0, s₁ * s₂, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1 =
      (⟨0, 0, s₁, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • ((⟨0, 0, s₂, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1)
    rw [← mul_smul]; congr 1; ext <;> simp)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul s₁ s₂ x := Subtype.ext (by
    change (⟨0, 0, s₁ + s₂, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1 =
      (⟨0, 0, s₁, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1 +
      (⟨0, 0, s₂, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • x.1
    rw [← add_smul]; congr 1; ext <;> simp)
  zero_smul _ := Subtype.ext (zero_smul _ _)

def eval₀ : ModuleCat.{u} (TriAlg3 R S₁ S₂ S₀ U₁ U₂) ⥤ ModuleCat.{u} S₀ where
  obj X := ModuleCat.of S₀ (idemSubgroup (e₀ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) X)
  map f := ModuleCat.ofHom
    { toFun := fun x ↦ ⟨f x.1, by change e₀ • f.hom x.1 = f.hom x.1; rw [← map_smul, x.2]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add f.hom x.1 y.1)
      map_smul' := fun s x ↦ Subtype.ext (map_smul f.hom (⟨0, 0, s, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) x.1) }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (eval₀ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂)).Additive where
  map_add := fun {_ _ _ _} ↦ rfl

lemma eval₀_map_exact (K : ShortComplex (ModuleCat.{u} (TriAlg3 R S₁ S₂ S₀ U₁ U₂))) (hK : K.Exact) :
    (K.map (eval₀ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂))).Exact := by
  rw [ShortComplex.moduleCat_exact_iff] at hK ⊢
  intro y hy
  obtain ⟨x, hx⟩ := idemSubgroup_exact e₀ e₀_mul_e₀ K.f.hom K.g.hom hK y (congrArg Subtype.val hy)
  exact ⟨x, Subtype.ext hx⟩

instance : Limits.PreservesFiniteLimits
    (eval₀ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂)) := by
  have h := ((Functor.exact_tfae
    (eval₀ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂))).out 2 4).mp
    eval₀_map_exact
  exact h.1

instance : Limits.PreservesFiniteColimits
    (eval₀ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂)) := by
  have h := ((Functor.exact_tfae
    (eval₀ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂))).out 2 4).mp
    eval₀_map_exact
  exact h.2

/-- Extension by zero at vertex 0, left adjoint to `eval₀`. -/
abbrev extZero₀ : ModuleCat.{u} S₀ ⥤ ModuleCat.{u} (TriAlg3 R S₁ S₂ S₀ U₁ U₂) :=
  ModuleCat.restrictScalars (proj₀ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂))

def adjExtZero₀ :
    extZero₀ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂) ⊣
      eval₀ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N X ↦
        { toFun := fun φ ↦ ModuleCat.ofHom
            { toFun := fun n ↦ ⟨φ.hom n, by
                let n' : extZero₀ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂)
                    |>.obj N := n
                change e₀ • φ.hom n' = φ.hom n'
                have h1 := map_smul φ.hom (e₀ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) n'
                rw [← h1]; exact congrArg φ.hom (one_smul S₀ n)⟩
              map_add' := fun n₁ n₂ ↦ Subtype.ext (map_add φ.hom n₁ n₂)
              map_smul' := fun s n ↦ Subtype.ext (by
                let n' : extZero₀ (R := R) (S₁ := S₁) (S₂ := S₂) (S₀ := S₀) (U₁ := U₁) (U₂ := U₂)
                    |>.obj N := n
                exact map_smul φ.hom (⟨0, 0, s, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) n') }
          invFun := fun ψ ↦ ModuleCat.homMk
            (AddCommGrpCat.ofHom
              { toFun := fun n ↦ (ψ.hom n).1
                map_zero' := congrArg Subtype.val (map_zero ψ.hom)
                map_add' := fun n₁ n₂ ↦ congrArg Subtype.val (map_add ψ.hom n₁ n₂) })
            fun x ↦ by
              ext n
              let n' : N := n
              change x • (ψ.hom n').1 = (ψ.hom (x.s₀ • n')).1
              have h1 : x * e₀ = ⟨0, 0, x.s₀, 0, 0⟩ := by ext <;> simp [e₀]
              have h2 : x • (ψ.hom n').1 = (⟨0, 0, x.s₀, 0, 0⟩ : TriAlg3 R S₁ S₂ S₀ U₁ U₂) • (ψ.hom n').1 := by
                conv_lhs => rw [← (ψ.hom n').2, ← mul_smul, h1]
              rw [h2]
              exact (congrArg Subtype.val (map_smul ψ.hom x.s₀ n')).symm
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
      homEquiv_naturality_right := fun _ _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl) }

/-- Explicit left `TriAlg3`-module built from `(N₁, N₂, N₀)` and bimodule actions `μ₁, μ₂`. -/
structure TriMod3 (R : Type u) [CommRing R]
    (S₁ : Type u) [Ring S₁] [Algebra R S₁]
    (S₂ : Type u) [Ring S₂] [Algebra R S₂]
    (S₀ : Type u) [Ring S₀] [Algebra R S₀]
    (U₁ : Type u) [AddCommGroup U₁] [Module R U₁] [Module S₀ U₁] [Module S₁ᵐᵒᵖ U₁]
    [IsScalarTower R S₀ U₁] [IsScalarTower R S₁ᵐᵒᵖ U₁] [SMulCommClass S₀ S₁ᵐᵒᵖ U₁]
    (U₂ : Type u) [AddCommGroup U₂] [Module R U₂] [Module S₀ U₂] [Module S₂ᵐᵒᵖ U₂]
    [IsScalarTower R S₀ U₂] [IsScalarTower R S₂ᵐᵒᵖ U₂] [SMulCommClass S₀ S₂ᵐᵒᵖ U₂]
    (N₁ N₂ N₀ : Type u)
    [AddCommGroup N₁] [Module S₁ N₁] [Module R N₁] [IsScalarTower R S₁ N₁]
    [AddCommGroup N₂] [Module S₂ N₂] [Module R N₂] [IsScalarTower R S₂ N₂]
    [AddCommGroup N₀] [Module S₀ N₀] [Module R N₀] [IsScalarTower R S₀ N₀]
    (μ₁ : U₁ →ₗ[S₀] (N₁ →ₗ[R] N₀)) (μ₂ : U₂ →ₗ[S₀] (N₂ →ₗ[R] N₀))
    (hμ₁ : ∀ (u : U₁) (s : S₁) (n : N₁), μ₁ (op s • u) n = μ₁ u (s • n))
    (hμ₂ : ∀ (u : U₂) (s : S₂) (n : N₂), μ₂ (op s • u) n = μ₂ u (s • n)) : Type u where
  x₁ : N₁
  x₂ : N₂
  x₀ : N₀

namespace TriMod3

variable {N₁ N₂ N₀ : Type u}
  [AddCommGroup N₁] [Module S₁ N₁] [Module R N₁] [IsScalarTower R S₁ N₁]
  [AddCommGroup N₂] [Module S₂ N₂] [Module R N₂] [IsScalarTower R S₂ N₂]
  [AddCommGroup N₀] [Module S₀ N₀] [Module R N₀] [IsScalarTower R S₀ N₀]
  {μ₁ : U₁ →ₗ[S₀] (N₁ →ₗ[R] N₀)} {μ₂ : U₂ →ₗ[S₀] (N₂ →ₗ[R] N₀)}
  {hμ₁ : ∀ (u : U₁) (s : S₁) (n : N₁), μ₁ (op s • u) n = μ₁ u (s • n)}
  {hμ₂ : ∀ (u : U₂) (s : S₂) (n : N₂), μ₂ (op s • u) n = μ₂ u (s • n)}

@[ext] lemma ext {a b : TriMod3 R S₁ S₂ S₀ U₁ U₂ N₁ N₂ N₀ μ₁ μ₂ hμ₁ hμ₂}
    (h₁ : a.x₁ = b.x₁) (h₂ : a.x₂ = b.x₂) (h₀ : a.x₀ = b.x₀) : a = b := by
  cases a; cases b; cases h₁; cases h₂; cases h₀; rfl

instance : AddCommGroup (TriMod3 R S₁ S₂ S₀ U₁ U₂ N₁ N₂ N₀ μ₁ μ₂ hμ₁ hμ₂) :=
  Equiv.addCommGroup
    { toFun := fun a ↦ (a.x₁, a.x₂, a.x₀)
      invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance : Module R (TriMod3 R S₁ S₂ S₀ U₁ U₂ N₁ N₂ N₀ μ₁ μ₂ hμ₁ hμ₂) where
  smul r a := ⟨r • a.x₁, r • a.x₂, r • a.x₀⟩
  one_smul _ := ext (one_smul _ _) (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)

instance : Module (TriAlg3 R S₁ S₂ S₀ U₁ U₂) (TriMod3 R S₁ S₂ S₀ U₁ U₂ N₁ N₂ N₀ μ₁ μ₂ hμ₁ hμ₂) where
  smul a x := ⟨a.s₁ • x.x₁, a.s₂ • x.x₂, μ₁ a.u₁ x.x₁ + μ₂ a.u₂ x.x₂ + a.s₀ • x.x₀⟩
  one_smul x := ext (one_smul _ _) (one_smul _ _) (by
    change μ₁ 0 x.x₁ + μ₂ 0 x.x₂ + (1 : S₀) • x.x₀ = x.x₀
    rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, add_zero, zero_add, one_smul])
  mul_smul a b x := ext (mul_smul _ _ _) (mul_smul _ _ _) (by
    change μ₁ (op b.s₁ • a.u₁ + a.s₀ • b.u₁) x.x₁ +
        μ₂ (op b.s₂ • a.u₂ + a.s₀ • b.u₂) x.x₂ + (a.s₀ * b.s₀) • x.x₀ =
      μ₁ a.u₁ (b.s₁ • x.x₁) + μ₂ a.u₂ (b.s₂ • x.x₂) +
        a.s₀ • (μ₁ b.u₁ x.x₁ + μ₂ b.u₂ x.x₂ + b.s₀ • x.x₀)
    rw [map_add μ₁, LinearMap.add_apply, map_add μ₂, LinearMap.add_apply, hμ₁, hμ₂,
      map_smul μ₁ a.s₀ b.u₁, LinearMap.smul_apply, map_smul μ₂ a.s₀ b.u₂, LinearMap.smul_apply,
      smul_add, smul_add, mul_smul]
    abel)
  smul_zero a := ext (smul_zero _) (smul_zero _) (by
    change μ₁ a.u₁ 0 + μ₂ a.u₂ 0 + a.s₀ • (0 : N₀) = 0
    rw [map_zero, map_zero, smul_zero, add_zero, add_zero])
  smul_add a x y := ext (smul_add _ _ _) (smul_add _ _ _) (by
    change μ₁ a.u₁ (x.x₁ + y.x₁) + μ₂ a.u₂ (x.x₂ + y.x₂) + a.s₀ • (x.x₀ + y.x₀) =
      (μ₁ a.u₁ x.x₁ + μ₂ a.u₂ x.x₂ + a.s₀ • x.x₀) + (μ₁ a.u₁ y.x₁ + μ₂ a.u₂ y.x₂ + a.s₀ • y.x₀)
    rw [map_add, map_add, smul_add]; abel)
  add_smul a b x := ext (add_smul _ _ _) (add_smul _ _ _) (by
    change μ₁ (a.u₁ + b.u₁) x.x₁ + μ₂ (a.u₂ + b.u₂) x.x₂ + (a.s₀ + b.s₀) • x.x₀ =
      (μ₁ a.u₁ x.x₁ + μ₂ a.u₂ x.x₂ + a.s₀ • x.x₀) + (μ₁ b.u₁ x.x₁ + μ₂ b.u₂ x.x₂ + b.s₀ • x.x₀)
    rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, add_smul]; abel)
  zero_smul x := ext (zero_smul _ _) (zero_smul _ _) (by
    change μ₁ 0 x.x₁ + μ₂ 0 x.x₂ + (0 : S₀) • x.x₀ = 0
    rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, zero_smul, add_zero, add_zero])

instance : IsScalarTower R (TriAlg3 R S₁ S₂ S₀ U₁ U₂)
    (TriMod3 R S₁ S₂ S₀ U₁ U₂ N₁ N₂ N₀ μ₁ μ₂ hμ₁ hμ₂) where
  smul_assoc r a x := ext (smul_assoc r a.s₁ x.x₁) (smul_assoc r a.s₂ x.x₂) (by
    change μ₁ (r • a.u₁) x.x₁ + μ₂ (r • a.u₂) x.x₂ + (r • a.s₀) • x.x₀ =
      r • (μ₁ a.u₁ x.x₁ + μ₂ a.u₂ x.x₂ + a.s₀ • x.x₀)
    have h₁ : r • a.u₁ = (algebraMap R S₀ r) • a.u₁ := (algebraMap_smul S₀ r a.u₁).symm
    have h₂ : r • a.u₂ = (algebraMap R S₀ r) • a.u₂ := (algebraMap_smul S₀ r a.u₂).symm
    rw [h₁, h₂, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      algebraMap_smul, algebraMap_smul, smul_assoc, smul_add, smul_add])

def toProdEquiv : TriMod3 R S₁ S₂ S₀ U₁ U₂ N₁ N₂ N₀ μ₁ μ₂ hμ₁ hμ₂ ≃ₗ[R] N₁ × N₂ × N₀ where
  toFun x := (x.x₁, x.x₂, x.x₀)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Module.Free R N₁] [Module.Free R N₂] [Module.Free R N₀] :
    Module.Free R (TriMod3 R S₁ S₂ S₀ U₁ U₂ N₁ N₂ N₀ μ₁ μ₂ hμ₁ hμ₂) :=
  Module.Free.of_equiv toProdEquiv.symm

instance [Module.Finite R N₁] [Module.Finite R N₂] [Module.Finite R N₀] :
    Module.Finite R (TriMod3 R S₁ S₂ S₀ U₁ U₂ N₁ N₂ N₀ μ₁ μ₂ hμ₁ hμ₂) :=
  Module.Finite.equiv toProdEquiv.symm

end TriMod3

end TriAlg3

end IntegralARC.Endomorphism
