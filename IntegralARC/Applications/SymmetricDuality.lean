module

public import IntegralARC.Endomorphism.DualRegular
public import IntegralARC.Endomorphism.StableCharacter

/-! # The dual regular module at a symmetric corner

Let `A` be symmetric over a field, `V = A × L`, `B = End_A(V)ᵒᵖ`, and `e`
the regular idempotent. We identify `e(DB)` with `V` by dualizing

  `Be ≃ Hom_A(V,A) ≃ D V`.

The map sends `v` to the functional `b ↦ tr((b v).1)`, where `b` acts
as an endomorphism of `V`. Symmetry of the trace gives `A`-linearity.
-/

@[expose] public noncomputable section

namespace IntegralARC.Applications

open CategoryTheory CategoryTheory.Abelian MulOpposite
open IntegralARC.Endomorphism

universe u

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
  (tr : A →ₗ[k] k) (hsym : ∀ x y : A, tr (x * y) = tr (y * x))
  (hbij : Function.Bijective (fun x : A ↦ tr.comp (LinearMap.mulLeft k x)))

/-- The regular module is its own dual via a symmetrizing trace. -/
def traceEquiv : A ≃ₗ[A] DualRegular k A :=
  LinearEquiv.ofBijective (dualLift tr) (by
    have h : (fun x : A ↦ asForm (dualLift (A := A) tr x)) =
        (fun x : A ↦ tr.comp (LinearMap.mulLeft k x)) :=
      funext fun x ↦ LinearMap.ext fun y ↦ hsym y x
    rw [← h] at hbij
    exact hbij)

include hsym hbij in
theorem selfInjective_of_trace : Module.Injective A A := by
  have hD := Module.injective_object_of_injective_module A (DualRegular k A)
    (inj := injective_dualRegular A)
  exact (Module.injective_iff_injective_object A A).mpr
    (Injective.of_iso (traceEquiv tr hsym hbij).symm.toModuleIso hD)

variable (V : Type u) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]

/-- Trace identifies `A`-linear maps into the regular module with linear forms. -/
def traceHomEquiv : (V →ₗ[A] A) ≃ₗ[k] Module.Dual k V :=
  LinearEquiv.ofBijective
    { toFun := fun f ↦ tr.comp (f.restrictScalars k)
      map_add' f g := LinearMap.ext fun v ↦ map_add tr (f v) (g v)
      map_smul' c f := LinearMap.ext fun v ↦ map_smul tr c (f v) }
    (by
      let E : (V →ₗ[A] A) ≃+ (V →ₗ[A] DualRegular k A) := (LinearEquiv.refl A V).arrowCongrAddEquiv (traceEquiv tr hsym hbij)
      convert (dualHomEquiv (A := A) (k := k) (X := V)).bijective.comp E.bijective using 1
      funext f
      apply LinearMap.ext
      intro v
      exact congrArg tr (one_mul (f v)).symm)

variable (L : Type u) [AddCommGroup L] [Module k L] [Module A L] [IsScalarTower k A L]

local notation "B" => EndOp A L
local notation "W" => A × L

/-- Projection to the regular component of the target of an endomorphism. -/
def firstRow : B →ₗ[k] (W →ₗ[A] A) where
  toFun b := (LinearMap.fst A A L).comp b.val.unop
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Include maps to the regular module as endomorphisms with image in it. -/
def ofFirstRow : (W →ₗ[A] A) →ₗ[k] B where
  toFun f := ⟨op ((LinearMap.inl A A L).comp f)⟩
  map_add' _ _ := EndOp.ext (unop_injective (LinearMap.ext fun _ ↦ Prod.ext rfl (add_zero 0).symm))
  map_smul' c _ := EndOp.ext (unop_injective (LinearMap.ext fun _ ↦ Prod.ext rfl (smul_zero c).symm))

/-- The symmetric corner of the dual regular module is the original generator. -/
def dualCornerEquiv [FiniteDimensional k A] [FiniteDimensional k L] :
    W ≃ₗ[A] cornerE (EndOp.idemE A L) (DualRegular k B) := by
  let t := traceHomEquiv tr hsym hbij W
  let q := t.toLinearMap.comp (firstRow (k := k) (A := A) L)
  let j := (ofFirstRow (k := k) (A := A) L).comp t.symm.toLinearMap
  have hqj (μ : Module.Dual k W) : q (j μ) = μ := t.apply_symm_apply μ
  have hjq (b : B) : j (q b) = b * EndOp.idemE A L :=
    congrArg (ofFirstRow (k := k) (A := A) L) (t.symm_apply_apply (firstRow L b))
  let θ : W →ₗ[A] cornerE (EndOp.idemE A L) (DualRegular k B) :=
    { toFun v := ⟨(Module.evalEquiv k W v).comp q, by
        apply LinearMap.ext
        intro b
        rfl⟩
      map_add' v w := Subtype.ext (LinearMap.ext fun b ↦ map_add (q b) v w)
      map_smul' a v := Subtype.ext (LinearMap.ext fun b ↦ by
        change tr (b.val.unop (a • v)).1 = tr ((b.val.unop v).1 * a)
        rw [map_smul]
        exact hsym a _) }
  refine LinearEquiv.ofBijective θ ⟨fun v w h ↦ ?_, fun μ ↦ ?_⟩
  · apply (Module.evalEquiv k W).injective
    apply LinearMap.ext
    intro φ
    have he : q (j φ) v = q (j φ) w := congrArg (fun f : cornerE (EndOp.idemE A L) (DualRegular k B) ↦ asForm f.1 (j φ)) h
    rw [hqj] at he
    exact he
  · obtain ⟨v, hv⟩ := (Module.evalEquiv k W).surjective ((asForm μ.1).comp j)
    refine ⟨v, Subtype.ext (LinearMap.ext fun b ↦ ?_)⟩
    change Module.evalEquiv k W v (q b) = asForm μ.1 b
    rw [hv, LinearMap.comp_apply, hjq]
    exact congrArg (fun f ↦ asForm f b) μ.2

end IntegralARC.Applications
