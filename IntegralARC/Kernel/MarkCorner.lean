module

public import IntegralARC.Kernel.BCExt

/-! # Corners of `V ⊠ Z` at a vertex where `Z` is one-dimensional

Let `Z` be a DG module over a finite directed `W`, and `ζ ∈ Z` a cycle of even degree `q`
with `Z e_w = R ζ` through a coordinate `c`. Then the corner of `V ⊠ Z` at `1 ⊗ e_w`,
restricted to `A₁`, is strictly isomorphic to the shift `V[-q]`. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule MulOpposite IntegralARC.Lift
open DifferentialGraded DifferentialGradedAlgebra
open scoped TensorProduct

variable {R : Type} [CommRing R] {A₁ : DifferentialGradedAlgebra.{0, 0} R} {W : FiniteDirectedDGA R}
  {w : Fin W.numVertices}

/-- A one-dimensional corner datum: `ζ` of even degree `q`, a cycle, with `x e_w = c(x) ζ`. -/
structure LineCorner (Z : DifferentialGradedModule.{0, 0, 0} W.toDGA) (w : Fin W.numVertices) where
  ζ : Z.M
  q : ℤ
  mem : ζ ∈ Z.grading q
  even : Even q
  d_eq : Z.d ζ = 0
  c : Z.M →ₗ[R] R
  c_ζ : c ζ = 1
  smul_eq : ∀ x : Z.M, op (W.idem w) • x = c x • ζ

variable {Z : DifferentialGradedModule.{0, 0, 0} W.toDGA} (L : LineCorner Z w)
  (V : DifferentialGradedModule.{0, 0, 0} A₁)

namespace LineCorner

theorem ζ_fixed : op (W.idem w) • L.ζ = L.ζ := by rw [L.smul_eq, L.c_ζ, one_smul]

theorem negOnePow_q_mul (r : ℤ) : ((r * L.q).negOnePow : ℤ) = 1 := by
  obtain ⟨t, ht⟩ := L.even
  rw [ht, show r * (t + t) = 2 * (r * t) by ring, Int.negOnePow_two_mul]
  rfl

theorem fW_smul (x : V.M) {p : ℤ} (y : Z.M) (hy : y ∈ Z.grading p) :
    op (cornerW A₁ W w).f • extT V Z x y = extT V Z x (op (W.idem w) • y) := by
  rw [cornerW_f]
  have h := extT_smul V Z (r := 0) (1 : A₁.A) (SetLike.one_mem_graded A₁.grading) (W.idem w) x y hy
  simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, op_one] at h
  exact h

theorem fW_smul_any (x : V.M) (y : Z.M) :
    op (cornerW A₁ W w).f • extT V Z x y = extT V Z x (op (W.idem w) • y) := by
  induction y using DirectSum.Decomposition.inductionOn Z.grading with
  | zero => rw [smul_zero, extT_zero_right, smul_zero]
  | add a b ha hb => rw [smul_add, extT_add_right, smul_add, ha, hb, extT_add_right]
  | @homogeneous p y => exact fW_smul V x y.1 y.2

theorem mem_fixed (v : V.M) : op (cornerW A₁ W w).f • extT V Z v L.ζ = extT V Z v L.ζ := by
  rw [fW_smul V v L.ζ L.mem, L.ζ_fixed]

/-- The underlying linear map `v ↦ v ⊗ ζ` into the corner. -/
def toCornerLin : (DifferentialGradedModule.shift V (-L.q)).M →ₗ[R]
    (cornerMod A₁ W w (dgExtModule V Z)).M where
  toFun v := (cornerW A₁ W w).elt (dgExtModule V Z) (extT V Z v L.ζ) (L.mem_fixed V v)
  map_add' u v := (cornerW A₁ W w).val_injective _ (extT_add_left V Z u v L.ζ)
  map_smul' c v := (cornerW A₁ W w).val_injective _ (TensorProduct.smul_tmul' c v L.ζ).symm

theorem val_toCornerLin (v : V.M) :
    (cornerW A₁ W w).val (dgExtModule V Z) (L.toCornerLin V v) = extT V Z v L.ζ := rfl

theorem negOnePow_neg_q : ((-L.q).negOnePow : ℤ) = 1 := by
  have := L.negOnePow_q_mul (-1)
  rwa [neg_one_mul] at this

/-- **The corner of `V ⊠ Z` at `1 ⊗ e_w` receives `V[-q]` by `v ↦ v ⊗ ζ`.** -/
def toCornerHom : DifferentialGradedModule.shift V (-L.q) ⟶ cornerMod A₁ W w (dgExtModule V Z) where
  toFun := L.toCornerLin V
  map_smul v a := by
    apply (cornerW A₁ W w).val_injective
    change extT V Z (op a • v) L.ζ = op (cornerW A₁ W w).f •
      (op ((tensorInclLeft A₁ W.toDGA).toAlgebraHom a) • extT V Z v L.ζ)
    induction a using DirectSum.Decomposition.inductionOn A₁.grading with
    | zero => rw [MulOpposite.op_zero, zero_smul, extT_zero_left, map_zero, MulOpposite.op_zero,
      zero_smul, smul_zero]
    | add a b ha hb =>
      rw [MulOpposite.op_add, add_smul, extT_add_left, ha, hb, map_add, MulOpposite.op_add, add_smul,
        smul_add]
    | @homogeneous r a =>
      have hinc : (tensorInclLeft A₁ W.toDGA).toAlgebraHom (a : A₁.A) = ttA (a : A₁.A) 1 := rfl
      rw [hinc, extT_smul V Z a.1 a.2 1 v L.ζ L.mem, L.negOnePow_q_mul, one_smul, op_one, one_smul,
        L.mem_fixed]
  map_grading n v hv := by
    change extT V Z v L.ζ ∈ (dgExtModule V Z).grading n
    have h := extT_mem V Z (show v ∈ V.grading (n + -L.q) from hv) L.mem
    rwa [neg_add_cancel_right] at h
  map_d := by
    refine LinearMap.ext fun v ↦ (cornerW A₁ W w).val_injective _ ?_
    change extT V Z (((-L.q).negOnePow • V.d) v) L.ζ = (dgExtModule V Z).d (extT V Z v L.ζ)
    rw [LinearMap.smul_apply, Units.smul_def, L.negOnePow_neg_q, one_smul]
    induction v using DirectSum.Decomposition.inductionOn V.grading with
    | zero => rw [map_zero, extT_zero_left, map_zero]
    | add a b ha hb => rw [map_add, extT_add_left, ha, hb, extT_add_left, map_add]
    | @homogeneous p v =>
      rw [extT_d V Z v.1 v.2, L.d_eq, extT_zero_right, smul_zero, add_zero]

/-- The inverse `v ⊗ x ↦ c(x) v`. -/
def fromLin : (dgExtModule V Z).M →ₗ[R] V.M :=
  (TensorProduct.rid R V.M).toLinearMap ∘ₗ LinearMap.lTensor V.M L.c

theorem fromLin_extT (v : V.M) (x : Z.M) : L.fromLin V (extT V Z v x) = L.c x • v := rfl

theorem extT_fromLin (t : (dgExtModule V Z).M) :
    extT V Z (L.fromLin V t) L.ζ = op (cornerW A₁ W w).f • t := by
  induction t using extInduction V Z with
  | h0 => rw [map_zero, extT_zero_left, smul_zero]
  | hadd x y hx hy => rw [map_add, extT_add_left, hx, hy, smul_add]
  | htmul p q v x _ hx =>
    rw [fromLin_extT, fW_smul V v x hx, L.smul_eq]
    exact (TensorProduct.smul_tmul _ _ _)

instance : IsIso (L.toCornerHom V) :=
  isIso_of_bijective _
    ⟨Function.LeftInverse.injective (g := fun y ↦ L.fromLin V ((cornerW A₁ W w).val _ y))
      (fun v ↦ by
        change L.fromLin V (extT V Z v L.ζ) = v
        rw [fromLin_extT, L.c_ζ, one_smul]),
    Function.RightInverse.surjective (g := fun y ↦ L.fromLin V ((cornerW A₁ W w).val _ y))
      (fun y ↦ (cornerW A₁ W w).val_injective _ (by
        change extT V Z (L.fromLin V ((cornerW A₁ W w).val _ y)) L.ζ = _
        rw [extT_fromLin]
        exact (cornerW A₁ W w).val_mem _ y))⟩

/-- **`V[-q] ≅ (V ⊠ Z)(1 ⊗ e_w)`.** -/
def cornerIso : DifferentialGradedModule.shift V (-L.q) ≅ cornerMod A₁ W w (dgExtModule V Z) :=
  asIso (L.toCornerHom V)

end LineCorner

section Kronecker

variable (R)

/-- The vertex `0` of the Kronecker algebra. -/
abbrev kv0 : Fin (kroneckerDGA R).numVertices := ⟨0, show 0 < 2 by decide⟩
/-- The vertex `1` of the Kronecker algebra. -/
abbrev kv1 : Fin (kroneckerDGA R).numVertices := ⟨1, show 1 < 2 by decide⟩

/-- The corner of the Kronecker mark at vertex `0`: spanned by `v₀` in degree `0`. -/
def markCorner0 : LineCorner (kroneckerMark R) (kv0 R) where
  ζ := ⟨1, 0⟩
  q := 0
  mem := rfl
  even := ⟨0, rfl⟩
  d_eq := rfl
  c := { toFun := fun x ↦ x.v0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  c_ζ := rfl
  smul_eq x := by
    have he : (kroneckerDGA R).idem (kv0 R) = KroneckerCarrier.e0 R := rfl
    rw [he]
    ext
    · change 1 * x.v0 = x.v0 * 1; ring
    · change 0 * x.v1 + 0 * x.v0 = x.v0 * 0; ring

/-- The corner of the Kronecker mark at vertex `1`: spanned by `v₁` in degree `-2`. -/
def markCorner1 : LineCorner (kroneckerMark R) (kv1 R) where
  ζ := ⟨0, 1⟩
  q := -2
  mem := by change (0 : R) = 0; rfl
  even := ⟨-1, by norm_num⟩
  d_eq := rfl
  c := { toFun := fun x ↦ x.v1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  c_ζ := rfl
  smul_eq x := by
    have he : (kroneckerDGA R).idem (kv1 R) = KroneckerCarrier.e1 R := rfl
    rw [he]
    ext
    · change 0 * x.v0 = x.v1 * 0; ring
    · change 1 * x.v1 + 0 * x.v0 = x.v1 * 1; ring

/-- The generator `e₀` of `P₀ = e₀ W`. -/
def pe0 : ((kroneckerDGA R).vertexProj 0).M :=
  ⟨KroneckerCarrier.e0 R, by
    change KroneckerCarrier.e0 R * KroneckerCarrier.e0 R = KroneckerCarrier.e0 R
    ext <;> simp [KroneckerCarrier.e0]⟩

/-- The corner of the cell resolution `Z'_W` at vertex `0`: spanned by `e₀` in degree `0`. -/
def markResCorner0 : LineCorner (kroneckerMarkRes R) (kv0 R) where
  ζ := ((pe0 R : ((kroneckerDGA R).vertexProj 0).M), (0 : ((kroneckerDGA R).vertexProj 1).M))
  q := 0
  mem := (coneGrading_mem 0 _).mpr ⟨(kroneckerDGA R).idem_deg0 0, Submodule.zero_mem _⟩
  even := ⟨0, rfl⟩
  d_eq := by
    apply Prod.ext
    · change ((kroneckerDGA R).vertexProj 0).d (pe0 R) + (kroneckerZMap R).toFun 0 = 0
      rw [map_zero, add_zero]
      exact Subtype.ext ((kroneckerDGA R).idem_d 0)
    · change -((kroneckerDGA R).vertexProj 1).d 0 = 0
      rw [map_zero, neg_zero]
  c := { toFun := fun x ↦ x.1.1.c0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  c_ζ := rfl
  smul_eq x := by
    have he : (kroneckerDGA R).idem (kv0 R) = KroneckerCarrier.e0 R := rfl
    apply Prod.ext
    · apply Subtype.ext
      change x.1.1 * (kroneckerDGA R).idem (kv0 R) = x.1.1.c0 • KroneckerCarrier.e0 R
      rw [he]
      ext <;> simp [KroneckerCarrier.e0]
    · apply Subtype.ext
      change x.2.1 * (kroneckerDGA R).idem (kv0 R) = (x.1.1.c0 • (0 : ((kroneckerDGA R).vertexProj 1).M)).1
      rw [smul_zero, he]
      have h2 : KroneckerCarrier.e1 R * x.2.1 = x.2.1 := x.2.2
      have h0 : x.2.1.c0 = 0 := by
        have := congrArg KroneckerCarrier.c0 h2
        simp [KroneckerCarrier.e1] at this
        exact this.symm
      ext <;> simp [KroneckerCarrier.e0, h0] <;> rfl

end Kronecker

end IntegralARC.Kernel
