module

public import IntegralARC.Lift.StabilizedLift

/-! # Corners of a DG module at a closed idempotent

Let `f` be a closed idempotent of degree zero in a DG algebra `A` with `f a (1 - f) b f = 0`.
For a DG `A`-module `M` the fixed points `M f` of right multiplication by `f` form a DG module
`corner M f` with the action `x · a = x a f`. When `(1 - e) A e = 0`, the corner at `1 - e` is a
submodule of `M`, the corner at `e` is a quotient of `M`, and the two form a short exact
sequence (`cornerShortComplex_shortExact`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule MulOpposite

variable {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}

/-- A closed idempotent of degree zero whose corner is closed under the action. -/
structure CornerIdem (A : DifferentialGradedAlgebra.{0, 0} R) where
  f : A.A
  idem : f * f = f
  mem : f ∈ A.grading 0
  d_eq : A.d f = 0
  cond : ∀ a b : A.A, f * a * ((1 - f) * b * f) = 0

namespace CornerIdem

variable (E : CornerIdem A) (M : DifferentialGradedModule.{0, 0, 0} A)

/-- Right multiplication by the idempotent. -/
def p : M.M →ₗ[R] M.M where
  toFun x := op E.f • x
  map_add' x y := smul_add _ x y
  map_smul' r x := by
    rw [RingHom.id_apply, smul_comm]

theorem p_apply (x : M.M) : E.p M x = op E.f • x := rfl

theorem p_p (x : M.M) : E.p M (E.p M x) = E.p M x := by
  simp only [p_apply, smul_smul, ← op_mul, E.idem]

theorem p_mem {n : ℤ} {x : M.M} (hx : x ∈ M.grading n) : E.p M x ∈ M.grading n := by
  have h := M.smul_mem n 0 x E.f hx E.mem
  rw [add_zero] at h
  exact h

theorem d_p (x : M.M) : M.d (E.p M x) = E.p M (M.d x) := by
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous n x =>
    rw [p_apply, M.leibniz n 0 x.1 E.f x.2 E.mem, E.d_eq, op_zero, zero_smul, smul_zero, add_zero,
      p_apply]

/-- The fixed points of right multiplication by the idempotent. -/
def carrier : Submodule R M.M where
  carrier := {x | op E.f • x = x}
  zero_mem' := smul_zero _
  add_mem' {x y} hx hy := by
    change op E.f • (x + y) = x + y
    rw [smul_add, hx, hy]
  smul_mem' r x hx := by
    change op E.f • (r • x) = r • x
    rw [smul_comm, hx]

theorem mem_carrier (x : M.M) : x ∈ E.carrier M ↔ op E.f • x = x := Iff.rfl

theorem p_mem_carrier (x : M.M) : E.p M x ∈ E.carrier M := E.p_p M x

/-- The twisted action `x · a = x a f` on the corner. -/
@[instance_reducible]
def cornerRModule : Module (MulOpposite A.A) (E.carrier M) where
  smul b x := ⟨op E.f • (b • x.1), E.p_mem_carrier M (b • x.1)⟩
  one_smul x := Subtype.ext (by
    change op E.f • ((1 : A.Aᵐᵒᵖ) • x.1) = x.1
    rw [one_smul]
    exact x.2)
  mul_smul b₁ b₂ x := Subtype.ext (by
    change op E.f • ((b₁ * b₂) • x.1) = op E.f • (b₁ • (op E.f • (b₂ • x.1)))
    obtain ⟨a₁, rfl⟩ : ∃ a, op a = b₁ := ⟨b₁.unop, op_unop b₁⟩
    obtain ⟨a₂, rfl⟩ : ∃ a, op a = b₂ := ⟨b₂.unop, op_unop b₂⟩
    conv_lhs => rw [← x.2]
    conv_rhs => rw [← x.2]
    simp only [smul_smul, ← op_mul]
    congr 1
    have h := E.cond a₂ a₁
    apply MulOpposite.unop_injective
    simp only [unop_op]
    rw [← sub_eq_zero, ← h]
    noncomm_ring)
  smul_zero b := Subtype.ext (by
    change op E.f • (b • (0 : M.M)) = 0
    rw [smul_zero, smul_zero])
  smul_add b x y := Subtype.ext (by
    change op E.f • (b • (x.1 + y.1)) = op E.f • (b • x.1) + op E.f • (b • y.1)
    rw [smul_add, smul_add])
  add_smul b₁ b₂ x := Subtype.ext (by
    change op E.f • ((b₁ + b₂) • x.1) = op E.f • (b₁ • x.1) + op E.f • (b₂ • x.1)
    rw [add_smul, smul_add])
  zero_smul x := Subtype.ext (by
    change op E.f • ((0 : A.Aᵐᵒᵖ) • x.1) = 0
    rw [zero_smul, smul_zero])

/-- The grading of the corner. -/
def cornerGrading (n : ℤ) : Submodule R (E.carrier M) := (M.grading n).comap (E.carrier M).subtype

/-- The degree projections followed by the idempotent. -/
def cornerPiece (n : ℤ) : M.grading n →+ E.cornerGrading M n where
  toFun y := ⟨⟨E.p M y.1, E.p_mem_carrier M y.1⟩, E.p_mem M y.2⟩
  map_zero' := Subtype.ext (Subtype.ext (map_zero _))
  map_add' _ _ := Subtype.ext (Subtype.ext (map_add _ _ _))

theorem coe_map_cornerPiece (d : DirectSum ℤ fun n ↦ M.grading n) :
    (DirectSum.coeAddMonoidHom (E.cornerGrading M) (DirectSum.map (E.cornerPiece M) d) :
      E.carrier M).1 = E.p M (DirectSum.coeAddMonoidHom M.grading d) := by
  induction d using DirectSum.induction_on with
  | zero => simp
  | of n y => simp [cornerPiece]
  | add d₁ d₂ h₁ h₂ => rw [map_add, map_add, Submodule.coe_add, h₁, h₂, map_add, map_add]

/-- The direct sum decomposition of the corner. -/
@[instance_reducible]
def cornerDecomposition : DirectSum.Decomposition (E.cornerGrading M) where
  decompose' x := DirectSum.map (E.cornerPiece M) (DirectSum.decompose M.grading x.1)
  left_inv x := by
    apply Subtype.ext
    rw [coe_map_cornerPiece]
    have hL : DirectSum.coeAddMonoidHom M.grading (DirectSum.decompose M.grading x.1) = x.1 :=
      DirectSum.Decomposition.left_inv x.1
    rw [hL]
    exact x.2
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero =>
      change DirectSum.map _ (DirectSum.decompose M.grading (0 : E.carrier M).1) = 0
      simp
    | add d₁ d₂ h₁ h₂ =>
      change DirectSum.map _ (DirectSum.decompose M.grading
        (DirectSum.coeAddMonoidHom (E.cornerGrading M) (d₁ + d₂)).1) = d₁ + d₂
      rw [map_add, Submodule.coe_add, DirectSum.decompose_add, map_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | of n y =>
      change DirectSum.map _ (DirectSum.decompose M.grading
        (DirectSum.coeAddMonoidHom (E.cornerGrading M) (DirectSum.of _ n y)).1) = _
      rw [DirectSum.coeAddMonoidHom_of]
      have hy : DirectSum.decompose M.grading y.1.1 =
          DirectSum.of (fun m : ℤ ↦ M.grading m) n ⟨y.1.1, y.2⟩ :=
        DirectSum.decompose_of_mem M.grading y.2
      rw [hy, DirectSum.map_of]
      congr 1
      exact Subtype.ext (Subtype.ext y.1.2)

/-- The differential of the corner. -/
def cornerD : E.carrier M →ₗ[R] E.carrier M where
  toFun x := ⟨M.d x.1, by
    change op E.f • M.d x.1 = M.d x.1
    have h := E.d_p M x.1
    rw [p_apply, p_apply, x.2] at h
    exact h.symm⟩
  map_add' x y := Subtype.ext (map_add M.d x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul M.d r x.1)

/-- **The corner of a DG module at a closed idempotent.** -/
def corner : DifferentialGradedModule.{0, 0, 0} A :=
  letI : Module (MulOpposite A.A) (E.carrier M) := E.cornerRModule M
  { M := E.carrier M
    rmodule := E.cornerRModule M
    isScalarTower := ⟨fun r b x ↦ Subtype.ext (by
      change op E.f • ((r • b) • x.1) = r • (op E.f • (b • x.1))
      rw [smul_assoc, smul_comm (op E.f) r])⟩
    grading := E.cornerGrading M
    decomposition := E.cornerDecomposition M
    smul_mem := fun n m x a hx ha ↦ by
      change op E.f • (op a • x.1) ∈ M.grading (n + m)
      exact E.p_mem M (M.smul_mem n m x.1 a hx ha)
    d := E.cornerD M
    d_comp_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun M.d_comp_d x.1)
    d_mem := fun n x hx ↦ M.d_mem n x.1 hx
    leibniz := fun n m x a hx ha ↦ Subtype.ext (by
      change M.d (op E.f • (op a • x.1)) =
        op E.f • (op a • M.d x.1) + (n.negOnePow : ℤ) • (op E.f • (op (A.d a) • x.1))
      have h := E.d_p M (op a • x.1)
      rw [p_apply, p_apply] at h
      rw [h, M.leibniz n m x.1 a hx ha, smul_add, smul_comm (op E.f) ((n.negOnePow : ℤ))]) }

/-- The underlying element of a corner element. -/
def val (x : (E.corner M).M) : M.M := Subtype.val (show E.carrier M from x)

theorem val_injective : Function.Injective (E.val M) := Subtype.val_injective

theorem val_mem (x : (E.corner M).M) : op E.f • E.val M x = E.val M x := (show E.carrier M from x).2

theorem val_add (x y : (E.corner M).M) : E.val M (x + y) = E.val M x + E.val M y := rfl

theorem val_smul (x : (E.corner M).M) (a : A.A) :
    E.val M (op a • x) = op E.f • (op a • E.val M x) := rfl

theorem val_d (x : (E.corner M).M) : E.val M ((E.corner M).d x) = M.d (E.val M x) := rfl

theorem mem_corner_grading (n : ℤ) (x : (E.corner M).M) :
    x ∈ (E.corner M).grading n ↔ E.val M x ∈ M.grading n := Iff.rfl

/-- An element of the corner from a fixed point. -/
def elt (x : M.M) (hx : op E.f • x = x) : (E.corner M).M := (⟨x, hx⟩ : E.carrier M)

theorem val_elt (x : M.M) (hx : op E.f • x = x) : E.val M (E.elt M x hx) = x := rfl

/-- The corner at the unit idempotent is the module itself. -/
def isoOfEqOne (h : E.f = 1) : E.corner M ≅ M where
  hom :=
    { toFun :=
        { toFun := E.val M
          map_add' := E.val_add M
          map_smul' _ _ := rfl }
      map_smul x a := by
        change op E.f • (op a • E.val M x) = op a • E.val M x
        rw [h, op_one, one_smul]
      map_grading _ _ hx := hx
      map_d := rfl }
  inv :=
    { toFun :=
        { toFun := fun x ↦ E.elt M x (by rw [h, op_one, one_smul])
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      map_smul x a := by
        apply E.val_injective M
        change op a • x = op E.f • (op a • x)
        rw [h, op_one, one_smul]
      map_grading _ _ hx := hx
      map_d := rfl }
  hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)
  inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)

/-- The corner at the zero idempotent is zero. -/
theorem isZero_of_eq_zero (h : E.f = 0) : Limits.IsZero (E.corner M) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  apply DifferentialGradedModule.Hom.ext
  apply LinearMap.ext
  intro x
  apply E.val_injective M
  change E.val M x = 0
  rw [← E.val_mem M x, h, MulOpposite.op_zero, zero_smul]

end CornerIdem

end IntegralARC.Kernel

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits DifferentialGradedModule MulOpposite

variable {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}

/-- A closed idempotent of degree zero with `(1 - e) A e = 0`. -/
structure UpperIdem (A : DifferentialGradedAlgebra.{0, 0} R) where
  e : A.A
  idem : e * e = e
  mem : e ∈ A.grading 0
  d_eq : A.d e = 0
  upper : ∀ a : A.A, (1 - e) * a * e = 0

namespace UpperIdem

variable (U : UpperIdem A) (M : DifferentialGradedModule.{0, 0, 0} A)

/-- The complementary idempotent, whose corner is a submodule. -/
def sub : CornerIdem A where
  f := 1 - U.e
  idem := by rw [sub_mul, one_mul, mul_sub, mul_one, U.idem, sub_self, sub_zero]
  mem := by
    refine sub_mem ?_ U.mem
    exact SetLike.GradedOne.one_mem
  d_eq := by rw [map_sub, U.d_eq, sub_zero]; exact DifferentialGradedAlgebra.d_one A
  cond a b := by
    rw [sub_sub_cancel, show (1 - U.e) * a * (U.e * b * (1 - U.e)) =
      ((1 - U.e) * a * U.e) * (b * (1 - U.e)) by noncomm_ring, U.upper, zero_mul]

/-- The idempotent itself, whose corner is a quotient. -/
def quot : CornerIdem A where
  f := U.e
  idem := U.idem
  mem := U.mem
  d_eq := U.d_eq
  cond a b := by
    rw [show U.e * a * ((1 - U.e) * b * U.e) = U.e * a * ((1 - U.e) * b * U.e) from rfl,
      U.upper, mul_zero]

theorem sub_f : U.sub.f = 1 - U.e := rfl

theorem quot_f : U.quot.f = U.e := rfl

/-- The inclusion of the corner at `1 - e`. -/
def incl : U.sub.corner M ⟶ M where
  toFun :=
    { toFun := U.sub.val M
      map_add' := U.sub.val_add M
      map_smul' _ _ := rfl }
  map_smul x a := by
    change U.sub.val M (op a • x) = op a • U.sub.val M x
    rw [CornerIdem.val_smul, sub_f]
    conv_rhs => rw [← U.sub.val_mem M x]
    conv_lhs => rw [← U.sub.val_mem M x]
    simp only [sub_f, smul_smul, ← op_mul]
    congr 1
    apply MulOpposite.unop_injective
    simp only [unop_op]
    have h := U.upper a
    rw [← sub_eq_zero]
    calc (1 - U.e) * a * (1 - U.e) - (1 - U.e) * a = -((1 - U.e) * a * U.e) := by noncomm_ring
      _ = 0 := by rw [h, neg_zero]
  map_grading _ _ hx := hx
  map_d := rfl

/-- The projection onto the corner at `e`. -/
def proj : M ⟶ U.quot.corner M where
  toFun :=
    { toFun := fun x ↦ U.quot.elt M (op U.e • x) (U.quot.p_p M x)
      map_add' x y := U.quot.val_injective M (smul_add _ x y)
      map_smul' r x := U.quot.val_injective M (smul_comm _ r x) }
  map_smul x a := by
    apply U.quot.val_injective M
    change op U.e • (op a • x) = op U.e • (op a • (op U.e • x))
    simp only [smul_smul, ← op_mul]
    congr 1
    apply MulOpposite.unop_injective
    simp only [unop_op]
    have h := U.upper a
    rw [← sub_eq_zero]
    calc a * U.e - U.e * a * U.e = (1 - U.e) * a * U.e := by noncomm_ring
      _ = 0 := h
  map_grading _ x hx := U.quot.p_mem M hx
  map_d := LinearMap.ext fun x ↦ U.quot.val_injective M (U.quot.d_p M x).symm

theorem val_proj (x : M.M) : U.quot.val M ((U.proj M).toFun x) = op U.e • x := rfl

theorem incl_proj : U.incl M ≫ U.proj M = 0 := by
  apply DifferentialGradedModule.Hom.ext
  apply LinearMap.ext
  intro x
  apply U.quot.val_injective M
  change op U.e • U.sub.val M x = 0
  rw [← U.sub.val_mem M x, sub_f, smul_smul, ← op_mul, sub_mul, one_mul, U.idem, sub_self, MulOpposite.op_zero,
    zero_smul]

/-- The short complex `M (1 - e) → M → M e`. -/
def shortComplex : ShortComplex (DifferentialGradedModule.{0, 0, 0} A) :=
  ShortComplex.mk (U.incl M) (U.proj M) (U.incl_proj M)

theorem incl_injective : Function.Injective (U.incl M).toFun := U.sub.val_injective M

theorem proj_surjective : Function.Surjective (U.proj M).toFun := fun y ↦
  ⟨U.quot.val M y, U.quot.val_injective M (U.quot.val_mem M y)⟩

theorem mem_range_incl (x : M.M) (hx : op U.e • x = 0) : ∃ y, (U.incl M).toFun y = x := by
  refine ⟨U.sub.elt M x ?_, rfl⟩
  rw [sub_f, MulOpposite.op_sub, sub_smul, op_one, one_smul, hx, sub_zero]

/-- The lift into the corner at `1 - e` of a map killed by the projection. -/
def lift {W : DifferentialGradedModule.{0, 0, 0} A} (k : W ⟶ M) (hk : k ≫ U.proj M = 0) :
    W ⟶ U.sub.corner M where
  toFun :=
    { toFun := fun x ↦ U.sub.elt M (k.toFun x) (by
        have h : op U.e • k.toFun x = 0 := by
          have := congrArg (fun φ : W ⟶ U.quot.corner M ↦ U.quot.val M (φ.toFun x)) hk
          exact this
        rw [sub_f, MulOpposite.op_sub, sub_smul, op_one, one_smul, h, sub_zero])
      map_add' x y := U.sub.val_injective M (map_add k.toFun x y)
      map_smul' r x := U.sub.val_injective M (map_smul k.toFun r x) }
  map_smul x a := by
    apply U.incl_injective M
    change k.toFun (op a • x) = (U.incl M).toFun (op a • U.sub.elt M (k.toFun x) _)
    rw [(U.incl M).map_smul, k.map_smul]
    rfl
  map_grading n x hx := k.map_grading n x hx
  map_d := LinearMap.ext fun x ↦ U.sub.val_injective M (LinearMap.congr_fun k.map_d x)

theorem lift_incl {W : DifferentialGradedModule.{0, 0, 0} A} (k : W ⟶ M) (hk : k ≫ U.proj M = 0) :
    U.lift M k hk ≫ U.incl M = k :=
  DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)

theorem shortComplex_shortExact : (U.shortComplex M).ShortExact := by
  have hmono : Mono (U.incl M) := ⟨fun g h hgh ↦ DifferentialGradedModule.Hom.ext
    (LinearMap.ext fun x ↦ U.incl_injective M
      (LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun hgh) x))⟩
  have hepi : Epi (U.proj M) := ⟨fun g h hgh ↦ DifferentialGradedModule.Hom.ext
    (LinearMap.ext fun y ↦ by
      obtain ⟨x, rfl⟩ := U.proj_surjective M y
      exact LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun hgh) x)⟩
  have hmono' : Mono (U.shortComplex M).f := hmono
  have hepi' : Epi (U.shortComplex M).g := hepi
  refine ShortComplex.ShortExact.mk (ShortComplex.exact_of_f_is_kernel _ ?_)
  refine KernelFork.IsLimit.ofι _ _ (fun k hk ↦ U.lift M k hk) (fun k hk ↦ U.lift_incl M k hk) ?_
  intro W k hk m hm
  apply DifferentialGradedModule.Hom.ext
  apply LinearMap.ext
  intro x
  apply U.incl_injective M
  exact LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun hm) x

/-- **The cone of the inclusion of the corner at `1 - e` is quasi-isomorphic to the corner at
`e`.** -/
theorem quasiIso_coneDesc :
    QuasiIso ((forgetToCochainComplex A).map (coneDescShortComplex (U.shortComplex M))) :=
  quasiIso_coneDescShortComplex _ (U.shortComplex_shortExact M)

/-- The image of a DG module in the derived category. -/
abbrev dQ (N : DifferentialGradedModule.{0, 0, 0} A) : derivedCategory' A :=
  (quasiIsomorphisms' A).Q.obj ((toHomotopyCategory A).obj N)

/-- The cone of the inclusion of the corner at `1 - e` is the corner at `e` in the derived
category. -/
def coneIso : (quasiIsomorphisms' A).Q.obj ((toHomotopyCategory A).obj (coneModule (U.incl M))) ≅
    dQ (U.quot.corner M) :=
  @asIso _ _ _ _ ((quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map
      (coneDescShortComplex (U.shortComplex M))))
    ((isIso_q_map_toHomotopyCategory_map_iff A _).mpr (U.quasiIso_coneDesc M))

/-- **The corner triangle**: a distinguished triangle whose vertices are the corner at `1 - e`,
the module, and (up to `coneIso`) the corner at `e`. -/
def triangle : Pretriangulated.Triangle (derivedCategory' A) :=
  (quasiIsomorphisms' A).Q.mapTriangle.obj (mappingConeTriangle (U.incl M))

theorem triangle_distinguished : U.triangle M ∈ distTriang (derivedCategory' A) :=
  (quasiIsomorphisms' A).Q.map_distinguished _ (mappingConeTriangle_mem_distTriang _)

theorem triangle_obj₁ : (U.triangle M).obj₁ = dQ (U.sub.corner M) := rfl

theorem triangle_obj₂ : (U.triangle M).obj₂ = dQ M := rfl

/-- The third vertex of the corner triangle is the corner at `e`. -/
def triangleObj₃Iso : (U.triangle M).obj₃ ≅ dQ (U.quot.corner M) := U.coneIso M

end UpperIdem



end IntegralARC.Kernel

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits DifferentialGradedModule MulOpposite

variable {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}

/-- Corner idempotents `q ≤ p` with `q A (p - q) = 0`: the corner at `q` is a submodule of the
corner at `p`, with quotient the corner at `r = p - q`. -/
structure CornerPair (A : DifferentialGradedAlgebra.{0, 0} R) where
  p : CornerIdem A
  q : CornerIdem A
  r : CornerIdem A
  qp : q.f * p.f = q.f
  pq : p.f * q.f = q.f
  r_eq : r.f = p.f - q.f
  qr : ∀ a : A.A, q.f * a * r.f = 0

namespace CornerPair

variable (P : CornerPair A) (M : DifferentialGradedModule.{0, 0, 0} A)

theorem rp : P.r.f * P.p.f = P.r.f := by
  rw [P.r_eq, sub_mul, P.p.idem, P.qp]

theorem pr : P.p.f * P.r.f = P.r.f := by
  rw [P.r_eq, mul_sub, P.p.idem, P.pq]

theorem qr_zero : P.q.f * P.r.f = 0 := by
  have h := P.qr 1
  rwa [mul_one] at h

theorem p_eq : P.p.f = P.q.f + P.r.f := by rw [P.r_eq]; abel

/-- The inclusion of the corner at `q` into the corner at `p`. -/
def incl : P.q.corner M ⟶ P.p.corner M where
  toFun :=
    { toFun := fun x ↦ P.p.elt M (P.q.val M x) (by
        rw [← P.q.val_mem M x, smul_smul, ← op_mul, P.qp])
      map_add' x y := P.p.val_injective M (P.q.val_add M x y)
      map_smul' _ _ := rfl }
  map_smul x a := by
    apply P.p.val_injective M
    change op P.q.f • (op a • P.q.val M x) = op P.p.f • (op a • P.q.val M x)
    conv_lhs => rw [← P.q.val_mem M x]
    conv_rhs => rw [← P.q.val_mem M x]
    simp only [smul_smul, ← op_mul]
    congr 1
    apply MulOpposite.unop_injective
    simp only [unop_op]
    rw [P.p_eq, mul_add, P.qr, add_zero]
  map_grading _ _ hx := hx
  map_d := rfl

theorem val_incl (x : (P.q.corner M).M) : P.p.val M ((P.incl M).toFun x) = P.q.val M x := rfl

/-- The projection of the corner at `p` onto the corner at `r`. -/
def proj : P.p.corner M ⟶ P.r.corner M where
  toFun :=
    { toFun := fun x ↦ P.r.elt M (op P.r.f • P.p.val M x) (P.r.p_p M _)
      map_add' x y := P.r.val_injective M (by
        change op P.r.f • P.p.val M (x + y) = op P.r.f • P.p.val M x + op P.r.f • P.p.val M y
        rw [P.p.val_add, smul_add])
      map_smul' c x := P.r.val_injective M (by
        change op P.r.f • P.p.val M (c • x) = c • (op P.r.f • P.p.val M x)
        rw [smul_comm]
        rfl) }
  map_smul x a := by
    apply P.r.val_injective M
    change op P.r.f • (op P.p.f • (op a • P.p.val M x)) =
      op P.r.f • (op a • (op P.r.f • P.p.val M x))
    conv_lhs => rw [← P.p.val_mem M x]
    conv_rhs => rw [← P.p.val_mem M x]
    simp only [smul_smul, ← op_mul]
    congr 1
    apply MulOpposite.unop_injective
    simp only [unop_op]
    rw [show P.p.f * a * P.p.f * P.r.f = P.p.f * a * (P.p.f * P.r.f) by noncomm_ring, P.pr]
    rw [P.p_eq, add_mul, add_mul, P.qr, zero_add]
  map_grading _ x hx := P.r.p_mem M hx
  map_d := LinearMap.ext fun x ↦ P.r.val_injective M (P.r.d_p M (P.p.val M x)).symm

theorem val_proj (x : (P.p.corner M).M) :
    P.r.val M ((P.proj M).toFun x) = op P.r.f • P.p.val M x := rfl

theorem incl_proj : P.incl M ≫ P.proj M = 0 := by
  apply DifferentialGradedModule.Hom.ext
  apply LinearMap.ext
  intro x
  apply P.r.val_injective M
  change op P.r.f • P.q.val M x = 0
  rw [← P.q.val_mem M x, smul_smul, ← op_mul, P.qr_zero, MulOpposite.op_zero, zero_smul]

/-- The short complex `M q → M p → M r`. -/
def shortComplex : ShortComplex (DifferentialGradedModule.{0, 0, 0} A) :=
  ShortComplex.mk (P.incl M) (P.proj M) (P.incl_proj M)

theorem incl_injective : Function.Injective (P.incl M).toFun := fun _ _ h ↦
  P.q.val_injective M (congrArg (P.p.val M) h)

theorem proj_surjective : Function.Surjective (P.proj M).toFun := fun y ↦ by
  refine ⟨P.p.elt M (P.r.val M y) ?_, ?_⟩
  · rw [← P.r.val_mem M y, smul_smul, ← op_mul, P.rp]
  · apply P.r.val_injective M
    exact P.r.val_mem M y

theorem lift_mem {W : DifferentialGradedModule.{0, 0, 0} A} (k : W ⟶ P.p.corner M)
    (hk : k ≫ P.proj M = 0) (x : W.M) :
    op P.q.f • P.p.val M (k.toFun x) = P.p.val M (k.toFun x) := by
  have h : op P.r.f • P.p.val M (k.toFun x) = 0 :=
    congrArg (fun φ : W ⟶ P.r.corner M ↦ P.r.val M (φ.toFun x)) hk
  conv_rhs => rw [← P.p.val_mem M (k.toFun x)]
  rw [P.p_eq, MulOpposite.op_add, add_smul, h, add_zero]

/-- The lift into the corner at `q` of a map killed by the projection. -/
def lift {W : DifferentialGradedModule.{0, 0, 0} A} (k : W ⟶ P.p.corner M)
    (hk : k ≫ P.proj M = 0) : W ⟶ P.q.corner M where
  toFun :=
    { toFun := fun x ↦ P.q.elt M (P.p.val M (k.toFun x)) (P.lift_mem M k hk x)
      map_add' x y := P.q.val_injective M (by
        change P.p.val M (k.toFun (x + y)) = P.p.val M (k.toFun x) + P.p.val M (k.toFun y)
        rw [map_add, P.p.val_add])
      map_smul' c x := P.q.val_injective M (by
        change P.p.val M (k.toFun (c • x)) = c • P.p.val M (k.toFun x)
        rw [map_smul]
        rfl) }
  map_smul x a := by
    apply P.q.val_injective M
    change P.p.val M (k.toFun (op a • x)) = op P.q.f • (op a • P.p.val M (k.toFun x))
    rw [k.map_smul]
    exact (congrArg (P.p.val M)
      ((P.incl M).map_smul (P.q.elt M _ (P.lift_mem M k hk x)) a)).symm
  map_grading n x hx := k.map_grading n x hx
  map_d := LinearMap.ext fun x ↦ P.q.val_injective M
    (congrArg (P.p.val M) (LinearMap.congr_fun k.map_d x))

theorem lift_incl {W : DifferentialGradedModule.{0, 0, 0} A} (k : W ⟶ P.p.corner M)
    (hk : k ≫ P.proj M = 0) : P.lift M k hk ≫ P.incl M = k :=
  DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)

theorem shortComplex_shortExact : (P.shortComplex M).ShortExact := by
  have hmono : Mono (P.incl M) := ⟨fun g h hgh ↦ DifferentialGradedModule.Hom.ext
    (LinearMap.ext fun x ↦ P.incl_injective M
      (LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun hgh) x))⟩
  have hepi : Epi (P.proj M) := ⟨fun g h hgh ↦ DifferentialGradedModule.Hom.ext
    (LinearMap.ext fun y ↦ by
      obtain ⟨x, rfl⟩ := P.proj_surjective M y
      exact LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun hgh) x)⟩
  have hmono' : Mono (P.shortComplex M).f := hmono
  have hepi' : Epi (P.shortComplex M).g := hepi
  refine ShortComplex.ShortExact.mk (ShortComplex.exact_of_f_is_kernel _ ?_)
  refine KernelFork.IsLimit.ofι _ _ (fun k hk ↦ P.lift M k hk) (fun k hk ↦ P.lift_incl M k hk) ?_
  intro W k hk m hm
  apply DifferentialGradedModule.Hom.ext
  apply LinearMap.ext
  intro x
  apply P.incl_injective M
  exact (LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun hm) x).trans
    (LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (P.lift_incl M k hk)) x).symm

/-- **The corner triangle of a pair**, distinguished in the derived category. -/
def triangle : Pretriangulated.Triangle (derivedCategory' A) :=
  (quasiIsomorphisms' A).Q.mapTriangle.obj (mappingConeTriangle (P.incl M))

theorem triangle_distinguished : P.triangle M ∈ distTriang (derivedCategory' A) :=
  (quasiIsomorphisms' A).Q.map_distinguished _ (mappingConeTriangle_mem_distTriang _)

theorem triangle_obj₁ : (P.triangle M).obj₁ = UpperIdem.dQ (P.q.corner M) := rfl

theorem triangle_obj₂ : (P.triangle M).obj₂ = UpperIdem.dQ (P.p.corner M) := rfl

/-- The third vertex of the corner triangle of a pair is the corner at `r`. -/
def triangleObj₃Iso : (P.triangle M).obj₃ ≅ UpperIdem.dQ (P.r.corner M) :=
  @asIso _ _ _ _ ((quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map
      (coneDescShortComplex (P.shortComplex M))))
    ((isIso_q_map_toHomotopyCategory_map_iff A _).mpr
      (quasiIso_coneDescShortComplex _ (P.shortComplex_shortExact M)))

end CornerPair

end IntegralARC.Kernel
