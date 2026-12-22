module

public import IntegralARC.Kernel.BaseChangeAdj
public import IntegralARC.Kernel.BimoduleFiltration

/-! # Maps out of `U ⊠ e_w W` are maps into the corner at `1 ⊗ e_w`

For DG algebras `A₁` and a finite directed `W` with vertex `w`, a DG map `φ : U ⊠ e_w W → Y`
restricts to `u ↦ φ(u ⊗ e_w)`, a map of `A₁`-modules into the corner `Y (1 ⊗ e_w)`. A homotopy
between two such restrictions extends to a homotopy between the maps. So derived maps out of
`U ⊠ e_w W` vanish when derived maps out of `U` into the corner do. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits DifferentialGradedModule MulOpposite IntegralARC.Lift
open DifferentialGraded DifferentialGradedAlgebra
open scoped TensorProduct

variable {R : Type} [CommRing R] (A₁ : DifferentialGradedAlgebra.{0, 0} R) (W : FiniteDirectedDGA R)
  (w : Fin W.numVertices)

/-- The idempotent `1 ⊗ e_w` of `A₁ ⊗ W`. -/
def cornerW : CornerIdem (tensorProduct A₁ W.toDGA) :=
  ((FiniteDirectedDGA'.directedIdems W).tensorRight A₁).vertexIdem w

theorem cornerW_f : (cornerW A₁ W w).f =
    ((1 : A₁.A) ᵍ⊗ₜ[R] W.idem w : A₁.grading ᵍ⊗[R] W.toDGA.grading) :=
  DirectedIdems.vertexIdem_f _ w

/-- The corner `Y (1 ⊗ e_w)`, as an `A₁`-module. -/
abbrev cornerMod (Y : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ W.toDGA)) :
    DifferentialGradedModule.{0, 0, 0} A₁ :=
  restrictScalars (tensorInclLeft A₁ W.toDGA) ((cornerW A₁ W w).corner Y)

/-- The generator `e_w` of the vertex projective `e_w W`. -/
def eW : (W.vertexProj w).M := ⟨W.idem w, W.idem_self w⟩

theorem eW_mem : eW W w ∈ (W.vertexProj w).grading 0 := W.idem_deg0 w

variable {A₁ W w}

/-- An element of `A₁ ⊗ W` from a pure tensor. -/
abbrev tt (a₁ : A₁.A) (a₂ : W.toDGA.A) : (tensorProduct A₁ W.toDGA).A :=
  GradedTensorProduct.of R A₁.grading W.toDGA.grading (a₁ ⊗ₜ[R] a₂)

/-- A pure tensor of `U ⊠ e_w W`. -/
abbrev ut (U : DifferentialGradedModule.{0, 0, 0} A₁) (u : U.M) (p : (W.vertexProj w).M) :
    (dgExtModule U (W.vertexProj w)).M :=
  u ⊗ₜ[R] p

/-- The action of a pure tensor on a pure tensor of `U ⊠ e_w W`. -/
theorem extP_smul (U : DifferentialGradedModule.{0, 0, 0} A₁) {r q : ℤ} (a₁ : A₁.grading r)
    (a₂ : W.toDGA.A) (u : U.M) (p : (W.vertexProj w).grading q) :
    letI := (dgExtModule U (W.vertexProj w)).rmodule
    op (tt (a₁ : A₁.A) a₂) • ut U u (p : (W.vertexProj w).M) =
      ((r * q).negOnePow : ℤ) • ut U (op (a₁ : A₁.A) • u) (op a₂ • (p : (W.vertexProj w).M)) :=
  dgExtModule_smul_tmul U (W.vertexProj w) a₁ a₂ u p

theorem vp_smul_val (p : (W.vertexProj w).M) (a : W.toDGA.A) :
    (op a • p : (W.vertexProj w).M).1 = p.1 * a := rfl

/-- `u ⊗ p = (u ⊗ e_w) (1 ⊗ p)`. -/
theorem tmul_eq_smul_eW (U : DifferentialGradedModule.{0, 0, 0} A₁) (u : U.M)
    (p : (W.vertexProj w).M) :
    letI := (dgExtModule U (W.vertexProj w)).rmodule
    ut U u p = op (tt (1 : A₁.A) p.1) • ut U u (eW W w) := by
  have h := extP_smul (r := 0) (q := 0) U ⟨1, SetLike.one_mem_graded A₁.grading⟩ p.1 u
    ⟨eW W w, eW_mem W w⟩
  simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, op_one] at h
  rw [h]
  congr 2
  apply Subtype.ext
  rw [vp_smul_val]
  exact p.2.symm

section Fwd

variable (U : DifferentialGradedModule.{0, 0, 0} A₁)
  (Y : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ W.toDGA))

theorem op_vp_eW : (op (W.idem w) • eW W w : (W.vertexProj w).M) = eW W w :=
  Subtype.ext (W.idem_self w)

theorem f_smul_ut (u : U.M) :
    letI := (dgExtModule U (W.vertexProj w)).rmodule
    op (cornerW A₁ W w).f • ut U u (eW W w) = ut U u (eW W w) := by
  rw [cornerW_f]
  have h := extP_smul (r := 0) (q := 0) U ⟨1, SetLike.one_mem_graded A₁.grading⟩ (W.idem w) u
    ⟨eW W w, eW_mem W w⟩
  simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, op_one] at h
  exact h.trans (by rw [op_vp_eW])

theorem tt_smul_ut {r : ℤ} (a : A₁.A) (ha : a ∈ A₁.grading r) (u : U.M) :
    letI := (dgExtModule U (W.vertexProj w)).rmodule
    op (tt a (1 : W.toDGA.A)) • ut U u (eW W w) = ut U (op a • u) (eW W w) := by
  have h := extP_smul (r := r) (q := 0) U ⟨a, ha⟩ (1 : W.toDGA.A) u ⟨eW W w, eW_mem W w⟩
  simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, op_one] at h
  exact h

variable {U Y}

/-- The value `φ(u ⊗ e_w)` lies in the corner. -/
theorem φ_ut_mem (φ : dgExtModule U (W.vertexProj w) ⟶ Y) (u : U.M) :
    op (cornerW A₁ W w).f • φ.toFun (ut U u (eW W w)) = φ.toFun (ut U u (eW W w)) := by
  rw [← φ.map_smul, f_smul_ut]

/-- The underlying linear map of `fwdC`. -/
def fwdCLin (φ : dgExtModule U (W.vertexProj w) ⟶ Y) : U.M →ₗ[R] (cornerMod A₁ W w Y).M :=
    { toFun := fun u ↦ (cornerW A₁ W w).elt Y (φ.toFun (ut U u (eW W w))) (φ_ut_mem φ u)
      map_add' := fun u v ↦ (cornerW A₁ W w).val_injective Y (by
        change φ.toFun (ut U (u + v) (eW W w)) =
          φ.toFun (ut U u (eW W w)) + φ.toFun (ut U v (eW W w))
        rw [← map_add, ut, ut, ut, TensorProduct.add_tmul]
        rfl)
      map_smul' := fun c u ↦ (cornerW A₁ W w).val_injective Y (by
        change φ.toFun (ut U (c • u) (eW W w)) = c • φ.toFun (ut U u (eW W w))
        rw [← map_smul]
        congr 1) }

theorem val_fwdCLin (φ : dgExtModule U (W.vertexProj w) ⟶ Y) (u : U.M) :
    (cornerW A₁ W w).val Y (fwdCLin φ u) = φ.toFun (ut U u (eW W w)) := rfl

/-- The restriction `u ↦ φ(u ⊗ e_w)` of a map out of `U ⊠ e_w W`. -/
def fwdC (φ : dgExtModule U (W.vertexProj w) ⟶ Y) : U ⟶ cornerMod A₁ W w Y where
  toFun := fwdCLin φ
  map_smul u a := by
    apply (cornerW A₁ W w).val_injective Y
    change φ.toFun (ut U (op a • u) (eW W w)) =
      op (cornerW A₁ W w).f • (op ((tensorInclLeft A₁ W.toDGA).toAlgebraHom a) •
        φ.toFun (ut U u (eW W w)))
    induction a using DirectSum.Decomposition.inductionOn A₁.grading with
    | zero => simp [ut]; exact (φ.toFun.map_zero)
    | add a b ha hb =>
      have e : ut U (op (a + b) • u) (eW W w) =
          ut U (op a • u) (eW W w) + ut U (op b • u) (eW W w) := by
        rw [MulOpposite.op_add, add_smul]; exact TensorProduct.add_tmul _ _ _
      rw [e, map_add, map_add, MulOpposite.op_add, add_smul, smul_add]
      exact congrArg₂ (· + ·) ha hb
    | @homogeneous r a =>
      rw [← φ.map_smul, ← φ.map_smul]
      have : (tensorInclLeft A₁ W.toDGA).toAlgebraHom (a : A₁.A) = tt (a : A₁.A) 1 := rfl
      rw [this, tt_smul_ut U a.1 a.2, f_smul_ut]
  map_grading n u hu := by
    change φ.toFun (ut U u (eW W w)) ∈ Y.grading n
    have h := dgExtTmul_mem U (W.vertexProj w) hu (eW_mem W w)
    rw [add_zero] at h
    exact φ.map_grading n _ h
  map_d := by
    refine LinearMap.ext fun u ↦ (cornerW A₁ W w).val_injective Y ?_
    change φ.toFun (ut U (U.d u) (eW W w)) = Y.d (φ.toFun (ut U u (eW W w)))
    have hφ := congrArg (fun g ↦ g (ut U u (eW W w))) φ.map_d
    simp only [LinearMap.comp_apply] at hφ
    rw [← hφ]
    congr 1
    clear hφ
    induction u using DirectSum.Decomposition.inductionOn U.grading with
    | zero =>
      change (U.d 0) ⊗ₜ[R] eW W w = dgExtDifferential U (W.vertexProj w) ((0 : U.M) ⊗ₜ[R] eW W w)
      rw [map_zero, TensorProduct.zero_tmul, map_zero]
    | add a b ha hb =>
      change (U.d (a + b)) ⊗ₜ[R] eW W w =
        dgExtDifferential U (W.vertexProj w) ((a + b) ⊗ₜ[R] eW W w)
      rw [map_add, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add]
      exact congrArg₂ (· + ·) ha hb
    | @homogeneous r u =>
      change _ = dgExtDifferential U (W.vertexProj w) ((u : U.M) ⊗ₜ[R] eW W w)
      rw [dgExtDifferential_tmul]
      have h0 : (W.vertexProj w).d (eW W w) = 0 := Subtype.ext (W.idem_d w)
      rw [h0, TensorProduct.tmul_zero, smul_zero, add_zero]

end Fwd

section Bwd

variable {U : DifferentialGradedModule.{0, 0, 0} A₁}
  {Y : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ W.toDGA)}

theorem tt_one_add (x y : W.toDGA.A) : tt (1 : A₁.A) (x + y) = tt 1 x + tt 1 y := by
  simp only [tt, TensorProduct.tmul_add, map_add]

theorem tt_one_smul (c : R) (x : W.toDGA.A) : tt (1 : A₁.A) (c • x) = c • tt 1 x := by
  simp only [tt, TensorProduct.tmul_smul, map_smul]

theorem op_smul_add' (a b : (tensorProduct A₁ W.toDGA).A) (y : Y.M) :
    op (a + b) • y = op a • y + op b • y := by
  rw [MulOpposite.op_add, add_smul]

theorem op_smul_csmul (c : R) (a : (tensorProduct A₁ W.toDGA).A) (y : Y.M) :
    op (c • a) • y = c • (op a • y) := by
  rw [MulOpposite.op_smul, smul_assoc]

/-- The bilinear map `(u, p) ↦ g(u) (1 ⊗ p)`. -/
def cbwdBil (G : U.M →ₗ[R] (cornerMod A₁ W w Y).M) : U.M →ₗ[R] (W.vertexProj w).M →ₗ[R] Y.M :=
  LinearMap.mk₂ R (fun u p ↦ op (tt (1 : A₁.A) p.1) • (cornerW A₁ W w).val Y (G u))
    (fun u v p ↦ by rw [map_add, (cornerW A₁ W w).val_add, smul_add])
    (fun c u p ↦ by
      rw [map_smul]
      exact smul_comm _ c _)
    (fun u p q ↦ by
      change op (tt (1 : A₁.A) (p.1 + q.1)) • _ = _
      rw [tt_one_add, op_smul_add'])
    (fun c u p ↦ by
      change op (tt (1 : A₁.A) (c • p.1)) • _ = _
      rw [tt_one_smul, op_smul_csmul])

/-- The underlying linear map of `bwdC`. -/
def cbwdLin (G : U.M →ₗ[R] (cornerMod A₁ W w Y).M) : U.M ⊗[R] (W.vertexProj w).M →ₗ[R] Y.M :=
  TensorProduct.lift (cbwdBil G)

theorem cbwdLin_tmul (G : U.M →ₗ[R] (cornerMod A₁ W w Y).M) (u : U.M) (p : (W.vertexProj w).M) :
    cbwdLin G (u ⊗ₜ[R] p) = op (tt (1 : A₁.A) p.1) • (cornerW A₁ W w).val Y (G u) :=
  TensorProduct.lift.tmul _ _

theorem val_g_smul (G : U.M →ₗ[R] (cornerMod A₁ W w Y).M)
    (hG : ∀ (u : U.M) (a : A₁.A), G (op a • u) = op a • G u) (a : A₁.A) (u : U.M) :
    (cornerW A₁ W w).val Y (G (op a • u)) =
      op (cornerW A₁ W w).f • (op (tt a (1 : W.toDGA.A)) • (cornerW A₁ W w).val Y (G u)) := by
  rw [hG]
  rfl

theorem cbwd_act (G : U.M →ₗ[R] (cornerMod A₁ W w Y).M)
    (hG : ∀ (u : U.M) (a : A₁.A), G (op a • u) = op a • G u)
    {r q : ℤ} (a₁ : A₁.grading r) (a₂ : W.toDGA.A)
    (u : U.M) (p : (W.vertexProj w).grading q) :
    letI := (dgExtModule U (W.vertexProj w)).rmodule
    cbwdLin G (op (tt (a₁ : A₁.A) a₂) • ut U u (p : (W.vertexProj w).M)) =
      op (tt (a₁ : A₁.A) a₂) • cbwdLin G (ut U u p) := by
  rw [extP_smul]
  change cbwdLin G (((r * q).negOnePow : ℤ) •
      ((op (a₁ : A₁.A) • u) ⊗ₜ[R] (op a₂ • (p : (W.vertexProj w).M)))) =
    op (tt (a₁ : A₁.A) a₂) • cbwdLin G (u ⊗ₜ[R] (p : (W.vertexProj w).M))
  rw [map_zsmul, cbwdLin_tmul, cbwdLin_tmul, val_g_smul G hG, cornerW_f, smul_smul,
    smul_smul, smul_smul, ← op_mul, ← op_mul, ← op_mul]
  have hp : (p : (W.vertexProj w).M).1 ∈ W.toDGA.grading q := p.2
  have h1 : (((1 : A₁.A) ᵍ⊗ₜ[R] W.idem w : A₁.grading ᵍ⊗[R] W.toDGA.grading) *
      ((1 : A₁.A) ᵍ⊗ₜ[R] (op a₂ • (p : (W.vertexProj w).M)).1 :
        A₁.grading ᵍ⊗[R] W.toDGA.grading)) = tt 1 ((p : (W.vertexProj w).M).1 * a₂) := by
    rw [tmul_mul_tmul_of_right _ _ _ _ (W.idem_deg0 w), one_mul,
      vp_smul_val, ← mul_assoc, (p : (W.vertexProj w).M).2]
  have h2 : tt (a₁ : A₁.A) (1 : W.toDGA.A) * tt (1 : A₁.A) ((p : (W.vertexProj w).M).1 * a₂) =
      tt (a₁ : A₁.A) ((p : (W.vertexProj w).M).1 * a₂) := by
    rw [tt, tt, ← GradedTensorProduct.tmul, ← GradedTensorProduct.tmul,
      tmul_mul_tmul_of_right _ _ _ _ (SetLike.one_mem_graded W.toDGA.grading), mul_one, one_mul]
  have h3 : tt (1 : A₁.A) (p : (W.vertexProj w).M).1 * tt (a₁ : A₁.A) a₂ =
      ((r * q).negOnePow : ℤ) • tt (a₁ : A₁.A) ((p : (W.vertexProj w).M).1 * a₂) := by
    rw [tt, tt, ← GradedTensorProduct.tmul, ← GradedTensorProduct.tmul]
    have := GradedTensorProduct.tmul_coe_mul_coe_tmul A₁.grading W.toDGA.grading (1 : A₁.A)
      ⟨_, hp⟩ a₁ a₂
    rw [this, one_mul, Int.negOnePow_def, mul_comm q r, Units.smul_def]
  rw [h1, h2, h3, MulOpposite.op_smul, smul_assoc]

theorem cbwd_act_all (G : U.M →ₗ[R] (cornerMod A₁ W w Y).M)
    (hG : ∀ (u : U.M) (a : A₁.A), G (op a • u) = op a • G u)
    (a : (tensorProduct A₁ W.toDGA).A)
    (x : U.M ⊗[R] (W.vertexProj w).M) :
    cbwdLin G (dgExtAct U (W.vertexProj w) a x) = op a • cbwdLin G x := by
  induction a using dgaTensor_induction A₁ W.toDGA with
  | hzero => rw [map_zero, LinearMap.zero_apply, map_zero, MulOpposite.op_zero, zero_smul]
  | hadd a b ha hb =>
    rw [map_add, LinearMap.add_apply, map_add, ha, hb, MulOpposite.op_add, add_smul]
  | htmul r s a₁ a₂ =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
    | tmul u p =>
      induction p using DirectSum.Decomposition.inductionOn (W.vertexProj w).grading with
      | zero =>
        rw [TensorProduct.tmul_zero, map_zero, map_zero, smul_zero]
      | add p p' hp hp' =>
        rw [TensorProduct.tmul_add, map_add, map_add, hp, hp', map_add, smul_add]
      | @homogeneous q p => exact cbwd_act G hG a₁ a₂.1 u p

/-- The extension `u ⊗ p ↦ g(u) (1 ⊗ p)` of a map into the corner. -/
def bwdC (g : U ⟶ cornerMod A₁ W w Y) : dgExtModule U (W.vertexProj w) ⟶ Y where
  toFun := cbwdLin g.toFun
  map_smul x a := cbwd_act_all g.toFun g.map_smul a x
  map_grading n z hz := by
    refine Submodule.span_induction (p := fun x _ ↦ cbwdLin g.toFun x ∈ Y.grading n)
      ?_ (by simp only [map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact (Y.grading n).add_mem hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact (Y.grading n).smul_mem c hu) hz
    rintro _ ⟨a, b, u, p, hu, hp, hab, rfl⟩
    rw [← hab]
    change cbwdLin g.toFun (ut U u p) ∈ _
    rw [cbwdLin_tmul]
    have ht : tt (1 : A₁.A) p.1 ∈ (tensorProduct A₁ W.toDGA).grading b := by
      simpa using tmul_mem_grading A₁ W.toDGA 0 b 1 p.1 (SetLike.one_mem_graded A₁.grading) hp
    exact Y.smul_mem a b _ _ (g.map_grading a u hu) ht
  map_d := by
    refine TensorProduct.ext' fun u p ↦ ?_
    change cbwdLin g.toFun (dgExtDifferential U (W.vertexProj w) (u ⊗ₜ[R] p)) =
      Y.d (cbwdLin g.toFun (ut U u p))
    induction u using DirectSum.Decomposition.inductionOn U.grading with
    | zero =>
      rw [TensorProduct.zero_tmul, map_zero, map_zero]
      change (0 : Y.M) = Y.d (cbwdLin g.toFun ((0 : U.M) ⊗ₜ[R] p))
      rw [TensorProduct.zero_tmul, map_zero, map_zero]
    | add u v hu hv =>
      rw [TensorProduct.add_tmul, map_add, map_add, hu, hv]
      change _ = Y.d (cbwdLin g.toFun ((u + v) ⊗ₜ[R] p))
      rw [TensorProduct.add_tmul, map_add, map_add]
    | @homogeneous a u =>
      rw [dgExtDifferential_tmul, map_add, map_zsmul]
      change cbwdLin g.toFun (ut U (U.d u) p) + ((a.negOnePow : ℤ)) • cbwdLin g.toFun (ut U u ((W.vertexProj w).d p)) = _
      rw [cbwdLin_tmul, cbwdLin_tmul, cbwdLin_tmul]
      have hgu : (cornerW A₁ W w).val Y (g.toFun u.1) ∈ Y.grading a := g.map_grading a u.1 u.2
      have hd : (cornerW A₁ W w).val Y (g.toFun (U.d u.1)) = Y.d ((cornerW A₁ W w).val Y (g.toFun u.1)) := by
        have := LinearMap.congr_fun g.map_d u.1
        exact congrArg ((cornerW A₁ W w).val Y) this
      induction p using DirectSum.Decomposition.inductionOn (W.vertexProj w).grading with
      | zero =>
        have e0 : ((0 : (W.vertexProj w).M)).1 = 0 := rfl
        have e1 : ((W.vertexProj w).d 0).1 = 0 := by rw [map_zero]; rfl
        rw [e0, e1, tt, TensorProduct.tmul_zero, map_zero, MulOpposite.op_zero, zero_smul,
          zero_smul, smul_zero, add_zero, map_zero]
      | add p p' hp hp' =>
        have e1 : ((p + p' : (W.vertexProj w).M)).1 = p.1 + p'.1 := rfl
        have e2 : ((W.vertexProj w).d (p + p')).1 =
            ((W.vertexProj w).d p).1 + ((W.vertexProj w).d p').1 := by rw [map_add]; rfl
        rw [e1, e2, tt_one_add, tt_one_add, op_smul_add', op_smul_add', op_smul_add', map_add,
          smul_add, ← hp, ← hp']
        abel
      | @homogeneous b p =>
        have ht : tt (1 : A₁.A) p.1.1 ∈ (tensorProduct A₁ W.toDGA).grading b := by
          simpa using tmul_mem_grading A₁ W.toDGA 0 b 1 p.1.1 (SetLike.one_mem_graded A₁.grading) p.2
        have hdt : tt (1 : A₁.A) ((W.vertexProj w).d p.1).1 =
            (tensorProduct A₁ W.toDGA).d (tt 1 p.1.1) := includeRight_map_d A₁ W.toDGA p.1.1
        rw [Y.leibniz a b _ _ hgu ht, hd, hdt]

theorem leibniz_any {n : ℤ} (y : Y.M) (hy : y ∈ Y.grading n) (t : (tensorProduct A₁ W.toDGA).A) :
    Y.d (op t • y) = op t • Y.d y + (n.negOnePow : ℤ) • (op ((tensorProduct A₁ W.toDGA).d t) • y) := by
  induction t using DirectSum.Decomposition.inductionOn (tensorProduct A₁ W.toDGA).grading with
  | zero => simp
  | add a b ha hb =>
    rw [MulOpposite.op_add, add_smul, map_add, ha, hb, map_add, MulOpposite.op_add, add_smul,
      add_smul, smul_add]
    abel
  | @homogeneous m t => exact Y.leibniz n m y t hy t.2

theorem tt_d (p : (W.vertexProj w).M) :
    tt (1 : A₁.A) ((W.vertexProj w).d p).1 = (tensorProduct A₁ W.toDGA).d (tt 1 p.1) :=
  includeRight_map_d A₁ W.toDGA p.1

theorem fwdC_bwdC (g : U ⟶ cornerMod A₁ W w Y) : fwdC (bwdC g) = g := by
  refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun u ↦ ?_)
  apply (cornerW A₁ W w).val_injective Y
  change cbwdLin g.toFun (u ⊗ₜ[R] eW W w) = _
  rw [cbwdLin_tmul]
  have h := (cornerW A₁ W w).val_mem Y (g.toFun u)
  rw [cornerW_f] at h
  exact h

theorem bwdC_fwdC (φ : dgExtModule U (W.vertexProj w) ⟶ Y) : bwdC (fwdC φ) = φ := by
  refine DifferentialGradedModule.Hom.ext (TensorProduct.ext' fun u p ↦ ?_)
  change cbwdLin (fwdC φ).toFun (u ⊗ₜ[R] p) = φ.toFun (ut U u p)
  rw [cbwdLin_tmul, tmul_eq_smul_eW, φ.map_smul]
  rfl

theorem bwdC_htpy_tmul {g g' : U ⟶ cornerMod A₁ W w Y} (H : Homotopy g g') (u : U.M)
    (p : (W.vertexProj w).M) :
    cbwdLin g.toFun (u ⊗ₜ[R] p) - cbwdLin g'.toFun (u ⊗ₜ[R] p) =
      Y.d (cbwdLin (H.toLinearMap.restrictScalars R) (u ⊗ₜ[R] p)) +
        cbwdLin (H.toLinearMap.restrictScalars R) (dgExtDifferential U (W.vertexProj w) (u ⊗ₜ[R] p)) := by
    induction u using DirectSum.Decomposition.inductionOn U.grading with
    | zero => simp only [TensorProduct.zero_tmul, map_zero, sub_zero, add_zero]
    | add u v hu hv =>
      simp only [TensorProduct.add_tmul, map_add] at hu hv ⊢
      rw [add_sub_add_comm, hu, hv]
      abel
    | @homogeneous a u =>
      rw [dgExtDifferential_tmul, map_add, map_zsmul, cbwdLin_tmul, cbwdLin_tmul, cbwdLin_tmul,
        cbwdLin_tmul, cbwdLin_tmul, ← smul_sub]
      have hHu : (cornerW A₁ W w).val Y (H.toLinearMap u.1) ∈ Y.grading (a - 1) :=
        H.map_grading a u.1 u.2
      have he : (cornerW A₁ W w).val Y (g.toFun u.1) - (cornerW A₁ W w).val Y (g'.toFun u.1) =
          Y.d ((cornerW A₁ W w).val Y (H.toLinearMap u.1)) +
            (cornerW A₁ W w).val Y (H.toLinearMap (U.d u.1)) := by
        exact congrArg ((cornerW A₁ W w).val Y) (H.homotopy_eq u.1)
      change op (tt (1 : A₁.A) p.1) • ((cornerW A₁ W w).val Y (g.toFun u.1) -
          (cornerW A₁ W w).val Y (g'.toFun u.1)) = _
      rw [he, smul_add]
      change _ = Y.d (op (tt (1 : A₁.A) p.1) • (cornerW A₁ W w).val Y (H.toLinearMap u.1)) +
        (op (tt (1 : A₁.A) p.1) • (cornerW A₁ W w).val Y (H.toLinearMap (U.d u.1)) +
          (a.negOnePow : ℤ) • op (tt (1 : A₁.A) ((W.vertexProj w).d p).1) •
            (cornerW A₁ W w).val Y (H.toLinearMap u.1))
      rw [leibniz_any _ hHu, tt_d, Int.negOnePow_sub, Int.negOnePow_one]
      simp only [Units.val_neg, mul_neg, mul_one, neg_smul]
      abel

/-- A homotopy of maps into the corner extends to a homotopy of the extended maps. -/
def bwdCHomotopy {g g' : U ⟶ cornerMod A₁ W w Y} (H : Homotopy g g') :
    Homotopy (bwdC g) (bwdC g') where
  toLinearMap :=
    { toFun := cbwdLin (H.toLinearMap.restrictScalars R)
      map_add' := map_add _
      map_smul' := fun a x ↦ cbwd_act_all (H.toLinearMap.restrictScalars R)
        (fun u b ↦ H.toLinearMap.map_smul (op b) u) a.unop x }
  map_grading n z hz := by
    refine Submodule.span_induction
      (p := fun x _ ↦ cbwdLin (H.toLinearMap.restrictScalars R) x ∈ Y.grading (n - 1))
      ?_ (by simp only [map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact (Y.grading _).add_mem hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact (Y.grading _).smul_mem c hu) hz
    rintro _ ⟨a, b, u, p, hu, hp, hab, rfl⟩
    rw [cbwdLin_tmul, ← hab, show a + b - 1 = (a - 1) + b by ring]
    have ht : tt (1 : A₁.A) p.1 ∈ (tensorProduct A₁ W.toDGA).grading b := by
      simpa using tmul_mem_grading A₁ W.toDGA 0 b 1 p.1 (SetLike.one_mem_graded A₁.grading) hp
    exact Y.smul_mem (a - 1) b _ _ (H.map_grading a u hu) ht
  homotopy_eq z := by
    let L := cbwdLin (H.toLinearMap.restrictScalars R)
    have hΦ : ((cbwdLin g.toFun - cbwdLin g'.toFun - Y.d ∘ₗ L -
        L ∘ₗ dgExtDifferential U (W.vertexProj w)) : U.M ⊗[R] (W.vertexProj w).M →ₗ[R] Y.M) =
        0 := by
      refine TensorProduct.ext' fun u p ↦ ?_
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply]
      rw [sub_sub, sub_eq_zero]
      exact bwdC_htpy_tmul H u p
    have h2 : ∀ x : U.M ⊗[R] (W.vertexProj w).M, cbwdLin g.toFun x - cbwdLin g'.toFun x =
        Y.d (L x) + L (dgExtDifferential U (W.vertexProj w) x) := fun x ↦ by
      have := LinearMap.congr_fun hΦ x
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply] at this
      rw [sub_sub, sub_eq_zero] at this
      exact this
    exact h2 z

end Bwd

variable (A₁ W w)

/-- The corner of a shift is the shift of the corner. -/
def cornerShiftHom (Y : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ W.toDGA)) (m : ℤ) :
    cornerMod A₁ W w (DifferentialGradedModule.shift Y m) ⟶
      DifferentialGradedModule.shift (cornerMod A₁ W w Y) m where
  toFun :=
    { toFun := fun x ↦ (cornerW A₁ W w).elt Y ((cornerW A₁ W w).val _ x)
        ((cornerW A₁ W w).val_mem _ x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_smul _ _ := rfl
  map_grading _ _ hx := hx
  map_d := LinearMap.ext fun _ ↦ rfl

def cornerShiftInv (Y : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ W.toDGA)) (m : ℤ) :
    DifferentialGradedModule.shift (cornerMod A₁ W w Y) m ⟶
      cornerMod A₁ W w (DifferentialGradedModule.shift Y m) where
  toFun :=
    { toFun := fun x ↦ (cornerW A₁ W w).elt (DifferentialGradedModule.shift Y m)
        ((cornerW A₁ W w).val Y x) ((cornerW A₁ W w).val_mem Y x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_smul _ _ := rfl
  map_grading _ _ hx := hx
  map_d := LinearMap.ext fun _ ↦ rfl

def cornerShiftIso (Y : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ W.toDGA)) (m : ℤ) :
    cornerMod A₁ W w (DifferentialGradedModule.shift Y m) ≅
      DifferentialGradedModule.shift (cornerMod A₁ W w Y) m where
  hom := cornerShiftHom A₁ W w Y m
  inv := cornerShiftInv A₁ W w Y m
  hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)
  inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

/-- **Derived maps out of `U ⊠ e_w W` vanish when derived maps from `U` into the corner do.** -/
theorem subsingleton_extP_of_corner (B : FiniteDirectedDGA R) {U : DifferentialGradedModule.{0, 0, 0} B.toDGA}
    (hU : B.HasFiniteVertexCell U)
    (Y : DifferentialGradedModule.{0, 0, 0} (tensorProduct B.toDGA W.toDGA))
    (hs : Subsingleton ((toDerivedCategory' B.toDGA).obj U ⟶
      (toDerivedCategory' B.toDGA).obj (cornerMod B.toDGA W w Y))) :
    Subsingleton ((toDerivedCategory' (tensorProduct B.toDGA W.toDGA)).obj
        (dgExtModule U (W.vertexProj w)) ⟶ (toDerivedCategory' (tensorProduct B.toDGA W.toDGA)).obj Y) := by
  have hP : (acyclic' (tensorProduct B.toDGA W.toDGA)).leftOrthogonal
      ((toHomotopyCategory (tensorProduct B.toDGA W.toDGA)).obj (dgExtModule U (W.vertexProj w))) :=
    (hasFiniteVertexCell_dgExtModule B W hU
      (FiniteDirectedDGA.HasFiniteVertexCell.vertexProj w)).leftOrthogonal_acyclic
  refine ⟨fun f f' ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := exists_map_eq hP f
  obtain ⟨φ', rfl⟩ := exists_map_eq hP f'
  obtain ⟨H⟩ := homotopic_of_map_eq hU.leftOrthogonal_acyclic
    (hs.elim ((toDerivedCategory' B.toDGA).map (fwdC φ)) ((toDerivedCategory' B.toDGA).map (fwdC φ')))
  have := bwdCHomotopy H
  rw [bwdC_fwdC, bwdC_fwdC] at this
  exact map_eq_of_homotopic ⟨this⟩

/-- The shifted form. -/
theorem subsingleton_extP_of_corner_shift (B : FiniteDirectedDGA R)
    {U : DifferentialGradedModule.{0, 0, 0} B.toDGA} (hU : B.HasFiniteVertexCell U)
    (Y : DifferentialGradedModule.{0, 0, 0} (tensorProduct B.toDGA W.toDGA)) (m : ℤ)
    (hs : Subsingleton ((toDerivedCategory' B.toDGA).obj U ⟶
      ((toDerivedCategory' B.toDGA).obj (cornerMod B.toDGA W w Y))⟦m⟧)) :
    Subsingleton ((toDerivedCategory' (tensorProduct B.toDGA W.toDGA)).obj
        (dgExtModule U (W.vertexProj w)) ⟶
      ((toDerivedCategory' (tensorProduct B.toDGA W.toDGA)).obj Y)⟦m⟧) := by
  have e1 : ((toDerivedCategory' (tensorProduct B.toDGA W.toDGA)).obj Y)⟦m⟧ ≅
      (toDerivedCategory' (tensorProduct B.toDGA W.toDGA)).obj (DifferentialGradedModule.shift Y m) :=
    (qShiftIso _ m).symm
  have e2 : ((toDerivedCategory' B.toDGA).obj (cornerMod B.toDGA W w Y))⟦m⟧ ≅
      (toDerivedCategory' B.toDGA).obj (cornerMod B.toDGA W w (DifferentialGradedModule.shift Y m)) :=
    (qShiftIso _ m).symm ≪≫ (toDerivedCategory' B.toDGA).mapIso (cornerShiftIso B.toDGA W w Y m).symm
  rw [(Iso.homCongr (Iso.refl _) e1).subsingleton_congr]
  rw [(Iso.homCongr (Iso.refl _) e2).subsingleton_congr] at hs
  exact subsingleton_extP_of_corner W w B hU _ hs

end IntegralARC.Kernel
