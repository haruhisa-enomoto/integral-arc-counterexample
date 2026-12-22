module

public import IntegralARC.Lift.OrderedQuiver

/-! # The graded opposite of a path DG algebra

For a quiver DG presentation `D`, the graded opposite of `D.algebra` (multiplication reversed with
the Koszul sign) is the multiplicative opposite of the path algebra, after rescaling each path by
the Koszul sign `ε(a₁ ⋯ aₘ) = (-1)^(∑_{i<j} |aᵢ||aⱼ|)` (`koszulOp`, `koszulOp_mul`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift MulOpposite

variable {R : Type} [CommRing R] {n : ℕ} [Quiver.{0} (Fin n)]

/-- The Koszul sign of a path. -/
def koszulSign (deg : ∀ {i j : Fin n}, (i ⟶ j) → ℤ) : ∀ {a b : Fin n}, Quiver.Path a b → ℤˣ
  | _, _, .nil => 1
  | _, _, .cons p e => koszulSign deg p * (p.addWeight deg * deg e).negOnePow

theorem koszulSign_comp (deg : ∀ {i j : Fin n}, (i ⟶ j) → ℤ) {a b c : Fin n}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    koszulSign deg (p.comp q) =
      koszulSign deg p * koszulSign deg q * (p.addWeight deg * q.addWeight deg).negOnePow := by
  induction q with
  | nil => simp [koszulSign]
  | cons q e ih =>
    simp only [Quiver.Path.comp_cons, koszulSign, ih, Quiver.Path.addWeight_comp,
      Quiver.Path.addWeight_cons, add_mul, mul_add, Int.negOnePow_add]
    ac_rfl

theorem koszulSign_mul_self (deg : ∀ {i j : Fin n}, (i ⟶ j) → ℤ) {a b : Fin n}
    (p : Quiver.Path a b) : koszulSign deg p * koszulSign deg p = 1 :=
  Int.units_mul_self _

variable (D : QuiverDGData R (n := n))

/-- The graded opposite of the path DG algebra. -/
abbrev pathOp : DifferentialGradedAlgebra.Opposite R D.algebra :=
  DifferentialGradedAlgebra.opposite R D.algebra

/-- Rescaling each path by its Koszul sign. -/
def koszulRescale : pathAlgebra R (Fin n) →ₗ[R] pathAlgebra R (Fin n) :=
  liftLinear R fun x ↦ ((koszulSign D.degree x.2.2 : ℤ) : R) • ofPath x

theorem koszulRescale_ofPath (x : Quiver.TotalPath (Fin n)) :
    koszulRescale D (ofPath x) = ((koszulSign D.degree x.2.2 : ℤ) : R) • ofPath x :=
  liftLinear_ofPath R _ x

theorem koszulRescale_koszulRescale (f : pathAlgebra R (Fin n)) :
    koszulRescale D (koszulRescale D f) = f := by
  induction f using induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single x c =>
    rw [single_eq_smul_ofPath, map_smul, map_smul, koszulRescale_ofPath, map_smul,
      koszulRescale_ofPath, smul_smul, smul_smul, mul_assoc, ← Int.cast_mul, ← Units.val_mul,
      koszulSign_mul_self, Units.val_one, Int.cast_one, mul_one]

/-- The Koszul identification of the multiplicative opposite with the graded opposite. -/
def koszulOp (u : (pathAlgebra R (Fin n))ᵐᵒᵖ) : (pathOp D).toDifferentialGradedAlgebra.A :=
  (pathOp D).equiv.symm (koszulRescale D (unop u))

theorem koszulOp_mem (x : Quiver.TotalPath (Fin n)) (c : R) :
    koszulOp D (op (c • ofPath x)) ∈
      (pathOp D).toDifferentialGradedAlgebra.grading (x.2.2.addWeight D.degree) := by
  rw [DifferentialGradedAlgebra.Opposite.mem_grading_iff]
  simp only [koszulOp, unop_op, LinearEquiv.apply_symm_apply, map_smul, koszulRescale_ofPath]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (ofPath_mem_gradeBy D.degree x))

theorem koszulOp_add (u v : (pathAlgebra R (Fin n))ᵐᵒᵖ) :
    koszulOp D (u + v) = koszulOp D u + koszulOp D v := by
  simp only [koszulOp, unop_add, map_add]

theorem koszulOp_zero : koszulOp D 0 = 0 := by
  simp only [koszulOp, unop_zero, map_zero]

theorem koszulOp_ofPath_mul (x y : Quiver.TotalPath (Fin n)) (c d : R) :
    koszulOp D (op (c • ofPath x) * op (d • ofPath y)) =
      koszulOp D (op (c • ofPath x)) * koszulOp D (op (d • ofPath y)) := by
  apply (pathOp D).equiv.injective
  rw [(pathOp D).map_mul_of_mem _ _ _ _ (koszulOp_mem D x c) (koszulOp_mem D y d)]
  simp only [koszulOp, unop_mul, unop_op, LinearEquiv.apply_symm_apply, map_smul,
    koszulRescale_ofPath, mul_smul_comm, smul_mul_assoc]
  obtain ⟨c0, a, q⟩ := x
  obtain ⟨a', b, p⟩ := y
  by_cases h : a' = a
  · subst h
    rw [ofPath_mul_ofPath_of_comp, koszulRescale_ofPath, koszulSign_comp]
    simp only [Units.val_mul, Int.cast_mul, Units.smul_def, ← Int.cast_smul_eq_zsmul R,
      smul_smul]
    congr 1
    ring
  · rw [ofPath_mul_ofPath_of_not_composable (Ne.symm h)]
    simp only [map_zero, smul_zero]

theorem koszulOp_mul (f g : pathAlgebra R (Fin n)) :
    koszulOp D (op f * op g) = koszulOp D (op f) * koszulOp D (op g) := by
  induction f using induction_linear with
  | zero => simp only [op_zero, zero_mul, koszulOp_zero]
  | add f f' hf hf' => rw [op_add, add_mul, koszulOp_add, koszulOp_add, hf, hf', add_mul]
  | single x c =>
    induction g using induction_linear with
    | zero => simp only [op_zero, mul_zero, koszulOp_zero]
    | add g g' hg hg' => rw [op_add, mul_add, koszulOp_add, koszulOp_add, hg, hg', mul_add]
    | single y d =>
      rw [single_eq_smul_ofPath, single_eq_smul_ofPath]
      exact koszulOp_ofPath_mul D x y c d

end IntegralARC.Kernel
