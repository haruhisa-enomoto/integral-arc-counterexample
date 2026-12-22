module

public import IntegralARC.Lift.OrderedQuiver
public import StacksFrontier.Algebra.DifferentialGraded.Module.Restriction

/-! # Modules over a free path DG algebra from actions of the arrows

A right DG module over the path DG algebra of a quiver presentation is a complex with an action of
the path algebra whose arrows act with their degrees and satisfy the Leibniz rule against their
boundaries. Given an algebra map `ρ` from the path algebra to the opposite endomorphism algebra of
the underlying complex of a DG module `Y`, with these two conditions on the vertices and arrows, we
build the DG module `extendModule` on the same complex. Restricting along a DG map that `ρ`
extends gives back `Y`.

This is the strict extension used to show that modules on which the inverted maps act invertibly
come from modules over the algebra with inverse blocks.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift DifferentialGradedModule MulOpposite

variable {R : Type} [CommRing R] {n : ℕ} [Quiver.{0} (Fin n)]
  {A : DifferentialGradedAlgebra.{0, 0} R} {Y : DifferentialGradedModule.{0, 0, 0} A}

local notation "P" => pathAlgebra R (Fin n)
local notation "e" => vertexIdempotent R
local notation "E" => Module.End R Y.M

/-- The ring map from the opposite path algebra to the endomorphisms of `Y`. -/
def actHom (ρ : P →ₐ[R] Eᵐᵒᵖ) : Pᵐᵒᵖ →+* E :=
  (RingEquiv.opOp E).symm.toRingHom.comp (RingHom.op ρ.toRingHom)

section General

variable {S : Type} [Ring S] [Algebra R S]

/-- The action of an element of an algebra on `Y` through `ρ`. -/
abbrev act (ρ : S →ₐ[R] Eᵐᵒᵖ) (a : S) (y : Y.M) : Y.M := (ρ a).unop y

theorem act_mul (ρ : S →ₐ[R] Eᵐᵒᵖ) (a b : S) (y : Y.M) :
    act ρ (a * b) y = act ρ b (act ρ a y) := by
  simp only [act, map_mul, unop_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]

theorem act_add (ρ : S →ₐ[R] Eᵐᵒᵖ) (a b : S) (y : Y.M) :
    act ρ (a + b) y = act ρ a y + act ρ b y := by
  simp only [act, map_add, unop_add, LinearMap.add_apply]

theorem act_smul (ρ : S →ₐ[R] Eᵐᵒᵖ) (r : R) (a : S) (y : Y.M) :
    act ρ (r • a) y = r • act ρ a y := by
  simp only [act, map_smul, unop_smul, LinearMap.smul_apply]

theorem act_zsmul (ρ : S →ₐ[R] Eᵐᵒᵖ) (z : ℤ) (a : S) (y : Y.M) :
    act ρ (z • a) y = z • act ρ a y := by
  simp only [act, map_zsmul]
  rfl

theorem act_unitsSMul (ρ : S →ₐ[R] Eᵐᵒᵖ) (z : ℤˣ) (a : S) (y : Y.M) :
    act ρ (z • a) y = (z : ℤ) • act ρ a y := by
  rw [Units.smul_def, act_zsmul]

theorem act_zero (ρ : S →ₐ[R] Eᵐᵒᵖ) (y : Y.M) : act ρ 0 y = 0 := by
  simp only [act, map_zero, unop_zero, LinearMap.zero_apply]

theorem act_sub {S : Type} [Ring S] [Algebra R S] (ρ : S →ₐ[R] Eᵐᵒᵖ) (a b : S) (y : Y.M) :
    act ρ (a - b) y = act ρ a y - act ρ b y := by
  simp only [act, map_sub, unop_sub, LinearMap.sub_apply]

theorem act_sum {κ : Type} (ρ : S →ₐ[R] Eᵐᵒᵖ) (s : Finset κ) (f : κ → S) (y : Y.M) :
    act ρ (∑ i ∈ s, f i) y = ∑ i ∈ s, act ρ (f i) y := by
  simp only [act, map_sum, Finset.unop_sum, LinearMap.coe_sum, Finset.sum_apply]

end General

/-- The conditions on the vertices and arrows for an action to give a DG module. -/
structure IsArrowAction (D : QuiverDGData R (n := n)) (ρ : P →ₐ[R] Eᵐᵒᵖ) : Prop where
  v_mem : ∀ (v : Fin n) (m : ℤ) (y : Y.M), y ∈ Y.grading m → act ρ (e v) y ∈ Y.grading m
  v_d : ∀ (v : Fin n) (y : Y.M), Y.d (act ρ (e v) y) = act ρ (e v) (Y.d y)
  a_mem : ∀ {i j : Fin n} (a : i ⟶ j) (m : ℤ) (y : Y.M), y ∈ Y.grading m →
    act ρ (ofArrow a) y ∈ Y.grading (m + D.degree a)
  a_d : ∀ {i j : Fin n} (a : i ⟶ j) (m : ℤ) (y : Y.M), y ∈ Y.grading m →
    Y.d (act ρ (ofArrow a) y) =
      act ρ (ofArrow a) (Y.d y) + (m.negOnePow : ℤ) • act ρ (D.boundary a) y


theorem act_ofPath_mem {D : QuiverDGData R (n := n)} {ρ : P →ₐ[R] (Module.End R Y.M)ᵐᵒᵖ}
    (h : IsArrowAction D ρ) {i j : Fin n} (p : Quiver.Path i j) (m : ℤ) (y : Y.M)
    (hy : y ∈ Y.grading m) :
    act ρ (ofPath ⟨i, j, p⟩) y ∈ Y.grading (m + p.addWeight D.degree) := by
  induction p generalizing m y with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath, Quiver.Path.addWeight_nil, add_zero]
    exact h.v_mem i m y hy
  | cons q a ih =>
    rw [← ofArrow_mul_ofPath, act_mul, Quiver.Path.addWeight_cons]
    refine Y.mem_grading_congr ?_ (ih _ _ (h.a_mem a m y hy))
    ring

theorem act_mem {D : QuiverDGData R (n := n)} {ρ : P →ₐ[R] (Module.End R Y.M)ᵐᵒᵖ}
    (h : IsArrowAction D ρ) {m w : ℤ} {a : P} (ha : a ∈ gradeBy R D.degree w) {y : Y.M}
    (hy : y ∈ Y.grading m) : act ρ a y ∈ Y.grading (m + w) := by
  rw [gradeBy_eq_span_range] at ha
  induction ha using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨⟨i, j, p⟩, hp⟩, rfl⟩ := hu
    change p.addWeight D.degree = w at hp
    subst hp
    exact act_ofPath_mem h p m y hy
  | zero => rw [act_zero]; exact Submodule.zero_mem _
  | add u w _ _ hu hw => rw [act_add]; exact Submodule.add_mem _ hu hw
  | smul r u _ hu => rw [act_smul]; exact Submodule.smul_mem _ r hu

theorem act_ofPath_d {D : QuiverDGData R (n := n)} {ρ : P →ₐ[R] (Module.End R Y.M)ᵐᵒᵖ}
    (h : IsArrowAction D ρ) {i j : Fin n} (p : Quiver.Path i j) (m : ℤ) (y : Y.M)
    (hy : y ∈ Y.grading m) :
    Y.d (act ρ (ofPath ⟨i, j, p⟩) y) = act ρ (ofPath ⟨i, j, p⟩) (Y.d y) +
      (m.negOnePow : ℤ) • act ρ (liftDerivation R D.degree D.boundary (ofPath ⟨i, j, p⟩ : P)) y := by
  induction p generalizing m y with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath, liftDerivation_vertexIdempotent, act_zero, smul_zero,
      add_zero, h.v_d]
  | cons q a ih =>
    rw [← ofArrow_mul_ofPath, act_mul, act_mul, liftDerivation_ofArrow_mul R D.degree D.boundary
      D.boundary_left D.boundary_right, act_add, act_mul, act_unitsSMul, act_mul,
      ih _ _ (h.a_mem a m y hy), h.a_d a m y hy]
    simp only [act, LinearMap.map_add, map_zsmul, Int.negOnePow_add, Units.val_mul, mul_smul,
      smul_add]
    abel

theorem act_d {D : QuiverDGData R (n := n)} {ρ : P →ₐ[R] (Module.End R Y.M)ᵐᵒᵖ}
    (h : IsArrowAction D ρ) {m w : ℤ} {a : P} (ha : a ∈ gradeBy R D.degree w) {y : Y.M}
    (hy : y ∈ Y.grading m) :
    Y.d (act ρ a y) = act ρ a (Y.d y) +
      (m.negOnePow : ℤ) • act ρ (liftDerivation R D.degree D.boundary a) y := by
  rw [gradeBy_eq_span_range] at ha
  induction ha using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨⟨i, j, p⟩, hp⟩, rfl⟩ := hu
    exact act_ofPath_d h p m y hy
  | zero => rw [act_zero, map_zero, map_zero, act_zero, act_zero, smul_zero, add_zero]
  | add u w _ _ hu hw =>
    rw [act_add, map_add, hu, hw, act_add, map_add, act_add, smul_add]
    abel
  | smul r u _ hu =>
    rw [act_smul, map_smul, hu, act_smul, map_smul, act_smul, smul_add, smul_comm r]

/-- **The DG module given by actions of the arrows.** -/
def extendModule {D : QuiverDGData R (n := n)} {ρ : P →ₐ[R] (Module.End R Y.M)ᵐᵒᵖ}
    (h : IsArrowAction D ρ) : DifferentialGradedModule.{0, 0, 0} D.algebra := by
  letI : Module (MulOpposite P) Y.M := Module.compHom Y.M (actHom (A := A) (Y := Y) ρ)
  haveI : IsScalarTower R (MulOpposite P) Y.M := by
    constructor
    intro r a y
    change act ρ (unop (r • a)) y = r • act ρ (unop a) y
    rw [unop_smul, act_smul]
  exact
    { M := Y.M
      grading := Y.grading
      d := Y.d
      d_comp_d := Y.d_comp_d
      d_mem := Y.d_mem
      smul_mem := fun m w y a hy ha ↦ act_mem h ha hy
      leibniz := fun m w y a hy ha ↦ act_d h ha hy }

/-- **Restricting the extension along a DG map that the action extends gives back the module.** -/
def restrictExtendIso {D : QuiverDGData R (n := n)} {ρ : P →ₐ[R] (Module.End R Y.M)ᵐᵒᵖ}
    (h : IsArrowAction D ρ) (φ : A.Hom D.algebra)
    (hφ : ∀ (a : A.A) (y : Y.M), act ρ (φ.toAlgebraHom a) y = op a • y) :
    restrictScalars φ (extendModule h) ≅ Y where
  hom :=
    { toFun := LinearMap.id
      map_smul := fun y a ↦ hφ a y
      map_grading := fun _ _ hy ↦ hy
      map_d := rfl }
  inv :=
    { toFun := LinearMap.id
      map_smul := fun y a ↦ (hφ a y).symm
      map_grading := fun _ _ hy ↦ hy
      map_d := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

end IntegralARC.Kernel
