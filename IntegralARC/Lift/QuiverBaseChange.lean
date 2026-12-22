module

public import IntegralARC.Lift.OrderedQuiver
public import IntegralARC.Line.IntegralDGA
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-! # Scalar extension of quiver DG algebras

For a quiver DG presentation over `ℤ` and one over `R` with the same degrees whose arrow
boundaries are the specializations of the integral ones, the scalar extension of the integral
DG algebra is isomorphic to the one over `R`, sending each path to itself. -/

@[expose] public noncomputable section

namespace IntegralARC.Lift

open IntegralARC.Line
open TauCeti TauCeti.PathAlgebra
open scoped TensorProduct

variable (R : Type) [CommRing R] {n : ℕ} [Quiver (Fin n)]

local notation "QPath" => TauCeti.Quiver.TotalPath (Fin n)
local notation "PathTensor" => TensorProduct ℤ R (AsRing (pathAlgebra ℤ (Fin n)))

local instance : DecidableEq QPath := Classical.decEq _

/-- Integral path coordinates. -/
def qIntegralPathCoordinates : AsRing (pathAlgebra ℤ (Fin n)) ≃ₗ[ℤ] (QPath →₀ ℤ) :=
  AddEquiv.toIntLinearEquiv
    { toFun := fun x ↦ (pathAlgebraBasis ℤ (Fin n)).repr x.val
      invFun := fun x ↦ ⟨(pathAlgebraBasis ℤ (Fin n)).repr.symm x⟩
      left_inv := fun x ↦ AsRing.ext ((pathAlgebraBasis ℤ (Fin n)).repr.symm_apply_apply x.val)
      right_inv := (pathAlgebraBasis ℤ (Fin n)).repr.apply_symm_apply
      map_add' := fun x y ↦ (pathAlgebraBasis ℤ (Fin n)).repr.map_add x.val y.val }

@[simp] lemma qIntegralPathCoordinates_single (p : QPath) (z : ℤ) :
    qIntegralPathCoordinates ⟨PathAlgebra.single p z⟩ = Finsupp.single p z :=
  pathAlgebraBasis_repr_single p z

/-- Scalar extension of the path basis, with the same path indices. -/
def qPathScalarEquiv : PathTensor ≃ₗ[R] pathAlgebra R (Fin n) :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R) qIntegralPathCoordinates).trans
    ((TensorProduct.finsuppRight ℤ R R ℤ QPath).trans
      ((Finsupp.mapRange.linearEquiv (TensorProduct.AlgebraTensorModule.rid ℤ R R)).trans
        (pathAlgebraBasis R (Fin n)).repr.symm))

@[simp] theorem qPathScalarEquiv_single (r : R) (p : QPath) (z : ℤ) :
    qPathScalarEquiv R (r ⊗ₜ[ℤ] ⟨PathAlgebra.single p z⟩) =
      (PathAlgebra.single p ((z : R) * r) : pathAlgebra R (Fin n)) := by
  unfold qPathScalarEquiv
  simp only [LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, qIntegralPathCoordinates_single,
    TensorProduct.finsuppRight_tmul_single]
  apply (pathAlgebraBasis R (Fin n)).repr.injective
  rw [LinearEquiv.apply_symm_apply, pathAlgebraBasis_repr_single]
  change Finsupp.mapRange (TensorProduct.AlgebraTensorModule.rid ℤ R R) (map_zero _)
    (Finsupp.single p (r ⊗ₜ[ℤ] z)) = _
  rw [Finsupp.mapRange_single, TensorProduct.AlgebraTensorModule.rid_tmul, zsmul_eq_mul]

@[simp] theorem qPathScalarEquiv_ofPath (r : R) (p : QPath) :
    qPathScalarEquiv R (r ⊗ₜ[ℤ] ⟨(ofPath p : pathAlgebra ℤ (Fin n))⟩) =
      r • (ofPath p : pathAlgebra R (Fin n)) := by
  rw [ofPath_eq_single, ofPath_eq_single, qPathScalarEquiv_single,
    Int.cast_one, one_mul, smul_single, mul_one]

theorem q_tensor_path_induction (P : PathTensor → Prop)
    (hzero : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hpath : ∀ (r : R) (p : QPath), P (r ⊗ₜ[ℤ] ⟨(ofPath p : pathAlgebra ℤ (Fin n))⟩))
    (a : PathTensor) : P a := by
  induction a using TensorProduct.inductionOn with
  | add x y hx hy => exact hadd x y hx hy
  | tmul r a =>
    obtain ⟨a⟩ := a
    induction a using TauCeti.PathAlgebra.induction_linear with
    | zero =>
      change P (r ⊗ₜ[ℤ] (0 : AsRing (pathAlgebra ℤ (Fin n))))
      rw [TensorProduct.tmul_zero]
      exact hzero
    | add x y hx hy =>
      change P (r ⊗ₜ[ℤ] ((⟨x⟩ : AsRing (pathAlgebra ℤ (Fin n))) + ⟨y⟩))
      rw [TensorProduct.tmul_add]
      exact hadd _ _ hx hy
    | single p z =>
      rw [single_eq_smul_ofPath]
      change P (r ⊗ₜ[ℤ] (z • (⟨ofPath p⟩ : AsRing (pathAlgebra ℤ (Fin n)))))
      rw [← TensorProduct.smul_tmul]
      exact hpath _ p

set_option backward.isDefEq.respectTransparency false in
theorem qPathScalarEquiv_mul_scalarPath (r s : R) (p q : QPath) :
    qPathScalarEquiv R ((r ⊗ₜ[ℤ] ⟨(ofPath p : pathAlgebra ℤ (Fin n))⟩ : PathTensor) *
      (s ⊗ₜ[ℤ] ⟨(ofPath q : pathAlgebra ℤ (Fin n))⟩)) =
      qPathScalarEquiv R (r ⊗ₜ[ℤ] ⟨(ofPath p : pathAlgebra ℤ (Fin n))⟩) *
        qPathScalarEquiv R (s ⊗ₜ[ℤ] ⟨(ofPath q : pathAlgebra ℤ (Fin n))⟩) := by
  have hpq : ((r ⊗ₜ[ℤ] ⟨(ofPath p : pathAlgebra ℤ (Fin n))⟩ : PathTensor) *
      (s ⊗ₜ[ℤ] ⟨(ofPath q : pathAlgebra ℤ (Fin n))⟩)) =
      (r * s) ⊗ₜ[ℤ] (⟨(ofPath p * ofPath q : pathAlgebra ℤ (Fin n))⟩ :
        AsRing (pathAlgebra ℤ (Fin n))) :=
    Algebra.TensorProduct.tmul_mul_tmul r s (⟨ofPath p⟩ : AsRing (pathAlgebra ℤ (Fin n)))
      (⟨ofPath q⟩ : AsRing (pathAlgebra ℤ (Fin n)))
  rw [hpq, qPathScalarEquiv_ofPath, qPathScalarEquiv_ofPath, smul_mul_smul_comm,
    ofPath_mul_ofPath, ofPath_mul_ofPath]
  cases h : p.mul? q with
  | none =>
    change qPathScalarEquiv R ((r * s) ⊗ₜ[ℤ] (0 : AsRing (pathAlgebra ℤ (Fin n)))) =
      (r * s) • (0 : pathAlgebra R (Fin n))
    simp
  | some t => exact qPathScalarEquiv_ofPath R (r * s) t

/-- Scalar extension respects path concatenation and the decomposition of the unit. -/
def qPathScalarAlgEquiv : PathTensor ≃ₐ[R] pathAlgebra R (Fin n) :=
  AlgEquiv.ofLinearEquiv (qPathScalarEquiv R) (by
    intro x y
    let f := qPathScalarEquiv R (n := n)
    refine q_tensor_path_induction R (fun x ↦ f (x * y) = f x * f y) ?_ ?_ ?_ x
    · simp
    · intro a b ha hb
      simp only [add_mul, map_add, ha, hb]
    · intro r p
      refine q_tensor_path_induction R (fun y ↦ f ((r ⊗ₜ[ℤ] ⟨ofPath p⟩ : PathTensor) * y) =
        f (r ⊗ₜ[ℤ] ⟨ofPath p⟩) * f y) ?_ ?_ ?_ y
      · simp
      · intro a b ha hb
        simp only [mul_add, map_add, ha, hb]
      · intro s q
        exact qPathScalarEquiv_mul_scalarPath R r s p q)

/-- The coefficient change on paths that sends each basis path to itself. -/
def qSpecializePaths : pathAlgebra ℤ (Fin n) →+* pathAlgebra R (Fin n) :=
  (qPathScalarAlgEquiv R).toRingEquiv.toRingHom.comp
    { toFun := fun x ↦ (1 : R) ⊗ₜ[ℤ] (⟨x⟩ : AsRing (pathAlgebra ℤ (Fin n)))
      map_one' := rfl
      map_zero' := TensorProduct.tmul_zero _ _
      map_add' _ _ := TensorProduct.tmul_add _ _ _
      map_mul' a b := by
        change (1 : R) ⊗ₜ[ℤ] (⟨a * b⟩ : AsRing (pathAlgebra ℤ (Fin n))) =
          ((1 : R) ⊗ₜ[ℤ] (⟨a⟩ : AsRing (pathAlgebra ℤ (Fin n)))) * ((1 : R) ⊗ₜ[ℤ] ⟨b⟩)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rfl }

@[simp] theorem qSpecializePaths_ofPath (p : QPath) :
    qSpecializePaths R (ofPath p : pathAlgebra ℤ (Fin n)) = ofPath p :=
  (qPathScalarEquiv_ofPath R 1 p).trans (one_smul R _)

@[simp] theorem qSpecializePaths_ofArrow {i j : Fin n} (a : i ⟶ j) :
    qSpecializePaths R (ofArrow a : pathAlgebra ℤ (Fin n)) = ofArrow a := by
  rw [ofArrow_eq_ofPath, ofArrow_eq_ofPath, qSpecializePaths_ofPath]

@[simp] theorem qSpecializePaths_vertexIdempotent (i : Fin n) :
    qSpecializePaths R (vertexIdempotent ℤ i) = vertexIdempotent R i := by
  rw [vertexIdempotent_eq_ofPath, vertexIdempotent_eq_ofPath, qSpecializePaths_ofPath]

theorem qPathScalarEquiv_tmul (r : R) (x : pathAlgebra ℤ (Fin n)) :
    qPathScalarEquiv R (r ⊗ₜ[ℤ] ⟨x⟩) = r • qSpecializePaths R x := by
  change qPathScalarEquiv R (r ⊗ₜ[ℤ] (⟨x⟩ : AsRing (pathAlgebra ℤ (Fin n)))) =
    r • qPathScalarEquiv R (1 ⊗ₜ[ℤ] ⟨x⟩)
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

section DG

variable {R} (Dz : QuiverDGData ℤ (n := n)) (D : QuiverDGData R (n := n))

/-- The hypotheses: same degrees, and boundaries that specialize. -/
structure SpecializesTo : Prop where
  degree_eq : ∀ {i j : Fin n} (a : i ⟶ j), D.degree a = Dz.degree a
  boundary_eq : ∀ {i j : Fin n} (a : i ⟶ j), qSpecializePaths R (Dz.boundary a) = D.boundary a

variable {Dz D} (h : SpecializesTo Dz D)
include h

theorem SpecializesTo.degree_fun :
    (fun {i j : Fin n} (a : i ⟶ j) ↦ D.degree a) = fun {i j : Fin n} (a : i ⟶ j) ↦ Dz.degree a := by
  funext i j a
  exact h.degree_eq a

theorem SpecializesTo.addWeight_eq {i j : Fin n} (p : Quiver.Path i j) :
    p.addWeight D.degree = p.addWeight Dz.degree := by
  induction p with
  | nil => simp only [Quiver.Path.addWeight_nil]
  | cons p a ih => rw [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_cons, ih, h.degree_eq]

set_option backward.isDefEq.respectTransparency false in
theorem SpecializesTo.specialize_d (a : pathAlgebra ℤ (Fin n)) :
    qSpecializePaths R (Dz.algebra.d a) = D.algebra.d (qSpecializePaths R a) := by
  have hpath {i j : Fin n} (p : Quiver.Path i j) :
      qSpecializePaths R (Dz.algebra.d (ofPath ⟨i, j, p⟩)) =
        D.algebra.d (qSpecializePaths R (ofPath ⟨i, j, p⟩)) := by
    rw [qSpecializePaths_ofPath]
    induction p with
    | nil =>
      rw [← vertexIdempotent_eq_ofPath, ← vertexIdempotent_eq_ofPath]
      change qSpecializePaths R (liftDerivation ℤ Dz.degree Dz.boundary (vertexIdempotent ℤ i)) =
        liftDerivation R D.degree D.boundary (vertexIdempotent R i)
      rw [liftDerivation_vertexIdempotent, liftDerivation_vertexIdempotent, map_zero]
    | cons p a ih =>
      change qSpecializePaths R (liftDerivation ℤ Dz.degree Dz.boundary
          (ofPath ⟨_, _, p.cons a⟩)) =
        liftDerivation R D.degree D.boundary (ofPath ⟨_, _, p.cons a⟩)
      rw [← ofArrow_mul_ofPath, ← ofArrow_mul_ofPath,
        liftDerivation_ofArrow_mul ℤ Dz.degree Dz.boundary Dz.boundary_left Dz.boundary_right,
        liftDerivation_ofArrow_mul R D.degree D.boundary D.boundary_left D.boundary_right,
        map_add, map_mul, h.boundary_eq, qSpecializePaths_ofPath,
        Units.smul_def, map_zsmul, map_mul, qSpecializePaths_ofArrow, h.degree_eq]
      change qSpecializePaths R (Dz.algebra.d (ofPath ⟨_, _, p⟩)) =
        D.algebra.d (ofPath ⟨_, _, p⟩) at ih
      exact congrArg (fun v ↦ D.boundary a * ofPath ⟨_, _, p⟩ +
        ((Dz.degree a).negOnePow : ℤ) • (ofArrow a * v)) ih
  induction a using TauCeti.PathAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add]
  | single p z =>
    rw [single_eq_smul_ofPath]
    change qSpecializePaths R (Dz.algebra.d (z • (ofPath p : pathAlgebra ℤ (Fin n)))) =
      D.algebra.d (qSpecializePaths R (z • (ofPath p : pathAlgebra ℤ (Fin n))))
    rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, hpath p.2.2]

set_option backward.isDefEq.respectTransparency false in
theorem SpecializesTo.specialize_mem {p : ℤ} {x : pathAlgebra ℤ (Fin n)}
    (hx : x ∈ Dz.algebra.grading p) : qSpecializePaths R x ∈ D.algebra.grading p := by
  change x ∈ gradeBy ℤ Dz.degree p at hx
  rw [gradeBy_eq_span_image_basis] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := hx
    change q.2.2.addWeight Dz.degree = p at hq
    rw [coe_pathAlgebraBasis, qSpecializePaths_ofPath]
    exact ofPath_mem_gradeBy_of_addWeight ((h.addWeight_eq q.2.2).trans hq)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul z x _ hx => rw [map_zsmul]; exact (D.algebra.grading p).toAddSubgroup.zsmul_mem hx z

set_option backward.isDefEq.respectTransparency false in
theorem SpecializesTo.scalar_mem (p : ℤ) (x : (baseChangeDGA R Dz.algebra).A)
    (hx : x ∈ (baseChangeDGA R Dz.algebra).grading p) :
    qPathScalarEquiv R x ∈ D.algebra.grading p := by
  rcases hx with ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  | tmul r a =>
    change qPathScalarEquiv R (r ⊗ₜ[ℤ] ⟨a.val.1⟩) ∈ D.algebra.grading p
    rw [qPathScalarEquiv_tmul]
    exact Submodule.smul_mem _ r (h.specialize_mem a.val.2)

set_option backward.isDefEq.respectTransparency false in
theorem SpecializesTo.scalar_symm_mem (p : ℤ) (x : D.algebra.A) (hx : x ∈ D.algebra.grading p) :
    (qPathScalarEquiv R).symm x ∈ (baseChangeDGA R Dz.algebra).grading p := by
  change x ∈ gradeBy R D.degree p at hx
  rw [gradeBy_eq_span_image_basis] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := hx
    change q.2.2.addWeight D.degree = p at hq
    rw [coe_pathAlgebraBasis]
    have he : (qPathScalarEquiv R).symm (ofPath q) =
        1 ⊗ₜ[ℤ] (⟨ofPath q⟩ : AsRing (pathAlgebra ℤ (Fin n))) :=
      (LinearEquiv.symm_apply_eq _).2 ((qPathScalarEquiv_ofPath R 1 q).trans (one_smul R _)).symm
    rw [he]
    exact BaseDGACarrier.tmul_mem_grading 1
      (ofPath_mem_gradeBy_of_addWeight ((h.addWeight_eq q.2.2).symm.trans hq))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

set_option backward.isDefEq.respectTransparency false in
theorem SpecializesTo.scalar_d (x : (baseChangeDGA R Dz.algebra).A) :
    qPathScalarEquiv R ((baseChangeDGA R Dz.algebra).d x) =
      D.algebra.d (qPathScalarEquiv R x) := by
  refine q_tensor_path_induction R (fun x ↦ qPathScalarEquiv R ((baseChangeDGA R Dz.algebra).d x) =
    D.algebra.d (qPathScalarEquiv R x)) ?_ ?_ ?_ x
  · simp
  · intro a b ha hb
    simp only [map_add, ha, hb]
  · intro r p
    rw [BaseDGACarrier.diff_tmul, qPathScalarEquiv_tmul, qPathScalarEquiv_tmul,
      map_smul, h.specialize_d]

/-- The scalar extension of the integral algebra maps isomorphically onto the one over `R`. -/
def SpecializesTo.scalarHom : (baseChangeDGA R Dz.algebra).Hom D.algebra where
  toAlgebraHom := (qPathScalarAlgEquiv R).toAlgHom
  map_grading := h.scalar_mem
  map_d := h.scalar_d

/-- The inverse DG map. -/
def SpecializesTo.scalarInv : D.algebra.Hom (baseChangeDGA R Dz.algebra) where
  toAlgebraHom := (qPathScalarAlgEquiv R).symm.toAlgHom
  map_grading := h.scalar_symm_mem
  map_d x := (qPathScalarEquiv R).injective (by
    change qPathScalarEquiv R ((qPathScalarEquiv R).symm (D.algebra.d x)) =
      qPathScalarEquiv R ((baseChangeDGA R Dz.algebra).d ((qPathScalarEquiv R).symm x))
    exact ((qPathScalarEquiv R).apply_symm_apply (D.algebra.d x)).trans
      ((congrArg D.algebra.d ((qPathScalarEquiv R).apply_symm_apply x).symm).trans
        (h.scalar_d ((qPathScalarEquiv R).symm x)).symm))

theorem SpecializesTo.scalarHom_apply (x : (baseChangeDGA R Dz.algebra).A) :
    h.scalarHom.toAlgebraHom x = qPathScalarEquiv R x := rfl

theorem SpecializesTo.scalarInv_apply (x : D.algebra.A) :
    h.scalarInv.toAlgebraHom x = (qPathScalarEquiv R).symm x := rfl

end DG

end IntegralARC.Lift
