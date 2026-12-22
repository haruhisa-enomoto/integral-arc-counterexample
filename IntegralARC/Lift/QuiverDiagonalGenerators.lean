module

public import IntegralARC.Lift.QuiverDiagonalTensor

/-! # Generators of the tensored diagonal terms -/

@[expose] public noncomputable section

namespace IntegralARC.Lift.QuiverDGData

open TauCeti TauCeti.PathAlgebra CategoryTheory MulOpposite
open DGBimoduleCat BalancedTensorProduct QuiverDiagonalTerms

open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {n : ℕ} [Quiver (Fin n)]
  (D : QuiverDGData R (n := n))

local notation "A" => pathAlgebra R (Fin n)
local notation "E" => A ⊗[R] Aᵐᵒᵖ

variable {S : Type} [Ring S] [Algebra R S] {g : ℤ → Submodule R S} [GradedAlgebra g]
  {d : S →ₗ[R] S} {hS : IsDGAlgebra g d}
  (X : DGBimoduleCat.{0,0,0,0} hS D.pathIsDG)
  {Y : Type} [AddCommGroup Y] [Module R Y] [Module (pathAlgebra R (Fin n))ᵐᵒᵖ Y]

abbrev tensorRightAction (P : DGBimoduleCat.{0,0,0,0} D.pathIsDG D.pathIsDG)
    (b : Aᵐᵒᵖ) (z : tensorObj X P) : tensorObj X P :=
  (tensorObj X P).moduleOp.smul b z

private theorem tmul_envelope_eq_zero
    (P : DGBimoduleCat.{0,0,0,0} D.pathIsDG D.pathIsDG)
    [Module E P] [IsScalarTower R E P]
    (haction : ∀ (a : A) (b : Aᵐᵒᵖ) (p : P),
      (a ⊗ₜ[R] b) • p = a • b • p)
    (f : tensorObj X P →ₗ[R] Y)
    (hf : ∀ (b : Aᵐᵒᵖ) z, f (tensorRightAction D X _ b z) = b • f z)
    (p : P) (h : ∀ x : X, f (tmul R A x p) = 0) (x : X) (u : E) :
    f (tmul R A x (u • p)) = 0 := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => rw [add_smul, tmul_add, map_add, hu, hv, add_zero]
  | tmul a b =>
    rw [haction, ← balance, ← smul_tmul_right]
    change f (D.tensorRightAction X P b (tmul R A (op a • x) p)) = 0
    rw [hf, h, smul_zero]

/-- Every right-linear map from the tensored vertex term is determined by the
values on tensors with the sum of the vertex idempotents. -/
theorem tensoredVertex_hom_eq_zero
    (f : tensorObj X D.diagonalVertex →ₗ[R] Y)
    (hf : ∀ (b : Aᵐᵒᵖ) z, f (tensorRightAction D X _ b z) = b • f z)
    (h : ∀ x : X, f (tmul R A x
      (spanSingletonGenerator (vertexTensorIdempotent R (Fin n)) : D.diagonalVertex)) = 0) :
    f = 0 := by
  apply LinearMap.ext
  intro z
  induction z using BalancedTensorProduct.induction_on with
  | ha x y hx hy => rw [map_add, hx, hy, map_add]
  | ht x p =>
    have hp : ∃ u : E, u • spanSingletonGenerator (vertexTensorIdempotent R (Fin n)) = p :=
      exists_smul_spanSingletonGenerator p
    obtain ⟨u, rfl⟩ := hp
    change f (tmul R A x (u • spanSingletonGenerator (vertexTensorIdempotent R (Fin n)))) = 0
    let : Module E D.diagonalVertex := inferInstanceAs (Module E (vertexTensorBimodule R (Fin n)))
    let : IsScalarTower R E D.diagonalVertex :=
      inferInstanceAs (IsScalarTower R E (vertexTensorBimodule R (Fin n)))
    exact D.tmul_envelope_eq_zero X D.diagonalVertex
      (fun a b p ↦ (Algebra.TensorProduct.smul_moduleLeft_smul_moduleRight _ a b p).symm)
      f hf _ h x u

variable [∀ i j : Fin n, DecidableEq (i ⟶ j)]

/-- Every right-linear map from the tensored arrow term is determined by the
values on tensors with the universal derivatives of the arrows. -/
theorem tensoredArrow_hom_eq_zero
    (f : tensorObj X D.diagonalArrow →ₗ[R] Y)
    (hf : ∀ (b : Aᵐᵒᵖ) z, f (tensorRightAction D X _ b z) = b • f z)
    (h : ∀ (i j : Fin n) (b : i ⟶ j) (x : X),
      f (tmul R A x (arrowTensorDerivation R (Fin n) (ofArrow b) : D.diagonalArrow)) = 0) :
    f = 0 := by
  apply LinearMap.ext
  intro z
  induction z using BalancedTensorProduct.induction_on with
  | ha x y hx hy => rw [map_add, hx, hy, map_add]
  | ht x p =>
    change f (tmul R A x p) = 0
    change arrowTensorBimodule R (Fin n) at p
    induction p using DirectSum.induction_on with
    | zero => rw [tmul_zero, map_zero]
    | add p q hp hq => rw [tmul_add, map_add, hp, hq, add_zero]
    | of b t =>
      rw [of_eq_smul_arrowTensorDerivation]
      let : Module E D.diagonalArrow := inferInstanceAs (Module E (arrowTensorBimodule R (Fin n)))
      let : IsScalarTower R E D.diagonalArrow :=
        inferInstanceAs (IsScalarTower R E (arrowTensorBimodule R (Fin n)))
      exact D.tmul_envelope_eq_zero X D.diagonalArrow
        (fun a b p ↦ (Algebra.TensorProduct.smul_moduleLeft_smul_moduleRight _ a b p).symm)
        f hf _ (h b.1 b.2.1 b.2.2) x t.val

open DifferentialGradedModule

/-- The vertex and suspended arrow generators detect homogeneous maps
out of the small cone. -/
theorem tensorDiagonal_homogeneousMap_eq_zero
    (Y' : DifferentialGradedModule.{0,0,0} D.algebra) {k : ℤ}
    (f : HomogeneousMap D.algebra (D.tensorDiagonalResolution X) Y' k)
    (hv0 : ∀ x : X, f.val (tmul R A x
      (spanSingletonGenerator (vertexTensorIdempotent R (Fin n)) : D.diagonalVertex), 0) = 0)
    (ht0 : ∀ (i j : Fin n) (a : i ⟶ j) (x : X),
      f.val (0, tmul R A x (arrowTensorDerivation R (Fin n) (ofArrow a) : D.diagonalArrow)) = 0) :
    f = 0 := by
  let : Module Aᵐᵒᵖ Y'.M := Y'.rmodule
  let V := tensorObj X D.diagonalVertex
  let T := tensorObj X D.diagonalArrow
  let fV : V →ₗ[R] Y'.M := f.val.comp (LinearMap.inl R V T)
  let fT : T →ₗ[R] Y'.M := f.val.comp (LinearMap.inr R V T)
  have hv : fV = 0 := by
    apply D.tensoredVertex_hom_eq_zero X fV
    · intro b z
      have h := f.2.2 b.unop (z, 0)
      rw [op_unop] at h
      change f.val (D.tensorRightAction X D.diagonalVertex b z,
        D.tensorRightAction X D.diagonalArrow b 0) = _ at h
      have hz : D.tensorRightAction X D.diagonalArrow b 0 = 0 := by
        let := (tensorObj X D.diagonalArrow).moduleOp
        exact smul_zero b
      rw [hz] at h
      exact h
    · exact hv0
  have ht : fT = 0 := by
    apply D.tensoredArrow_hom_eq_zero X fT
    · intro b z
      have h := f.2.2 b.unop (0, z)
      rw [op_unop] at h
      change f.val (D.tensorRightAction X D.diagonalVertex b 0,
        D.tensorRightAction X D.diagonalArrow b z) = _ at h
      have hz : D.tensorRightAction X D.diagonalVertex b 0 = 0 := by
        let := (tensorObj X D.diagonalVertex).moduleOp
        exact smul_zero b
      rw [hz] at h
      exact h
    · exact ht0
  apply Subtype.ext
  apply LinearMap.ext
  rintro ⟨v, t⟩
  change f.val (v, t) = 0
  have hv' : f.val (v, 0) = 0 := LinearMap.congr_fun hv v
  have ht' : f.val (0, t) = 0 := LinearMap.congr_fun ht t
  have hp : (v, t) = (v, 0) + (0, t) := by simp
  rw [hp, map_add, hv', ht', add_zero]

/-- When the coefficients live in degree zero and the arrows have degrees zero
and minus one, the Hom complex out of the small cone is supported in degrees
zero, one and two. -/
theorem tensorDiagonal_homogeneousMap_subsingleton
    (hX : ∀ x : X, x ∈ X.grading 0)
    (Y' : DifferentialGradedModule.{0,0,0} D.algebra)
    (hY : ∀ q : ℤ, q ≠ 0 → Y'.grading q = ⊥)
    (hw : ∀ {i j : Fin n} (a : i ⟶ j), -1 ≤ D.degree a ∧ D.degree a ≤ 0)
    {k : ℤ} (hk : k < 0 ∨ 2 < k) :
    Subsingleton (HomogeneousMap D.algebra (D.tensorDiagonalResolution X) Y' k) := by
  let V := tensorObj X D.diagonalVertex
  let T := tensorObj X D.diagonalArrow
  let fBoundary := (D.tensorDiagonalSequence X).f
  apply subsingleton_of_forall_eq 0
  intro f
  apply D.tensorDiagonal_homogeneousMap_eq_zero X Y' f
  · intro x
    let g : D.diagonalVertex := spanSingletonGenerator (vertexTensorIdempotent R (Fin n))
    have hg : g ∈ D.diagonalVertex.grading 0 :=
      (mem_vertexTensorDGBimodule_grading_iff _ _).mpr
        (spanSingletonGenerator_mem_vertexTensorGrading_zero R (Fin n) D.degree)
    have hx : tmul R A x g ∈ V.grading 0 := by
      simpa only [zero_add] using
        (tmul_mem_tensorObj_grading (M := X) (N := D.diagonalVertex) (hX x) hg)
    have hc : (tmul R A x g, 0) ∈ (coneObject fBoundary).grading 0 :=
      (coneGrading_mem 0 _).mpr ⟨hx, Submodule.zero_mem _⟩
    have hf := f.2.1 0 _ hc
    rw [zero_add, hY k (by omega)] at hf
    exact (Submodule.mem_bot R).mp hf
  · intro i j a x
    let g : D.diagonalArrow := arrowTensorDerivation R (Fin n) (ofArrow a)
    have hg : g ∈ D.diagonalArrow.grading (D.degree a) :=
      (mem_arrowTensorDGBimodule_grading_iff _ _).mpr
        (arrowTensorDerivation_ofArrow_mem R (Fin n) D.degree a)
    have hx : tmul R A x g ∈ T.grading (D.degree a) := by
      simpa only [zero_add] using
        (tmul_mem_tensorObj_grading (M := X) (N := D.diagonalArrow) (hX x) hg)
    have hc : (0, tmul R A x g) ∈ (coneObject fBoundary).grading (D.degree a - 1) :=
      (coneGrading_mem _ _).mpr ⟨Submodule.zero_mem _, (sub_add_cancel (D.degree a) (1 : ℤ)).symm ▸ hx⟩
    have hf := f.2.1 _ _ hc
    have hne : D.degree a - 1 + k ≠ 0 := by have := hw a; omega
    rw [hY _ hne] at hf
    exact (Submodule.mem_bot R).mp hf

end IntegralARC.Lift.QuiverDGData
