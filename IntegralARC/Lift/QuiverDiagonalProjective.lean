module

public import IntegralARC.Lift.QuiverDiagonalDifferential
public import IntegralARC.Lift.QuiverDiagonalEvaluationGrading
public import StacksFrontier.Algebra.DifferentialGraded.Module.LeftOrthogonalAcyclicGeneral

/-! # Lifting primitives from the generators of the small quiver cone -/

@[expose] public noncomputable section

namespace IntegralARC.Lift

open CategoryTheory DifferentialGradedModule

variable {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0,0} R}

/-- A homogeneous family of cycles in an acyclic module has a linear family
of primitives when its parameter module is projective over the base. -/
theorem exists_linear_primitive {W : Type} [AddCommGroup W] [Module R W]
    [Module.Projective R W] {Y : DifferentialGradedModule.{0,0,0} A}
    (hY : Y.toCochainComplex.Acyclic) (p : ℤ) (f : W →ₗ[R] Y.M)
    (hf : ∀ x, f x ∈ Y.grading p) (hc : ∀ x, Y.d (f x) = 0) :
    ∃ g : W →ₗ[R] Y.M, (∀ x, g x ∈ Y.grading (p - 1)) ∧ ∀ x, Y.d (g x) = f x := by
  let C := Y.grading p ⊓ LinearMap.ker Y.d
  let T := Y.grading (p - 1)
  let fC := f.codRestrict C (fun x ↦ ⟨hf x, hc x⟩)
  let dT : T →ₗ[R] C := (Y.d.comp T.subtype).codRestrict C (fun x ↦ by
    refine ⟨?_, ?_⟩
    · change Y.d x.val ∈ Y.grading p
      simpa only [sub_add_cancel] using Y.d_mem (p - 1) x.val x.property
    · exact LinearMap.congr_fun Y.d_comp_d x.val)
  have hd : Function.Surjective dT := by
    intro x
    have hx : x.val ∈ Y.grading (p - 1 + 1) := by
      rw [sub_add_cancel]
      exact x.property.1
    obtain ⟨u, hu, he⟩ := exists_d_eq_of_acyclic hY (p - 1) x.val hx x.property.2
    exact ⟨⟨u, hu⟩, Subtype.ext he⟩
  obtain ⟨g, hg⟩ := Module.projective_lifting_property dT fC hd
  refine ⟨T.subtype.comp g, fun x ↦ (g x).property, fun x ↦ ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hg x)

theorem homogeneousMapDifferential_neg_one_apply
    {P Y : DifferentialGradedModule.{0,0,0} A}
    (h : HomogeneousMap A P Y (-1)) (z : P.M) :
    (homogeneousMapDifferential A h).val z = Y.d (h.val z) + h.val (P.d z) := by
  rw [homogeneousMapDifferential_val]
  change Y.d (h.val z) - DifferentialGraded.gradedSign R (-1) • h.val (P.d z) = _
  rw [show DifferentialGraded.gradedSign R (-1) = -1 by simp [DifferentialGraded.gradedSign],
    neg_one_smul, sub_neg_eq_add]

end IntegralARC.Lift

namespace IntegralARC.Lift.QuiverDGData

open TauCeti TauCeti.PathAlgebra CategoryTheory MulOpposite DifferentialGradedModule
open DGBimoduleCat BalancedTensorProduct QuiverDiagonalTerms

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {n : ℕ} [Quiver (Fin n)]
  [∀ i j : Fin n, DecidableEq (i ⟶ j)] (D : QuiverDGData R (n := n))

local notation "A" => pathAlgebra R (Fin n)
local notation "B" => (Σ i j : Fin n, i ⟶ j)

variable {S : Type} [Ring S] [Algebra R S] {g : ℤ → Submodule R S} [GradedAlgebra g]
  {d : S →ₗ[R] S} {hS : IsDGAlgebra g d}
  (X : DGBimoduleCat.{0,0,0,0} hS D.pathIsDG)

local notation "Res" => D.tensorDiagonalResolution X
local notation "V" => tensorObj X D.diagonalVertex
local notation "T" => tensorObj X D.diagonalArrow

/-- The unsuspended vertex generator, evaluated at a source element. -/
def coneVertexInput : X →ₗ[R] (Res).M where
  toFun x := (D.tensorVertexGenerator X x, 0)
  map_add' x y := Prod.ext (add_tmul R A x y _) (zero_add _).symm
  map_smul' r x := Prod.ext (smul_tmul R A r x _) (smul_zero r).symm

/-- The suspended universal derivative of a path with a source element. -/
def coneArrowInput (a : A) : X →ₗ[R] (Res).M where
  toFun x := (0, D.tensorArrowGenerator X x a)
  map_add' x y := Prod.ext (zero_add _).symm (add_tmul R A x y _)
  map_smul' r x := Prod.ext (smul_zero r).symm (smul_tmul R A r x _)

theorem coneVertexInput_apply (x : X) :
    D.coneVertexInput X x = (D.tensorVertexGenerator X x, 0) := rfl

theorem coneArrowInput_apply (a : A) (x : X) :
    D.coneArrowInput X a x = (0, D.tensorArrowGenerator X x a) := rfl

theorem arrowGenerator_vertex (x : X) (i : Fin n) :
    D.tensorArrowGenerator X x (vertexIdempotent R i) = 0 := by
  unfold tensorArrowGenerator
  rw [arrowTensorDerivation_vertexIdempotent, tmul_zero]

theorem coneVertexInput_idem (x : X) (i : Fin n) :
    D.coneVertexInput X (op (vertexIdempotent R i) • x) =
      (Res).rmodule.smul (op (vertexIdempotent R i)) (D.coneVertexInput X x) := by
  let a := vertexIdempotent R i
  rw [D.coneVertexInput_apply, D.coneVertexInput_apply]
  have h := (D.tensorDiagonalBoundary_generator X x a).symm
  change D.tensorVertexGenerator X (op a • x) -
      D.tensorRightAction X D.diagonalVertex (op a) (D.tensorVertexGenerator X x) =
    D.tensorDiagonalBoundary X (D.tensorArrowGenerator X x (vertexIdempotent R i)) at h
  rw [D.arrowGenerator_vertex] at h
  let : Module Aᵐᵒᵖ T := (tensorObj X D.diagonalArrow).moduleOp
  let : Module Aᵐᵒᵖ V := (tensorObj X D.diagonalVertex).moduleOp
  have hz := (D.diagonalTensorRightMap (D.tensorDiagonalBoundary X)).toFun.map_zero
  change D.tensorDiagonalBoundary X 0 = 0 at hz
  rw [hz] at h
  apply Prod.ext
  · exact sub_eq_zero.mp h
  · change 0 = D.tensorRightAction X D.diagonalArrow (op a) 0
    let := (tensorObj X D.diagonalArrow).moduleOp
    exact (smul_zero (op a)).symm

theorem tensorArrowGenerator_target (x : X) {i j : Fin n} (a : i ⟶ j) :
    D.tensorArrowGenerator X (op (vertexIdempotent R j) • x) (ofArrow a) =
      D.tensorArrowGenerator X x (ofArrow a) := by
  have h := (D.tensorArrowGenerator_mul X x (vertexIdempotent R j) (ofArrow a)).symm
  rw [D.arrowGenerator_vertex, vertexIdempotent_mul_ofArrow_self] at h
  change _ + (tensorObj X D.diagonalArrow).moduleOp.smul (op (ofArrow a : A)) 0 = _ at h
  have hz : (tensorObj X D.diagonalArrow).moduleOp.smul (op (ofArrow a : A)) 0 = 0 := by
    let := (tensorObj X D.diagonalArrow).moduleOp
    exact smul_zero _
  rw [hz, add_zero] at h
  exact h

theorem tensorArrowGenerator_source (x : X) {i j : Fin n} (a : i ⟶ j) :
    D.tensorRightAction X D.diagonalArrow (op (vertexIdempotent R i))
      (D.tensorArrowGenerator X x (ofArrow a)) = D.tensorArrowGenerator X x (ofArrow a) := by
  have h := (D.tensorArrowGenerator_mul X x (ofArrow a) (vertexIdempotent R i)).symm
  rw [D.arrowGenerator_vertex, ofArrow_mul_vertexIdempotent_self, zero_add] at h
  exact h


variable (Y : DifferentialGradedModule.{0,0,0} D.algebra)
local instance : Module Aᵐᵒᵖ Y.M := Y.rmodule
local instance : IsScalarTower R Aᵐᵒᵖ Y.M := Y.isScalarTower

abbrev ConeMap (s : ℤ) := HomogeneousMap D.algebra Res Y s

def ConeClosed (f : D.ConeMap X Y 0) : Prop :=
  ∀ z : (Res).M, Y.d (f.val z) = f.val ((Res).d z)

def coneResidual (f : D.ConeMap X Y 0) (h : D.ConeMap X Y (-1)) :
    D.ConeMap X Y 0 := f - (show D.ConeMap X Y 0 from homogeneousMapDifferential D.algebra h)

theorem coneResidual_apply (f : D.ConeMap X Y 0) (h : D.ConeMap X Y (-1)) (z : (Res).M) :
    (D.coneResidual X Y f h).val z = f.val z - (Y.d (h.val z) + h.val ((Res).d z)) := by
  change f.val z - (homogeneousMapDifferential D.algebra h).val z = _
  rw [homogeneousMapDifferential_neg_one_apply]

theorem coneResidual_closed (f : D.ConeMap X Y 0) (hf : D.ConeClosed X Y f)
    (h : D.ConeMap X Y (-1)) : D.ConeClosed X Y (D.coneResidual X Y f h) := by
  intro z
  rw [coneResidual_apply, coneResidual_apply, map_sub, map_add, hf]
  change f.val ((Res).d z) - (Y.d (Y.d (h.val z)) + Y.d (h.val ((Res).d z))) =
    f.val ((Res).d z) - (Y.d (h.val ((Res).d z)) + h.val ((Res).d ((Res).d z)))
  have hY := LinearMap.congr_fun Y.d_comp_d (h.val z)
  have hK := LinearMap.congr_fun (Res).d_comp_d z
  change Y.d (Y.d (h.val z)) = 0 at hY
  change (Res).d ((Res).d z) = 0 at hK
  rw [hY, hK, map_zero, zero_add, add_zero]

variable (hXzero : ∀ x : X, x ∈ X.grading 0)
  (hXoff : ∀ p : ℤ, p ≠ 0 → X.grading p = ⊥)
  (hXclosed : ∀ x : X, X.differential x = 0)

include hXzero in
theorem coneVertexInput_mem (x : X) : D.coneVertexInput X x ∈ (Res).grading 0 := by
  rw [D.coneVertexInput_apply]
  apply (coneGrading_mem (K := D.diagonalTensorRight T) (L := D.diagonalTensorRight V) 0 _).mpr
  refine ⟨?_, Submodule.zero_mem _⟩
  let v : D.diagonalVertex := spanSingletonGenerator (vertexTensorIdempotent R (Fin n))
  have hv : v ∈ D.diagonalVertex.grading 0 :=
    (mem_vertexTensorDGBimodule_grading_iff _ _).mpr
      (spanSingletonGenerator_mem_vertexTensorGrading_zero R (Fin n) D.degree)
  exact tmul_mem_tensorObj_grading (M := X) (N := D.diagonalVertex) (hXzero x) hv

include hXzero in
theorem coneArrowInput_mem {i j : Fin n} (a : i ⟶ j) (x : X) :
    D.coneArrowInput X (ofArrow a) x ∈ (Res).grading (D.degree a - 1) := by
  rw [D.coneArrowInput_apply]
  apply (coneGrading_mem (K := D.diagonalTensorRight T) (L := D.diagonalTensorRight V) _ _).mpr
  refine ⟨Submodule.zero_mem _, ?_⟩
  let v : D.diagonalArrow := arrowTensorDerivation R (Fin n) (ofArrow a)
  have hv : v ∈ D.diagonalArrow.grading (D.degree a) :=
    (mem_arrowTensorDGBimodule_grading_iff _ _).mpr
      (arrowTensorDerivation_ofArrow_mem R (Fin n) D.degree a)
  rw [sub_add_cancel]
  simpa only [zero_add] using tmul_mem_tensorObj_grading (M := X) (N := D.diagonalArrow) (hXzero x) hv

include hXzero hXclosed in
/-- The cone differential in terms of its vertex and suspended arrow inputs. -/
theorem coneArrowInput_d (a : A) (x : X) :
    (Res).d (D.coneArrowInput X a x) =
      D.coneVertexInput X (op a • x) -
        (Res).rmodule.smul (op a) (D.coneVertexInput X x) -
        D.coneArrowInput X (D.algebra.d a) x := by
  rw [D.coneArrowInput_apply, D.tensorDiagonalResolution_d_arrow X x (hXzero x) (hXclosed x),
    D.coneVertexInput_apply, D.coneVertexInput_apply, D.coneArrowInput_apply]
  apply Prod.ext
  · change D.tensorDiagonalBoundary X (D.tensorArrowGenerator X x a) =
      D.tensorVertexGenerator X (op a • x) -
        D.tensorRightAction X D.diagonalVertex (op a) (D.tensorVertexGenerator X x) - 0
    rw [sub_zero, D.tensorDiagonalBoundary_generator]
  · change -D.tensorArrowGenerator X x (D.algebra.d a) =
      0 - D.tensorRightAction X D.diagonalArrow (op a) 0 -
        D.tensorArrowGenerator X x (D.algebra.d a)
    let : Module Aᵐᵒᵖ T := (tensorObj X D.diagonalArrow).moduleOp
    rw [show D.tensorRightAction X D.diagonalArrow (op a) 0 = 0 from smul_zero (op a), sub_zero, zero_sub]

variable [Module.Projective R X] (hY : Y.toCochainComplex.Acyclic)

include hXzero hXoff hXclosed hY in
private theorem exists_kill_vertices (f : D.ConeMap X Y 0) (hf : D.ConeClosed X Y f) :
    ∃ h : D.ConeMap X Y (-1),
      ∀ x : X, (D.coneResidual X Y f h).val (D.coneVertexInput X x) = 0 := by
  let F := f.val.comp (D.coneVertexInput X)
  have hd (x : X) : (Res).d (D.coneVertexInput X x) = 0 := by
    rw [D.coneVertexInput_apply]
    exact D.tensorDiagonalResolution_d_vertex X x (hXzero x) (hXclosed x)
  have hF (x : X) : F x ∈ Y.grading 0 := f.2.1 0 _ (D.coneVertexInput_mem X hXzero x)
  have hc (x : X) : Y.d (F x) = 0 := by
    change Y.d (f.val (D.coneVertexInput X x)) = 0
    rw [hf, hd, map_zero]
  obtain ⟨p, hp, hpd⟩ := exists_linear_primitive hY 0 F hF hc
  have hp' : ∀ x, p x ∈ Y.grading (-1) := by simpa only [zero_sub] using hp
  let h := D.extendTensorDiagonal X Y hXzero hXoff (-1) p (fun _ ↦ 0) hp'
    (fun _ _ ↦ Submodule.zero_mem _)
  refine ⟨h, fun x ↦ ?_⟩
  rw [coneResidual_apply, hd, map_zero, add_zero, D.coneVertexInput_apply]
  change f.val (D.tensorVertexGenerator X x, 0) -
    Y.d ((D.extendTensorDiagonal X Y hXzero hXoff (-1) p (fun _ ↦ 0) hp'
      (fun _ _ ↦ Submodule.zero_mem _)).val (D.tensorVertexGenerator X x, 0)) = 0
  rw [D.extendTensorDiagonal_vertex, tensorVertexGenerator, D.extendTensorVertex_generator, map_sum]
  apply sub_eq_zero.mpr
  calc
    f.val (D.tensorVertexGenerator X x, 0) =
        ∑ i : Fin n, op (vertexIdempotent R i) • F (op (vertexIdempotent R i) • x) := by
      let a := vertexIdempotent R (Q := Fin n)
      have hv (i : Fin n) : F (op (a i) • x) = op (a i) • F x := by
        change f.val (D.coneVertexInput X (op (a i) • x)) = _
        rw [D.coneVertexInput_idem]
        exact f.2.2 (a i) _
      rw [← D.coneVertexInput_apply]
      change F x = ∑ i : Fin n, op (a i) • F (op (a i) • x)
      have ha (i : Fin n) : a i * a i = a i := vertexIdempotent_mul_self i
      simp only [hv, smul_smul, ← op_mul, ha, ← Finset.sum_smul]
      have hone : (∑ i : Fin n, op (a i)) = (1 : Aᵐᵒᵖ) := calc
        _ = op (∑ i : Fin n, a i) := (map_sum (opLinearEquiv R : A ≃ₗ[R] Aᵐᵒᵖ) a Finset.univ).symm
        _ = 1 := by
          change op (∑ i : Fin n, vertexIdempotent R i) = _
          rw [← one_def, op_one]
      rw [hone, one_smul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have hzero := D.pathVertex_closed i
      have hh := Y.leibniz_apply (-1) (p (op (vertexIdempotent R i) • x)) (hp _) (vertexIdempotent R i)
      rw [hzero, op_zero, zero_smul, smul_zero, add_zero, hpd] at hh
      exact hh.symm


omit [Module.Projective R X] in
theorem coneArrowInput_target {i j : Fin n} (a : i ⟶ j) (x : X) :
    D.coneArrowInput X (ofArrow a) (op (vertexIdempotent R j) • x) =
      D.coneArrowInput X (ofArrow a) x := by
  rw [D.coneArrowInput_apply, D.coneArrowInput_apply, D.tensorArrowGenerator_target]

omit [Module.Projective R X] in
theorem coneArrowInput_source {i j : Fin n} (a : i ⟶ j) (x : X) :
    (Res).rmodule.smul (op (vertexIdempotent R i)) (D.coneArrowInput X (ofArrow a) x) =
      D.coneArrowInput X (ofArrow a) x := by
  rw [D.coneArrowInput_apply]
  apply Prod.ext
  · change D.tensorRightAction X D.diagonalVertex (op (vertexIdempotent R i)) 0 = 0
    let : Module Aᵐᵒᵖ V := (tensorObj X D.diagonalVertex).moduleOp
    exact smul_zero _
  · exact D.tensorArrowGenerator_source X x a

include hXzero hXoff hY in
private theorem exists_arrow_primitives (tag : B → Prop)
    (f : D.ConeMap X Y 0)
    (hc : ∀ b : B, tag b → ∀ x : X, Y.d (f.val (D.coneArrowInput X (ofArrow b.2.2) x)) = 0) :
    ∃ h : D.ConeMap X Y (-1),
      (∀ v : V, h.val (v, 0) = 0) ∧
      (∀ b : B, tag b → ∀ x : X, Y.d (h.val (D.coneArrowInput X (ofArrow b.2.2) x)) =
        f.val (D.coneArrowInput X (ofArrow b.2.2) x)) ∧
      (∀ b : B, ¬ tag b → ∀ x : X, h.val (D.coneArrowInput X (ofArrow b.2.2) x) = 0) := by
  classical
  let F : B → X →ₗ[R] Y.M := fun b ↦ f.val.comp (D.coneArrowInput X (ofArrow b.2.2))
  have hF (b : B) (x : X) : F b x ∈ Y.grading (D.degree b.2.2 - 1) := by
    have hh := f.2.1 _ _ (D.coneArrowInput_mem X hXzero b.2.2 x)
    rw [add_zero] at hh
    exact hh
  have hh (b : B) : ∃ p : X →ₗ[R] Y.M,
      (∀ x, p x ∈ Y.grading (D.degree b.2.2 + (-1 - 1))) ∧
      (tag b → ∀ x, Y.d (p x) = F b x) ∧ (¬ tag b → p = 0) := by
    by_cases hb : tag b
    · obtain ⟨p, hp, hd⟩ := exists_linear_primitive hY _ (F b) (hF b) (hc b hb)
      refine ⟨p, ?_, fun _ ↦ hd, fun h ↦ (h hb).elim⟩
      intro x
      have he : D.degree b.2.2 + (-1 - 1) = D.degree b.2.2 - 1 - 1 := by omega
      rw [he]
      exact hp x
    · exact ⟨0, fun _ ↦ Submodule.zero_mem _, fun h ↦ (hb h).elim, fun _ ↦ rfl⟩
  choose p hp hpd hp0 using hh
  let h := D.extendTensorDiagonal X Y hXzero hXoff (-1) 0 p (fun _ ↦ Submodule.zero_mem _) hp
  refine ⟨h, ?_, ?_, ?_⟩
  · intro v
    change (D.extendTensorDiagonal X Y hXzero hXoff (-1) 0 p
      (fun _ ↦ Submodule.zero_mem _) hp).val (v, 0) = 0
    rw [D.extendTensorDiagonal_vertex]
    have hv : D.extendTensorVertex X (0 : X →ₗ[R] Y.M) = 0 := by
      apply D.tensoredVertex_hom_eq_zero X
      · exact D.extendTensorVertex_right X 0
      · intro x
        rw [D.extendTensorVertex_generator]
        simp
    rw [hv, LinearMap.zero_apply]
  · rintro ⟨i, j, a⟩ ha x
    rw [D.coneArrowInput_apply]
    change Y.d ((D.extendTensorDiagonal X Y hXzero hXoff (-1) 0 p
      (fun _ ↦ Submodule.zero_mem _) hp).val (0, D.tensorArrowGenerator X x (ofArrow a))) = _
    rw [D.extendTensorDiagonal_arrow, tensorArrowGenerator, D.extendTensorArrow_generator]
    let b := (⟨i, j, a⟩ : B)
    have he := D.pathVertex_closed i
    have hd := Y.leibniz_apply _ (p b (op (vertexIdempotent R j) • x)) (hp b _) (vertexIdempotent R i)
    rw [he, op_zero, zero_smul, smul_zero, add_zero, hpd b ha] at hd
    refine hd.trans ?_
    change op (vertexIdempotent R i) • f.val (D.coneArrowInput X (ofArrow a)
      (op (vertexIdempotent R j) • x)) = _
    rw [D.coneArrowInput_target, ← f.2.2]
    change f.val ((Res).rmodule.smul (op (vertexIdempotent R i))
      (D.coneArrowInput X (ofArrow a) x)) = _
    rw [D.coneArrowInput_source, D.coneArrowInput_apply]
  · rintro ⟨i, j, a⟩ ha x
    rw [D.coneArrowInput_apply]
    change (D.extendTensorDiagonal X Y hXzero hXoff (-1) 0 p
      (fun _ ↦ Submodule.zero_mem _) hp).val (0, D.tensorArrowGenerator X x (ofArrow a)) = 0
    rw [D.extendTensorDiagonal_arrow, tensorArrowGenerator, D.extendTensorArrow_generator,
      hp0 ⟨i, j, a⟩ ha, LinearMap.zero_apply, smul_zero]


omit [Module.Projective R X] in
theorem coneMap_zero_at_vertexTerm {s : ℤ} (f : D.ConeMap X Y s)
    (hv : ∀ x, f.val (D.coneVertexInput X x) = 0) (v : V) :
    f.val (v, 0) = 0 := by
  let F : V →ₗ[R] Y.M := f.val.comp (LinearMap.inl R V T)
  have hF : F = 0 := by
    apply D.tensoredVertex_hom_eq_zero X
    · intro b z
      have h := f.2.2 b.unop (z, 0)
      rw [op_unop] at h
      change f.val (D.tensorRightAction X D.diagonalVertex b z,
        D.tensorRightAction X D.diagonalArrow b 0) = _ at h
      have hz : D.tensorRightAction X D.diagonalArrow b 0 = 0 := by
        let : Module Aᵐᵒᵖ T := (tensorObj X D.diagonalArrow).moduleOp
        exact smul_zero b
      rw [hz] at h
      exact h
    · intro x
      have h := hv x
      rw [D.coneVertexInput_apply] at h
      exact h
  exact LinearMap.congr_fun hF v

include hXzero hXclosed in
omit [Module.Projective R X] in
private theorem coneMap_apply_d_arrow_of_zero_vertex {s : ℤ} (f : D.ConeMap X Y s)
    (hv : ∀ v : V, f.val (v, 0) = 0) (a : A) (x : X) :
    f.val ((Res).d (D.coneArrowInput X a x)) =
      -f.val (D.coneArrowInput X (D.algebra.d a) x) := by
  rw [D.coneArrowInput_apply, D.tensorDiagonalResolution_d_arrow X x (hXzero x) (hXclosed x)]
  let u := D.tensorArrowGenerator X x (D.algebra.d a)
  let v := D.tensorDiagonalBoundary X (D.tensorArrowGenerator X x a)
  change f.val (v, -u) = _
  have h : (v, -u) = ((v, 0) : (Res).M) - (0, u) := by
    apply Prod.ext
    · exact (sub_zero v).symm
    · exact (zero_sub u).symm
  rw [h, map_sub, hv, zero_sub, D.coneArrowInput_apply]

omit [Module.Projective R X] in
theorem coneArrowInput_zero (x : X) : D.coneArrowInput X (0 : A) x = 0 := by
  rw [D.coneArrowInput_apply, tensorArrowGenerator, map_zero, tmul_zero]
  rfl

omit [Module.Projective R X] in
theorem coneArrowInput_vertex (x : X) (i : Fin n) :
    D.coneArrowInput X (vertexIdempotent R i) x = 0 := by
  rw [D.coneArrowInput_apply, D.arrowGenerator_vertex]
  rfl

omit [Module.Projective R X] in
theorem coneArrowInput_mul (x : X) (a b : A) :
    D.coneArrowInput X (a * b) x =
      D.coneArrowInput X b (op a • x) +
        (Res).rmodule.smul (op b) (D.coneArrowInput X a x) := by
  rw [D.coneArrowInput_apply, D.coneArrowInput_apply, D.coneArrowInput_apply]
  apply Prod.ext
  · change 0 = 0 + D.tensorRightAction X D.diagonalVertex (op b) 0
    let : Module Aᵐᵒᵖ V := (tensorObj X D.diagonalVertex).moduleOp
    rw [show D.tensorRightAction X D.diagonalVertex (op b) 0 = 0 from smul_zero (op b)]
    exact (zero_add (0 : V)).symm
  · exact D.tensorArrowGenerator_mul X x a b

/-- Products of two degree-zero arrows in the ordered path algebra. -/
def quadraticArrowWords : Set A :=
  { y | ∃ b c : B, D.degree b.2.2 = 0 ∧ D.degree c.2.2 = 0 ∧ y = ofArrow b.2.2 * ofArrow c.2.2 }

omit [Module.Projective R X] in
private theorem coneMap_zero_at_quadratic {s : ℤ} (f : D.ConeMap X Y s)
    (hf : ∀ b : B, D.degree b.2.2 = 0 → ∀ x, f.val (D.coneArrowInput X (ofArrow b.2.2) x) = 0)
    (y : A) (hy : y ∈ Submodule.span R D.quadraticArrowWords) (x : X) :
    f.val (D.coneArrowInput X y x) = 0 := by
  let F : A →ₗ[R] Y.M := f.val.comp ((LinearMap.inr R V T).comp
    (((BalancedTensorProduct.mk R A) x).comp (arrowTensorDerivation R (Fin n))))
  have hF (a : A) : F a = f.val (D.coneArrowInput X a x) := by
    rw [D.coneArrowInput_apply]
    change f.val (0, (BalancedTensorProduct.mk R A) x
      (arrowTensorDerivation R (Fin n) a)) = _
    rw [BalancedTensorProduct.mk_apply]
  have hsub : Submodule.span R D.quadraticArrowWords ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro a ⟨b, c, hb, hc, rfl⟩
    change F (ofArrow b.2.2 * ofArrow c.2.2) = 0
    rw [hF, D.coneArrowInput_mul, map_add, hf c hc]
    have h := f.2.2 (ofArrow c.2.2) (D.coneArrowInput X (ofArrow b.2.2) x)
    change f.val ((Res).rmodule.smul (op (ofArrow c.2.2))
        (D.coneArrowInput X (ofArrow b.2.2) x)) = _ at h
    rw [h, hf b hb, smul_zero, add_zero]
  exact (hF y).symm.trans (LinearMap.mem_ker.mp (hsub hy))


/-- Products of two arrows satisfying a predicate. -/
def wordsOf (P : B → Prop) : Set A :=
  { y | ∃ b c : B, P b ∧ P c ∧ y = ofArrow b.2.2 * ofArrow c.2.2 }

omit [Module.Projective R X] in
private theorem coneMap_zero_at_words {s : ℤ} (f : D.ConeMap X Y s) (P : B → Prop)
    (hf : ∀ b : B, P b → ∀ x, f.val (D.coneArrowInput X (ofArrow b.2.2) x) = 0)
    (y : A) (hy : y ∈ Submodule.span R (wordsOf (R := R) P)) (x : X) :
    f.val (D.coneArrowInput X y x) = 0 := by
  let F : A →ₗ[R] Y.M := f.val.comp ((LinearMap.inr R V T).comp
    (((BalancedTensorProduct.mk R A) x).comp (arrowTensorDerivation R (Fin n))))
  have hF (a : A) : F a = f.val (D.coneArrowInput X a x) := by
    rw [D.coneArrowInput_apply]
    change f.val (0, (BalancedTensorProduct.mk R A) x
      (arrowTensorDerivation R (Fin n) a)) = _
    rw [BalancedTensorProduct.mk_apply]
  have hsub : Submodule.span R (wordsOf (R := R) P) ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro a ⟨b, c, hb, hc, rfl⟩
    change F (ofArrow b.2.2 * ofArrow c.2.2) = 0
    rw [hF, D.coneArrowInput_mul, map_add, hf c hc]
    have h := f.2.2 (ofArrow c.2.2) (D.coneArrowInput X (ofArrow b.2.2) x)
    change f.val ((Res).rmodule.smul (op (ofArrow c.2.2))
        (D.coneArrowInput X (ofArrow b.2.2) x)) = _ at h
    rw [h, hf b hb, smul_zero, add_zero]
  exact (hF y).symm.trans (LinearMap.mem_ker.mp (hsub hy))

/-- Arrows satisfying a predicate. -/
def arrowsOf (P : B → Prop) : Set A := { y | ∃ b : B, P b ∧ y = ofArrow b.2.2 }

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] in
theorem span_wordsOf_le_adjoin (P : B → Prop) :
    Submodule.span R (wordsOf (R := R) P) ≤
      (NonUnitalAlgebra.adjoin R (arrowsOf (R := R) P)).toSubmodule := by
  apply Submodule.span_le.mpr
  rintro y ⟨b, c, hb, hc, rfl⟩
  exact (NonUnitalAlgebra.adjoin R (arrowsOf (R := R) P)).mul_mem
    (NonUnitalAlgebra.subset_adjoin R ⟨b, hb, rfl⟩)
    (NonUnitalAlgebra.subset_adjoin R ⟨c, hc, rfl⟩)

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] in
theorem adjoin_arrowsOf_mono {P Q : B → Prop} (h : ∀ b, P b → Q b) :
    NonUnitalAlgebra.adjoin R (arrowsOf (R := R) P) ≤ NonUnitalAlgebra.adjoin R (arrowsOf (R := R) Q) :=
  NonUnitalAlgebra.adjoin_mono (fun _ ⟨b, hb, e⟩ ↦ ⟨b, h b hb, e⟩)

omit [Module.Projective R X] in
theorem coneMap_zero_at_adjoin {s : ℤ} (f : D.ConeMap X Y s) (P : B → Prop)
    (hf : ∀ b : B, P b → ∀ x, f.val (D.coneArrowInput X (ofArrow b.2.2) x) = 0)
    (y : A) (hy : y ∈ NonUnitalAlgebra.adjoin R (arrowsOf (R := R) P)) (x : X) :
    f.val (D.coneArrowInput X y x) = 0 := by
  induction hy using NonUnitalAlgebra.adjoin_induction generalizing x with
  | mem y hy =>
    obtain ⟨b, hb, rfl⟩ := hy
    exact hf b hb x
  | zero =>
    rw [D.coneArrowInput_apply]
    have h : D.tensorArrowGenerator X x 0 = 0 := by
      unfold tensorArrowGenerator
      rw [map_zero, tmul_zero]
    rw [h]
    exact f.val.map_zero
  | add y z _ _ hy hz =>
    have h : D.coneArrowInput X (y + z) x = D.coneArrowInput X y x + D.coneArrowInput X z x := by
      rw [D.coneArrowInput_apply, D.coneArrowInput_apply, D.coneArrowInput_apply]
      apply Prod.ext
      · exact (add_zero 0).symm
      · unfold tensorArrowGenerator
        rw [map_add, BalancedTensorProduct.tmul_add]
        rfl
    rw [h, map_add, hy, hz, add_zero]
  | smul c y _ hy =>
    have h : D.coneArrowInput X (c • y) x = c • D.coneArrowInput X y x := by
      rw [D.coneArrowInput_apply, D.coneArrowInput_apply]
      apply Prod.ext
      · exact (smul_zero c).symm
      · unfold tensorArrowGenerator
        rw [map_smul, BalancedTensorProduct.tmul_smul]
        rfl
    rw [h, map_smul, hy, smul_zero]
  | mul y z _ _ hy hz =>
    rw [D.coneArrowInput_mul, map_add, hz]
    have h := f.2.2 z (D.coneArrowInput X y x)
    change f.val ((Res).rmodule.smul (op z) (D.coneArrowInput X y x)) = _ at h
    rw [h, hy, smul_zero, add_zero]

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] in
variable (R) in
/-- The span of the vertex idempotents and of the nonunital subalgebra generated by the
arrows satisfying a predicate. The arrows met by an element of it all satisfy the predicate. -/
def rankSpan (P : B → Prop) : Submodule R A :=
  (NonUnitalAlgebra.adjoin R (arrowsOf (R := R) P)).toSubmodule ⊔
    Submodule.span R (Set.range (vertexIdempotent R : Fin n → A))

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] in
theorem mem_rankSpan_of_adjoin {P : B → Prop} {y : A}
    (hy : y ∈ NonUnitalAlgebra.adjoin R (arrowsOf (R := R) P)) : y ∈ rankSpan R P :=
  Submodule.mem_sup_left hy

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] in
theorem rankSpan_mono {P Q : B → Prop} (h : ∀ b, P b → Q b) : rankSpan R P ≤ rankSpan R Q :=
  sup_le_sup_right (fun _ hy ↦ adjoin_arrowsOf_mono h hy) _

omit [Module.Projective R X] in
/-- A map vanishing on the inputs of the arrows satisfying `P` vanishes on the inputs of the
rank span of `P`: the vertex idempotents have no arrow derivative. -/
theorem coneMap_zero_at_rankSpan {s : ℤ} (f : D.ConeMap X Y s) (P : B → Prop)
    (hf : ∀ b : B, P b → ∀ x, f.val (D.coneArrowInput X (ofArrow b.2.2) x) = 0)
    (y : A) (hy : y ∈ rankSpan R P) (x : X) :
    f.val (D.coneArrowInput X y x) = 0 := by
  have hadd (y z : A) :
      D.coneArrowInput X (y + z) x = D.coneArrowInput X y x + D.coneArrowInput X z x := by
    rw [D.coneArrowInput_apply, D.coneArrowInput_apply, D.coneArrowInput_apply]
    apply Prod.ext
    · exact (add_zero 0).symm
    · unfold tensorArrowGenerator
      rw [map_add, BalancedTensorProduct.tmul_add]
      rfl
  have hspan : ∀ z ∈ Submodule.span R (Set.range (vertexIdempotent R : Fin n → A)),
      f.val (D.coneArrowInput X z x) = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [D.coneArrowInput_apply, D.arrowGenerator_vertex]
      exact f.val.map_zero
    | zero =>
      rw [D.coneArrowInput_apply]
      have h : D.tensorArrowGenerator X x 0 = 0 := by
        unfold tensorArrowGenerator
        rw [map_zero, tmul_zero]
      rw [h]
      exact f.val.map_zero
    | add y z _ _ hy hz => rw [hadd, map_add, hy, hz, add_zero]
    | smul c y _ hy =>
      have h : D.coneArrowInput X (c • y) x = c • D.coneArrowInput X y x := by
        rw [D.coneArrowInput_apply, D.coneArrowInput_apply]
        apply Prod.ext
        · exact (smul_zero c).symm
        · unfold tensorArrowGenerator
          rw [map_smul, BalancedTensorProduct.tmul_smul]
          rfl
      rw [h, map_smul, hy, smul_zero]
  obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.mp hy
  rw [hadd, map_add, D.coneMap_zero_at_adjoin X Y f P hf y1 hy1 x, hspan y2 hy2, zero_add]

section General

variable (μ : (Σ i j : Fin n, i ⟶ j) → ℕ)
  (hμ : ∀ b : (Σ i j : Fin n, i ⟶ j), D.algebra.d (ofArrow b.2.2) ∈
    NonUnitalAlgebra.adjoin R (arrowsOf (R := R) (fun c ↦ μ c < μ b)))

omit [Module.Projective R X] in
theorem coneResidual_add_apply (f : D.ConeMap X Y 0) (h h' : D.ConeMap X Y (-1))
    (z : (Res).M) :
    (D.coneResidual X Y f (h + h')).val z =
      (D.coneResidual X Y (D.coneResidual X Y f h) h').val z := by
  rw [coneResidual_apply, coneResidual_apply, coneResidual_apply]
  change f.val z - (Y.d (h.val z + h'.val z) + (h.val ((Res).d z) + h'.val ((Res).d z))) = _
  rw [map_add]
  abel

include hXzero hXoff hXclosed hY hμ in
private theorem exists_cone_homotopy_upto (f : D.ConeMap X Y 0) (hf : D.ConeClosed X Y f) :
    ∀ N : ℕ, ∃ h : D.ConeMap X Y (-1),
      (∀ x : X, (D.coneResidual X Y f h).val (D.coneVertexInput X x) = 0) ∧
      (∀ b : B, μ b < N → ∀ x : X,
        (D.coneResidual X Y f h).val (D.coneArrowInput X (ofArrow b.2.2) x) = 0) := by
  intro N
  induction N with
  | zero =>
    obtain ⟨h, hh⟩ := D.exists_kill_vertices X Y hXzero hXoff hXclosed hY f hf
    exact ⟨h, hh, fun b hb ↦ absurd hb (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨h, hvert, harr⟩ := ih
    let g := D.coneResidual X Y f h
    have hg := D.coneResidual_closed X Y f hf h
    have hgv (v : V) : g.val (v, 0) = 0 := D.coneMap_zero_at_vertexTerm X Y g hvert v
    have hcyc (b : B) (hb : μ b = N) (x : X) :
        Y.d (g.val (D.coneArrowInput X (ofArrow b.2.2) x)) = 0 := by
      rw [show D.ConeClosed X Y g from hg,
        D.coneMap_apply_d_arrow_of_zero_vertex X Y hXzero hXclosed g hgv]
      rw [D.coneMap_zero_at_adjoin X Y g (fun c ↦ μ c < μ b)
        (fun c hc ↦ harr c (hb ▸ hc)) _ (hμ b) x, neg_zero]
    obtain ⟨hA, hAv, hAd, hAoff⟩ :=
      D.exists_arrow_primitives X Y hXzero hXoff hY (fun b ↦ μ b = N) g hcyc
    have hAsmall (b : B) (hb : μ b < N) (x : X) :
        hA.val (D.coneArrowInput X (ofArrow b.2.2) x) = 0 :=
      hAoff b (Nat.ne_of_lt hb) x
    refine ⟨h + hA, fun x ↦ ?_, fun b hb x ↦ ?_⟩
    · rw [coneResidual_add_apply, coneResidual_apply, hvert]
      have hd := D.tensorDiagonalResolution_d_vertex X x (hXzero x) (hXclosed x)
      rw [D.coneVertexInput_apply, hd, map_zero, hAv, map_zero, add_zero, sub_zero]
    · rw [coneResidual_add_apply, coneResidual_apply,
        D.coneMap_apply_d_arrow_of_zero_vertex X Y hXzero hXclosed hA hAv]
      have hsmall : D.algebra.d (ofArrow b.2.2) ∈
          NonUnitalAlgebra.adjoin R (arrowsOf (R := R) (fun c ↦ μ c < N)) :=
        adjoin_arrowsOf_mono (fun c hc ↦ by omega) (hμ b)
      rw [D.coneMap_zero_at_adjoin X Y hA (fun c ↦ μ c < N) hAsmall _ hsmall x, neg_zero,
        add_zero]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | heq
      · rw [harr b hlt x, hAsmall b hlt x, map_zero, sub_zero]
      · rw [hAd b heq x, sub_self]

include hXzero hXoff hXclosed hY hμ in
private theorem exists_cone_homotopy_general (N : ℕ) (hN : ∀ b : B, μ b < N)
    (f : D.ConeMap X Y 0) (hf : D.ConeClosed X Y f) :
    ∃ h : D.ConeMap X Y (-1), ∀ z : (Res).M, f.val z = Y.d (h.val z) + h.val ((Res).d z) := by
  obtain ⟨h, hv, ha⟩ := D.exists_cone_homotopy_upto X Y hXzero hXoff hXclosed hY μ hμ f hf N
  have hr : D.coneResidual X Y f h = 0 := by
    apply D.tensorDiagonal_homogeneousMap_eq_zero X Y
    · intro x
      have hh := hv x
      rwa [D.coneVertexInput_apply] at hh
    · intro i j a x
      have hh := ha ⟨i, j, a⟩ (hN _) x
      rwa [D.coneArrowInput_apply] at hh
  refine ⟨h, fun z ↦ ?_⟩
  have hz := congrArg (fun g : D.ConeMap X Y 0 ↦ g.val z) hr
  change (D.coneResidual X Y f h).val z = 0 at hz
  rw [coneResidual_apply] at hz
  exact sub_eq_zero.mp hz

end General

variable (hdegree : ∀ b : (Σ i j : Fin n, i ⟶ j), D.degree b.2.2 = 0 ∨ D.degree b.2.2 = -1)
  (hzero : ∀ b : (Σ i j : Fin n, i ⟶ j), D.degree b.2.2 = 0 → D.algebra.d (ofArrow b.2.2) = 0)
  (hquad : ∀ b : (Σ i j : Fin n, i ⟶ j), D.degree b.2.2 = -1 →
    D.algebra.d (ofArrow b.2.2) ∈ Submodule.span R D.quadraticArrowWords)

include hXzero hXoff hXclosed hY hdegree hzero hquad in
private theorem exists_cone_homotopy (f : D.ConeMap X Y 0) (hf : D.ConeClosed X Y f) :
    ∃ h : D.ConeMap X Y (-1), ∀ z : (Res).M, f.val z = Y.d (h.val z) + h.val ((Res).d z) := by
  obtain ⟨hV, hVzero⟩ := D.exists_kill_vertices X Y hXzero hXoff hXclosed hY f hf
  let fv := D.coneResidual X Y f hV
  have hfv := D.coneResidual_closed X Y f hf hV
  have hv (v : V) : fv.val (v, 0) = 0 := D.coneMap_zero_at_vertexTerm X Y fv hVzero v
  have hAcycle (b : B) (hb : D.degree b.2.2 = 0) (x : X) :
      Y.d (fv.val (D.coneArrowInput X (ofArrow b.2.2) x)) = 0 := by
    rw [show D.ConeClosed X Y fv from hfv,
      D.coneMap_apply_d_arrow_of_zero_vertex X Y hXzero hXclosed fv hv,
      hzero b hb, D.coneArrowInput_zero, map_zero, neg_zero]
  obtain ⟨hA, hAv, hAd, hAoff⟩ :=
    D.exists_arrow_primitives X Y hXzero hXoff hY (fun b ↦ D.degree b.2.2 = 0) fv hAcycle
  let fa := D.coneResidual X Y fv hA
  have hfa := D.coneResidual_closed X Y fv hfv hA
  have hav (x : X) :
      fa.val (D.coneVertexInput X x) = 0 := by
    rw [coneResidual_apply, hVzero]
    have hd := D.tensorDiagonalResolution_d_vertex X x (hXzero x) (hXclosed x)
    rw [D.coneVertexInput_apply, hd, map_zero, hAv, map_zero, add_zero, sub_zero]
  have hv' := D.coneMap_zero_at_vertexTerm X Y fa (hav)
  have ha (b : B) (hb : D.degree b.2.2 = 0) (x : X) :
      fa.val (D.coneArrowInput X (ofArrow b.2.2) x) = 0 := by
    rw [coneResidual_apply, hAd b hb,
      D.coneMap_apply_d_arrow_of_zero_vertex X Y hXzero hXclosed hA hAv,
      hzero b hb, D.coneArrowInput_zero, map_zero, neg_zero, add_zero, sub_self]
  have hRcycle (b : B) (hb : D.degree b.2.2 = -1) (x : X) :
      Y.d (fa.val (D.coneArrowInput X (ofArrow b.2.2) x)) = 0 := by
    rw [show D.ConeClosed X Y fa from hfa,
      D.coneMap_apply_d_arrow_of_zero_vertex X Y hXzero hXclosed fa hv',
      D.coneMap_zero_at_quadratic X Y fa ha _ (hquad b hb) x, neg_zero]
  obtain ⟨hR, hRv, hRd, hRoff⟩ :=
    D.exists_arrow_primitives X Y hXzero hXoff hY (fun b ↦ D.degree b.2.2 = -1) fa hRcycle
  let fr := D.coneResidual X Y fa hR
  have hfrv (x : X) : fr.val (D.coneVertexInput X x) = 0 := by
    rw [coneResidual_apply, hav]
    have hd := D.tensorDiagonalResolution_d_vertex X x (hXzero x) (hXclosed x)
    rw [D.coneVertexInput_apply, hd, map_zero, hRv, map_zero, add_zero, sub_zero]
  have hRforward (b : B) (hb : D.degree b.2.2 = 0) (x : X) :
      hR.val (D.coneArrowInput X (ofArrow b.2.2) x) = 0 :=
    hRoff b (by rw [hb]; decide) x
  have hfra (b : B) (x : X) : fr.val (D.coneArrowInput X (ofArrow b.2.2) x) = 0 := by
    rw [coneResidual_apply,
      D.coneMap_apply_d_arrow_of_zero_vertex X Y hXzero hXclosed hR hRv]
    rcases hdegree b with hb | hb
    · rw [ha b hb, hRforward b hb, hzero b hb, D.coneArrowInput_zero]
      rw [Y.d.map_zero, hR.val.map_zero, neg_zero, add_zero, sub_zero]
    · rw [hRd b hb, D.coneMap_zero_at_quadratic X Y hR hRforward _ (hquad b hb) x,
        neg_zero, add_zero, sub_self]
  have hfr : fr = 0 := by
    apply D.tensorDiagonal_homogeneousMap_eq_zero X Y
    · intro x
      have hh := hfrv x
      rwa [D.coneVertexInput_apply] at hh
    · intro i j a x
      have hh := hfra ⟨i, j, a⟩ x
      rwa [D.coneArrowInput_apply] at hh
  refine ⟨hV + hA + hR, fun z ↦ ?_⟩
  have hz := congrArg (fun g : D.ConeMap X Y 0 ↦ g.val z) hfr
  change fr.val z = 0 at hz
  change (D.coneResidual X Y (D.coneResidual X Y (D.coneResidual X Y f hV) hA) hR).val z = 0 at hz
  rw [coneResidual_apply, coneResidual_apply, coneResidual_apply] at hz
  change f.val z =
    Y.d (hV.val z + hA.val z + hR.val z) +
      (hV.val ((Res).d z) + hA.val ((Res).d z) + hR.val ((Res).d z))
  rw [map_add, map_add]
  have he := sub_eq_zero.mp hz
  have he' := sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp he)
  rw [he']
  abel

include hXzero hXoff hXclosed hdegree hzero hquad in
/-- With an ordinary projective source and a differential made of quadratic
words in degree-zero arrows, the small cone is homotopically projective. -/
theorem tensorDiagonal_leftOrthogonal :
    (acyclic' D.algebra).leftOrthogonal ((toHomotopyCategory D.algebra).obj Res) := by
  refine (General.leftOrthogonal_acyclic_iff Res).2 ?_
  intro Y' hY' f
  let F : D.ConeMap X Y' 0 := ⟨f.toFun,
    fun p x hx ↦ by simpa only [add_zero] using f.map_grading p x hx,
    fun a x ↦ f.map_smul x a⟩
  have hf : D.ConeClosed X Y' F := fun z ↦ (LinearMap.congr_fun f.map_d z).symm
  obtain ⟨h, hh⟩ := D.exists_cone_homotopy X Y' hXzero hXoff hXclosed hY'
    hdegree hzero hquad F hf
  apply (General.isNullHomotopic_iff_homotopic_zero f).mp
  let l : (Res).M →ₗ[D.algebra.Aᵐᵒᵖ] Y'.M :=
    { toFun := h.val
      map_add' := map_add _
      map_smul' a x := by
        have he := h.2.2 a.unop x
        rw [op_unop] at he
        exact he }
  refine ⟨l, ?_, hh⟩
  intro p x hx
  change h.val x ∈ Y'.grading (p - 1)
  simpa only [sub_eq_add_neg] using h.2.1 p x hx

include hXzero hXoff hXclosed in
/-- With an ordinary projective source concentrated in degree zero, the small cone
is homotopically projective as soon as each arrow's boundary lies in the nonunital
subalgebra generated by the arrows of smaller rank. -/
theorem tensorDiagonal_leftOrthogonal_of_adjoin (μ : (Σ i j : Fin n, i ⟶ j) → ℕ)
    (hμ : ∀ b : (Σ i j : Fin n, i ⟶ j), D.algebra.d (ofArrow b.2.2) ∈
      NonUnitalAlgebra.adjoin R (arrowsOf (R := R) (fun c ↦ μ c < μ b)))
    (N : ℕ) (hN : ∀ b : (Σ i j : Fin n, i ⟶ j), μ b < N) :
    (acyclic' D.algebra).leftOrthogonal ((toHomotopyCategory D.algebra).obj Res) := by
  refine (General.leftOrthogonal_acyclic_iff Res).2 ?_
  intro Y' hY' f
  let F : D.ConeMap X Y' 0 := ⟨f.toFun,
    fun p x hx ↦ by simpa only [add_zero] using f.map_grading p x hx,
    fun a x ↦ f.map_smul x a⟩
  have hf : D.ConeClosed X Y' F := fun z ↦ (LinearMap.congr_fun f.map_d z).symm
  obtain ⟨h, hh⟩ := D.exists_cone_homotopy_general X Y' hXzero hXoff hXclosed hY' μ hμ N hN F hf
  apply (General.isNullHomotopic_iff_homotopic_zero f).mp
  let l : (Res).M →ₗ[D.algebra.Aᵐᵒᵖ] Y'.M :=
    { toFun := h.val
      map_add' := map_add _
      map_smul' a x := by
        have he := h.2.2 a.unop x
        rw [op_unop] at he
        exact he }
  refine ⟨l, ?_, hh⟩
  intro p x hx
  change h.val x ∈ Y'.grading (p - 1)
  simpa only [sub_eq_add_neg] using h.2.1 p x hx

include hXzero hXoff hXclosed in
/-- With an ordinary projective source concentrated in degree zero, the small cone
is homotopically projective as soon as each arrow's boundary is a combination of
products of two arrows of smaller rank. -/
theorem tensorDiagonal_leftOrthogonal_of_rank (μ : (Σ i j : Fin n, i ⟶ j) → ℕ)
    (hμ : ∀ b : (Σ i j : Fin n, i ⟶ j),
      D.algebra.d (ofArrow b.2.2) ∈ Submodule.span R (wordsOf (R := R) (fun c ↦ μ c < μ b)))
    (N : ℕ) (hN : ∀ b : (Σ i j : Fin n, i ⟶ j), μ b < N) :
    (acyclic' D.algebra).leftOrthogonal ((toHomotopyCategory D.algebra).obj Res) :=
  D.tensorDiagonal_leftOrthogonal_of_adjoin X hXzero hXoff hXclosed μ
    (fun b ↦ span_wordsOf_le_adjoin _ (hμ b)) N hN

end IntegralARC.Lift.QuiverDGData
