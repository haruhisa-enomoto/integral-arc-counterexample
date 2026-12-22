module

public import IntegralARC.Lift.QuiverDiagonalSplit
public import TauCeti.Algebra.Homology.DG.Bimodule.TensorProduct.Functor
public import TauCeti.Algebra.Homology.DG.Bimodule.Scalar
public import StacksFrontier.Algebra.DifferentialGraded.Module.CanonicalDeltaFunctor
import StacksFrontier.Algebra.DifferentialGraded.Module.CompactFiniteCellFiltration.DirectSums

/-! # The small quiver diagonal after tensoring with a right module -/

@[expose] public noncomputable section

namespace IntegralARC.Lift.QuiverDGData

open TauCeti TauCeti.PathAlgebra CategoryTheory CategoryTheory.Limits
open DGBimoduleCat BalancedTensorProduct QuiverDiagonalTerms

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {n : ℕ} [Quiver (Fin n)]
  [∀ i j : Fin n, DecidableEq (i ⟶ j)] (D : QuiverDGData R (n := n))

local notation "A" => pathAlgebra R (Fin n)

variable {S : Type} [Ring S] [Algebra R S] {gr : ℤ → Submodule R S}
  [GradedAlgebra gr] {d : S →ₗ[R] S} {hS : IsDGAlgebra gr d}
  (X : DGBimoduleCat.{0,0,0,0} hS D.pathIsDG)

/-- A right module underlying a DG bimodule in the Stacks conventions. -/
abbrev diagonalTensorRight (M : DGBimoduleCat.{0,0,0,0} hS D.pathIsDG) :
    DifferentialGradedModule D.algebra where
  M := M.carrier
  grading := M.grading
  d := M.differential
  d_comp_d := LinearMap.ext M.isDGRightModule.sq_zero
  d_mem _ _ hx := M.isDGRightModule.isHomogeneous.map_mem hx
  leibniz _ _ _ a hx _ := M.isDGRightModule.leibniz hx a
  smul_mem _ _ _ _ hx ha := op_smul_mem_of_mem_graded ha hx

/-- Regard a strict bimodule map as a right module map. -/
def diagonalTensorRightMap {M N : DGBimoduleCat.{0,0,0,0} hS D.pathIsDG} (f : M ⟶ N) :
    D.diagonalTensorRight M ⟶ D.diagonalTensorRight N where
  toFun := f.val.toLinearMap.restrictScalars R
  map_smul x a := map_smul f (MulOpposite.op a) x
  map_grading _ _ hz := f.val.map_mem' hz
  map_d := LinearMap.ext fun z ↦ (DGBimoduleCat.map_d f z).symm

abbrev tensorDiagonalBoundary := tensorMap (𝟙 X) D.diagonalBoundary

abbrev tensorDiagonalMultiply := tensorMap (𝟙 X) D.diagonalMultiply

private def leftSectionOnUnit : D.diagonalUnit →ₗ[A] D.diagonalVertex where
  toFun z := D.diagonalLeftSection z.down
  map_add' x y := D.diagonalLeftSection.map_add x.down y.down
  map_smul' a x := by
    change D.diagonalLeftSection ((a • x).down) = a • D.diagonalLeftSection x.down
    rw [tensorUnit_smul_down]
    exact D.diagonalLeftSection.map_smul a x.down

private def tensorSection : tensorObj X D.diagonalUnit →ₗ[R] tensorObj X D.diagonalVertex :=
  BalancedTensorProduct.map LinearMap.id ((D.leftSectionOnUnit).restrictScalars R)
    (fun _ _ ↦ rfl) (fun a z ↦ D.leftSectionOnUnit.map_smul a z)

private def tensorRetract : tensorObj X D.diagonalVertex →ₗ[R] tensorObj X D.diagonalArrow :=
  BalancedTensorProduct.map LinearMap.id ((D.diagonalLeftRetract).restrictScalars R)
    (fun _ _ ↦ rfl) (fun a z ↦ D.diagonalLeftRetract.map_smul a z)

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] in
private theorem tensorSection_tmul (x : X) (u : D.diagonalUnit) :
    D.tensorSection X (tmul R A x u) = tmul R A x (D.diagonalLeftSection u.down) :=
  BalancedTensorProduct.map_tmul _ _ _ _ x u

private theorem tensorRetract_tmul (x : X) (v : D.diagonalVertex) :
    D.tensorRetract X (tmul R A x v) = tmul R A x (D.diagonalLeftRetract v) :=
  BalancedTensorProduct.map_tmul _ _ _ _ x v

private theorem tensorBoundary_tmul (x : X) (t : D.diagonalArrow) :
    D.tensorDiagonalBoundary X (tmul R A x t) = tmul R A x (D.diagonalBoundary t) := by
  have h := tensorMap_tmul (𝟙 X) D.diagonalBoundary x t
  exact h.trans (congrArg (fun a ↦ tmul R A a (D.diagonalBoundary t)) (DGBimoduleCat.id_apply X x))

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] in
private theorem tensorMultiply_tmul (x : X) (v : D.diagonalVertex) :
    D.tensorDiagonalMultiply X (tmul R A x v) = tmul R A x (D.diagonalMultiply v) := by
  have h := tensorMap_tmul (𝟙 X) D.diagonalMultiply x v
  exact h.trans (congrArg (fun a ↦ tmul R A a (D.diagonalMultiply v)) (DGBimoduleCat.id_apply X x))

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] in
private theorem tensorMultiply_section (z : tensorObj X D.diagonalUnit) :
    D.tensorDiagonalMultiply X (D.tensorSection X z) = z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht x u =>
    rw [D.tensorSection_tmul, D.tensorMultiply_tmul]
    have he : D.diagonalMultiply (D.diagonalLeftSection u.down) = u :=
      ULift.ext (D.diagonalMultiply_leftSection u.down)
    rw [he]
  | ha x y hx hy => simp only [map_add, hx, hy]

private theorem tensorRetract_boundary (z : tensorObj X D.diagonalArrow) :
    D.tensorRetract X (D.tensorDiagonalBoundary X z) = z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht x t =>
    rw [D.tensorBoundary_tmul, D.tensorRetract_tmul]
    rw [D.diagonalLeftRetract_boundary]
  | ha x y hx hy => simp only [map_add, hx, hy]

private theorem tensorBoundary_retract (z : tensorObj X D.diagonalVertex) :
    D.tensorDiagonalBoundary X (D.tensorRetract X z) =
      z - D.tensorSection X (D.tensorDiagonalMultiply X z) := by
  induction z using BalancedTensorProduct.induction_on with
  | ht x v =>
    rw [D.tensorRetract_tmul, D.tensorBoundary_tmul, D.tensorMultiply_tmul, D.tensorSection_tmul]
    change tmul R A x (D.diagonalBoundary (D.diagonalLeftRetract v)) =
      tmul R A x v - tmul R A x (D.diagonalLeftSection (D.diagonalLeftMultiply v))
    rw [D.diagonalBoundary_leftRetract, ← tmul_sub]
  | ha x y hx hy =>
    simp only [map_add, hx, hy]
    abel

private theorem tensorBoundary_comp_tensorMultiply :
    D.tensorDiagonalBoundary X ≫ D.tensorDiagonalMultiply X = 0 := by
  rw [tensorDiagonalBoundary, tensorDiagonalMultiply, ← tensorMap_comp,
    arrowTensorDGBimoduleBoundary_comp_vertexTensorDGBimoduleMul, tensorMap_zero_right]

/-- Tensoring the generator sequence with any DG right module gives a short exact
sequence in the right module category. -/
abbrev tensorDiagonalSequence : ShortComplex (DifferentialGradedModule D.algebra) :=
  ShortComplex.mk (D.diagonalTensorRightMap (D.tensorDiagonalBoundary X))
    (D.diagonalTensorRightMap (D.tensorDiagonalMultiply X)) (by
      apply DifferentialGradedModule.Hom.ext
      apply LinearMap.ext
      intro z
      change D.tensorDiagonalMultiply X (D.tensorDiagonalBoundary X z) = 0
      have h := congrArg (fun f : tensorObj X D.diagonalArrow ⟶ tensorObj X D.diagonalUnit ↦ f z)
        (D.tensorBoundary_comp_tensorMultiply X)
      have hh := DGBimoduleCat.comp_apply (D.tensorDiagonalBoundary X) (D.tensorDiagonalMultiply X) z
      have hz := DGBimoduleCat.zero_apply (M := tensorObj X D.diagonalArrow)
        (N := tensorObj X D.diagonalUnit) z
      exact hh.symm.trans (h.trans hz))

theorem tensorDiagonalSequence_shortExact : (D.tensorDiagonalSequence X).ShortExact := by
  let T := D.tensorDiagonalSequence X
  have hinj : Function.Injective T.f.toFun :=
    (show Function.LeftInverse (D.tensorRetract X) (D.tensorDiagonalBoundary X) from
      D.tensorRetract_boundary X).injective
  have hsurj : Function.Surjective T.g.toFun :=
    (show Function.RightInverse (D.tensorSection X) (D.tensorDiagonalMultiply X) from
      D.tensorMultiply_section X).surjective
  have hex (z : T.X₂.M) : T.g.toFun z = 0 ↔ ∃ x, T.f.toFun x = z := by
    constructor
    · intro hz
      refine ⟨D.tensorRetract X z, ?_⟩
      have hu := D.tensorBoundary_retract X z
      change D.tensorDiagonalMultiply X z = 0 at hz
      rw [hz, map_zero] at hu
      exact hu.trans (sub_zero (z : tensorObj X D.diagonalVertex))
    · rintro ⟨x, rfl⟩
      exact congrArg (fun f : T.X₁ ⟶ T.X₃ ↦ f.toFun x) T.zero
  apply ShortComplex.ShortExact.mk'
  · rw [T.exact_iff_mono_cokernel_desc]
    let e := DifferentialGradedModule.cokernelIsoOfExact T.f T.g hsurj hex
    have h : cokernel.desc T.f T.g T.zero = e.hom := by
      apply (cancel_epi (cokernel.π T.f)).mp
      rw [cokernel.π_desc, DifferentialGradedModule.cokernelIsoOfExact_π]
    rw [h]
    infer_instance
  · exact DifferentialGradedModule.mono_of_injective T.f hinj
  · exact DifferentialGradedModule.epi_of_surjective T.g hsurj

/-- The small resolution is the cone of the tensored generator boundary. -/
abbrev tensorDiagonalResolution := DifferentialGradedModule.coneObject (D.tensorDiagonalSequence X).f

/-- The augmentation of the small cone resolution is a quasi-isomorphism. -/
theorem tensorDiagonalResolution_augmentation :
    QuasiIso ((DifferentialGradedModule.forgetToCochainComplex D.algebra).map
      (DifferentialGradedModule.coneDescShortComplex (D.tensorDiagonalSequence X))) :=
  DifferentialGradedModule.quasiIso_coneDescShortComplex (D.tensorDiagonalSequence X)
    (D.tensorDiagonalSequence_shortExact X)

section RightModules

open DifferentialGradedModule

/-- A Stacks right DG module with the scalar left action used in the
balanced tensor product. -/
abbrev diagonalBimoduleOfRight (Y : DifferentialGradedModule.{0,0,0} D.algebra) :
    DGBimoduleCat.{0,0,0,0} (isDGAlgebra_trivialGrading R) D.pathIsDG := by
  letI : Module Aᵐᵒᵖ Y.M := Y.rmodule
  letI : IsScalarTower R Aᵐᵒᵖ Y.M := Y.isScalarTower
  letI : SetLike.GradedSMul
      (InternalGrading.ofDecomposition (gradeBy R D.degree)).opposite.piece Y.grading := ⟨by
      intro i j a y ha hy
      rw [vadd_eq_add, add_comm]
      rw [InternalGrading.mem_opposite_piece_iff, InternalGrading.ofDecomposition_piece] at ha
      exact Y.smul_mem j i y a.unop hy ha⟩
  let M : DGRightModuleCat.{0,0,0} D.pathIsDG :=
    DGRightModuleCat.of (M := Y.M) (ℳ := Y.grading) (dM := Y.d)
      { isHomogeneous := LinearMap.isHomogeneous_def.mpr fun i y hy ↦ Y.d_mem i y hy
        sq_zero := fun y ↦ LinearMap.congr_fun Y.d_comp_d y
        leibniz := by
          intro i y hy a
          induction a using DirectSum.Decomposition.inductionOn (gradeBy R D.degree) with
          | zero =>
            change Y.d (MulOpposite.op (0 : A) • y) = _
            simp
          | add a b ha hb =>
            change Y.d (MulOpposite.op (a + b) • y) = _
            simp only [MulOpposite.op_add, add_smul, map_add, ha, hb, smul_add]
            abel
          | homogeneous a => exact Y.leibniz i _ y a.val hy a.property }
  exact M.toScalarBimodule

/-- The cone resolution of the right module in the Stacks conventions. -/
abbrev rightDiagonalResolution (Y : DifferentialGradedModule.{0,0,0} D.algebra) :=
  D.tensorDiagonalResolution (D.diagonalBimoduleOfRight Y)

/-- The comparison from the small cone resolution to the given right module. -/
def rightDiagonalAugmentation (Y : DifferentialGradedModule.{0,0,0} D.algebra) :
    D.rightDiagonalResolution Y ⟶ Y :=
  coneDescShortComplex (D.tensorDiagonalSequence (D.diagonalBimoduleOfRight Y)) ≫
    D.diagonalTensorRightMap (tensorRightUnitor (isDGAlgebra_trivialGrading R) D.pathIsDG (D.diagonalBimoduleOfRight Y)).hom

theorem rightDiagonalAugmentation_quasiIso (Y : DifferentialGradedModule.{0,0,0} D.algebra) :
    QuasiIso ((forgetToCochainComplex D.algebra).map (D.rightDiagonalAugmentation Y)) := by
  have := D.tensorDiagonalResolution_augmentation (D.diagonalBimoduleOfRight Y)
  let I := tensorRightUnitor (isDGAlgebra_trivialGrading R) D.pathIsDG (D.diagonalBimoduleOfRight Y)
  have hi : IsIso (D.diagonalTensorRightMap I.hom) :=
    ⟨⟨D.diagonalTensorRightMap I.inv,
      by
        apply DifferentialGradedModule.Hom.ext
        apply LinearMap.ext
        intro z
        change I.inv (I.hom z) = z
        exact (DGBimoduleCat.comp_apply I.hom I.inv z).symm.trans
          ((congrArg (fun f ↦ f z) I.hom_inv_id).trans (DGBimoduleCat.id_apply (tensorObj (D.diagonalBimoduleOfRight Y) D.diagonalUnit) z)),
      by
        apply DifferentialGradedModule.Hom.ext
        apply LinearMap.ext
        intro z
        change I.hom (I.inv z) = z
        exact (DGBimoduleCat.comp_apply I.inv I.hom z).symm.trans
          ((congrArg (fun f ↦ f z) I.inv_hom_id).trans (DGBimoduleCat.id_apply (D.diagonalBimoduleOfRight Y) z))⟩⟩
  rw [rightDiagonalAugmentation, Functor.map_comp]
  infer_instance

end RightModules

end IntegralARC.Lift.QuiverDGData
