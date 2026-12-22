module

public import IntegralARC.Kernel.Transpose
public import IntegralARC.Kernel.ChartSplit

/-! # Row and column coordinates on the graph over the enveloping algebra -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule
  DifferentialGradedAlgebra IntegralARC.Lift MulOpposite

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type} [CommRing k] {A B R : DifferentialGradedAlgebra.{0,0} k}
  {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

def matrixSpec (A R : DifferentialGradedAlgebra.{0,0} k)
    (ε : P → R.A) (f : A.A → Matrix P P R.A) :
    RowSpec A (P → R.A) R.A where
  supp e x := ∀ q, e * x q = x q ∧ x q * ε q = x q
  degree n x := ∀ q, x q ∈ R.grading n
  d x := fun q ↦ R.d (x q)
  act a x := fun q ↦ ∑ p, x p * f a p q
  supp_zero e q := by simp
  d_zero := by funext q; simp
  act_zero a := by funext q; simp

namespace ColRep

variable (I : ColRep A R P) (F : ColRep B R Q)

local notation "G" => graph I F
local notation "M" => mat I F
local notation "H" => tensorActionApply A B (G)
local notation "inclL" => GradedTensorProduct.includeLeft (oppAlgebra A).grading B.grading
local notation "inclR" => GradedTensorProduct.includeRight (oppAlgebra A).grading B.grading

abbrev gTensor := toTensorModule A B (graph I F)
abbrev rightPart := restrictScalars (tensorInclRight (oppAlgebra A) B) (gTensor I F)
abbrev leftPart := restrictScalars (tensorInclLeft (oppAlgebra A) B) (gTensor I F)

abbrev tmat := (tr R).toLinearMap ∘ₗ mat I F

theorem mat_inclR (x : (G).rightModule.M) (b : B.A) :
    M (H (inclR b) x) = M x * F.val b := by
  rw [tensorActionApply_includeRight, mat_smul]

theorem mat_inclL_zero (x : (G).rightModule.M) {a : A.A} (ha : a ∈ A.grading 0) :
    M (H (inclL (rev A a)) x) = I.val a * M x := by
  induction x using DirectSum.Decomposition.inductionOn (G).rightModule.grading with
  | zero => rw [tensorActionApply_zero_right, map_zero, Matrix.mul_zero]
  | add x y hx hy => rw [tensorActionApply_add_right, map_add, hx, hy, map_add, Matrix.mul_add]
  | @homogeneous n x =>
    rw [tensorActionApply_includeLeft A B (G) ⟨_,(rev_mem _ _ _).mpr ha⟩ x]
    simp only [zero_mul, Int.negOnePow_zero, one_smul, rev, LinearEquiv.apply_symm_apply]
    exact I.mat_lact F a x.val

theorem tmat_inclL (x : (G).rightModule.M) (a : (oppAlgebra A).A) :
    tmat I F (H (inclL a) x) = tmat I F x * reverseMap A R I.val a := by
  obtain ⟨b, rfl⟩ := (rev A).surjective a
  rw [reverseMap_rev]
  induction b using DirectSum.Decomposition.inductionOn A.grading with
  | zero => rw [map_zero, map_zero, tensorActionApply_zero, map_zero, map_zero, map_zero, Matrix.mul_zero]
  | add a b ha hb =>
    rw [map_add, map_add, tensorActionApply_add, map_add, ha, hb, map_add, map_add, Matrix.mul_add]
  | @homogeneous n b =>
    induction x using DirectSum.Decomposition.inductionOn (G).rightModule.grading with
    | zero => rw [tensorActionApply_zero_right, map_zero, Matrix.zero_mul]
    | add x y hx hy =>
      rw [tensorActionApply_add_right, map_add, hx, hy, map_add, Matrix.add_mul]
    | @homogeneous m x =>
      rw [tensorActionApply_includeLeft A B (G) ⟨_,(rev_mem _ _ _).mpr b.property⟩ x,
        DifferentialGraded.map_units_smul]
      change (n*m).negOnePow • tr R (M (lact (G) ((rev A).symm (rev A b.val)) x.val)) =
        tr R (M x.val) * tr R (I.val b.val)
      rw [LinearEquiv.symm_apply_apply, mat_lact]
      ext q p
      rw [Matrix.smul_apply, tr_apply, Matrix.mul_apply, map_sum, Finset.smul_sum, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ ↦
        (rev_mul R (I.val_mem b.property p i) ((I.mat_mem F).mp x.property i q)).symm

def rightChart : Chart (matrixSpec B R F.ε F.val) (rightPart I F) I.ε where
  m := { toFun := fun x ↦ M x
         map_add' := fun _ _ ↦ by rw [map_add]
         map_smul' := fun _ _ ↦ by rw [map_smul]; rfl }
  inj := fun _ _ h ↦ I.mat_inj F h
  supp x i j := ⟨(I.mat_cut F x).1 i j, (I.mat_cut F x).2 i j⟩
  onto f hf := I.mat_exists F (Matrix.of f) (fun i j ↦ (hf i j).1) (fun i j ↦ (hf i j).2)
  deg _ _ := I.mat_mem F
  diff x p := funext (I.mat_d F x p)
  mul x b p := congrFun (I.mat_inclR F x b) p

def leftChart : Chart (matrixSpec (oppAlgebra A) (oppAlgebra R) (rev R ∘ I.ε)
    (reverseMap A R I.val)) (leftPart I F) (rev R ∘ F.ε) where
  m := { toFun := fun x ↦ tmat I F x
         map_add' := fun _ _ ↦ by rw [map_add]
         map_smul' := fun _ _ ↦ by rw [map_smul]; rfl }
  inj := fun _ _ h ↦ I.mat_inj F ((tr R).injective h)
  supp x j i := by
    change rev R (F.ε j) * rev R (M x i j) = _ ∧ rev R (M x i j) * rev R (I.ε i) = _
    rw [rev_mul_right R (F.deg j), rev_mul_left R (I.deg i), (I.mat_cut F x).2, (I.mat_cut F x).1]
    exact ⟨rfl, rfl⟩
  onto f hf := by
    obtain ⟨y, hy⟩ := (tr R).surjective (Matrix.of f)
    have hs (j i) : rev R (F.ε j) * rev R (y i j) = rev R (y i j) ∧
        rev R (y i j) * rev R (I.ε i) = rev R (y i j) := by
      change rev R (F.ε j) * tr R y j i = _ ∧ tr R y j i * rev R (I.ε i) = _
      simp only [← tr_apply, hy]
      exact hf j i
    simp only [rev_mul_right R (F.deg _), rev_mul_left R (I.deg _),
      EmbeddingLike.apply_eq_iff_eq] at hs
    obtain ⟨x,rfl⟩ := I.mat_exists F y (fun i j ↦ (hs j i).2) (fun i j ↦ (hs j i).1)
    exact ⟨x,hy⟩
  deg n x := (I.mat_mem F).trans
    ⟨fun h j i ↦ (rev_mem R _ _).mpr (h i j), fun h i j ↦ (rev_mem R _ _).mp (h j i)⟩
  diff x j := funext fun i ↦ (congrArg (rev R) (I.mat_d F x i j)).trans (rev_d R _)
  mul x b p := congrFun (I.tmat_inclL F x b) p

end ColRep
end IntegralARC.Kernel
