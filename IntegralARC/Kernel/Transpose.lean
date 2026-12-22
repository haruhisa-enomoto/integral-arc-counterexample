module

public import IntegralARC.Kernel.GraphAction

/-! # Passing the path comparison to the graded opposite -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule

variable {k : Type} [CommRing k] (R : DifferentialGradedAlgebra.{0,0} k)
  {P Q : Type}

abbrev rev : R.A ≃ₗ[k] (oppAlgebra R).A := (opposite k R).equiv.symm

theorem rev_mem (n : ℤ) (x : R.A) : rev R x ∈ (oppAlgebra R).grading n ↔ x ∈ R.grading n := by
  rw [(opposite k R).mem_grading_iff, rev, LinearEquiv.apply_symm_apply]

theorem rev_d (x : R.A) : rev R (R.d x) = (oppAlgebra R).d (rev R x) := by
  apply (opposite k R).equiv.injective
  rw [(opposite k R).map_d, rev, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem rev_mul {a b : R.A} {n m : ℤ} (ha : a ∈ R.grading n) (hb : b ∈ R.grading m) :
    rev R b * rev R a = (n*m).negOnePow • rev R (a*b) := by
  apply (opposite k R).equiv.injective
  rw [(opposite k R).map_mul_of_mem m n _ _ ((rev_mem R m b).mpr hb) ((rev_mem R n a).mpr ha),
    Units.smul_def, Units.smul_def, map_zsmul]
  simp only [rev, LinearEquiv.apply_symm_apply, mul_comm m n]

theorem rev_mul_left {a : R.A} (ha : a ∈ R.grading 0) (b : R.A) :
    rev R b * rev R a = rev R (a*b) := by
  induction b using DirectSum.Decomposition.inductionOn R.grading with
  | zero => simp
  | add b c hb hc => rw [map_add, add_mul, hb, hc, ← map_add, mul_add]
  | homogeneous b => simpa using rev_mul R ha b.property

theorem rev_mul_right {a : R.A} (ha : a ∈ R.grading 0) (b : R.A) :
    rev R a * rev R b = rev R (b*a) := by
  induction b using DirectSum.Decomposition.inductionOn R.grading with
  | zero => simp
  | add b c hb hc => rw [map_add, mul_add, hb, hc, ← map_add, add_mul]
  | homogeneous b => simpa using rev_mul R b.property ha

def tr : Matrix P Q R.A ≃ₗ[k] Matrix Q P (oppAlgebra R).A where
  toFun x := Matrix.of fun i j ↦ rev R (x j i)
  invFun x := Matrix.of fun i j ↦ (rev R).symm (x j i)
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

theorem tr_apply (x : Matrix P Q R.A) (i : Q) (j : P) : tr R x i j = rev R (x j i) := rfl

theorem tr_d (x : Matrix P P R.A) : tr R (mxD R x) = mxD (oppAlgebra R) (tr R x) :=
  Matrix.ext fun _ _ ↦ rev_d R _

theorem tr_mem (n : ℤ) (x : Matrix P P R.A) : tr R x ∈ mxGr (oppAlgebra R) n ↔ x ∈ mxGr R n :=
  ⟨fun h i j ↦ (rev_mem R _ _).mp (h j i), fun h i j ↦ (rev_mem R _ _).mpr (h j i)⟩

theorem tr_cut {ε : P → R.A} (h : ∀ p, ε p ∈ R.grading 0) (x : Matrix P P R.A) :
    Cut (R := oppAlgebra R) (rev R ∘ ε) (tr R x) ↔ Cut (R := R) ε x := by
  simp only [Cut, Function.comp_apply, tr_apply, rev_mul_right R (h _), rev_mul_left R (h _),
    EmbeddingLike.apply_eq_iff_eq]
  exact ⟨fun ⟨u,v⟩ ↦ ⟨fun i j ↦ v j i, fun i j ↦ u j i⟩,
    fun ⟨u,v⟩ ↦ ⟨fun i j ↦ v j i, fun i j ↦ u j i⟩⟩

variable {R} {B : DifferentialGradedAlgebra.{0,0} k}

def reverseMap (B R : DifferentialGradedAlgebra.{0,0} k) (f : B.A → Matrix P P R.A)
    (b : (oppAlgebra B).A) : Matrix P P (oppAlgebra R).A := tr R (f ((rev B).symm b))

theorem reverseMap_rev (f : B.A → Matrix P P R.A) (b : B.A) :
    reverseMap B R f (rev B b) = tr R (f b) := by
  rw [reverseMap, LinearEquiv.symm_apply_apply]

theorem MatrixQI.opposite {ε : P → R.A} {f : B.A → Matrix P P R.A} (hq : MatrixQI B R ε f)
    (he : ∀ p, ε p ∈ R.grading 0) :
    MatrixQI (oppAlgebra B) (oppAlgebra R) (rev R ∘ ε) (reverseMap B R f) := by
  intro n a ha y hy cy hd hf
  obtain ⟨b, rfl⟩ := (rev B).surjective a
  obtain ⟨x, rfl⟩ := (tr R).surjective y
  rw [← rev_d, map_eq_zero_iff _ (rev B).injective] at hd
  rw [reverseMap_rev, ← tr_d, EmbeddingLike.apply_eq_iff_eq] at hf
  obtain ⟨u, hu, v, hv, cv, hdu, hfu⟩ := hq n b ((rev_mem B _ _).mp ha)
    x ((tr_mem R _ _).mp hy) ((tr_cut R he x).mp cy) hd hf
  exact ⟨rev B u, (rev_mem B _ _).mpr hu, tr R v, (tr_mem R _ _).mpr hv,
    (tr_cut R he v).mpr cv, by rw [← rev_d, hdu],
    by rw [reverseMap_rev, hfu, map_add, tr_d]⟩

end IntegralARC.Kernel
