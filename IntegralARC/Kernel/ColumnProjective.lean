module

public import IntegralARC.Kernel.ListColumn
public import StacksFrontier.Algebra.DifferentialGraded.Module.LeftOrthogonalAcyclicGeneral
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleHom
public import StacksFrontier.Algebra.DifferentialGraded.Module.CompactFiniteProjective
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryHom

/-! # The column module is homotopically projective

A chain map from the column module `⊕ ε_p R` into an acyclic module sends each generator `ε_p`
to a cycle of degree zero; a primitive cut on the right by `ε_p` gives a null-homotopy. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGradedModule MulOpposite

variable {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}

/-- The Leibniz rule with a homogeneous module element and an arbitrary algebra element. -/
theorem DGModule.leibniz_any (N : DifferentialGradedModule.{0, 0, 0} A) {n : ℤ} {z : N.M}
    (hz : z ∈ N.grading n) (a : A.A) :
    N.d (op a • z) = op a • N.d z + (n.negOnePow : ℤ) • (op (A.d a) • z) := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | homogeneous a => exact N.leibniz _ _ z a.1 hz a.2
  | add a b ha hb =>
    rw [MulOpposite.op_add, add_smul, map_add, ha, hb, map_add, MulOpposite.op_add, add_smul,
      add_smul, smul_add]
    abel

variable (R : DifferentialGradedAlgebra.{0, 0} k)
  {Pos : Type} [Fintype Pos] [DecidableEq Pos] {ε : Pos → R.A}
  (hε0 : ∀ p, ε p ∈ R.grading 0) (hεi : ∀ p, ε p * ε p = ε p) (hεd : ∀ p, R.d (ε p) = 0)

/-- The entries of an element of the column module. -/
def colV (x : (colModule R hε0 hεi hεd).M) : Pos → R.A := (show colSub R ε from x).1

theorem colV_mem (x : (colModule R hε0 hεi hεd).M) (p : Pos) :
    ε p * colV R hε0 hεi hεd x p = colV R hε0 hεi hεd x p := (show colSub R ε from x).2 p

theorem colV_ext {x y : (colModule R hε0 hεi hεd).M}
    (h : colV R hε0 hεi hεd x = colV R hε0 hεi hεd y) : x = y :=
  Subtype.ext (p := fun x : Pos → R.A ↦ x ∈ colSub R ε) h

/-- The entries, as an additive map. -/
def colVHom : (colModule R hε0 hεi hεd).M →+ (Pos → R.A) :=
  (colSub R ε).subtype.toAddMonoidHom.comp (AddMonoidHom.id _)

theorem colVHom_apply (x : (colModule R hε0 hεi hεd).M) :
    colVHom R hε0 hεi hεd x = colV R hε0 hεi hεd x := rfl

theorem colV_sum {ι : Type*} (s : Finset ι) (f : ι → (colModule R hε0 hεi hεd).M) :
    colV R hε0 hεi hεd (∑ i ∈ s, f i) = ∑ i ∈ s, colV R hε0 hεi hεd (f i) := by
  simp only [← colVHom_apply, map_sum]

theorem colV_smul (a : R.A) (x : (colModule R hε0 hεi hεd).M) (p : Pos) :
    colV R hε0 hεi hεd (op a • x) p = colV R hε0 hεi hεd x p * a := rfl

theorem colV_d (x : (colModule R hε0 hεi hεd).M) (p : Pos) :
    colV R hε0 hεi hεd ((colModule R hε0 hεi hεd).d x) p = R.d (colV R hε0 hεi hεd x p) := rfl

/-- The generator `ε_p` of the column module. -/
def colGen (p : Pos) : (colModule R hε0 hεi hεd).M := colSingle R hεi p 1

theorem colGen_mem (p : Pos) : colGen R hε0 hεi hεd p ∈ (colModule R hε0 hεi hεd).grading 0 :=
  colSingle_mem R hε0 hεi p (SetLike.GradedOne.one_mem)

theorem colGen_val (p : Pos) :
    colV R hε0 hεi hεd (colGen R hε0 hεi hεd p) = Pi.single p (ε p) := by
  change (Pi.single p (ε p * 1) : Pos → R.A) = _
  rw [mul_one]

theorem colGen_smul_idem (p : Pos) :
    op (ε p) • colGen R hε0 hεi hεd p = colGen R hε0 hεi hεd p := by
  apply colV_ext
  funext q
  change colV R hε0 hεi hεd (colGen R hε0 hεi hεd p) q * ε p = _
  rw [colGen_val]
  by_cases h : q = p
  · subst h; simp [hεi]
  · simp [Pi.single_eq_of_ne h]

theorem d_colGen (p : Pos) : (colModule R hε0 hεi hεd).d (colGen R hε0 hεi hεd p) = 0 := by
  apply colV_ext
  funext q
  change R.d (colV R hε0 hεi hεd (colGen R hε0 hεi hεd p) q) = 0
  rw [colGen_val]
  by_cases h : q = p
  · subst h; simp [hεd]
  · simp [Pi.single_eq_of_ne h]

theorem sum_colGen (x : (colModule R hε0 hεi hεd).M) :
    ∑ p, op (colV R hε0 hεi hεd x p) • colGen R hε0 hεi hεd p = x := by
  apply colV_ext
  funext q
  have hx := colV_mem R hε0 hεi hεd x q
  rw [colV_sum, Finset.sum_apply, Finset.sum_eq_single q]
  · change colV R hε0 hεi hεd (colGen R hε0 hεi hεd q) q * _ = _
    rw [colGen_val, Pi.single_eq_same, unop_op, hx]
  · intro b _ hb
    change colV R hε0 hεi hεd (colGen R hε0 hεi hεd b) q * _ = 0
    rw [colGen_val, Pi.single_eq_of_ne' hb, zero_mul]
  · simp

/-- **The column module is homotopically projective.** -/
theorem colModule_leftOrthogonal :
    (acyclic' R).leftOrthogonal ((toHomotopyCategory R).obj (colModule R hε0 hεi hεd)) := by
  classical
  refine (General.leftOrthogonal_acyclic_iff _).2 fun N hN g ↦ ?_
  let y : Pos → N.M := fun p ↦ g.toFun (colGen R hε0 hεi hεd p)
  have hy : ∀ p, y p ∈ N.grading (-1 + 1) := fun p ↦ by
    simpa using g.map_grading 0 _ (colGen_mem R hε0 hεi hεd p)
  have hdy : ∀ p, N.d (y p) = 0 := fun p ↦ by
    have := LinearMap.congr_fun g.map_d (colGen R hε0 hεi hεd p)
    simp only [LinearMap.comp_apply] at this
    rw [d_colGen, map_zero] at this
    exact this.symm
  choose z hz hdz using fun p ↦ exists_d_eq_of_acyclic hN (-1) (y p) (hy p) (hdy p)
  let z' : Pos → N.M := fun p ↦ op (ε p) • z p
  have hz' : ∀ p, z' p ∈ N.grading (-1) := fun p ↦ by
    simpa using N.smul_mem (-1) 0 (z p) (ε p) (hz p) (hε0 p)
  have hyε : ∀ p, op (ε p) • y p = y p := fun p ↦ by
    change op (ε p) • g.toFun _ = g.toFun _
    rw [← g.map_smul, colGen_smul_idem]
  have hdz' : ∀ p, N.d (z' p) = y p := fun p ↦ by
    rw [DGModule.leibniz_any N (hz p), hεd p, op_zero, zero_smul, smul_zero, add_zero, hdz p,
      hyε p]
  let h : (colModule R hε0 hεi hεd).M →ₗ[R.Aᵐᵒᵖ] N.M :=
    { toFun := fun x ↦ ∑ p, op (colV R hε0 hεi hεd x p) • z' p
      map_add' := fun x x' ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← colVHom_apply, map_add, Pi.add_apply, colVHom_apply, colVHom_apply,
          MulOpposite.op_add, add_smul]
      map_smul' := fun a x ↦ by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        change op (colV R hε0 hεi hεd (a • x) p) • z' p = a • (op (colV R hε0 hεi hεd x p) • z' p)
        rw [show a • x = op a.unop • x from by rw [op_unop], colV_smul, op_mul, op_unop, mul_smul] }
  refine (General.isNullHomotopic_iff_homotopic_zero g).mp ⟨h, fun n x hx ↦ ?_, fun x ↦ ?_⟩
  · refine Submodule.sum_mem _ fun p _ ↦ ?_
    have := N.smul_mem (-1) n (z' p) (colV R hε0 hεi hεd x p) (hz' p) (hx p)
    rwa [show -1 + n = n - 1 by ring] at this
  · have hgx : g.toFun x = ∑ p, op (colV R hε0 hεi hεd x p) • y p := by
      conv_lhs => rw [← sum_colGen R hε0 hεi hεd x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact g.map_smul _ _
    change g.toFun x = N.d (∑ p, op (colV R hε0 hεi hεd x p) • z' p) +
      ∑ p, op (R.d (colV R hε0 hεi hεd x p)) • z' p
    rw [hgx, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [DGModule.leibniz_any N (hz' p), hdz' p]
    simp only [Int.reduceNeg, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg,
      Units.val_one, neg_smul, one_smul]
    abel

/-- The column module is finitely generated, by the `ε_p`. -/
theorem colModule_isFinite : IsFinite (colModule R hε0 hεi hεd) := by
  classical
  refine ⟨⟨Finset.univ.image (colGen R hε0 hεi hεd), ?_⟩⟩
  refine eq_top_iff.2 fun x _ ↦ ?_
  rw [← sum_colGen R hε0 hεi hεd x]
  refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  simp

/-- **The column module is compact** in the derived category. -/
theorem colModule_isCompact :
    IsCompactObject.{0} ((toHomotopyCategory R ⋙ (quasiIsomorphisms' R).Q).obj
      (colModule R hε0 hεi hεd)) :=
  isCompactObject_q_of_isFinite R (colModule_isFinite R hε0 hεi hεd) fun _ ↦
    bijective_q_map_of_leftOrthogonal (colModule_leftOrthogonal R hε0 hεi hεd) _

end IntegralARC.Kernel
