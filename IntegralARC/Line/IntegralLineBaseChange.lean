module

public import IntegralARC.Line.IntegralDGModule
public import IntegralARC.BaseChange.Lattice
public import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # Scalar extension commutes with the finite line

The canonical algebra isomorphism `baseAlgLineAlgEquiv` identifies the two
line algebras. The corresponding map on modules is `baseModOfDGAddEquiv`,
with action compatibility `baseModOfDGAddEquiv_map_smul`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Line

open TensorProduct CategoryTheory CategoryTheory.Abelian
open IntegralARC.BaseChange
open scoped BigOperators DirectSum

attribute [local instance] RingHomInvPair.of_ringEquiv

universe u

section LineAlgBaseChange

variable (R : Type u) [CommRing R] (T : DifferentialGradedAlgebra.{0, 0} ℤ) (d : ℕ)

/-- Diamond-free wrapper of `LineAlg.OfDG d M` as a left `AsRing (LineAlg T d)`-module. -/
@[ext]
structure AsLineMod {T : DifferentialGradedAlgebra.{0, 0} ℤ} (d : ℕ) [IsSupportedIn T d]
    (M : DifferentialGradedModule.{0, 0, 0} T) [LineAlg.IsSupportedInMod M d] : Type 0 where
  val : LineAlg.OfDG d M

namespace AsLineMod

variable {T : DifferentialGradedAlgebra.{0, 0} ℤ} {d : ℕ} [IsSupportedIn T d]
  {M : DifferentialGradedModule.{0, 0, 0} T} [LineAlg.IsSupportedInMod M d]

instance : AddCommGroup (AsLineMod d M) :=
  Equiv.addCommGroup
    { toFun := AsLineMod.val
      invFun := AsLineMod.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance : Module (AsRing (LineAlg T d)) (AsLineMod d M) where
  smul a x := ⟨a.val • x.val⟩
  one_smul x := AsLineMod.ext (one_smul (LineAlg T d) x.val)
  mul_smul a b x := AsLineMod.ext (mul_smul a.val b.val x.val)
  smul_zero a := AsLineMod.ext (smul_zero a.val)
  smul_add a x y := AsLineMod.ext (smul_add a.val x.val y.val)
  add_smul a b x := AsLineMod.ext (add_smul a.val b.val x.val)
  zero_smul x := AsLineMod.ext (zero_smul (LineAlg T d) x.val)

end AsLineMod

/-- A finite array with entries of degree j − i. -/
abbrev Entries (m : ℕ) : Type :=
  ∀ i j : Fin m, AsAb (T.grading ((j.val : ℤ) - (i.val : ℤ)))

/-- The two arrays are the underlying additive group of the finite line. -/
def entriesEquiv [IsSupportedIn T d] :
    AsRing (LineAlg T d) ≃ₗ[ℤ] Entries T (d + 1) × Entries T d :=
  ({ toFun := fun x ↦ (fun i j ↦ ⟨x.val.pure i j⟩, fun i j ↦ ⟨x.val.diff i j⟩)
     invFun := fun p ↦ ⟨⟨fun i j ↦ (p.1 i j).val, fun i j ↦ (p.2 i j).val⟩⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl
     map_add' := fun _ _ ↦ rfl } :
    AsRing (LineAlg T d) ≃+ Entries T (d + 1) × Entries T d).toIntLinearEquiv

/-- Over ℤ the homogeneous pieces and their finite products are lattices. -/
lemma lineAlg_finite_free_int [IsSupportedIn T d] [Module.Free ℤ T.A] [Module.Finite ℤ T.A] :
    Module.Finite ℤ (AsRing (LineAlg T d)) ∧ Module.Free ℤ (AsRing (LineAlg T d)) := by
  have pieces (n : ℤ) : Module.Finite ℤ (AsAb (T.grading n)) ∧
      Module.Free ℤ (AsAb (T.grading n)) := by
    let P := (T.grading n).toAddSubgroup.toIntSubmodule
    obtain ⟨_, _⟩ := BaseChange.submodule_finite_free_int P
    let e : P ≃ₗ[ℤ] AsAb (T.grading n) :=
      ({ toFun := fun x ↦ ⟨⟨x.val, x.2⟩⟩
         invFun := fun x ↦ ⟨x.val.val, x.val.2⟩
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl
         map_add' := fun _ _ ↦ rfl } : P ≃+ AsAb (T.grading n)).toIntLinearEquiv
    exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
  have (n : ℤ) : Module.Finite ℤ (AsAb (T.grading n)) := (pieces n).1
  have (n : ℤ) : Module.Free ℤ (AsAb (T.grading n)) := (pieces n).2
  exact ⟨Module.Finite.equiv (entriesEquiv T d).symm, Module.Free.of_equiv (entriesEquiv T d).symm⟩

def underlying {T : DifferentialGradedAlgebra.{0, 0} ℤ} [IsSupportedIn T d]
    (M : DifferentialGradedModule.{0, 0, 0} T) [LineAlg.IsSupportedInMod M d] :
    AsLineMod d M ≃ₗ[ℤ] AsAb M.M :=
  ({ toFun := fun x ↦ ⟨x.val.val⟩
     invFun := fun x ↦ ⟨⟨x.val⟩⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl
     map_add' := fun _ _ ↦ rfl } : AsLineMod d M ≃+ AsAb M.M).toIntLinearEquiv

/-- The line module has the same underlying abelian group as M. -/
lemma ofDG_finite_free_int {T : DifferentialGradedAlgebra.{0, 0} ℤ} [IsSupportedIn T d]
    (M : DifferentialGradedModule.{0, 0, 0} T) [LineAlg.IsSupportedInMod M d]
    [Module.Free ℤ M.M] [Module.Finite ℤ M.M] :
    Module.Finite ℤ (AsLineMod d M) ∧ Module.Free ℤ (AsLineMod d M) := by
  let e : M.M ≃ₗ[ℤ] AsLineMod d M := AsAb.wrap ≪≫ₗ (underlying d M).symm
  exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩

/-- Helper: pure tensor `r ⊗ₜ ⟨x⟩` in `(baseChangeDGA R T).grading n`. -/
def grTmul (n : ℤ) (r : R) (x : T.grading n) : (baseChangeDGA R T).grading n :=
  BaseDGACarrier.gradingEquiv R T n (r ⊗ₜ[ℤ] ⟨x⟩)

@[simp] lemma grTmul_val (n : ℤ) (r : R) (x : T.grading n) :
    (grTmul R T n r x).1 = r ⊗ₜ[ℤ] (⟨x.1⟩ : AsRing T.A) := rfl

/-- The unit of scalar extension is a ring homomorphism commuting with d. -/
def dgaUnit : T.A →+* (baseChangeDGA R T).A where
  toFun x := (1 : R) ⊗ₜ[ℤ] (⟨x⟩ : AsRing T.A)
  map_one' := Algebra.TensorProduct.one_def.symm
  map_zero' := TensorProduct.tmul_zero _ _
  map_add' x y := TensorProduct.tmul_add _ (⟨x⟩ : AsRing T.A) ⟨y⟩
  map_mul' x y := by
    change (1 : R) ⊗ₜ[ℤ] (⟨x * y⟩ : AsRing T.A) =
      ((1 : R) ⊗ₜ[ℤ] (⟨x⟩ : AsRing T.A)) * ((1 : R) ⊗ₜ[ℤ] ⟨y⟩)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rfl

lemma dgaUnit_d (x : T.A) :
    dgaUnit R T (T.d x) = (baseChangeDGA R T).d (dgaUnit R T x) :=
  (BaseDGACarrier.diff_tmul _ _).symm

/-- The two multiplication formulas use only sums, products, signs and d.
Thus the unit acts coefficientwise on the finite line. -/
def lineAlgBaseChangeMap [IsSupportedIn T d] :
    AsRing (LineAlg T d) →+* LineAlg (baseChangeDGA R T) d where
  toFun x := ⟨fun i j ↦ grTmul R T _ 1 (x.val.pure i j), fun i j ↦ grTmul R T _ 1 (x.val.diff i j)⟩
  map_zero' := LineAlg.ext_val (fun _ _ ↦ map_zero (dgaUnit R T)) (fun _ _ ↦ map_zero (dgaUnit R T))
  map_add' x y := LineAlg.ext_val (fun i j ↦ map_add (dgaUnit R T) (x.val.pVal i j) (y.val.pVal i j))
    (fun i j ↦ map_add (dgaUnit R T) (x.val.qVal i j) (y.val.qVal i j))
  map_one' := by
    apply LineAlg.ext_val
    · intro i j
      change dgaUnit R T (LineAlg.one (T := T) (d := d) |>.pVal i j) =
        (LineAlg.one : LineAlg (baseChangeDGA R T) d).pVal i j
      rw [LineAlg.one_pVal, LineAlg.one_pVal]
      split_ifs <;> simp
    · exact fun _ _ ↦ map_zero (dgaUnit R T)
  map_mul' x y := by
    apply LineAlg.ext_val
    · intro i j
      change dgaUnit R T ((LineAlg.mul x.val y.val).pVal i j) =
        (LineAlg.mul _ _ : LineAlg (baseChangeDGA R T) d).pVal i j
      rw [LineAlg.mul_pVal, LineAlg.mul_pVal]
      split_ifs <;> simp only [map_add, map_sub, map_sum, map_mul, dgaUnit_d R T, map_zsmul, map_zero]
      all_goals rfl
    · intro i j
      change dgaUnit R T ((LineAlg.mul x.val y.val).qVal i j) =
        (LineAlg.mul _ _ : LineAlg (baseChangeDGA R T) d).qVal i j
      rw [LineAlg.mul_qVal, LineAlg.mul_qVal, map_sub, map_add, map_sum, map_sum, map_sum]
      simp only [map_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> simp only [map_mul, dgaUnit_d R T, map_zsmul, map_zero]
      rfl

/-- Tensoring commutes with both finite products of graded pieces. -/
def extendEntries (m : ℕ) :
    R ⊗[ℤ] Entries T m ≃ₗ[R]
      ∀ i j : Fin m, (baseChangeDGA R T).grading ((j.val : ℤ) - (i.val : ℤ)) :=
  TensorProduct.piRight ℤ R R _ ≪≫ₗ LinearEquiv.piCongrRight fun i ↦
    TensorProduct.piRight ℤ R R _ ≪≫ₗ LinearEquiv.piCongrRight fun j ↦
      BaseDGACarrier.gradingEquiv R T ((j.val : ℤ) - (i.val : ℤ))

def lineEquiv [IsSupportedIn T d] :
    BaseAlg R (AsRing (LineAlg T d)) ≃ₗ[R] LineAlg (baseChangeDGA R T) d :=
  LinearEquiv.baseChange ℤ R _ _ (entriesEquiv T d) ≪≫ₗ TensorProduct.prodRight ℤ R R _ _ ≪≫ₗ
    LinearEquiv.prodCongr (extendEntries R T (d+1)) (extendEntries R T d) ≪≫ₗ
      LineAlg.toProdLinearEquiv.symm

lemma lineEquiv_tmul [IsSupportedIn T d] (r : R) (x : AsRing (LineAlg T d)) :
    lineEquiv R T d (r ⊗ₜ[ℤ] x) =
      { pure := fun i j ↦ grTmul R T _ r (x.val.pure i j)
        diff := fun i j ↦ grTmul R T _ r (x.val.diff i j) } := by
  simp only [lineEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    TensorProduct.prodRight_tmul]
  rfl

/-- The coefficientwise linear equivalence is the algebra map extending the unit. -/
def baseAlgLineAlgEquiv [IsSupportedIn T d] :
    BaseAlg R (AsRing (LineAlg T d)) ≃ₐ[R] LineAlg (baseChangeDGA R T) d := by
  let f := BaseMod.extendAction (R := R) (lineAlgBaseChangeMap R T d)
  have h (z) : lineEquiv R T d z = f z := by
    symm
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
    | tmul r x =>
      rw [lineEquiv_tmul, show f (r ⊗ₜ[ℤ] x) = r • lineAlgBaseChangeMap R T d x from
        BaseMod.extendAction_tmul _ _ _]
      apply LineAlg.ext_val
      · intro i j
        rw [LineAlg.smul_pVal]
        change r • ((1 : R) ⊗ₜ[ℤ] (⟨x.val.pVal i j⟩ : AsRing T.A)) = r ⊗ₜ[ℤ] ⟨x.val.pVal i j⟩
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      · intro i j
        rw [LineAlg.smul_qVal]
        change r • ((1 : R) ⊗ₜ[ℤ] (⟨x.val.qVal i j⟩ : AsRing T.A)) = r ⊗ₜ[ℤ] ⟨x.val.qVal i j⟩
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact AlgEquiv.ofLinearEquiv (lineEquiv R T d) fun x y ↦ by rw [h, h, h, map_mul]

lemma baseAlgLineAlgEquiv_tmul [IsSupportedIn T d] (r : R) (x : AsRing (LineAlg T d)) :
    baseAlgLineAlgEquiv R T d (r ⊗ₜ[ℤ] x) =
      { pure := fun i j ↦ grTmul R T _ r (x.val.pure i j)
        diff := fun i j ↦ grTmul R T _ r (x.val.diff i j) } :=
  lineEquiv_tmul R T d r x

/-- The underlying additive equivalence is obtained by forgetting the module
structures, extending the identity on M, and putting the structures back. -/
def baseModOfDGAddEquiv {T : DifferentialGradedAlgebra.{0, 0} ℤ} [IsSupportedIn T d]
    (M : DifferentialGradedModule.{0, 0, 0} T) [LineAlg.IsSupportedInMod M d] :
    BaseMod R (AsRing (LineAlg T d)) (AsLineMod d M) ≃+ LineAlg.OfDG d (baseChangeDGMod R M) :=
  (BaseMod.toTensorEquiv ≪≫ₗ LinearEquiv.baseChange ℤ R _ _ (underlying d M) ≪≫ₗ
    BaseDGModCarrier.toTensorEquiv.symm).toAddEquiv.trans
    { toFun := fun m ↦ ⟨m⟩
      invFun := fun m ↦ m.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

lemma baseModOfDGAddEquiv_tmul {T : DifferentialGradedAlgebra.{0, 0} ℤ} [IsSupportedIn T d]
    (M : DifferentialGradedModule.{0, 0, 0} T) [LineAlg.IsSupportedInMod M d] (r : R)
    (x : AsLineMod d M) :
    baseModOfDGAddEquiv R d M ⟨r ⊗ₜ[ℤ] x⟩ = ⟨⟨r ⊗ₜ[ℤ] ⟨x.val.val⟩⟩⟩ := rfl

/-- Compatibility follows from the action formula on pure tensors, since
the homogeneous projections and the differential commute with base change. -/
lemma baseModOfDGAddEquiv_map_smul {T : DifferentialGradedAlgebra.{0, 0} ℤ} [IsSupportedIn T d]
    (M : DifferentialGradedModule.{0, 0, 0} T) [LineAlg.IsSupportedInMod M d]
    (a : BaseAlg R (AsRing (LineAlg T d))) (x : BaseMod R (AsRing (LineAlg T d)) (AsLineMod d M)) :
    baseModOfDGAddEquiv R d M (a • x) =
      baseAlgLineAlgEquiv R T d a • baseModOfDGAddEquiv R d M x := by
  induction a using TensorProduct.inductionOn with
  | add _ _ ha hb => rw [add_smul, map_add, map_add, add_smul, ha, hb]
  | tmul r g =>
    rcases x with ⟨z⟩
    induction z using TensorProduct.inductionOn with
    | add u v hu hv =>
      change baseModOfDGAddEquiv R d M ((r ⊗ₜ[ℤ] g) • (⟨u⟩ + ⟨v⟩)) =
        baseAlgLineAlgEquiv R T d (r ⊗ₜ[ℤ] g) • baseModOfDGAddEquiv R d M (⟨u⟩ + ⟨v⟩)
      rw [smul_add, map_add, map_add, smul_add, hu, hv]
    | tmul s m =>
      rw [BaseMod.smul_tmul, baseModOfDGAddEquiv_tmul, baseModOfDGAddEquiv_tmul,
        baseAlgLineAlgEquiv_tmul]
      apply LineAlg.OfDG.ext
      let ι : M.M →+ BaseDGModCarrier R M :=
        { toFun := fun x ↦ ⟨(r * s) ⊗ₜ[ℤ] ⟨x⟩⟩
          map_zero' := BaseDGModCarrier.ext (TensorProduct.tmul_zero _ _)
          map_add' := fun x y ↦ BaseDGModCarrier.ext (TensorProduct.tmul_add _ (⟨x⟩ : AsAb M.M) ⟨y⟩) }
      change ι (LineAlg.OfDG.act g.val m.val).val =
        (LineAlg.OfDG.act (X := baseChangeDGMod R M) (d := d) _ _).val
      simp only [LineAlg.OfDG.act, map_add, map_sum]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      · change _ = MulOpposite.op (r ⊗ₜ[ℤ] (⟨g.val.pVal i j⟩ : AsRing T.A)) •
          LineAlg.OfDG.proj (d := d) (baseChangeDGMod R M) j ⟨s ⊗ₜ[ℤ] ⟨m.val.val⟩⟩
        rw [baseChangeDGMod_proj_tmul, BaseDGModCarrier.op_tmul_smul_tmul]
        rfl
      · change _ = BaseDGModCarrier.diff R M
          (MulOpposite.op (r ⊗ₜ[ℤ] (⟨g.val.qVal i j⟩ : AsRing T.A)) •
          LineAlg.OfDG.proj (d := d) (baseChangeDGMod R M) j.succ ⟨s ⊗ₜ[ℤ] ⟨m.val.val⟩⟩)
        rw [baseChangeDGMod_proj_tmul, BaseDGModCarrier.op_tmul_smul_tmul, BaseDGModCarrier.diff_tmul]
        rfl

end LineAlgBaseChange

end IntegralARC.Line
