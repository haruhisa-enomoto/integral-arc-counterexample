/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.DerivedHom

/-! # Strict scalar extension of DG algebras and DG modules

The tensor, opposite and enveloping algebras commute with scalar extension.
A linear equivalence gives a DG module isomorphism once the grading,
differential and action agree on the integral generators.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TauCeti TauCeti.PathAlgebra MulOpposite
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Kernel hiding GradedComplex
open IntegralARC.Lift IntegralARC.Line IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.Env IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare
open IntegralARC.BaseChange
open scoped TensorProduct DirectSum GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

attribute [local instance 10000] altAlgModHigh altModModHigh

/-- A strict isomorphism between two DG `R`-algebras (a pair of mutually inverse DG algebra
homomorphisms). -/
structure StrictDGAIso {R : Type 0} [CommRing R]
    (A B : DifferentialGradedAlgebra.{0, 0} R) where
  fwd : A.Hom B
  inv : B.Hom A
  left_inv : ∀ a : A.A, inv.toAlgebraHom (fwd.toAlgebraHom a) = a
  right_inv : ∀ b : B.A, fwd.toAlgebraHom (inv.toAlgebraHom b) = b

namespace StrictDGAIso

variable {R : Type 0} [CommRing R]

lemma fwd_injective {A B : DifferentialGradedAlgebra.{0, 0} R} (e : StrictDGAIso A B) :
    Function.Injective e.fwd.toAlgebraHom :=
  Function.LeftInverse.injective e.left_inv

lemma inv_injective {A B : DifferentialGradedAlgebra.{0, 0} R} (e : StrictDGAIso A B) :
    Function.Injective e.inv.toAlgebraHom :=
  Function.LeftInverse.injective e.right_inv

lemma comp_inv_fwd {A B : DifferentialGradedAlgebra.{0, 0} R} (e : StrictDGAIso A B) :
    e.inv.comp e.fwd = A.idHom :=
  IntegralARC.Lift.dgaHom_ext e.left_inv

lemma comp_fwd_inv {A B : DifferentialGradedAlgebra.{0, 0} R} (e : StrictDGAIso A B) :
    e.fwd.comp e.inv = B.idHom :=
  IntegralARC.Lift.dgaHom_ext e.right_inv

/-- Build a `StrictDGAIso` from a single bijective `DGA.Hom`: grading, algebra, and differential
compatibility of the inverse are deduced automatically. -/
def ofHom {A B : DifferentialGradedAlgebra.{0, 0} R} (fwd : A.Hom B)
    (invFun : B.A → A.A)
    (hl : Function.LeftInverse invFun fwd.toAlgebraHom)
    (hr : Function.RightInverse invFun fwd.toAlgebraHom) : StrictDGAIso A B where
  fwd := fwd
  inv :=
    { toAlgebraHom := (AlgEquiv.ofBijective fwd.toAlgebraHom ⟨hl.injective, hr.surjective⟩).symm.toAlgHom
      map_grading := fun n b hb ↦ by
        classical
        let ae := AlgEquiv.ofBijective fwd.toAlgebraHom ⟨hl.injective, hr.surjective⟩
        let a : A.A := ae.symm b
        have ha : fwd.toAlgebraHom a = b := ae.apply_symm_apply b
        let dA := DirectSum.decompose A.grading a
        have hdecomp : DirectSum.decompose B.grading b =
            DirectSum.map (fun m ↦
              { toFun := fun x : A.grading m ↦ ⟨fwd.toAlgebraHom x.1, fwd.map_grading m x.1 x.2⟩
                map_zero' := Subtype.ext (map_zero _)
                map_add' := fun x y ↦ Subtype.ext (map_add _ _ _) }) dA := by
          apply (DirectSum.decomposeLinearEquiv B.grading).symm.injective
          change DirectSum.coeAddMonoidHom B.grading (DirectSum.decompose B.grading b) =
            DirectSum.coeAddMonoidHom B.grading _
          rw [show DirectSum.decompose B.grading b = DirectSum.Decomposition.decompose' b from rfl,
            DirectSum.Decomposition.left_inv, ← ha]
          have hcoe : ∀ g : ⨁ m, A.grading m,
              fwd.toAlgebraHom (DirectSum.coeAddMonoidHom A.grading g) =
                DirectSum.coeAddMonoidHom B.grading (DirectSum.map (fun m ↦
                  { toFun := fun x : A.grading m ↦ ⟨fwd.toAlgebraHom x.1, fwd.map_grading m x.1 x.2⟩
                    map_zero' := Subtype.ext (map_zero _)
                    map_add' := fun x y ↦ Subtype.ext (map_add _ _ _) }) g) := by
            intro g
            induction g using DirectSum.induction_on with
            | zero => simp
            | add x y hx hy => simp only [map_add, hx, hy]
            | of m x => simp [DirectSum.map_of]
          rw [← hcoe dA,
            show DirectSum.coeAddMonoidHom A.grading dA = a from DirectSum.Decomposition.left_inv a]
        have hzero : ∀ m : ℤ, m ≠ n → (dA m).1 = 0 := by
          intro m hmn
          apply hl.injective
          rw [map_zero]
          have h1 : ((DirectSum.decompose B.grading b) m).1 = 0 :=
            DirectSum.decompose_of_mem_ne B.grading hb hmn.symm
          rw [hdecomp] at h1
          simpa using h1
        have ha_eq : a = (dA n).1 := by
          conv_lhs => rw [← DirectSum.Decomposition.left_inv (ℳ := A.grading) a]
          rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
          change ∑ m ∈ dA.support, (dA m).1 = (dA n).1
          by_cases hn : n ∈ dA.support
          · rw [Finset.sum_eq_single n (fun m _ hmn ↦ hzero m hmn) (fun h ↦ absurd hn h)]
          · rw [Finset.sum_eq_zero (fun m hm ↦ hzero m fun h ↦ hn (h ▸ hm))]
            have h0 : dA n = 0 := DFinsupp.notMem_support_iff.mp hn
            simp [h0]
        change a ∈ A.grading n
        rw [ha_eq]
        exact (dA n).2
      map_d := fun b ↦ by
        let ae := AlgEquiv.ofBijective fwd.toAlgebraHom ⟨hl.injective, hr.surjective⟩
        exact hl.injective (by
          rw [fwd.map_d]
          change ae (ae.symm (B.d b)) = B.d (ae (ae.symm b))
          rw [ae.apply_symm_apply, ae.apply_symm_apply]) }
  left_inv a := (AlgEquiv.ofBijective fwd.toAlgebraHom ⟨hl.injective, hr.surjective⟩).symm_apply_apply a
  right_inv b := (AlgEquiv.ofBijective fwd.toAlgebraHom ⟨hl.injective, hr.surjective⟩).apply_symm_apply b

end StrictDGAIso

/-- Lift a `ℤ`-bilinear/ring specialization `spec : A.A →+* B.A` from `e : StrictDGAIso (baseChangeDGA R A) B`. -/
def bcSpec {R : Type 0} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {B : DifferentialGradedAlgebra.{0, 0} R} (e : StrictDGAIso (baseChangeDGA R A) B) :
    A.A →+* B.A where
  toFun a := e.fwd.toAlgebraHom ((1 : R) ⊗ₜ[ℤ] (⟨a⟩ : AsRing A.A))
  map_one' := e.fwd.toAlgebraHom.map_one
  map_mul' a b := by
    rw [← map_mul]
    congr 1
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]; rfl
  map_zero' := by
    change e.fwd.toAlgebraHom ((1 : R) ⊗ₜ[ℤ] (0 : AsRing A.A)) = 0
    rw [TensorProduct.tmul_zero, map_zero]
  map_add' a b := by
    change e.fwd.toAlgebraHom ((1 : R) ⊗ₜ[ℤ] ((⟨a⟩ : AsRing A.A) + ⟨b⟩)) = _
    rw [TensorProduct.tmul_add, map_add]

lemma bcFwd_tmul {R : Type 0} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {B : DifferentialGradedAlgebra.{0, 0} R} (e : StrictDGAIso (baseChangeDGA R A) B)
    (r : R) (a : A.A) :
    e.fwd.toAlgebraHom (r ⊗ₜ[ℤ] (⟨a⟩ : AsRing A.A)) = r • bcSpec e a := by
  have h : r ⊗ₜ[ℤ] (⟨a⟩ : AsRing A.A) = r • ((1 : R) ⊗ₜ[ℤ] (⟨a⟩ : AsRing A.A)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h, map_smul]; rfl

lemma bcInv_spec {R : Type 0} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {B : DifferentialGradedAlgebra.{0, 0} R} (e : StrictDGAIso (baseChangeDGA R A) B)
    (a : A.A) :
    e.inv.toAlgebraHom (bcSpec e a) = (1 : R) ⊗ₜ[ℤ] (⟨a⟩ : AsRing A.A) :=
  e.left_inv _

lemma bcSpec_mem {R : Type 0} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {B : DifferentialGradedAlgebra.{0, 0} R} (e : StrictDGAIso (baseChangeDGA R A) B)
    {n : ℤ} {a : A.A} (ha : a ∈ A.grading n) : bcSpec e a ∈ B.grading n :=
  e.fwd.map_grading n _ (BaseDGACarrier.tmul_mem_grading 1 ha)

lemma bcSpec_d {R : Type 0} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {B : DifferentialGradedAlgebra.{0, 0} R} (e : StrictDGAIso (baseChangeDGA R A) B)
    (a : A.A) : bcSpec e (A.d a) = B.d (bcSpec e a) := by
  change e.fwd.toAlgebraHom ((1 : R) ⊗ₜ[ℤ] ⟨A.d a⟩) = _
  rw [← BaseDGACarrier.diff_tmul 1 a]
  exact e.fwd.map_d _

/-- Helper to build a `ℤ`-linear map `AsAb X →ₗ[ℤ] AsAb Y` from an `AddMonoidHom`. -/
def liftBC {R : Type 0} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {M : Type 0} [AddCommGroup M] [Module R M]
    (f : A.A →+ M) : (baseChangeDGA R A).A →ₗ[R] M :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun r ↦
        { toFun := fun a ↦ r • f a.val
          map_add' := fun a b ↦ by change r • f (a.val + b.val) = _; rw [map_add, smul_add]
          map_smul' := fun n a ↦ by
            change r • f (n • a.val) = n • (r • f a.val)
            rw [map_zsmul, smul_comm] }
      map_add' := fun r s ↦ LinearMap.ext fun a ↦ add_smul r s (f a.val)
      map_smul' := fun r s ↦ LinearMap.ext fun a ↦ mul_smul r s (f a.val) }

lemma liftBC_tmul {R : Type 0} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {M : Type 0} [AddCommGroup M] [Module R M]
    (f : A.A →+ M) (r : R) (a : A.A) :
    liftBC f (r ⊗ₜ[ℤ] (⟨a⟩ : AsRing A.A)) = r • f a := rfl

/-- Lift an additive map `f : A.A →+ B.A` to an `R`-linear map `baseChangeDGA R A →ₗ[R] baseChangeDGA R B`. -/
def liftBCAdd {R : Type 0} [CommRing R] {A B : DifferentialGradedAlgebra.{0, 0} ℤ}
    (f : A.A →+ B.A) : (baseChangeDGA R A).A →ₗ[R] (baseChangeDGA R B).A :=
  liftBC
    { toFun := fun a ↦ (1 : R) ⊗ₜ[ℤ] (⟨f a⟩ : AsRing B.A)
      map_zero' := by
        change (1 : R) ⊗ₜ[ℤ] (⟨f 0⟩ : AsRing B.A) = 0
        rw [map_zero]
        exact TensorProduct.tmul_zero (R := ℤ) (N := AsRing B.A) (1 : R)
      map_add' := fun x y ↦ by
        change (1 : R) ⊗ₜ[ℤ] (⟨f (x + y)⟩ : AsRing B.A) = _
        rw [map_add]
        exact TensorProduct.tmul_add (R := ℤ) (1 : R) (⟨f x⟩ : AsRing B.A) ⟨f y⟩ }

lemma liftBCAdd_tmul {R : Type 0} [CommRing R] {A B : DifferentialGradedAlgebra.{0, 0} ℤ}
    (f : A.A →+ B.A) (r : R) (a : A.A) :
    liftBCAdd f (r ⊗ₜ[ℤ] (⟨a⟩ : AsRing A.A)) = r ⊗ₜ[ℤ] (⟨f a⟩ : AsRing B.A) := by
  change r • ((1 : R) ⊗ₜ[ℤ] (⟨f a⟩ : AsRing B.A)) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Induction principle on `baseChangeDGA R A` using homogeneous tensors `r ⊗ₜ ⟨a⟩`. -/
lemma bcDGA_induction {R : Type 0} [CommRing R] (A : DifferentialGradedAlgebra.{0, 0} ℤ)
    {P : (baseChangeDGA R A).A → Prop}
    (hadd : ∀ x y, P x → P y → P (x + y))
    (htmul : ∀ (r : R) (a : A.A), P (r ⊗ₜ[ℤ] (⟨a⟩ : AsRing A.A)))
    (x : (baseChangeDGA R A).A) : P x :=
  TensorProduct.inductionOn x (fun r a ↦ htmul r a.val) hadd

lemma asRing_natCast_val {X : Type 0} [Ring X] (k : ℕ) : ((k : AsRing X)).val = (k : X) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.cast_add, Nat.cast_one, AsRing.val_add, AsRing.val_one, ih]

lemma asRing_intCast_val {X : Type 0} [Ring X] (n : ℤ) : ((n : AsRing X)).val = (n : X) := by
  cases n with
  | ofNat k => exact (by simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using asRing_natCast_val (X := X) k)
  | negSucc k =>
    simp only [Int.negSucc_eq, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
      AsRing.val_neg, AsRing.val_add, AsRing.val_one, asRing_natCast_val (X := X)]

/-- Lift a ring hom `f : A.A →+* B.A` to `AsRing A.A →ₐ[ℤ] B.A`. -/
def asRingAlgHom {A : Type 0} [Ring A] {B : Type 0} [Ring B] (f : A →+* B) : AsRing A →ₐ[ℤ] B where
  toFun a := f a.val
  map_one' := f.map_one
  map_mul' a b := f.map_mul a.val b.val
  map_zero' := f.map_zero
  map_add' a b := f.map_add a.val b.val
  commutes' n := by
    rw [eq_intCast (algebraMap ℤ (AsRing A)), eq_intCast (algebraMap ℤ B), asRing_intCast_val,
      map_intCast]

/-- Build `baseChangeDGA R A → B` from a grading- and differential-preserving ring hom `A.A →+* B.A`. -/
def bcHomOfRingHom {R : Type 0} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {B : DifferentialGradedAlgebra.{0, 0} R}
    (f : A.A →+* B.A)
    (hgr : ∀ n a, a ∈ A.grading n → f a ∈ B.grading n)
    (hd : ∀ a, f (A.d a) = B.d (f a)) : (baseChangeDGA R A).Hom B where
  toAlgebraHom := Algebra.TensorProduct.lift (Algebra.ofId R B.A) (asRingAlgHom f)
    (fun r a ↦ Algebra.commutes r (f a.val))
  map_grading n x hx := by
    rcases hx with ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add]; exact Submodule.add_mem _ hu hv
    | tmul r a =>
      change (Algebra.TensorProduct.lift (Algebra.ofId R B.A) (asRingAlgHom f) _)
        (r ⊗ₜ[ℤ] (⟨a.val.1⟩ : AsRing A.A)) ∈ B.grading n
      rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
      change algebraMap R B.A r * f a.val.1 ∈ B.grading n
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ r (hgr n a.val.1 a.val.2)
  map_d x := by
    induction x using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul r a =>
      obtain ⟨a⟩ := a
      rw [BaseDGACarrier.diff_tmul]
      change algebraMap R B.A r * f (A.d a) = B.d (algebraMap R B.A r * f a)
      rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul, hd]

lemma bcHomOfRingHom_tmul {R : Type 0} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {B : DifferentialGradedAlgebra.{0, 0} R}
    (f : A.A →+* B.A) (hgr hd) (r : R) (a : A.A) :
    (bcHomOfRingHom f hgr hd).toAlgebraHom (r ⊗ₜ[ℤ] (⟨a⟩ : AsRing A.A)) = r • f a := by
  dsimp only [bcHomOfRingHom]
  rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, ← Algebra.smul_def]; rfl

lemma bcSpec_ofHom_ringHom {R : Type 0} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {B : DifferentialGradedAlgebra.{0, 0} R}
    (f : A.A →+* B.A) (hgr hd invFun hl hr) (a : A.A) :
    bcSpec (StrictDGAIso.ofHom (bcHomOfRingHom f hgr hd) invFun hl hr) a = f a := by
  change (bcHomOfRingHom f hgr hd).toAlgebraHom ((1 : R) ⊗ₜ[ℤ] (⟨a⟩ : AsRing A.A)) = f a
  rw [bcHomOfRingHom_tmul, one_smul]

/-- Forget the multiplicative, grading and differential data. -/
def StrictDGAIso.linearEquiv {R : Type} [CommRing R]
    {A B : DifferentialGradedAlgebra.{0, 0} R} (e : StrictDGAIso A B) :
    A.A ≃ₗ[R] B.A :=
  LinearEquiv.ofLinearMap e.fwd.toAlgebraHom.toLinearMap e.inv.toAlgebraHom.toLinearMap
    (LinearMap.ext e.right_inv) (LinearMap.ext e.left_inv)

/-- On the underlying modules this is the ordinary distributivity of
extension of scalars over the tensor product. The grading only affects
the multiplicative and differential laws. -/
def tensorComparison {R : Type} [CommRing R]
    {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} ℤ}
    {B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    (e₁ : StrictDGAIso (baseChangeDGA R A₁) B₁)
    (e₂ : StrictDGAIso (baseChangeDGA R A₂) B₂) :
    (baseChangeDGA R (A₁.tensorProduct A₂)).A ≃ₗ[R] (B₁.tensorProduct B₂).A :=
  letI : Module ℤ (A₁.A ⊗[ℤ] A₂.A) := TensorProduct.instModule
  let f : (R ⊗[ℤ] A₁.A) ≃ₗ[R] B₁.A :=
    LinearEquiv.baseChange ℤ R _ _ AsRing.wrap ≪≫ₗ e₁.linearEquiv
  let g : (R ⊗[ℤ] A₂.A) ≃ₗ[R] B₂.A :=
    LinearEquiv.baseChange ℤ R _ _ AsRing.wrap ≪≫ₗ e₂.linearEquiv
  let a := GradedTensorProduct.of ℤ A₁.grading A₂.grading
  let b := GradedTensorProduct.of R B₁.grading B₂.grading
  LinearEquiv.baseChange ℤ R _ _ (AsRing.wrap.symm ≪≫ₗ a.symm) ≪≫ₗ
    TensorProduct.AlgebraTensorModule.distribBaseChange ℤ R A₁.A A₂.A ≪≫ₗ
    TensorProduct.congr f g ≪≫ₗ b

/-- Restrict a comparison to the integral generators. -/
def specializeLinear {R : Type} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} ℤ} {B : DifferentialGradedAlgebra.{0, 0} R}
    (e : (baseChangeDGA R A).A ≃ₗ[R] B.A) : A.A →+ B.A where
  toFun x := e ((1 : R) ⊗ₜ[ℤ] (⟨x⟩ : AsRing A.A))
  map_zero' := by
    change e ((1 : R) ⊗ₜ[ℤ] (0 : AsRing A.A)) = 0
    rw [TensorProduct.tmul_zero, map_zero]
  map_add' x y := by
    change e ((1 : R) ⊗ₜ[ℤ] (⟨x⟩ + ⟨y⟩ : AsRing A.A)) = _
    rw [TensorProduct.tmul_add, map_add]

/-- Bijectivity is determined on the integral generators. -/
def strictIsoOfComparison {R : Type} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} ℤ} {B : DifferentialGradedAlgebra.{0, 0} R}
    (f : (baseChangeDGA R A).Hom B)
    (e : (baseChangeDGA R A).A ≃ₗ[R] B.A)
    (h : ∀ x : A.A, f.toAlgebraHom ((1 : R) ⊗ₜ[ℤ] (⟨x⟩ : AsRing A.A)) =
      e ((1 : R) ⊗ₜ[ℤ] (⟨x⟩ : AsRing A.A))) :
    StrictDGAIso (baseChangeDGA R A) B := by
  have he (z : (baseChangeDGA R A).A) : f.toAlgebraHom z = e z := by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul r x =>
      obtain ⟨x⟩ := x
      rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, h]
  exact StrictDGAIso.ofHom f e.symm (fun z ↦ by rw [he, e.symm_apply_apply])
    (fun z ↦ by rw [he, e.apply_symm_apply])

/-- Additive specialization map `(A₁ ⊗ A₂) →+ (B₁ ⊗ B₂)` for `bcTensorDGA`. -/
def bcTensorSpecAdd {R : Type 0} [CommRing R]
    {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} ℤ}
    {B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    (e₁ : StrictDGAIso (baseChangeDGA R A₁) B₁)
    (e₂ : StrictDGAIso (baseChangeDGA R A₂) B₂) :
    (A₁.tensorProduct A₂).A →+ (B₁.tensorProduct B₂).A :=
  specializeLinear (A := A₁.tensorProduct A₂) (B := B₁.tensorProduct B₂) (tensorComparison e₁ e₂)

lemma bcTensorSpecAdd_tmul {R : Type 0} [CommRing R]
    {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} ℤ}
    {B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    (e₁ : StrictDGAIso (baseChangeDGA R A₁) B₁)
    (e₂ : StrictDGAIso (baseChangeDGA R A₂) B₂) (a₁ : A₁.A) (a₂ : A₂.A) :
    bcTensorSpecAdd e₁ e₂ (GradedTensorProduct.of ℤ A₁.grading A₂.grading (a₁ ⊗ₜ[ℤ] a₂)) =
      GradedTensorProduct.of R B₁.grading B₂.grading (bcSpec e₁ a₁ ⊗ₜ[R] bcSpec e₂ a₂) := by
  let : Module ℤ (A₁.A ⊗[ℤ] A₂.A) := TensorProduct.instModule
  change GradedTensorProduct.of R B₁.grading B₂.grading
    (TensorProduct.congr _ _ (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ R A₁.A A₂.A
      ((1 : R) ⊗ₜ[ℤ] ((GradedTensorProduct.of ℤ A₁.grading A₂.grading).symm
        (GradedTensorProduct.of ℤ A₁.grading A₂.grading (a₁ ⊗ₜ[ℤ] a₂)))))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- Base change commutes with graded tensor products of DGAs. -/
def bcTensorDGA {R : Type 0} [CommRing R]
    {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} ℤ}
    {B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    (e₁ : StrictDGAIso (baseChangeDGA R A₁) B₁)
    (e₂ : StrictDGAIso (baseChangeDGA R A₂) B₂) :
    StrictDGAIso (baseChangeDGA R (A₁.tensorProduct A₂)) (B₁.tensorProduct B₂) :=
  let toGT_A (a₁ : A₁.A) (a₂ : A₂.A) : (A₁.tensorProduct A₂).A :=
    GradedTensorProduct.of ℤ A₁.grading A₂.grading (a₁ ⊗ₜ[ℤ] a₂)
  let toGT_B (b₁ : B₁.A) (b₂ : B₂.A) : (B₁.tensorProduct B₂).A :=
    GradedTensorProduct.of R B₁.grading B₂.grading (b₁ ⊗ₜ[R] b₂)
  let specAdd := bcTensorSpecAdd e₁ e₂
  have hspec_tmul : ∀ (a₁ : A₁.A) (a₂ : A₂.A),
      specAdd (toGT_A a₁ a₂) = toGT_B (bcSpec e₁ a₁) (bcSpec e₂ a₂) :=
    bcTensorSpecAdd_tmul e₁ e₂
  let specRing : (A₁.tensorProduct A₂).A →+* (B₁.tensorProduct B₂).A :=
    { toFun := specAdd
      map_zero' := specAdd.map_zero
      map_add' := specAdd.map_add
      map_one' := by
        change specAdd (toGT_A 1 1) = toGT_B 1 1
        rw [hspec_tmul, map_one, map_one]
      map_mul' := fun x y ↦ by
        refine dgaTensor_induction A₁ A₂ (P := fun u ↦ specAdd (u * y) = specAdd u * specAdd y)
          (by simp [zero_mul, map_zero])
          (fun u₁ u₂ h₁ h₂ ↦ by simp only [add_mul, map_add, h₁, h₂])
          (fun m₁ n₁ a₁ b₁ ↦ ?_) x
        refine dgaTensor_induction A₁ A₂
          (P := fun v ↦ specAdd (toGT_A a₁.1 b₁.1 * v) = specAdd (toGT_A a₁.1 b₁.1) * specAdd v)
          (by simp [mul_zero, map_zero])
          (fun v₁ v₂ h₁ h₂ ↦ by simp only [mul_add, map_add, h₁, h₂])
          (fun m₂ n₂ a₂ b₂ ↦ ?_) y
        have hmA : toGT_A a₁.1 b₁.1 * toGT_A a₂.1 b₂.1 =
            ((n₁ * m₂).negOnePow : ℤ) • toGT_A (a₁.1 * a₂.1) (b₁.1 * b₂.1) := by
          have h := GradedTensorProduct.tmul_coe_mul_coe_tmul A₁.grading A₂.grading a₁.1 b₁ a₂ b₂.1
          simpa only [toGT_A, GradedTensorProduct.tmul, ← Int.negOnePow_def, Units.smul_def] using h
        have hmB : toGT_B (bcSpec e₁ a₁.1) (bcSpec e₂ b₁.1) * toGT_B (bcSpec e₁ a₂.1) (bcSpec e₂ b₂.1) =
            ((n₁ * m₂).negOnePow : ℤ) • toGT_B (bcSpec e₁ a₁.1 * bcSpec e₁ a₂.1) (bcSpec e₂ b₁.1 * bcSpec e₂ b₂.1) := by
          have h := GradedTensorProduct.tmul_coe_mul_coe_tmul B₁.grading B₂.grading
            (bcSpec e₁ a₁.1) ⟨bcSpec e₂ b₁.1, bcSpec_mem e₂ b₁.2⟩
            ⟨bcSpec e₁ a₂.1, bcSpec_mem e₁ a₂.2⟩ (bcSpec e₂ b₂.1)
          simpa only [toGT_B, GradedTensorProduct.tmul, ← Int.negOnePow_def, Units.smul_def] using h
        change specAdd (toGT_A a₁.1 b₁.1 * toGT_A a₂.1 b₂.1) =
          specAdd (toGT_A a₁.1 b₁.1) * specAdd (toGT_A a₂.1 b₂.1)
        rw [hmA, hspec_tmul, hspec_tmul, map_zsmul specAdd, hspec_tmul, map_mul, map_mul, hmB] }
  let fwd : (baseChangeDGA R (A₁.tensorProduct A₂)).Hom (B₁.tensorProduct B₂) :=
    bcHomOfRingHom specRing
      (fun n x hx ↦ by
        refine Submodule.span_induction ?_ (by simp)
          (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
          (fun c u _ hu ↦ by
            have h1 : @HSMul.hSMul ℤ (A₁.tensorProduct A₂).A (A₁.tensorProduct A₂).A
                (@instHSMul ℤ _ (A₁.tensorProduct A₂).isAlg.toModule.toSMul) c u = c • u :=
              (zsmul_eq_module_smul (A₁.tensorProduct A₂).isAlg.toModule c u).symm
            erw [h1]
            rw [map_zsmul specRing c u]
            exact zsmul_mem hu c) hx
        rintro _ ⟨p, q, a₁, a₂, ha₁, ha₂, rfl, rfl⟩
        change specAdd (toGT_A a₁ a₂) ∈ _
        rw [hspec_tmul]
        exact DifferentialGradedAlgebra.tmul_mem_grading B₁ B₂ p q _ _
          (bcSpec_mem e₁ ha₁) (bcSpec_mem e₂ ha₂))
      (fun x ↦ by
        refine dgaTensor_induction A₁ A₂
          (P := fun u ↦ specAdd ((A₁.tensorProduct A₂).d u) = (B₁.tensorProduct B₂).d (specAdd u))
          (by simp) (fun u v hu hv ↦ by simp only [map_add, hu, hv])
          (fun m n a₁ a₂ ↦ ?_) x
        have hdA := tensorProductDifferential_tmul A₁ A₂ m a₁ a₂.1
        have hdB := tensorProductDifferential_tmul B₁ B₂ m ⟨bcSpec e₁ a₁.1, bcSpec_mem e₁ a₁.2⟩ (bcSpec e₂ a₂.1)
        change specAdd ((A₁.tensorProduct A₂).d (toGT_A a₁.1 a₂.1)) =
          (B₁.tensorProduct B₂).d (specAdd (toGT_A a₁.1 a₂.1))
        erw [hdA]
        rw [hspec_tmul]
        erw [hdB]
        rw [map_add specAdd, map_zsmul specAdd,
          show specAdd (toGT_A (A₁.d a₁.1) a₂.1) = toGT_B (bcSpec e₁ (A₁.d a₁.1)) (bcSpec e₂ a₂.1) from
            hspec_tmul _ _,
          show specAdd (toGT_A a₁.1 (A₂.d a₂.1)) = toGT_B (bcSpec e₁ a₁.1) (bcSpec e₂ (A₂.d a₂.1)) from
            hspec_tmul _ _,
          bcSpec_d e₁, bcSpec_d e₂])
  strictIsoOfComparison fwd (tensorComparison e₁ e₂) (fun x ↦ by
    rw [bcHomOfRingHom_tmul, one_smul]
    rfl)

lemma bcTensorDGA_spec_tmul {R : Type 0} [CommRing R]
    {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} ℤ}
    {B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    (e₁ : StrictDGAIso (baseChangeDGA R A₁) B₁)
    (e₂ : StrictDGAIso (baseChangeDGA R A₂) B₂)
    (a₁ : A₁.A) (a₂ : A₂.A) :
    bcSpec (bcTensorDGA e₁ e₂) (GradedTensorProduct.of ℤ A₁.grading A₂.grading (a₁ ⊗ₜ[ℤ] a₂)) =
      GradedTensorProduct.of R B₁.grading B₂.grading (bcSpec e₁ a₁ ⊗ₜ[R] bcSpec e₂ a₂) := by
  dsimp only [bcTensorDGA, strictIsoOfComparison]
  rw [bcSpec_ofHom_ringHom]
  exact bcTensorSpecAdd_tmul e₁ e₂ a₁ a₂

/-- Base change commutes with graded opposite DGAs. -/
def bcOppDGA {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {B : DifferentialGradedAlgebra.{0, 0} R}
    (e : StrictDGAIso (baseChangeDGA R A) B) :
    StrictDGAIso (baseChangeDGA R (oppAlgebra A)) (oppAlgebra B) :=
  let specRing : (oppAlgebra A).A →+* (oppAlgebra B).A :=
    { toFun := fun x ↦ rev B (bcSpec e ((rev A).symm x))
      map_zero' := by simp [map_zero]
      map_add' := fun x y ↦ by simp only [map_add]
      map_one' := by
        have h1 : rev A (1 : A.A) = 1 := by
          apply (opposite ℤ A).equiv.injective
          rw [rev, LinearEquiv.apply_symm_apply, (opposite ℤ A).map_one]
        have h2 : rev B (1 : B.A) = 1 := by
          apply (opposite R B).equiv.injective
          rw [rev, LinearEquiv.apply_symm_apply, (opposite R B).map_one]
        change rev B (bcSpec e ((rev A).symm 1)) = 1
        rw [← h1, LinearEquiv.symm_apply_apply, map_one, h2]
      map_mul' := fun x y ↦ by
        obtain ⟨a, rfl⟩ := (rev A).surjective x
        obtain ⟨b, rfl⟩ := (rev A).surjective y
        induction a using DirectSum.Decomposition.inductionOn A.grading with
        | zero => simp [map_zero]
        | add a₁ a₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
        | @homogeneous p a =>
        induction b using DirectSum.Decomposition.inductionOn A.grading with
        | zero => simp [map_zero]
        | add b₁ b₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
        | @homogeneous q b =>
          rw [rev_mul A b.2 a.2]
          change rev B (bcSpec e ((rev A).symm ((q * p).negOnePow • rev A (b.1 * a.1)))) =
            rev B (bcSpec e ((rev A).symm (rev A a.1))) *
              rev B (bcSpec e ((rev A).symm (rev A b.1)))
          rw [Units.smul_def, map_zsmul (rev A).symm, LinearEquiv.symm_apply_apply,
            LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
            map_zsmul (bcSpec e), map_zsmul (rev B), map_mul,
            rev_mul B (bcSpec_mem e b.2) (bcSpec_mem e a.2), Units.smul_def] }
  let fwd : (baseChangeDGA R (oppAlgebra A)).Hom (oppAlgebra B) :=
    bcHomOfRingHom specRing
      (fun n x hx ↦ by
        obtain ⟨a, rfl⟩ := (rev A).surjective x
        have ha : a ∈ A.grading n := (rev_mem A n a).mp hx
        change rev B (bcSpec e ((rev A).symm (rev A a))) ∈ _
        rw [LinearEquiv.symm_apply_apply]
        exact (rev_mem B n _).mpr (bcSpec_mem e ha))
      (fun x ↦ by
        obtain ⟨a, rfl⟩ := (rev A).surjective x
        rw [← rev_d]
        change rev B (bcSpec e ((rev A).symm (rev A (A.d a)))) =
          (oppAlgebra B).d (rev B (bcSpec e ((rev A).symm (rev A a))))
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, bcSpec_d e, rev_d])
  let flip : AsRing (oppAlgebra A).A ≃ₗ[ℤ] AsRing A.A :=
    AsRing.wrap.symm ≪≫ₗ (rev A).symm ≪≫ₗ AsRing.wrap
  let cmp := LinearEquiv.baseChange ℤ R _ _ flip ≪≫ₗ e.linearEquiv ≪≫ₗ rev B
  strictIsoOfComparison fwd cmp (fun x ↦ by
    rw [bcHomOfRingHom_tmul, one_smul]
    rfl)

/-- Base change commutes with the enveloping DG algebra `E A = Aᵒᵖ ⊗ A`. -/
def bcEnvDGA {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {B : DifferentialGradedAlgebra.{0, 0} R}
    (e : StrictDGAIso (baseChangeDGA R A) B) :
    StrictDGAIso (baseChangeDGA R (E A)) (E B) :=
  bcTensorDGA (bcOppDGA e) e

lemma bcEnvDGA_spec_pt {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {B : DifferentialGradedAlgebra.{0, 0} R}
    (e : StrictDGAIso (baseChangeDGA R A) B) (a₁ a₂ : A.A) :
    bcSpec (bcEnvDGA e) (pt A a₁ a₂) = pt B (bcSpec e a₁) (bcSpec e a₂) := by
  change bcSpec (bcTensorDGA (bcOppDGA e) e)
    (GradedTensorProduct.of ℤ (oppAlgebra A).grading A.grading (rev A a₁ ⊗ₜ[ℤ] a₂)) = _
  rw [bcTensorDGA_spec_tmul]
  have hr : bcSpec (bcOppDGA e) (rev A a₁) = rev B (bcSpec e a₁) := by
    dsimp only [bcOppDGA, strictIsoOfComparison]
    rw [bcSpec_ofHom_ringHom]
    change rev B (bcSpec e ((rev A).symm (rev A a₁))) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [hr]; rfl


/-- Build a strict DG module isomorphism `baseChangeDGMod R M ≅ restrictScalars e.fwd N` from an
`R`-linear equivalence `R ⊗[ℤ] AsAb M.M ≃ₗ[R] N.M` whose `1 ⊗ₜ -` specialization preserves grading,
differential, and right action along `bcSpec e`. -/
def bcModIsoOfEquiv {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {B : DifferentialGradedAlgebra.{0, 0} R}
    (e : StrictDGAIso (baseChangeDGA R A) B)
    (M : DifferentialGradedModule.{0, 0, 0} A)
    (N : DifferentialGradedModule.{0, 0, 0} B)
    (eqv : (R ⊗[ℤ] AsAb M.M) ≃ₗ[R] N.M)
    (hgr : ∀ n m, m ∈ M.grading n → eqv ((1 : R) ⊗ₜ[ℤ] ⟨m⟩) ∈ N.grading n)
    (hd : ∀ m, eqv ((1 : R) ⊗ₜ[ℤ] ⟨M.d m⟩) = N.d (eqv ((1 : R) ⊗ₜ[ℤ] ⟨m⟩)))
    (hsmul : ∀ (a : A.A) (m : M.M),
      eqv ((1 : R) ⊗ₜ[ℤ] ⟨let _ := M.rmodule; op a • m⟩) =
        (let _ := N.rmodule; op (bcSpec e a) • eqv ((1 : R) ⊗ₜ[ℤ] ⟨m⟩))) :
    baseChangeDGMod R M ≅ restrictScalars e.fwd N :=
  let eqvM : (baseChangeDGMod R M).M ≃ₗ[R] (restrictScalars e.fwd N).M :=
    (BaseDGModCarrier.toTensorEquiv (R := R) (M := M)).trans eqv
  have heqv_tmul : ∀ (r : R) (m : M.M),
      eqv (r ⊗ₜ[ℤ] ⟨m⟩) = r • eqv ((1 : R) ⊗ₜ[ℤ] ⟨m⟩) := fun r m ↦ by
    rw [show r ⊗ₜ[ℤ] (⟨m⟩ : AsAb M.M) = r • ((1 : R) ⊗ₜ[ℤ] ⟨m⟩) from by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], eqv.map_smul]
  have hfwd_smul : ∀ (x : (baseChangeDGMod R M).M) (u : (baseChangeDGA R A).A),
      eqvM (let _ := (baseChangeDGMod R M).rmodule; op u • x) =
        (let _ := (restrictScalars e.fwd N).rmodule; op u • eqvM x) := by
    intro x u
    obtain ⟨t, rfl⟩ := (BaseDGModCarrier.toTensorEquiv (R := R) (M := M)).symm.surjective x
    let _ := (baseChangeDGMod R M).rmodule
    let _ := (restrictScalars e.fwd N).rmodule
    let _ := N.rmodule
    let _ := N.isScalarTower
    induction u using TensorProduct.inductionOn generalizing t with
    | add u₁ u₂ h₁ h₂ => simp only [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
    | tmul s a =>
      obtain ⟨a⟩ := a
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
      | tmul r m =>
        obtain ⟨m⟩ := m
        change eqvM (op (s ⊗ₜ[ℤ] (⟨a⟩ : AsRing A.A)) • (⟨r ⊗ₜ[ℤ] ⟨m⟩⟩ : BaseDGModCarrier R M)) =
          op (e.fwd.toAlgebraHom (s ⊗ₜ[ℤ] (⟨a⟩ : AsRing A.A))) • eqv (r ⊗ₜ[ℤ] ⟨m⟩)
        rw [BaseDGModCarrier.op_tmul_smul_tmul, bcFwd_tmul, MulOpposite.op_smul, smul_assoc]
        change eqv ((s * r) ⊗ₜ[ℤ] ⟨let _ := M.rmodule; op a • m⟩) =
          s • (op (bcSpec e a) • eqv (r ⊗ₜ[ℤ] ⟨m⟩))
        rw [heqv_tmul (s * r), heqv_tmul r, hsmul a m, smul_comm (op (bcSpec e a)) r, smul_smul]
  have hfwd_gr : ∀ (n : ℤ) (x : (baseChangeDGMod R M).M),
      x ∈ (baseChangeDGMod R M).grading n → eqvM x ∈ (restrictScalars e.fwd N).grading n := by
    intro n x hx
    rcases hx with ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      change eqvM (BaseDGModCarrier.modInclR R M n (t₁ + t₂)) ∈ N.grading n
      rw [map_add, map_add]; exact Submodule.add_mem _ h₁ h₂
    | tmul r m =>
      change eqv (r ⊗ₜ[ℤ] ⟨m.val.1⟩) ∈ N.grading n
      rw [heqv_tmul]
      exact Submodule.smul_mem _ r (hgr n m.val.1 m.val.2)
  have hinv_gr : ∀ (n : ℤ) (y : N.M),
      y ∈ N.grading n → eqvM.symm y ∈ (baseChangeDGMod R M).grading n := by
    classical
    intro n y hy
    let x := eqvM.symm y
    let dM := DirectSum.decompose (baseChangeDGMod R M).grading x
    have hdecomp : DirectSum.decompose N.grading y =
        DirectSum.map (fun m ↦
          { toFun := fun z : (baseChangeDGMod R M).grading m ↦
              (⟨eqvM z.1, hfwd_gr m z.1 z.2⟩ : N.grading m)
            map_zero' := Subtype.ext (map_zero _)
            map_add' := fun a b ↦ Subtype.ext (map_add _ _ _) }) dM := by
      apply (DirectSum.decomposeLinearEquiv N.grading).symm.injective
      change DirectSum.coeAddMonoidHom N.grading (DirectSum.Decomposition.decompose' y) =
        DirectSum.coeAddMonoidHom N.grading _
      rw [DirectSum.Decomposition.left_inv, show y = eqvM x from (eqvM.apply_symm_apply y).symm]
      have hcoe : ∀ g : ⨁ m, (baseChangeDGMod R M).grading m,
          eqvM (DirectSum.coeAddMonoidHom (baseChangeDGMod R M).grading g) =
            DirectSum.coeAddMonoidHom N.grading (DirectSum.map (fun m ↦
              { toFun := fun z : (baseChangeDGMod R M).grading m ↦
                  (⟨eqvM z.1, hfwd_gr m z.1 z.2⟩ : N.grading m)
                map_zero' := Subtype.ext (map_zero _)
                map_add' := fun a b ↦ Subtype.ext (map_add _ _ _) }) g) := by
        intro g
        induction g using DirectSum.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | of m z => simp only [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← hcoe dM, show DirectSum.coeAddMonoidHom (baseChangeDGMod R M).grading dM = x from
        DirectSum.Decomposition.left_inv x]
    have hzero : ∀ m : ℤ, m ≠ n → (dM m).1 = 0 := by
      intro m hmn
      apply eqvM.injective
      rw [map_zero]
      have h1 : ((DirectSum.decompose N.grading y) m).1 = 0 :=
        DirectSum.decompose_of_mem_ne N.grading hy hmn.symm
      rw [hdecomp, DirectSum.map_apply] at h1; exact h1
    have hx_eq : x = (dM n).1 := by
      conv_lhs => rw [← DirectSum.Decomposition.left_inv (ℳ := (baseChangeDGMod R M).grading) x]
      rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
      change ∑ m ∈ dM.support, (dM m).1 = (dM n).1
      by_cases hn : n ∈ dM.support
      · rw [Finset.sum_eq_single n (fun m _ hmn ↦ hzero m hmn) (fun h ↦ absurd hn h)]
      · rw [Finset.sum_eq_zero (fun m hm ↦ hzero m fun h ↦ hn (h ▸ hm))]
        have h0 : dM n = 0 := DFinsupp.notMem_support_iff.mp hn
        rw [h0]; rfl
    change x ∈ _; rw [hx_eq]; exact (dM n).2
  have hfwd_d : ∀ x : (baseChangeDGMod R M).M,
      eqvM ((baseChangeDGMod R M).d x) = N.d (eqvM x) := by
    intro x
    obtain ⟨t, rfl⟩ := (BaseDGModCarrier.toTensorEquiv (R := R) (M := M)).symm.surjective x
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul r m =>
      obtain ⟨m⟩ := m
      change eqvM (BaseDGModCarrier.diff R M ⟨r ⊗ₜ[ℤ] ⟨m⟩⟩) = N.d (eqv (r ⊗ₜ[ℤ] ⟨m⟩))
      rw [BaseDGModCarrier.diff_tmul]
      change eqv (r ⊗ₜ[ℤ] ⟨M.d m⟩) = N.d (eqv (r ⊗ₜ[ℤ] ⟨m⟩))
      rw [heqv_tmul r (M.d m), heqv_tmul r m, map_smul, hd]
  { hom :=
      { toFun := eqvM.toLinearMap
        map_smul := hfwd_smul
        map_grading := hfwd_gr
        map_d := LinearMap.ext hfwd_d }
    inv :=
      { toFun := eqvM.symm.toLinearMap
        map_smul := fun y u ↦ eqvM.injective (by
          change eqvM (eqvM.symm _) = eqvM (let _ := (baseChangeDGMod R M).rmodule; op u • eqvM.symm y)
          rw [eqvM.apply_symm_apply, hfwd_smul, eqvM.apply_symm_apply])
        map_grading := hinv_gr
        map_d := LinearMap.ext fun y ↦ eqvM.injective (by
          change eqvM (eqvM.symm (N.d y)) = eqvM ((baseChangeDGMod R M).d (eqvM.symm y))
          rw [eqvM.apply_symm_apply, hfwd_d, eqvM.apply_symm_apply]) }
    hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext eqvM.symm_apply_apply)
    inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext eqvM.apply_symm_apply) }

end IntegralARC.Crossing
