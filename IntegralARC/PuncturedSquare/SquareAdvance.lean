/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.PuncturedSquare.SquareSucc
public import IntegralARC.ProjectiveLine.SuccAdvance
public import IntegralARC.Kernel.HomAdvance
public import IntegralARC.Lift.StabilizedLift

/-! # Graph-module advance for the punctured-square successor (Lemma 4.3, part 2)

Over an arbitrary commutative ring `R : Type`, proves that the localized successor functor
`rHomD (psSuccBim R)` sends the graph module `psGraphMod R n = L_n ⊠ L_n` (restricted along
`psProjAA R`) to `psGraphMod R (n + 1)`:

1. **Product projections and localized graph module:**
   - `psShuffleUToTensor : (psShuffleU R).Hom (tensorProduct (p1LocU R true) (p1LocU R true))`
     and `psShuffleVToTensor : (psShuffleV R).Hom (tensorProduct (p1LocV R true) (p1LocV R true))`
     constructed via `shuffleLiftPair`, compatible with `psProjAA R` (`psShuffleUToTensor_comp`,
     `psShuffleVToTensor_comp`).
   - `psGraphShuffleU R n`: restriction of `dgExtModule (graphLocU R true n) (graphLocU R true n)`
     along `psShuffleUToTensor R`, with zero differential (`psGraphShuffleU_d`) and strict
     restriction isomorphism `psGraphShuffleU_restrictIso` to `psGraphMod R n`.
2. **Strict Künneth isomorphism on `TwistRow`:**
   - `psSuccRow_extIso`: strict right DG `C`-module isomorphism
     `TwistRow.module (psSuccDataU R) (psGraphShuffleU R n) ((psSuccHom R).comp (psShuffleVHom R)) _
       ≅ restrictScalars (psProjAA R) (dgExtModule (succRow R true n) (succRow R true n))`
     and the induced isomorphism `psSuccHom_extIso` on `homPresentation (psSuccBim R)`.
3. **Derived-category advance:**
   - `graphMod_extFlat` and `succRow_extFlat` (bounded complexes of finitely generated free
     `R`-modules).
   - `psSucc_rHom_psGraphShuffleU_iso` and `psSucc_rHom_psGraph_iso`.
-/

@[expose] public noncomputable section

namespace IntegralARC.PuncturedSquare

open CategoryTheory MulOpposite TauCeti TauCeti.PathAlgebra
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Lift IntegralARC.Kernel IntegralARC.ProjectiveLine
open scoped TensorProduct GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

local instance (priority := high) psAdvAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) psAdvModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

/-! ## Section 1: Product projections and `psGraphShuffleU` -/

section ProductProj

variable (R : Type) [CommRing R]

private lemma negOnePow_sq_zsmul {M : Type*} [AddCommGroup M] (k : ℤ) (x : M) :
    (k.negOnePow : ℤ) • (k.negOnePow : ℤ) • x = x := by
  rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
    Int.negOnePow_even _ ⟨k, rfl⟩, Units.val_one, one_zsmul]

private lemma negOnePow_eq_of_mod {a b : ℤ} (h : Even (a - b)) :
    (a.negOnePow : ℤ) = (b.negOnePow : ℤ) :=
  congrArg Units.val (IntegralARC.Kernel.negOnePow_eq_of_even_sub h)

private lemma tensorInclLeft_mul_right {A B : DifferentialGradedAlgebra.{0, 0} R}
    (a : A.A) (b : B.A) :
    (tensorInclLeft A B).toAlgebraHom a * (tensorInclRight A B).toAlgebraHom b =
      GradedTensorProduct.of R A.grading B.grading (a ⊗ₜ[R] b) := by
  change GradedTensorProduct.includeLeft A.grading B.grading a *
      GradedTensorProduct.includeRight A.grading B.grading b = _
  rw [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
  exact (GradedTensorProduct.tmul_zero_coe_mul_coe_tmul A.grading B.grading a
    ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ b).trans
    (by rw [mul_one, one_mul])

private lemma tensorInclRight_mul_left {A B : DifferentialGradedAlgebra.{0, 0} R}
    {m n : ℤ} {a : A.A} {b : B.A} (ha : a ∈ A.grading m) (hb : b ∈ B.grading n) :
    (tensorInclRight A B).toAlgebraHom b * (tensorInclLeft A B).toAlgebraHom a =
      ((m * n).negOnePow : ℤ) • GradedTensorProduct.of R A.grading B.grading (a ⊗ₜ[R] b) := by
  have hcomm := anticommutesAlong_tensorIncl A B m n ⟨a, ha⟩ ⟨b, hb⟩
  have h1 : ((m * n).negOnePow : ℤ) •
      ((tensorInclLeft A B).toAlgebraHom a * (tensorInclRight A B).toAlgebraHom b) =
      (tensorInclRight A B).toAlgebraHom b * (tensorInclLeft A B).toAlgebraHom a := by
    rw [hcomm, Units.smul_def, mul_comm n m, ← Int.negOnePow_def, negOnePow_sq_zsmul]
  rw [← h1, tensorInclLeft_mul_right]

lemma shuffleToTensor_comm {n : ℕ} {Q : Quiver.{0} (Fin n)}
    (D : @QuiverDGData R _ n Q) (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool)
    (p q : TauCeti.Quiver.TotalPath (Fin n))
    (_ : pinCount isPin p.2.2 = 0 ∨ pinCount isPin q.2.2 = 0) :
    (tensorInclRight D.algebra D.algebra).toAlgebraHom (@ofPath R (Fin n) _ Q q) *
        (tensorInclLeft D.algebra D.algebra).toAlgebraHom (@ofPath R (Fin n) _ Q p) =
      ((p.2.2.addWeight D.degree * q.2.2.addWeight D.degree).negOnePow : ℤ) •
        ((tensorInclLeft D.algebra D.algebra).toAlgebraHom (@ofPath R (Fin n) _ Q p) *
          (tensorInclRight D.algebra D.algebra).toAlgebraHom (@ofPath R (Fin n) _ Q q)) := by
  rw [tensorInclRight_mul_left R
        (@ofPath_mem_gradeBy R _ (Fin n) Q ℤ _ D.degree p)
        (@ofPath_mem_gradeBy R _ (Fin n) Q ℤ _ D.degree q),
      tensorInclLeft_mul_right]

/-- Canonical product projection `psShuffleU R ⟶ tensorProduct (p1LocU R true) (p1LocU R true)`. -/
def psShuffleUToTensor :
    (psShuffleU R).Hom (tensorProduct (p1LocU R true) (p1LocU R true)) :=
  @shuffleLiftPair R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
    (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)
    (tensorProduct (p1LocU R true) (p1LocU R true))
    (tensorInclLeft (p1LocU R true) (p1LocU R true))
    (tensorInclRight (p1LocU R true) (p1LocU R true))
    (shuffleToTensor_comm R (p1DrinUData R) (p1DrinUIsPin R))

/-- Canonical product projection `psShuffleV R ⟶ tensorProduct (p1LocV R true) (p1LocV R true)`. -/
def psShuffleVToTensor :
    (psShuffleV R).Hom (tensorProduct (p1LocV R true) (p1LocV R true)) :=
  @shuffleLiftPair R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true))
    (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)
    (tensorProduct (p1LocV R true) (p1LocV R true))
    (tensorInclLeft (p1LocV R true) (p1LocV R true))
    (tensorInclRight (p1LocV R true) (p1LocV R true))
    (shuffleToTensor_comm R (p1DrinVData R) (p1DrinVIsPin R))

lemma psShuffleUToTensor_comp_inclL :
    (psShuffleUToTensor R).comp (psShuffleUInclL R) =
      tensorInclLeft (p1LocU R true) (p1LocU R true) :=
  @shuffleLiftPair_comp_inclL R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
    (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)
    (tensorProduct (p1LocU R true) (p1LocU R true)) _ _ _

lemma psShuffleUToTensor_comp_inclR :
    (psShuffleUToTensor R).comp (psShuffleUInclR R) =
      tensorInclRight (p1LocU R true) (p1LocU R true) :=
  @shuffleLiftPair_comp_inclR R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
    (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)
    (tensorProduct (p1LocU R true) (p1LocU R true)) _ _ _

lemma psShuffleVToTensor_comp_inclL :
    (psShuffleVToTensor R).comp (psShuffleVInclL R) =
      tensorInclLeft (p1LocV R true) (p1LocV R true) :=
  @shuffleLiftPair_comp_inclL R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true))
    (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)
    (tensorProduct (p1LocV R true) (p1LocV R true)) _ _ _

lemma psShuffleVToTensor_comp_inclR :
    (psShuffleVToTensor R).comp (psShuffleVInclR R) =
      tensorInclRight (p1LocV R true) (p1LocV R true) :=
  @shuffleLiftPair_comp_inclR R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true))
    (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)
    (tensorProduct (p1LocV R true) (p1LocV R true)) _ _ _

private lemma psLiftPair_comp_toTensor {E S : DifferentialGradedAlgebra.{0, 0} R}
    (π : E.Hom (tensorProduct S S)) (j : (p1PinFD R).toDGA.Hom S)
    (iL iR : S.Hom E) (hL : π.comp iL = tensorInclLeft S S) (hR : π.comp iR = tensorInclRight S S)
    (hcL hcR) :
    π.comp (psLiftPair (iL.comp j) (iR.comp j) hcL hcR) =
      (tensorHomPair j j).comp (psProjAA R) := by
  have hπL : ∀ a : (p1PinFD R).toDGA.A,
      π.toAlgebraHom ((iL.comp j).toAlgebraHom a) =
        (tensorInclLeft S S).toAlgebraHom (j.toAlgebraHom a) := fun a ↦
    congrArg (fun f ↦ f.toAlgebraHom (j.toAlgebraHom a)) hL
  have hπR : ∀ b : (p1PinFD R).toDGA.A,
      π.toAlgebraHom ((iR.comp j).toAlgebraHom b) =
        (tensorInclRight S S).toAlgebraHom (j.toAlgebraHom b) := fun b ↦
    congrArg (fun f ↦ f.toAlgebraHom (j.toAlgebraHom b)) hR
  have hm12 : ∀ z : (p1AA R).A,
      π.toAlgebraHom (psMul12 (iL.comp j) (iR.comp j) z) =
        (tensorHomPair j j).toAlgebraHom z := by
    intro z
    obtain ⟨t, rfl⟩ := (aaOf R).surjective z
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      rw [psMul12_tmul, map_mul, hπL, hπR, tensorInclLeft_mul_right]
      exact (tensorHomPair_tmul j j a b).symm
  have hm21 : ∀ z : (p1AA R).A,
      π.toAlgebraHom (psMul21 (iL.comp j) (iR.comp j) z) =
        (tensorHomPair j j).toAlgebraHom z := by
    have hlin : π.toAlgebraHom.toLinearMap.comp (psMul21 (iL.comp j) (iR.comp j)) =
        (tensorHomPair j j).toAlgebraHom.toLinearMap := by
      apply (aaPathBasis R).ext
      rintro ⟨p, q⟩
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, psMul21, Module.Basis.constr_basis,
        map_zsmul, map_mul, hπL, hπR, pinOfPath]
      rw [tensorInclRight_mul_left R
            (j.map_grading _ _ (ofPath_mem_gradeBy (k := R) (Q := P1V true) (p1DiagDeg (withPin := true)) p))
            (j.map_grading _ _ (ofPath_mem_gradeBy (k := R) (Q := P1V true) (p1DiagDeg (withPin := true)) q)),
          negOnePow_sq_zsmul, aaPathBasis_apply]
      exact (tensorHomPair_tmul j j (pinOfPath R p) (pinOfPath R q)).symm
    exact fun z ↦ congrArg (fun f ↦ f z) hlin
  apply dgaHom_ext
  intro x
  change π.toAlgebraHom ((psLiftPair (iL.comp j) (iR.comp j) hcL hcR).toAlgebraHom x) =
    (tensorHomPair j j).toAlgebraHom ((psProjAA R).toAlgebraHom x)
  rw [psLiftPair_apply, map_add, hm12, hm21, ← map_add]
  rfl

lemma psShuffleUToTensor_comp :
    (psShuffleUToTensor R).comp (psShuffleUHom R) =
      (tensorHomPair (p1LocUHom R true) (p1LocUHom R true)).comp (psProjAA R) :=
  psLiftPair_comp_toTensor R (psShuffleUToTensor R) (p1LocUHom R true)
    (psShuffleUInclL R) (psShuffleUInclR R)
    (psShuffleUToTensor_comp_inclL R) (psShuffleUToTensor_comp_inclR R) _ _

lemma psShuffleVToTensor_comp :
    (psShuffleVToTensor R).comp (psShuffleVHom R) =
      (tensorHomPair (p1LocVHom R true) (p1LocVHom R true)).comp (psProjAA R) :=
  psLiftPair_comp_toTensor R (psShuffleVToTensor R) (p1LocVHom R true)
    (psShuffleVInclL R) (psShuffleVInclR R)
    (psShuffleVToTensor_comp_inclL R) (psShuffleVToTensor_comp_inclR R) _ _

/-- Strict right DG `psShuffleU R`-module lifting `psGraphMod R n = L_n ⊠ L_n`. -/
def psGraphShuffleU (n : ℕ) : DifferentialGradedModule.{0, 0, 0} (psShuffleU R) :=
  DifferentialGradedModule.restrictScalars (psShuffleUToTensor R)
    (dgExtModule (graphLocU R true n) (graphLocU R true n))

lemma psGraphShuffleU_d (n : ℕ) : (psGraphShuffleU R n).d = 0 := by
  apply LinearMap.ext; intro z
  change dgExtDifferential (graphLocU R true n) (graphLocU R true n) z = 0
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | tmul m₁ m₂ =>
    induction m₁ using DirectSum.Decomposition.inductionOn (graphLocU R true n).grading with
    | zero => rw [TensorProduct.zero_tmul, map_zero]
    | add x y hx hy => rw [TensorProduct.add_tmul, map_add, hx, hy, add_zero]
    | @homogeneous p m₁ =>
      rw [dgExtDifferential_tmul, graphLocU_d, LinearMap.zero_apply, LinearMap.zero_apply,
        TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero, add_zero]

/-- Strict isomorphism between `restrictScalars (psShuffleUHom R) (psGraphShuffleU R n)` and
`psGraphMod R n`. -/
def psGraphShuffleU_restrictIso (n : ℕ) :
    DifferentialGradedModule.restrictScalars (psShuffleUHom R) (psGraphShuffleU R n) ≅
      psGraphMod R n :=
  let e1 : DifferentialGradedModule.restrictScalars (psShuffleUHom R) (psGraphShuffleU R n) ≅
      DifferentialGradedModule.restrictScalars (psProjAA R)
        (DifferentialGradedModule.restrictScalars
          (tensorHomPair (p1LocUHom R true) (p1LocUHom R true))
          (dgExtModule (graphLocU R true n) (graphLocU R true n))) :=
    { hom :=
        { toFun := LinearMap.id
          map_smul := fun z c ↦ congrArg (fun f ↦
              (dgExtModule (graphLocU R true n) (graphLocU R true n)).rmodule.smul
                (op (f.toAlgebraHom c)) z) (psShuffleUToTensor_comp R)
          map_grading := fun _ _ h ↦ h
          map_d := rfl }
      inv :=
        { toFun := LinearMap.id
          map_smul := fun z c ↦ (congrArg (fun f ↦
              (dgExtModule (graphLocU R true n) (graphLocU R true n)).rmodule.smul
                (op (f.toAlgebraHom c)) z) (psShuffleUToTensor_comp R)).symm
          map_grading := fun _ _ h ↦ h
          map_d := rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let e2 : DifferentialGradedModule.restrictScalars
        (tensorHomPair (p1LocUHom R true) (p1LocUHom R true))
        (dgExtModule (graphLocU R true n) (graphLocU R true n)) ≅
      dgExtModule (graphMod R true n) (graphMod R true n) :=
    dgExtModule_restrictScalars_pair_iso (p1LocUHom R true) (p1LocUHom R true)
      (graphLocU R true n) (graphLocU R true n) ≪≫
    dgExtModuleIso (graphLocU_restrictIso R true n) (graphLocU_restrictIso R true n)
  e1 ≪≫ (restrictScalarsFunctor (psProjAA R)).mapIso e2

end ProductProj

/-! ## Section 2: Strict Künneth isomorphism on `TwistRow` -/

section RowKunneth

variable (R : Type) [CommRing R]

private lemma rmod_smul_zero {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (a : A.A) :
    M.rmodule.smul (op a) 0 = 0 := by
  letI := M.rmodule; exact smul_zero (op a)

private lemma rmod_smul_add {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (a : A.A) (x y : M.M) :
    M.rmodule.smul (op a) (x + y) = M.rmodule.smul (op a) x + M.rmodule.smul (op a) y := by
  letI := M.rmodule; exact smul_add (op a) x y

private lemma rmod_zero_smul {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (x : M.M) :
    M.rmodule.smul (op (0 : A.A)) x = 0 := by
  letI := M.rmodule; rw [MulOpposite.op_zero]; exact zero_smul _ x

private lemma rmod_one_smul {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (x : M.M) :
    M.rmodule.smul (op (1 : A.A)) x = x := by
  letI := M.rmodule; rw [MulOpposite.op_one]; exact one_smul _ x

private lemma rmod_add_smul {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (a b : A.A) (x : M.M) :
    M.rmodule.smul (op (a + b)) x = M.rmodule.smul (op a) x + M.rmodule.smul (op b) x := by
  letI := M.rmodule; rw [MulOpposite.op_add]; exact add_smul (op a) (op b) x

private lemma rmod_mul_smul {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (a b : A.A) (x : M.M) :
    M.rmodule.smul (op (a * b)) x = M.rmodule.smul (op b) (M.rmodule.smul (op a) x) := by
  letI := M.rmodule; rw [MulOpposite.op_mul]; exact mul_smul (op b) (op a) x

private lemma rmod_zsmul_left {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (z : ℤ) (a : A.A) (x : M.M) :
    M.rmodule.smul (op (z • a)) x = z • M.rmodule.smul (op a) x := by
  let _ := M.rmodule; rw [MulOpposite.op_smul]; exact smul_assoc z (op a) x

private lemma rmod_zsmul_right {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (a : A.A) (z : ℤ) (x : M.M) :
    M.rmodule.smul (op a) (z • x) = z • M.rmodule.smul (op a) x := by
  let _ := M.rmodule; exact smul_comm (op a) z x

private lemma rmod_rsmul_left {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (r : R) (a : A.A) (x : M.M) :
    M.rmodule.smul (op (r • a)) x = r • M.rmodule.smul (op a) x := by
  let _ := M.rmodule; have := M.isScalarTower
  rw [MulOpposite.op_smul]; exact smul_assoc r (op a) x

private lemma rmod_rsmul_right {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (a : A.A) (r : R) (x : M.M) :
    M.rmodule.smul (op a) (r • x) = r • M.rmodule.smul (op a) x := by
  let _ := M.rmodule; have := M.isScalarTower
  change op a • (r • x) = r • (op a • x)
  rw [← smul_one_smul A.Aᵐᵒᵖ r x, ← mul_smul, ← smul_one_smul A.Aᵐᵒᵖ r (op a • x), ← mul_smul]
  congr 1; rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

private lemma psGraphShuffleU_smul_inclL_mul_inclR (n : ℕ)
    {r q₂ : ℤ} {u₁ u₂ : (p1LocU R true).A} (hu₁ : u₁ ∈ (p1LocU R true).grading r)
    (m₁ : (graphLocU R true n).M) {m₂ : (graphLocU R true n).M}
    (hm₂ : m₂ ∈ (graphLocU R true n).grading q₂) :
    (psGraphShuffleU R n).rmodule.smul
        (op ((psShuffleUInclL R).toAlgebraHom u₁ * (psShuffleUInclR R).toAlgebraHom u₂))
        (m₁ ⊗ₜ[R] m₂) =
      ((r * q₂).negOnePow : ℤ) •
        (((graphLocU R true n).rmodule.smul (op u₁) m₁) ⊗ₜ[R]
          ((graphLocU R true n).rmodule.smul (op u₂) m₂)) := by
  change (dgExtModule (graphLocU R true n) (graphLocU R true n)).rmodule.smul
      (op ((psShuffleUToTensor R).toAlgebraHom
        ((psShuffleUInclL R).toAlgebraHom u₁ * (psShuffleUInclR R).toAlgebraHom u₂)))
      (m₁ ⊗ₜ[R] m₂) = _
  rw [map_mul,
      show (psShuffleUToTensor R).toAlgebraHom ((psShuffleUInclL R).toAlgebraHom u₁) =
        (tensorInclLeft (p1LocU R true) (p1LocU R true)).toAlgebraHom u₁ from
          congrArg (fun f ↦ f.toAlgebraHom u₁) (psShuffleUToTensor_comp_inclL R),
      show (psShuffleUToTensor R).toAlgebraHom ((psShuffleUInclR R).toAlgebraHom u₂) =
        (tensorInclRight (p1LocU R true) (p1LocU R true)).toAlgebraHom u₂ from
          congrArg (fun f ↦ f.toAlgebraHom u₂) (psShuffleUToTensor_comp_inclR R),
      tensorInclLeft_mul_right]
  exact dgExtModule_smul_tmul (graphLocU R true n) (graphLocU R true n) ⟨u₁, hu₁⟩ u₂ m₁ ⟨m₂, hm₂⟩

/-- Koszul sign twist on the second factor for the row-Künneth isomorphism at index `i`:
on `m₂ ∈ L.grading q₂`, multiplies by `(-1)^{deg(i.1) * (q₂ - deg(i.2))}`. -/
def psRowSign (n : ℕ) (i : SuccIdx × SuccIdx) :
    (graphLocU R true n).M →ₗ[R] (graphLocU R true n).M :=
  ((-((p1SuccDataU R true).deg i.1 * (p1SuccDataU R true).deg i.2)).negOnePow : ℤ) •
    koszulPower (graphLocU R true n) ((p1SuccDataU R true).deg i.1)

lemma psRowSign_apply (n : ℕ) (i : SuccIdx × SuccIdx) {q₂ : ℤ}
    {m₂ : (graphLocU R true n).M} (hm₂ : m₂ ∈ (graphLocU R true n).grading q₂) :
    psRowSign R n i m₂ =
      (((p1SuccDataU R true).deg i.1 * (q₂ - (p1SuccDataU R true).deg i.2)).negOnePow : ℤ) • m₂ := by
  dsimp only [psRowSign]
  rw [LinearMap.smul_apply, koszulPower_apply_coe (graphLocU R true n) _ q₂ ⟨m₂, hm₂⟩,
    smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  congr 1; exact congrArg (fun k : ℤ ↦ (k.negOnePow : ℤ)) (by ring)

lemma psRowSign_mem (n : ℕ) (i : SuccIdx × SuccIdx) {q₂ : ℤ}
    {m₂ : (graphLocU R true n).M} (hm₂ : m₂ ∈ (graphLocU R true n).grading q₂) :
    psRowSign R n i m₂ ∈ (graphLocU R true n).grading q₂ := by
  rw [psRowSign_apply R n i hm₂]
  exact zsmul_mem hm₂ _

lemma psRowSign_invol (n : ℕ) (i : SuccIdx × SuccIdx) (m₂ : (graphLocU R true n).M) :
    psRowSign R n i (psRowSign R n i m₂) = m₂ := by
  induction m₂ using DirectSum.Decomposition.inductionOn (graphLocU R true n).grading with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | @homogeneous q₂ m₂ =>
    rw [psRowSign_apply R n i m₂.2, map_zsmul, psRowSign_apply R n i m₂.2, negOnePow_sq_zsmul]

/-- Underlying `R`-linear map `(succRow R true n) ⊗ (succRow R true n) ⟶ TwistRow.sub (psSuccDataU R) (psGraphShuffleU R n)`. -/
def psRowKunnethLin (n : ℕ) :
    (succRow R true n).M ⊗[R] (succRow R true n).M →ₗ[R]
      TwistRow.sub (psSuccDataU R) (psGraphShuffleU R n) :=
  TensorProduct.lift
    { toFun := fun x₁ ↦
        { toFun := fun x₂ ↦
            ⟨fun i ↦ x₁.1 i.1 ⊗ₜ[R] psRowSign R n i (x₂.1 i.2), fun i ↦ by
              change (psGraphShuffleU R n).rmodule.smul
                (op ((psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f i.1) *
                  (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f i.2)))
                (x₁.1 i.1 ⊗ₜ[R] psRowSign R n i (x₂.1 i.2)) = _
              have hx₁ : (graphLocU R true n).rmodule.smul (op ((p1SuccDataU R true).f i.1)) (x₁.1 i.1) =
                  x₁.1 i.1 := x₁.2 i.1
              have hx₂ : ∀ m₂ : (graphLocU R true n).M,
                  (psGraphShuffleU R n).rmodule.smul
                    (op ((psShuffleUInclL R).toAlgebraHom ((p1SuccDataU R true).f i.1) *
                      (psShuffleUInclR R).toAlgebraHom ((p1SuccDataU R true).f i.2)))
                    (x₁.1 i.1 ⊗ₜ[R] m₂) =
                  x₁.1 i.1 ⊗ₜ[R] ((graphLocU R true n).rmodule.smul (op ((p1SuccDataU R true).f i.2)) m₂) := by
                intro m₂
                induction m₂ using DirectSum.Decomposition.inductionOn (graphLocU R true n).grading with
                | zero =>
                  rw [TensorProduct.tmul_zero, rmod_smul_zero R (psGraphShuffleU R n),
                    rmod_smul_zero R (graphLocU R true n), TensorProduct.tmul_zero]
                | add a b ha hb =>
                  rw [TensorProduct.tmul_add]
                  exact (rmod_smul_add R (psGraphShuffleU R n) _ _ _).trans <| by
                    erw [ha, hb, rmod_smul_add R (graphLocU R true n), TensorProduct.tmul_add]
                | @homogeneous q₂ m₂ =>
                  rw [psGraphShuffleU_smul_inclL_mul_inclR R n ((p1SuccDataU R true).f_mem i.1) _ m₂.2,
                    zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, hx₁]
              rw [hx₂]
              congr 1
              have hcomm : ∀ m₂ : (graphLocU R true n).M,
                  (graphLocU R true n).rmodule.smul (op ((p1SuccDataU R true).f i.2)) (psRowSign R n i m₂) =
                    psRowSign R n i ((graphLocU R true n).rmodule.smul (op ((p1SuccDataU R true).f i.2)) m₂) := by
                intro m₂
                induction m₂ using DirectSum.Decomposition.inductionOn (graphLocU R true n).grading with
                | zero => rw [map_zero, rmod_smul_zero R (graphLocU R true n), map_zero]
                | add a b ha hb => rw [map_add, rmod_smul_add, ha, hb, rmod_smul_add, map_add]
                | @homogeneous q₂ m₂ =>
                  have hfm : (graphLocU R true n).rmodule.smul (op ((p1SuccDataU R true).f i.2)) m₂.1 ∈
                      (graphLocU R true n).grading q₂ := by
                    have h := (graphLocU R true n).smul_mem q₂ 0 m₂.1 _ m₂.2 ((p1SuccDataU R true).f_mem i.2)
                    rwa [add_zero] at h
                  rw [psRowSign_apply R n i m₂.2, psRowSign_apply R n i hfm, rmod_zsmul_right]
              rw [hcomm, show (graphLocU R true n).rmodule.smul (op ((p1SuccDataU R true).f i.2)) (x₂.1 i.2) =
                x₂.1 i.2 from x₂.2 i.2]⟩
          map_add' := fun a b ↦ Subtype.ext (funext fun i ↦ by
            change x₁.1 i.1 ⊗ₜ[R] psRowSign R n i (a.1 i.2 + b.1 i.2) =
              x₁.1 i.1 ⊗ₜ[R] psRowSign R n i (a.1 i.2) + x₁.1 i.1 ⊗ₜ[R] psRowSign R n i (b.1 i.2)
            rw [map_add, TensorProduct.tmul_add])
          map_smul' := fun r a ↦ Subtype.ext (funext fun i ↦ by
            change x₁.1 i.1 ⊗ₜ[R] psRowSign R n i (r • a.1 i.2) =
              r • (x₁.1 i.1 ⊗ₜ[R] psRowSign R n i (a.1 i.2))
            rw [map_smul, TensorProduct.tmul_smul]) }
      map_add' := fun a b ↦ LinearMap.ext fun x₂ ↦ Subtype.ext (funext fun i ↦ by
        change (a.1 i.1 + b.1 i.1) ⊗ₜ[R] psRowSign R n i (x₂.1 i.2) =
          a.1 i.1 ⊗ₜ[R] psRowSign R n i (x₂.1 i.2) + b.1 i.1 ⊗ₜ[R] psRowSign R n i (x₂.1 i.2)
        rw [TensorProduct.add_tmul])
      map_smul' := fun r a ↦ LinearMap.ext fun x₂ ↦ Subtype.ext (funext fun i ↦ by
        change (r • a.1 i.1) ⊗ₜ[R] psRowSign R n i (x₂.1 i.2) =
          r • (a.1 i.1 ⊗ₜ[R] psRowSign R n i (x₂.1 i.2))
        rw [TensorProduct.smul_tmul']) }

lemma psRowKunnethLin_tmul (n : ℕ) (x₁ x₂ : (succRow R true n).M) (i : SuccIdx × SuccIdx) :
    (psRowKunnethLin R n (x₁ ⊗ₜ[R] x₂)).1 i =
      x₁.1 i.1 ⊗ₜ[R] psRowSign R n i (x₂.1 i.2) := by
  simp [psRowKunnethLin]

lemma psRowKunnethLin_tmul_homog (n : ℕ) (x₁ : (succRow R true n).M) {p₂ : ℤ}
    {x₂ : (succRow R true n).M} (hx₂ : x₂ ∈ (succRow R true n).grading p₂) (i : SuccIdx × SuccIdx) :
    (psRowKunnethLin R n (x₁ ⊗ₜ[R] x₂)).1 i =
      (((p1SuccDataU R true).deg i.1 * p₂).negOnePow : ℤ) • (x₁.1 i.1 ⊗ₜ[R] x₂.1 i.2) := by
  rw [psRowKunnethLin_tmul, psRowSign_apply R n i (hx₂ i.2), add_sub_cancel_right,
    ← Int.cast_smul_eq_zsmul R, TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]

private def singleRowLM (n : ℕ) (j : SuccIdx) :
    (graphLocU R true n).M →ₗ[R] (succRow R true n).M where
  toFun m := TwistRow.single (p1SuccDataU R true) (graphLocU R true n) j m
  map_add' a b := Subtype.ext (funext fun i ↦ by
    change (Pi.single j ((graphLocU R true n).rmodule.smul (op ((p1SuccDataU R true).f j)) (a + b)) : SuccIdx → _) i =
      (Pi.single j ((graphLocU R true n).rmodule.smul (op ((p1SuccDataU R true).f j)) a) : SuccIdx → _) i +
      (Pi.single j ((graphLocU R true n).rmodule.smul (op ((p1SuccDataU R true).f j)) b) : SuccIdx → _) i
    by_cases h : i = j
    · subst h; simp only [Pi.single_eq_same, rmod_smul_add]
    · simp only [Pi.single_eq_of_ne h, add_zero])
  map_smul' r a := Subtype.ext (funext fun i ↦ by
    change (Pi.single j ((graphLocU R true n).rmodule.smul (op ((p1SuccDataU R true).f j)) (r • a)) : SuccIdx → _) i =
      r • (Pi.single j ((graphLocU R true n).rmodule.smul (op ((p1SuccDataU R true).f j)) a) : SuccIdx → _) i
    by_cases h : i = j
    · subst h; simp only [Pi.single_eq_same, rmod_rsmul_right]
    · simp only [Pi.single_eq_of_ne h, smul_zero])

private def psRowKunnethInv (n : ℕ) :
    TwistRow.sub (psSuccDataU R) (psGraphShuffleU R n) →ₗ[R]
      (succRow R true n).M ⊗[R] (succRow R true n).M :=
  ∑ i : SuccIdx × SuccIdx,
    (TensorProduct.map (singleRowLM R n i.1) ((singleRowLM R n i.2).comp (psRowSign R n i))).comp
      (LinearMap.proj i |>.comp (TwistRow.sub (psSuccDataU R) (psGraphShuffleU R n)).subtype)

lemma psRowKunnethLin_bijective (n : ℕ) :
    Function.Bijective (psRowKunnethLin R n) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨psRowKunnethInv R n, ?_, ?_⟩
  · intro t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul x₁ x₂ =>
      have hx_sum : ∀ x : (succRow R true n).M, ∑ j : SuccIdx, singleRowLM R n j (x.1 j) = x :=
        fun x ↦ Subtype.ext (funext fun i ↦ by
          change (∑ j : SuccIdx, (TwistRow.single (p1SuccDataU R true) (graphLocU R true n) j (x.1 j)).1) i = x.1 i
          rw [Finset.sum_apply, Finset.sum_eq_single i]
          · change (Pi.single i ((graphLocU R true n).rmodule.smul (op ((p1SuccDataU R true).f i)) (x.1 i)) : SuccIdx → _) i = x.1 i
            rw [Pi.single_eq_same]; exact x.2 i
          · intro j _ hj
            change (Pi.single j ((graphLocU R true n).rmodule.smul (op ((p1SuccDataU R true).f j)) (x.1 j)) : SuccIdx → _) i = 0
            exact Pi.single_eq_of_ne (Ne.symm hj) _
          · intro h; exact (h (Finset.mem_univ i)).elim)
      dsimp only [psRowKunnethInv]
      rw [LinearMap.sum_apply]
      have hterm : ∀ i : SuccIdx × SuccIdx,
          ((TensorProduct.map (singleRowLM R n i.1) ((singleRowLM R n i.2).comp (psRowSign R n i))).comp
            (LinearMap.proj i |>.comp (TwistRow.sub (psSuccDataU R) (psGraphShuffleU R n)).subtype))
            (psRowKunnethLin R n (x₁ ⊗ₜ[R] x₂)) =
          singleRowLM R n i.1 (x₁.1 i.1) ⊗ₜ[R] singleRowLM R n i.2 (x₂.1 i.2) := by
        intro i
        change TensorProduct.map (singleRowLM R n i.1) ((singleRowLM R n i.2).comp (psRowSign R n i))
          (x₁.1 i.1 ⊗ₜ[R] psRowSign R n i (x₂.1 i.2)) = _
        rw [TensorProduct.map_tmul, LinearMap.comp_apply, psRowSign_invol]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      simp_rw [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, hx_sum]
  · intro z
    apply Subtype.ext; funext i
    dsimp only [psRowKunnethInv]
    rw [LinearMap.sum_apply, map_sum, Submodule.coe_sum, Finset.sum_apply]
    have hterm : ∀ (j : SuccIdx × SuccIdx) (u : (graphLocU R true n).M ⊗[R] (graphLocU R true n).M),
        (psRowKunnethLin R n
          (TensorProduct.map (singleRowLM R n j.1) ((singleRowLM R n j.2).comp (psRowSign R n j)) u)).1 i =
        if j = i then
          (psGraphShuffleU R n).rmodule.smul (op ((psSuccDataU R).f i)) u
        else 0 := by
      intro j u
      induction u using TensorProduct.inductionOn with
      | add a b ha hb =>
        rw [map_add, map_add]
        change (psRowKunnethLin R n _).1 i + (psRowKunnethLin R n _).1 i = _
        rw [ha, hb]; split_ifs
        · exact (rmod_smul_add R (psGraphShuffleU R n) _ _ _).symm
        · exact add_zero 0
      | tmul m₁ m₂ =>
        rw [TensorProduct.map_tmul, LinearMap.comp_apply, psRowKunnethLin_tmul]
        by_cases hj : j = i
        · subst hj
          rw [if_pos rfl]
          have h1 : (singleRowLM R n j.1 m₁).1 j.1 =
              (graphLocU R true n).rmodule.smul (op ((p1SuccDataU R true).f j.1)) m₁ := by
            change (Pi.single j.1 _ : SuccIdx → _) j.1 = _; exact Pi.single_eq_same _ _
          have h2 : (singleRowLM R n j.2 (psRowSign R n j m₂)).1 j.2 =
              (graphLocU R true n).rmodule.smul (op ((p1SuccDataU R true).f j.2)) (psRowSign R n j m₂) := by
            change (Pi.single j.2 _ : SuccIdx → _) j.2 = _; exact Pi.single_eq_same _ _
          rw [h1, h2]
          clear h2
          induction m₂ using DirectSum.Decomposition.inductionOn (graphLocU R true n).grading with
          | zero =>
            rw [map_zero, rmod_smul_zero R (graphLocU R true n), map_zero,
              TensorProduct.tmul_zero, TensorProduct.tmul_zero]
            exact (rmod_smul_zero R (psGraphShuffleU R n) _).symm
          | add a b ha hb =>
            rw [map_add, rmod_smul_add R (graphLocU R true n), map_add, TensorProduct.tmul_add,
              ha, hb, TensorProduct.tmul_add]
            exact (rmod_smul_add R (psGraphShuffleU R n) _ _ _).symm
          | @homogeneous q₂ m₂ =>
            have hfm : (graphLocU R true n).rmodule.smul (op ((p1SuccDataU R true).f j.2)) m₂.1 ∈
                (graphLocU R true n).grading q₂ := by
              have h := (graphLocU R true n).smul_mem q₂ 0 m₂.1 _ m₂.2 ((p1SuccDataU R true).f_mem j.2)
              rwa [add_zero] at h
            rw [psRowSign_apply R n j m₂.2, rmod_zsmul_right,
              map_zsmul, psRowSign_apply R n j hfm, negOnePow_sq_zsmul]
            have hf := psGraphShuffleU_smul_inclL_mul_inclR R n (u₂ := (p1SuccDataU R true).f j.2)
              ((p1SuccDataU R true).f_mem j.1) m₁ m₂.2
            rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at hf
            exact hf.symm
        · rw [if_neg hj]
          by_cases h1 : i.1 = j.1
          · have h2 : i.2 ≠ j.2 := fun h ↦ hj (Prod.ext h1.symm h.symm)
            have hz : (singleRowLM R n j.2 (psRowSign R n j m₂)).1 i.2 = 0 := by
              change (Pi.single j.2 _ : SuccIdx → _) i.2 = 0; exact Pi.single_eq_of_ne h2 _
            rw [hz, map_zero, TensorProduct.tmul_zero]
          · have hz : (singleRowLM R n j.1 m₁).1 i.1 = 0 := by
              change (Pi.single j.1 _ : SuccIdx → _) i.1 = 0; exact Pi.single_eq_of_ne h1 _
            rw [hz, TensorProduct.zero_tmul]
    refine (Finset.sum_congr rfl fun j _ ↦ hterm j (z.1 j)).trans ?_
    rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
    exact z.2 i

lemma psRowKunnethLin_grading (n : ℕ) (p : ℤ)
    (t : (succRow R true n).M ⊗[R] (succRow R true n).M)
    (ht : t ∈ (dgExtModule (succRow R true n) (succRow R true n)).grading p) :
    psRowKunnethLin R n t ∈
      TwistRow.gr (psSuccDataU R) (psGraphShuffleU R n) p := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨p₁, p₂, x₁, x₂, hx₁, hx₂, hp, rfl⟩ i
    rw [psRowKunnethLin_tmul]
    have hm := dgExtTmul_mem (graphLocU R true n) (graphLocU R true n)
      (hx₁ i.1) (psRowSign_mem R n i (hx₂ i.2))
    have hd : p₁ + (p1SuccDataU R true).deg i.1 + (p₂ + (p1SuccDataU R true).deg i.2) =
        p + (psSuccDataU R).deg i := by
      change _ = p + ((p1SuccDataU R true).deg i.1 + (p1SuccDataU R true).deg i.2); omega
    exact hd ▸ hm
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro _ _ _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro r _ _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha

lemma psRowKunnethLin_d (n : ℕ)
    (t : (succRow R true n).M ⊗[R] (succRow R true n).M) :
    TwistRow.dLin (psSuccDataU R) (psGraphShuffleU R n) (psRowKunnethLin R n t) =
      psRowKunnethLin R n (dgExtDifferential (succRow R true n) (succRow R true n) t) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | tmul x₁ x₂ =>
    induction x₁ using DirectSum.Decomposition.inductionOn (succRow R true n).grading with
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero, map_zero]
    | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, ha, hb]
    | @homogeneous p₁ x₁ =>
      induction x₂ using DirectSum.Decomposition.inductionOn (succRow R true n).grading with
      | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero, map_zero]
      | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, ha, hb]
      | @homogeneous p₂ x₂ =>
        let T := p1SuccDataU R true
        let L := graphLocU R true n
        let S := succRow R true n
        apply Subtype.ext; funext ⟨i₁, i₂⟩
        have hmem : psRowKunnethLin R n (x₁.1 ⊗ₜ[R] x₂.1) ∈
            TwistRow.gr (psSuccDataU R) (psGraphShuffleU R n) (p₁ + p₂) :=
          psRowKunnethLin_grading R n (p₁ + p₂) _ (dgExtTmul_mem S S x₁.2 x₂.2)
        rw [TwistRow.dLin_of_mem (T := psSuccDataU R) (N := psGraphShuffleU R n) hmem (i₁, i₂),
            dgExtDifferential_tmul S S p₁ x₁ x₂.1, map_add, map_zsmul]
        change -(((p₁ + p₂).negOnePow : ℤ) • ∑ j : SuccIdx × SuccIdx,
            (psGraphShuffleU R n).rmodule.smul (op ((psSuccDataU R).δ j (i₁, i₂)))
              ((psRowKunnethLin R n (x₁.1 ⊗ₜ[R] x₂.1)).1 j)) =
          (psRowKunnethLin R n (S.d x₁.1 ⊗ₜ[R] x₂.1)).1 (i₁, i₂) +
            (p₁.negOnePow : ℤ) • (psRowKunnethLin R n (x₁.1 ⊗ₜ[R] S.d x₂.1)).1 (i₁, i₂)
        rw [psRowKunnethLin_tmul_homog R n _ x₂.2 (i₁, i₂),
            psRowKunnethLin_tmul_homog R n _ (S.d_mem p₂ x₂.1 x₂.2) (i₁, i₂),
            show (S.d x₁.1).1 i₁ = -((p₁.negOnePow : ℤ) • ∑ j₁,
              L.rmodule.smul (op (T.δ j₁ i₁)) (x₁.1.1 j₁)) from TwistRow.dLin_of_mem T L x₁.2 i₁,
            show (S.d x₂.1).1 i₂ = -((p₂.negOnePow : ℤ) • ∑ j₂,
              L.rmodule.smul (op (T.δ j₂ i₂)) (x₂.1.1 j₂)) from TwistRow.dLin_of_mem T L x₂.2 i₂]
        have hL_term : ∀ j : SuccIdx × SuccIdx,
            (psGraphShuffleU R n).rmodule.smul (op ((psSuccDataU R).δ j (i₁, i₂)))
              ((psRowKunnethLin R n (x₁.1 ⊗ₜ[R] x₂.1)).1 j) =
            (if j.2 = i₂ then
              ((T.deg j.1 * p₂ + T.deg i₂ * (T.deg i₁ - T.deg j.1 + 1) +
                (T.deg i₁ - T.deg j.1 + 1) * (p₂ + T.deg i₂)).negOnePow : ℤ) •
                (L.rmodule.smul (op (T.δ j.1 i₁)) (x₁.1.1 j.1) ⊗ₜ[R] x₂.1.1 i₂)
            else 0) +
            (if j.1 = i₁ then
              ((T.deg i₁ * p₂ + T.deg i₁).negOnePow : ℤ) •
                (x₁.1.1 i₁ ⊗ₜ[R] L.rmodule.smul (op (T.δ j.2 i₂)) (x₂.1.1 j.2))
            else 0) := by
          rintro ⟨j₁, j₂⟩
          rw [psRowKunnethLin_tmul_homog R n _ x₂.2 (j₁, j₂)]
          change (psGraphShuffleU R n).rmodule.smul (op (
              (if j₂ = i₂ then
                ((T.deg i₂ * (T.deg i₁ - T.deg j₁ + 1)).negOnePow : ℤ) •
                  ((psShuffleUInclL R).toAlgebraHom (T.δ j₁ i₁) * (psShuffleUInclR R).toAlgebraHom (T.f i₂))
              else 0) +
              (if j₁ = i₁ then
                ((T.deg i₁).negOnePow : ℤ) •
                  ((psShuffleUInclL R).toAlgebraHom (T.f i₁) * (psShuffleUInclR R).toAlgebraHom (T.δ j₂ i₂))
              else 0)))
            (((T.deg j₁ * p₂).negOnePow : ℤ) • (x₁.1.1 j₁ ⊗ₜ[R] x₂.1.1 j₂)) = _
          rw [rmod_add_smul R (psGraphShuffleU R n)]
          congr 1
          · split_ifs with h
            · subst h
              rw [rmod_zsmul_left R (psGraphShuffleU R n), rmod_zsmul_right R (psGraphShuffleU R n),
                psGraphShuffleU_smul_inclL_mul_inclR R n (T.δ_mem j₁ i₁) _ (x₂.2 j₂),
                show L.rmodule.smul (op (T.f j₂)) (x₂.1.1 j₂) = x₂.1.1 j₂ from x₂.1.2 j₂,
                smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
                ← Int.negOnePow_add, ← Int.negOnePow_add]
              congr 1; exact congrArg (fun k : ℤ ↦ (k.negOnePow : ℤ)) (by ring)
            · rw [rmod_zero_smul R (psGraphShuffleU R n)]
          · split_ifs with h
            · subst h
              rw [rmod_zsmul_left R (psGraphShuffleU R n), rmod_zsmul_right R (psGraphShuffleU R n),
                psGraphShuffleU_smul_inclL_mul_inclR R n (T.f_mem j₁) _ (x₂.2 j₂),
                zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul,
                show L.rmodule.smul (op (T.f j₁)) (x₁.1.1 j₁) = x₁.1.1 j₁ from x₁.1.2 j₁,
                smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
              congr 1; exact congrArg (fun k : ℤ ↦ (k.negOnePow : ℤ)) (by ring)
            · rw [rmod_zero_smul R (psGraphShuffleU R n)]
        simp_rw [hL_term, Finset.sum_add_distrib, Fintype.sum_prod_type]
        rw [show ∑ j₁ : SuccIdx, ∑ j₂ : SuccIdx,
              (if j₂ = i₂ then
                ((T.deg j₁ * p₂ + T.deg i₂ * (T.deg i₁ - T.deg j₁ + 1) +
                  (T.deg i₁ - T.deg j₁ + 1) * (p₂ + T.deg i₂)).negOnePow : ℤ) •
                  (L.rmodule.smul (op (T.δ j₁ i₁)) (x₁.1.1 j₁) ⊗ₜ[R] x₂.1.1 i₂)
              else 0) =
              ∑ j₁ : SuccIdx,
                ((T.deg i₁ * p₂ + p₂).negOnePow : ℤ) •
                  (L.rmodule.smul (op (T.δ j₁ i₁)) (x₁.1.1 j₁) ⊗ₜ[R] x₂.1.1 i₂) from
            Finset.sum_congr rfl fun j₁ _ ↦ by
              rw [Finset.sum_ite_eq' Finset.univ i₂, if_pos (Finset.mem_univ i₂)]
              congr 1; exact negOnePow_eq_of_mod ⟨T.deg i₂ * (T.deg i₁ - T.deg j₁ + 1), by ring⟩]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j₁ j₂ ↦ if j₁ = i₁ then _ else _)]
        simp_rw [Finset.sum_ite_eq' Finset.univ i₁, if_pos (Finset.mem_univ i₁)]
        simp_rw [← Int.cast_smul_eq_zsmul R]
        simp only [TensorProduct.neg_tmul, TensorProduct.tmul_neg,
          TensorProduct.sum_tmul, TensorProduct.tmul_sum,
          smul_add, neg_add, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        have htmul2 : ∀ (a b : ℤ) (u v : L.M),
            ((a : R) • ((b : R) • u) ⊗ₜ[R] v) = (((a * b : ℤ) : R) • u) ⊗ₜ[R] v := by
          intro a b u v; rw [TensorProduct.smul_tmul', smul_smul, ← Int.cast_mul]
        have htmul3 : ∀ (a b c : ℤ) (u v : L.M),
            ((a : R) • ((b : R) • u) ⊗ₜ[R] ((c : R) • v)) = (((a * b * c : ℤ) : R) • u) ⊗ₜ[R] v := by
          intro a b c u v
          rw [← TensorProduct.smul_tmul, smul_smul, TensorProduct.smul_tmul', smul_smul,
            ← Int.cast_mul, ← Int.cast_mul]
          congr 3; ring
        congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ congrArg Neg.neg ?_
        · refine (htmul2 _ _ _ _).trans (Eq.trans ?_ (htmul2 _ _ _ _).symm)
          rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
          exact congrArg (fun z : ℤ ↦ ((z : R) • _) ⊗ₜ[R] _)
            (negOnePow_eq_of_mod ⟨p₂, by ring⟩)
        · refine (htmul2 _ _ _ _).trans (Eq.trans ?_ (htmul3 _ _ _ _ _).symm)
          rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
            ← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add]
          exact congrArg (fun k : ℤ ↦ (((k.negOnePow : ℤ) : R) • _) ⊗ₜ[R] _) (by ring)

private lemma psRowKunnethLin_smul_left (n : ℕ)
    {m : ℤ} {a : (p1Alg R true).A} (ha : a ∈ (p1Alg R true).grading m)
    (t : (succRow R true n).M ⊗[R] (succRow R true n).M) :
    psRowKunnethLin R n
        ((dgExtModule (succRow R true n) (succRow R true n)).rmodule.smul
          (op ((tensorInclLeft (p1Alg R true) (p1Alg R true)).toAlgebraHom a)) t) =
      (TwistRow.module (psSuccDataU R) (psGraphShuffleU R n)
          (psSuccHom R) (psGraphShuffleU_d R n)).rmodule.smul
        (op ((psShuffleVInclL R).toAlgebraHom ((p1LocVHom R true).toAlgebraHom a)))
        (psRowKunnethLin R n t) := by
  let T := p1SuccDataU R true
  let L := graphLocU R true n
  let S := succRow R true n
  have hval : ∀ j i : SuccIdx × SuccIdx,
      TwistEnd.val (psSuccDataU R)
        ((psSuccHom R).toAlgebraHom ((psShuffleVInclL R).toAlgebraHom ((p1LocVHom R true).toAlgebraHom a))) j i =
      if j.2 = i.2 then
        ((T.deg i.2 * (m + T.deg i.1 - T.deg j.1)).negOnePow : ℤ) •
          ((psShuffleUInclL R).toAlgebraHom
              (TwistEnd.val T ((p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom a) j.1 i.1) *
            (psShuffleUInclR R).toAlgebraHom (T.f i.2))
      else 0 := by
    intro j i
    rw [show (psSuccHom R).toAlgebraHom ((psShuffleVInclL R).toAlgebraHom ((p1LocVHom R true).toAlgebraHom a)) =
          ((psSuccHom R).comp (psShuffleVInclL R)).toAlgebraHom ((p1LocVHom R true).toAlgebraHom a) from rfl,
        psSuccHom_comp_inclL]
    dsimp only [shuffleCommProdLeftHom, psSuccDataU, shuffleCommProdData]
    rw [TwistEnd.commProdLeftHom_apply_homog _ _ _ _ _ _ ((p1LocVHom R true).map_grading m a ha),
        TwistEnd.val_commProdLeftMat]
    have hcomp : (p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom a) =
        (p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom a :=
      congrArg (fun f ↦ f.toAlgebraHom a) (p1SuccHom_comp_incl R true)
    split_ifs with h
    · congr 2
      change (psShuffleUInclL R).toAlgebraHom
        (TwistEnd.val T ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom a)) j.1 i.1) = _
      rw [hcomp]
    · rfl
  let E := dgExtModule S S
  let W := TwistRow.module (psSuccDataU R) (psGraphShuffleU R n) (psSuccHom R) (psGraphShuffleU_d R n)
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [rmod_smul_add R E, map_add, hx, hy, map_add, rmod_smul_add R W]
  | tmul x₁ x₂ =>
    induction x₂ using DirectSum.Decomposition.inductionOn (succRow R true n).grading with
    | zero => rw [TensorProduct.tmul_zero, rmod_smul_zero R E, map_zero, rmod_smul_zero R W]
    | add x y hx hy => rw [TensorProduct.tmul_add, rmod_smul_add R E, map_add, hx, hy, map_add, rmod_smul_add R W]
    | @homogeneous p₂ x₂ =>
      apply Subtype.ext; funext ⟨i₁, i₂⟩
      rw [show (tensorInclLeft (p1Alg R true) (p1Alg R true)).toAlgebraHom a =
            GradedTensorProduct.of R (p1Alg R true).grading (p1Alg R true).grading (a ⊗ₜ[R] (1 : (p1Alg R true).A)) from
              GradedTensorProduct.includeLeft_apply _ _ a,
          show E.rmodule.smul (op (GradedTensorProduct.of R (p1Alg R true).grading (p1Alg R true).grading
              (a ⊗ₜ[R] (1 : (p1Alg R true).A)))) (x₁ ⊗ₜ[R] x₂.1) =
              ((m * p₂).negOnePow : ℤ) • (S.rmodule.smul (op a) x₁ ⊗ₜ[R] x₂.1) from
            (dgExtModule_smul_tmul S S ⟨a, ha⟩ 1 x₁ x₂).trans
              (congrArg (((m * p₂).negOnePow : ℤ) • ·)
                (congrArg (S.rmodule.smul (op a) x₁ ⊗ₜ[R] ·) (rmod_one_smul R S x₂.1))),
          map_zsmul]
      change ((m * p₂).negOnePow : ℤ) • (psRowKunnethLin R n (S.rmodule.smul (op a) x₁ ⊗ₜ[R] x₂.1)).1 (i₁, i₂) =
        ∑ j : SuccIdx × SuccIdx,
          (psGraphShuffleU R n).rmodule.smul
            (op (TwistEnd.val (psSuccDataU R) ((psSuccHom R).toAlgebraHom
              ((psShuffleVInclL R).toAlgebraHom ((p1LocVHom R true).toAlgebraHom a))) j (i₁, i₂)))
            ((psRowKunnethLin R n (x₁ ⊗ₜ[R] x₂.1)).1 j)
      rw [psRowKunnethLin_tmul_homog R n _ x₂.2 (i₁, i₂)]
      simp_rw [hval, psRowKunnethLin_tmul_homog R n _ x₂.2, Fintype.sum_prod_type]
      have hterm : ∀ j₁ j₂ : SuccIdx,
          (psGraphShuffleU R n).rmodule.smul
            (op (if j₂ = i₂ then
              ((T.deg i₂ * (m + T.deg i₁ - T.deg j₁)).negOnePow : ℤ) •
                ((psShuffleUInclL R).toAlgebraHom
                    (TwistEnd.val T ((p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom a) j₁ i₁) *
                  (psShuffleUInclR R).toAlgebraHom (T.f i₂))
            else 0))
            (((T.deg j₁ * p₂).negOnePow : ℤ) • (x₁.1 j₁ ⊗ₜ[R] x₂.1.1 j₂)) =
          if j₂ = i₂ then
            (((m * p₂ + T.deg i₁ * p₂)).negOnePow : ℤ) •
              (L.rmodule.smul (op (TwistEnd.val T ((p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom a) j₁ i₁))
                (x₁.1 j₁) ⊗ₜ[R] x₂.1.1 i₂)
          else 0 := by
        intro j₁ j₂; split_ifs with h
        · subst h
          rw [rmod_zsmul_left R (psGraphShuffleU R n), rmod_zsmul_right R (psGraphShuffleU R n),
            psGraphShuffleU_smul_inclL_mul_inclR R n
              ((p1SuccBaseHom R true (p1SuccNu R true)).map_grading m a ha j₁ i₁) _ (x₂.2 j₂),
            show L.rmodule.smul (op (T.f j₂)) (x₂.1.1 j₂) = x₂.1.1 j₂ from x₂.1.2 j₂,
            smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
            ← Int.negOnePow_add, ← Int.negOnePow_add]
          congr 1; exact negOnePow_eq_of_mod ⟨T.deg j₂ * (m + T.deg i₁ - T.deg j₁), by ring⟩
        · rw [rmod_zero_smul R (psGraphShuffleU R n)]
      have hrhs : (∑ j₁ : SuccIdx, ∑ j₂ : SuccIdx,
            (psGraphShuffleU R n).rmodule.smul
              (op (if j₂ = i₂ then
                ((T.deg i₂ * (m + T.deg i₁ - T.deg j₁)).negOnePow : ℤ) •
                  ((psShuffleUInclL R).toAlgebraHom
                      (TwistEnd.val T ((p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom a) j₁ i₁) *
                    (psShuffleUInclR R).toAlgebraHom (T.f i₂))
              else 0))
              (((T.deg j₁ * p₂).negOnePow : ℤ) • (x₁.1 j₁ ⊗ₜ[R] x₂.1.1 j₂))) =
          ∑ j₁ : SuccIdx,
            (((m * p₂ + T.deg i₁ * p₂)).negOnePow : ℤ) •
              (L.rmodule.smul (op (TwistEnd.val T ((p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom a) j₁ i₁))
                (x₁.1 j₁) ⊗ₜ[R] x₂.1.1 i₂) := by
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.sum_congr rfl fun j₂ _ ↦ hterm j₁ j₂, Finset.sum_ite_eq' Finset.univ i₂,
          if_pos (Finset.mem_univ i₂)]
      refine Eq.trans ?_ hrhs.symm
      change ((m * p₂).negOnePow : ℤ) • ((T.deg i₁ * p₂).negOnePow : ℤ) •
          ((∑ j₁ : SuccIdx, L.rmodule.smul
            (op (TwistEnd.val T ((p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom a) j₁ i₁)) (x₁.1 j₁)) ⊗ₜ[R]
            x₂.1.1 i₂) = _
      rw [TensorProduct.sum_tmul, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]

private lemma psRowKunnethLin_smul_right (n : ℕ)
    {k : ℤ} {b : (p1Alg R true).A} (hb : b ∈ (p1Alg R true).grading k)
    (t : (succRow R true n).M ⊗[R] (succRow R true n).M) :
    psRowKunnethLin R n
        ((dgExtModule (succRow R true n) (succRow R true n)).rmodule.smul
          (op ((tensorInclRight (p1Alg R true) (p1Alg R true)).toAlgebraHom b)) t) =
      (TwistRow.module (psSuccDataU R) (psGraphShuffleU R n)
          (psSuccHom R) (psGraphShuffleU_d R n)).rmodule.smul
        (op ((psShuffleVInclR R).toAlgebraHom ((p1LocVHom R true).toAlgebraHom b)))
        (psRowKunnethLin R n t) := by
  let T := p1SuccDataU R true
  let L := graphLocU R true n
  let S := succRow R true n
  have hval : ∀ j i : SuccIdx × SuccIdx,
      TwistEnd.val (psSuccDataU R)
        ((psSuccHom R).toAlgebraHom ((psShuffleVInclR R).toAlgebraHom ((p1LocVHom R true).toAlgebraHom b))) j i =
      if j.1 = i.1 then
        ((T.deg i.1 * k).negOnePow : ℤ) •
          ((psShuffleUInclL R).toAlgebraHom (T.f i.1) *
            (psShuffleUInclR R).toAlgebraHom
              (TwistEnd.val T ((p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom b) j.2 i.2))
      else 0 := by
    intro j i
    rw [show (psSuccHom R).toAlgebraHom ((psShuffleVInclR R).toAlgebraHom ((p1LocVHom R true).toAlgebraHom b)) =
          ((psSuccHom R).comp (psShuffleVInclR R)).toAlgebraHom ((p1LocVHom R true).toAlgebraHom b) from rfl,
        psSuccHom_comp_inclR]
    dsimp only [shuffleCommProdRightHom, psSuccDataU, shuffleCommProdData]
    rw [TwistEnd.commProdRightHom_apply_homog _ _ _ _ _ _ ((p1LocVHom R true).map_grading k b hb),
        TwistEnd.val_commProdRightMat]
    have hcomp : (p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom b) =
        (p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom b :=
      congrArg (fun f ↦ f.toAlgebraHom b) (p1SuccHom_comp_incl R true)
    split_ifs with h
    · congr 2
      change (psShuffleUInclR R).toAlgebraHom
        (TwistEnd.val T ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom b)) j.2 i.2) = _
      rw [hcomp]
    · rfl
  let E := dgExtModule S S
  let W := TwistRow.module (psSuccDataU R) (psGraphShuffleU R n) (psSuccHom R) (psGraphShuffleU_d R n)
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [rmod_smul_add R E, map_add, hx, hy, map_add, rmod_smul_add R W]
  | tmul x₁ x₂ =>
    induction x₂ using DirectSum.Decomposition.inductionOn (succRow R true n).grading with
    | zero => rw [TensorProduct.tmul_zero, rmod_smul_zero R E, map_zero, rmod_smul_zero R W]
    | add x y hx hy => rw [TensorProduct.tmul_add, rmod_smul_add R E, map_add, hx, hy, map_add, rmod_smul_add R W]
    | @homogeneous p₂ x₂ =>
      apply Subtype.ext; funext ⟨i₁, i₂⟩
      rw [show (tensorInclRight (p1Alg R true) (p1Alg R true)).toAlgebraHom b =
            GradedTensorProduct.of R (p1Alg R true).grading (p1Alg R true).grading ((1 : (p1Alg R true).A) ⊗ₜ[R] b) from
              GradedTensorProduct.includeRight_apply _ _ b,
          show E.rmodule.smul (op (GradedTensorProduct.of R (p1Alg R true).grading (p1Alg R true).grading
              ((1 : (p1Alg R true).A) ⊗ₜ[R] b))) (x₁ ⊗ₜ[R] x₂.1) =
              (x₁ ⊗ₜ[R] S.rmodule.smul (op b) x₂.1) from
            (dgExtModule_smul_tmul S S ⟨1, SetLike.one_mem_graded _⟩ b x₁ x₂).trans (by
              rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
              exact congrArg (· ⊗ₜ[R] _) (rmod_one_smul R S x₁))]
      change (psRowKunnethLin R n (x₁ ⊗ₜ[R] S.rmodule.smul (op b) x₂.1)).1 (i₁, i₂) =
        ∑ j : SuccIdx × SuccIdx,
          (psGraphShuffleU R n).rmodule.smul
            (op (TwistEnd.val (psSuccDataU R) ((psSuccHom R).toAlgebraHom
              ((psShuffleVInclR R).toAlgebraHom ((p1LocVHom R true).toAlgebraHom b))) j (i₁, i₂)))
            ((psRowKunnethLin R n (x₁ ⊗ₜ[R] x₂.1)).1 j)
      have hbx : S.rmodule.smul (op b) x₂.1 ∈ S.grading (p₂ + k) := S.smul_mem p₂ k x₂.1 b x₂.2 hb
      rw [psRowKunnethLin_tmul_homog R n _ hbx (i₁, i₂)]
      simp_rw [hval, psRowKunnethLin_tmul_homog R n _ x₂.2, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hterm : ∀ j₂ j₁ : SuccIdx,
          (psGraphShuffleU R n).rmodule.smul
            (op (if j₁ = i₁ then
              ((T.deg i₁ * k).negOnePow : ℤ) •
                ((psShuffleUInclL R).toAlgebraHom (T.f i₁) *
                  (psShuffleUInclR R).toAlgebraHom
                    (TwistEnd.val T ((p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom b) j₂ i₂))
            else 0))
            (((T.deg j₁ * p₂).negOnePow : ℤ) • (x₁.1 j₁ ⊗ₜ[R] x₂.1.1 j₂)) =
          if j₁ = i₁ then
            ((T.deg i₁ * (p₂ + k)).negOnePow : ℤ) •
              (x₁.1 i₁ ⊗ₜ[R] L.rmodule.smul
                (op (TwistEnd.val T ((p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom b) j₂ i₂)) (x₂.1.1 j₂))
          else 0 := by
        intro j₂ j₁; split_ifs with h
        · subst h
          rw [rmod_zsmul_left R (psGraphShuffleU R n), rmod_zsmul_right R (psGraphShuffleU R n),
            psGraphShuffleU_smul_inclL_mul_inclR R n (T.f_mem j₁) _ (x₂.2 j₂),
            zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul,
            show L.rmodule.smul (op (T.f j₁)) (x₁.1 j₁) = x₁.1 j₁ from x₁.2 j₁,
            smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
          congr 1; exact congrArg (fun k : ℤ ↦ (k.negOnePow : ℤ)) (by ring)
        · rw [rmod_zero_smul R (psGraphShuffleU R n)]
      have hrhs : (∑ j₂ : SuccIdx, ∑ j₁ : SuccIdx,
            (psGraphShuffleU R n).rmodule.smul
              (op (if j₁ = i₁ then
                ((T.deg i₁ * k).negOnePow : ℤ) •
                  ((psShuffleUInclL R).toAlgebraHom (T.f i₁) *
                    (psShuffleUInclR R).toAlgebraHom
                      (TwistEnd.val T ((p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom b) j₂ i₂))
              else 0))
              (((T.deg j₁ * p₂).negOnePow : ℤ) • (x₁.1 j₁ ⊗ₜ[R] x₂.1.1 j₂))) =
          ∑ j₂ : SuccIdx,
            ((T.deg i₁ * (p₂ + k)).negOnePow : ℤ) •
              (x₁.1 i₁ ⊗ₜ[R] L.rmodule.smul
                (op (TwistEnd.val T ((p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom b) j₂ i₂)) (x₂.1.1 j₂)) := by
        refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        rw [Finset.sum_congr rfl fun j₁ _ ↦ hterm j₂ j₁, Finset.sum_ite_eq' Finset.univ i₁,
          if_pos (Finset.mem_univ i₁)]
      refine Eq.trans ?_ hrhs.symm
      change ((T.deg i₁ * (p₂ + k)).negOnePow : ℤ) •
          (x₁.1 i₁ ⊗ₜ[R] ∑ j₂ : SuccIdx, L.rmodule.smul
            (op (TwistEnd.val T ((p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom b) j₂ i₂)) (x₂.1.1 j₂)) = _
      rw [TensorProduct.tmul_sum, Finset.smul_sum]

private lemma psRowKunnethLin_smul_left_any (n : ℕ) (a : (p1Alg R true).A)
    (t : (succRow R true n).M ⊗[R] (succRow R true n).M) :
    psRowKunnethLin R n
        ((dgExtModule (succRow R true n) (succRow R true n)).rmodule.smul
          (op ((tensorInclLeft (p1Alg R true) (p1Alg R true)).toAlgebraHom a)) t) =
      (TwistRow.module (psSuccDataU R) (psGraphShuffleU R n)
          (psSuccHom R) (psGraphShuffleU_d R n)).rmodule.smul
        (op ((psShuffleVInclL R).toAlgebraHom ((p1LocVHom R true).toAlgebraHom a)))
        (psRowKunnethLin R n t) := by
  induction a using DirectSum.Decomposition.inductionOn (p1Alg R true).grading with
  | zero =>
    rw [map_zero, map_zero, map_zero,
      rmod_zero_smul R (dgExtModule (succRow R true n) (succRow R true n)),
      map_zero, rmod_zero_smul R (TwistRow.module (psSuccDataU R) (psGraphShuffleU R n)
        (psSuccHom R) (psGraphShuffleU_d R n))]
  | add x y hx hy =>
    rw [map_add, map_add, map_add,
      rmod_add_smul R (dgExtModule (succRow R true n) (succRow R true n)),
      map_add, rmod_add_smul R (TwistRow.module (psSuccDataU R) (psGraphShuffleU R n)
        (psSuccHom R) (psGraphShuffleU_d R n)), hx, hy]
  | homogeneous a => exact psRowKunnethLin_smul_left R n a.2 t

private lemma psRowKunnethLin_smul_right_any (n : ℕ) (b : (p1Alg R true).A)
    (t : (succRow R true n).M ⊗[R] (succRow R true n).M) :
    psRowKunnethLin R n
        ((dgExtModule (succRow R true n) (succRow R true n)).rmodule.smul
          (op ((tensorInclRight (p1Alg R true) (p1Alg R true)).toAlgebraHom b)) t) =
      (TwistRow.module (psSuccDataU R) (psGraphShuffleU R n)
          (psSuccHom R) (psGraphShuffleU_d R n)).rmodule.smul
        (op ((psShuffleVInclR R).toAlgebraHom ((p1LocVHom R true).toAlgebraHom b)))
        (psRowKunnethLin R n t) := by
  induction b using DirectSum.Decomposition.inductionOn (p1Alg R true).grading with
  | zero =>
    rw [map_zero, map_zero, map_zero,
      rmod_zero_smul R (dgExtModule (succRow R true n) (succRow R true n)),
      map_zero, rmod_zero_smul R (TwistRow.module (psSuccDataU R) (psGraphShuffleU R n)
        (psSuccHom R) (psGraphShuffleU_d R n))]
  | add x y hx hy =>
    rw [map_add, map_add, map_add,
      rmod_add_smul R (dgExtModule (succRow R true n) (succRow R true n)),
      map_add, rmod_add_smul R (TwistRow.module (psSuccDataU R) (psGraphShuffleU R n)
        (psSuccHom R) (psGraphShuffleU_d R n)), hx, hy]
  | homogeneous b => exact psRowKunnethLin_smul_right R n b.2 t

lemma psRowKunnethLin_smul (n : ℕ)
    (t : (succRow R true n).M ⊗[R] (succRow R true n).M)
    (c : (puncturedSquareFD R).toDGA.A) :
    psRowKunnethLin R n
        ((DifferentialGradedModule.restrictScalars (psProjAA R)
          (dgExtModule (succRow R true n) (succRow R true n))).rmodule.smul (op c) t) =
      (TwistRow.module (psSuccDataU R) (psGraphShuffleU R n)
          ((psSuccHom R).comp (psShuffleVHom R)) (psGraphShuffleU_d R n)).rmodule.smul
        (op c) (psRowKunnethLin R n t) := by
  set E := dgExtModule (succRow R true n) (succRow R true n)
  set W := TwistRow.module (psSuccDataU R) (psGraphShuffleU R n) (psSuccHom R) (psGraphShuffleU_d R n)
  let f₁ := (psShuffleVInclL R).comp (p1LocVHom R true)
  let f₂ := (psShuffleVInclR R).comp (p1LocVHom R true)
  have hL : ∀ (a : (p1PinFD R).toDGA.A) (s : E.M),
      psRowKunnethLin R n (E.rmodule.smul (op ((tensorInclLeft (p1Alg R true) (p1Alg R true)).toAlgebraHom a)) s) =
        W.rmodule.smul (op (f₁.toAlgebraHom a)) (psRowKunnethLin R n s) :=
    fun a s ↦ psRowKunnethLin_smul_left_any R n a s
  have hR : ∀ (b : (p1PinFD R).toDGA.A) (s : E.M),
      psRowKunnethLin R n (E.rmodule.smul (op ((tensorInclRight (p1Alg R true) (p1Alg R true)).toAlgebraHom b)) s) =
        W.rmodule.smul (op (f₂.toAlgebraHom b)) (psRowKunnethLin R n s) :=
    fun b s ↦ psRowKunnethLin_smul_right_any R n b s
  have hpair : ∀ (z : (p1AA R).A),
      psRowKunnethLin R n (E.rmodule.smul (op z) t) =
        W.rmodule.smul (op (psMul12 f₁ f₂ z)) (psRowKunnethLin R n t) ∧
      psRowKunnethLin R n (E.rmodule.smul (op z) t) =
        W.rmodule.smul (op (psMul21 f₁ f₂ z)) (psRowKunnethLin R n t) := by
    intro z
    have h12 : psRowKunnethLin R n (E.rmodule.smul (op z) t) =
        W.rmodule.smul (op (psMul12 f₁ f₂ z)) (psRowKunnethLin R n t) := by
      obtain ⟨u, rfl⟩ := (aaOf R).surjective z
      induction u using TensorProduct.inductionOn with
      | add x y hx hy =>
        rw [map_add, map_add]
        erw [rmod_add_smul R E, map_add, rmod_add_smul R W, hx, hy]
      | tmul a b =>
        rw [psMul12_tmul]
        erw [show aaOf R (a ⊗ₜ[R] b) =
            (tensorInclLeft (p1Alg R true) (p1Alg R true)).toAlgebraHom a *
              (tensorInclRight (p1Alg R true) (p1Alg R true)).toAlgebraHom b from
              (tensorInclLeft_mul_right R a b).symm,
            rmod_mul_smul R E, rmod_mul_smul R W, hR, hL]
        rfl
    have h21 : psRowKunnethLin R n (E.rmodule.smul (op z) t) =
        W.rmodule.smul (op (psMul21 f₁ f₂ z)) (psRowKunnethLin R n t) := by
      have hlin : (psRowKunnethLin R n).comp
            ({ toFun := fun w : (p1AA R).A ↦ E.rmodule.smul (op w) t
               map_add' := fun x y ↦ rmod_add_smul R E x y t
               map_smul' := fun r x ↦ rmod_rsmul_left R E r x t } : (p1AA R).A →ₗ[R] E.M) =
          ({ toFun := fun v : (psShuffleV R).A ↦ W.rmodule.smul (op v) (psRowKunnethLin R n t)
             map_add' := fun x y ↦ rmod_add_smul R W x y _
             map_smul' := fun r x ↦ rmod_rsmul_left R W r x _ } : (psShuffleV R).A →ₗ[R] W.M).comp
            (psMul21 f₁ f₂) := by
        apply (aaPathBasis R).ext
        rintro ⟨p, q⟩
        change psRowKunnethLin R n (E.rmodule.smul (op (aaPathBasis R (p, q))) t) =
          W.rmodule.smul (op (psMul21 f₁ f₂ (aaPathBasis R (p, q)))) (psRowKunnethLin R n t)
        dsimp only [psMul21]
        rw [Module.Basis.constr_basis, aaPathBasis_apply]
        have hp := ofPath_mem_gradeBy (k := R) (Q := P1V true) (p1DiagDeg (withPin := true)) p
        have hq := ofPath_mem_gradeBy (k := R) (Q := P1V true) (p1DiagDeg (withPin := true)) q
        have hcomm : GradedTensorProduct.of R (p1Alg R true).grading (p1Alg R true).grading
              (pinOfPath R p ⊗ₜ[R] pinOfPath R q) =
            ((p.2.2.addWeight (p1DiagDeg (withPin := true)) *
              q.2.2.addWeight (p1DiagDeg (withPin := true))).negOnePow : ℤ) •
              ((tensorInclRight (p1Alg R true) (p1Alg R true)).toAlgebraHom (pinOfPath R q) *
                (tensorInclLeft (p1Alg R true) (p1Alg R true)).toAlgebraHom (pinOfPath R p)) := by
          rw [tensorInclRight_mul_left R hp hq, negOnePow_sq_zsmul]
        refine (congrArg (fun w ↦ psRowKunnethLin R n (E.rmodule.smul (op w) t)) hcomm).trans ?_
        dsimp only
        rw [rmod_zsmul_left R E, rmod_zsmul_left R W, map_zsmul,
          rmod_mul_smul R E, rmod_mul_smul R W, hL, hR]
        rfl
      exact congrArg (fun g ↦ g z) hlin
    exact ⟨h12, h21⟩
  change psRowKunnethLin R n (E.rmodule.smul (op ((psProjAA R).toAlgebraHom c)) t) =
    W.rmodule.smul (op ((psShuffleVHom R).toAlgebraHom c)) (psRowKunnethLin R n t)
  dsimp only [psShuffleVHom]
  rw [psLiftPair_apply, rmod_add_smul R W]
  have hc : (psProjAA R).toAlgebraHom c = (c.d0.1 + c.j1.1 + c.j2.1 + c.u12.1) + c.u21.1 := rfl
  erw [hc, rmod_add_smul R E, map_add, (hpair _).1, (hpair _).2]

/-- Strict Künneth isomorphism between the twisted-row model of the punctured-square successor on
`psGraphShuffleU R n` and `restrictScalars (psProjAA R) (succRow R true n ⊠ succRow R true n)`. -/
def psSuccRow_extIso (n : ℕ) :
    TwistRow.module (psSuccDataU R) (psGraphShuffleU R n)
        ((psSuccHom R).comp (psShuffleVHom R)) (psGraphShuffleU_d R n) ≅
      DifferentialGradedModule.restrictScalars (psProjAA R)
        (dgExtModule (succRow R true n) (succRow R true n)) :=
  (dgModIsoOfBijective
    { toFun := psRowKunnethLin R n
      map_smul := psRowKunnethLin_smul R n
      map_grading := psRowKunnethLin_grading R n
      map_d := LinearMap.ext fun t ↦ (psRowKunnethLin_d R n t).symm }
    (psRowKunnethLin_bijective R n)).symm

/-- Strict right DG `C`-module isomorphism comparing the restricted `homPresentation` of
`psSuccBim R` at `psGraphShuffleU R n` with the exterior square of `succRow R true n`. -/
def psSuccHom_extIso (n : ℕ) :
    DifferentialGradedModule.restrictScalars (psShuffleVHom R)
        (homPresentation (psSuccBim R) (psGraphShuffleU R n)).module ≅
      DifferentialGradedModule.restrictScalars (psProjAA R)
        (dgExtModule (succRow R true n) (succRow R true n)) :=
  (restrictScalarsFunctor (psShuffleVHom R)).mapIso
    (TwistRow.homIso (psSuccDataU R) (psGraphShuffleU R n) (psSuccHom R) (psGraphShuffleU_d R n)).symm ≪≫
  { hom := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
    inv := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
    hom_inv_id := rfl
    inv_hom_id := rfl } ≪≫
  psSuccRow_extIso R n

end RowKunneth

/-! ## Section 3: Flatness and derived-category advance theorems -/

section DerivedAdvance

variable (R : Type) [CommRing R]

private lemma graphMod_extFlat (n : ℕ) :
    ExtFlat (p1Alg R true) (graphMod R true n) := by
  haveI : Module.Free R (graphMod R true n).M := by
    change Module.Free R (∀ v : Fin 8, (Fin (graphDim0 n v) → R) × (Fin (graphDim1 n v) → R))
    infer_instance
  refine extFlat_of_projective (graphMod R true n) 0 1 fun q hq ↦ ?_
  have h0 : q ≠ 0 := by omega
  have h1 : q ≠ 1 := by omega
  exact graphModPin_grading_eq_bot R n h0 h1

private lemma succRow_extFlat (n : ℕ) :
    ExtFlat (p1Alg R true) (succRow R true n) := by
  let eqv : (succRow R true n).M ≃ₗ[R]
      ∀ i : SuccIdx, (Fin (graphDim0 n i.base) → R) × (Fin (graphDim1 n i.base) → R) :=
    { toFun := fun y i ↦ y.1 i i.base
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨fun i v ↦ if h : v = i.base then h ▸ f i else 0, fun i ↦ by
          change (graphLocU R true n).rmodule.smul
            (op ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R i.base))) _ = _
          rw [graphLocU_smul_incl]
          change ((graphRaw R n).action true (vertexIdempotent R i.base)).unop _ = _
          rw [(graphRaw R n).action_vertexIdempotent true i.base]
          funext v; by_cases hv : v = i.base
          · subst hv; simp [P1ZeroDiffRaw.projV, P1V.toFin]
          · simp [P1ZeroDiffRaw.projV, P1V.toFin, hv]⟩
      left_inv := fun y ↦ Subtype.ext (funext fun i ↦ funext fun v ↦ by
        have hy := y.2 i
        change (graphLocU R true n).rmodule.smul
          (op ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R i.base))) (y.1 i) = y.1 i at hy
        rw [graphLocU_smul_incl] at hy
        change ((graphRaw R n).action true (vertexIdempotent R i.base)).unop (y.1 i) = y.1 i at hy
        rw [(graphRaw R n).action_vertexIdempotent true i.base] at hy
        have hyv := congrFun hy v
        by_cases hv : v = i.base
        · subst hv; simp
        · simp [P1ZeroDiffRaw.projV, P1V.toFin, hv] at hyv ⊢; exact hyv)
      right_inv := fun f ↦ funext fun i ↦ by simp }
  haveI : Module.Free R (succRow R true n).M := Module.Free.of_equiv eqv.symm
  refine extFlat_of_projective (succRow R true n) (-2) 2 fun q hq ↦ ?_
  apply le_antisymm _ bot_le
  intro y hy
  apply Subtype.ext; funext i
  have hi : y.1 i ∈ (graphModPin R n).grading (q + (p1SuccDataU R true).deg i) := hy i
  have hd : -1 ≤ (p1SuccDataU R true).deg i ∧ (p1SuccDataU R true).deg i ≤ 1 := by
    change -1 ≤ i.deg ∧ i.deg ≤ 1
    cases i <;> simp [SuccIdx.deg]
  have h0 : q + (p1SuccDataU R true).deg i ≠ 0 := by omega
  have h1 : q + (p1SuccDataU R true).deg i ≠ 1 := by omega
  rw [graphModPin_grading_eq_bot R n h0 h1] at hi
  exact hi

/-- Punctured-square graph-module advance (Lemma 4.3): restricting `rHomD (psSuccBim R)` applied to
`psGraphShuffleU R n` along `psShuffleVHom R` recovers `psGraphMod R (n + 1)` in
`D((puncturedSquareFD R).toDGA)`. -/
theorem psSucc_rHom_psGraphShuffleU_iso (n : ℕ) :
    Nonempty ((derivedRestriction (psShuffleVHom R)).obj
        ((rHomD (psSuccBim R)).obj
          ((toDerivedCategory' (psShuffleU R)).obj (psGraphShuffleU R n))) ≅
      (toDerivedCategory' (puncturedSquareFD R).toDGA).obj (psGraphMod R (n + 1))) := by
  let C := (puncturedSquareFD R).toDGA
  let A := p1Alg R true
  let F := TwistEnd.bimodule (psSuccDataU R) ((psSuccHom R).comp (psShuffleVHom R))
  let M := psSuccBim R
  let ψ := psShuffleVHom R
  have hFM_lact : ∀ (a : C.A) (y : M.rightModule.M),
      (Iso.refl M.rightModule).hom.toFun (lact M (ψ.toAlgebraHom a) y) =
        lact F a ((Iso.refl M.rightModule).hom.toFun y) := fun a y ↦ by
    change leftActionTotal (psShuffleV R) (psShuffleU R) M.rightModule M.leftAction.val
        (ψ.toAlgebraHom a) y =
      leftActionTotal C (psShuffleU R) F.rightModule F.leftAction.val a y
    induction a using DirectSum.Decomposition.inductionOn C.grading with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) h₁ h₂
    | @homogeneous m a =>
      rw [leftActionTotal_apply (psShuffleV R) (psShuffleU R) M.rightModule M.leftAction.val m
            ⟨ψ.toAlgebraHom a.1, ψ.map_grading m _ a.2⟩,
          leftActionTotal_apply C (psShuffleU R) F.rightModule F.leftAction.val m a]
      induction y using DirectSum.Decomposition.inductionOn M.rightModule.grading with
      | zero => rw [map_zero]; exact (map_zero _).symm
      | add y₁ y₂ h₁ h₂ => rw [map_add, h₁, h₂]; exact (map_add _ y₁ y₂).symm
      | @homogeneous p y =>
        rw [DifferentialGradedModule.totalizeCochain_apply]
        have hR : (totalizeCochain (psShuffleU R) F.rightModule m (F.leftAction.val.action m a)) y.1 =
            (F.rightModule.grading (p + m)).subtype
              (((F.leftAction.val.action m a).v p (p + m) rfl).hom y) := by
          erw [DifferentialGradedModule.totalizeCochain_apply]
        rw [hR]
        have h1 : ((show M.rightModule.grading (p + m) from
            (M.leftAction.val.action m ⟨ψ.toAlgebraHom a.1, ψ.map_grading m _ a.2⟩).v p (p + m) rfl y) :
            M.rightModule.M) = TwistEnd.mulVec (psSuccDataU R)
              (((psSuccHom R).comp ψ).toAlgebraHom a.1) y.1 := by
          dsimp only [M, psSuccBim, TwistEnd.bimodule]; erw [bimoduleOfAction_action]; rfl
        have h2 : ((show F.rightModule.grading (p + m) from
            (F.leftAction.val.action m a).v p (p + m) rfl y) :
            F.rightModule.M) = TwistEnd.mulVec (psSuccDataU R)
              (((psSuccHom R).comp ψ).toAlgebraHom a.1) y.1 := by
          dsimp only [F, TwistEnd.bimodule]; erw [bimoduleOfAction_action]; rfl
        exact h1.trans h2.symm
  let eRestrict := (colHomRestrictIso ψ F M (Iso.refl M.rightModule) hFM_lact).app
    ((toDerivedCategory' (psShuffleU R)).obj (psGraphShuffleU R n))
  have hp := TwistCol.leftOrthogonal (psSuccDataU R) psSuccWeight (psSuccDataU_weight_lt R)
  let eHom : (toDerivedCategory' C).obj (homPresentation F (psGraphShuffleU R n)).module ≅
      (rHomD F).obj ((toDerivedCategory' (psShuffleU R)).obj (psGraphShuffleU R n)) :=
    (quasiIsomorphisms' C).Q.mapIso
        ((homHomotopyDescent F.rightModule F.leftAction).symm.app (psGraphShuffleU R n)) ≪≫
      (DerivedHomData.comparisonNatIso C (psShuffleU R) F.rightModule F.leftAction
        (derivedHomData C (psShuffleU R) F.rightModule F.leftAction)
        (fun X ↦ bijective_q_map_of_leftOrthogonal hp X)).app
          ((toHomotopyCategory (psShuffleU R)).obj (psGraphShuffleU R n))
  let eRow := (toDerivedCategory' C).mapIso
    ((TwistRow.homIso (psSuccDataU R) (psGraphShuffleU R n)
        ((psSuccHom R).comp ψ) (psGraphShuffleU_d R n)).symm ≪≫ psSuccRow_extIso R n)
  let S := succRow R true n
  let L := graphMod R true (n + 1)
  let e1D : (toDerivedCategory' A).obj S ≅ (toDerivedCategory' A).obj L :=
    (toDerivedCategory' A).mapIso
      (TwistRow.homIso (p1SuccDataU R true) (graphLocU R true n)
        (p1SuccBaseHom R true (p1SuccNu R true)) (graphLocU_d R true n)) ≪≫
    (asIso ((toDerivedCategory' A).map (p1SuccGraphQI R true n))).symm ≪≫
    asIso ((toDerivedCategory' A).map (p1SuccGraphAug R true n))
  obtain ⟨eSL_L⟩ := nonempty_dgExtLeftFunctor_obj_iso_of_flat S L (graphMod_extFlat R (n + 1))
  obtain ⟨eLL_L⟩ := nonempty_dgExtLeftFunctor_obj_iso_of_flat L L (graphMod_extFlat R (n + 1))
  let eSL_LL : (toDerivedCategory' (tensorProduct A A)).obj (dgExtModule S L) ≅
      (toDerivedCategory' (tensorProduct A A)).obj (dgExtModule L L) :=
    eSL_L.symm ≪≫ (dgExtLeftFunctor A L).mapIso e1D ≪≫ eLL_L
  obtain ⟨eSS_S⟩ := nonempty_dgExtLeftFunctor_obj_iso_of_flat S S (succRow_extFlat R n)
  obtain ⟨eLS_S⟩ := nonempty_dgExtLeftFunctor_obj_iso_of_flat L S (succRow_extFlat R n)
  let eSS_LS : (toDerivedCategory' (tensorProduct A A)).obj (dgExtModule S S) ≅
      (toDerivedCategory' (tensorProduct A A)).obj (dgExtModule L S) :=
    eSS_S.symm ≪≫ (dgExtLeftFunctor A S).mapIso e1D ≪≫ eLS_S
  let eSS_SL : (toDerivedCategory' (tensorProduct A A)).obj (dgExtModule S S) ≅
      (toDerivedCategory' (tensorProduct A A)).obj (dgExtModule S L) :=
    (toDerivedCategory' (tensorProduct A A)).mapIso (dgExtModule_swap_iso S S) ≪≫
    (derivedRestrictionObjIso (tensorSwap A A) (dgExtModule S S)).symm ≪≫
    (derivedRestriction (tensorSwap A A)).mapIso eSS_LS ≪≫
    derivedRestrictionObjIso (tensorSwap A A) (dgExtModule L S) ≪≫
    ((toDerivedCategory' (tensorProduct A A)).mapIso (dgExtModule_swap_iso S L)).symm
  let eAA : (toDerivedCategory' C).obj
        (DifferentialGradedModule.restrictScalars (psProjAA R) (dgExtModule S S)) ≅
      (toDerivedCategory' C).obj (psGraphMod R (n + 1)) :=
    (derivedRestrictionObjIso (psProjAA R) (dgExtModule S S)).symm ≪≫
    (derivedRestriction (psProjAA R)).mapIso (eSS_SL ≪≫ eSL_LL) ≪≫
    derivedRestrictionObjIso (psProjAA R) (dgExtModule L L)
  exact ⟨eRestrict.symm ≪≫ eHom.symm ≪≫ eRow ≪≫ eAA⟩

/-- Punctured-square graph-module advance for any `X : derivedCategory' (psShuffleU R)` whose
restriction along `psShuffleUHom R` is isomorphic to `psGraphMod R n`. -/
theorem psSucc_rHom_psGraph_iso (n : ℕ)
    (X : derivedCategory' (psShuffleU R))
    (hX : (derivedRestriction (psShuffleUHom R)).obj X ≅
      (toDerivedCategory' (puncturedSquareFD R).toDGA).obj (psGraphMod R n)) :
    Nonempty ((derivedRestriction (psShuffleVHom R)).obj ((rHomD (psSuccBim R)).obj X) ≅
      (toDerivedCategory' (puncturedSquareFD R).toDGA).obj (psGraphMod R (n + 1))) := by
  obtain ⟨_, _⟩ := (isHomologicalEpi_iff_fullyFaithful (psShuffleUHom R)).mp
    (isHomologicalEpi_psShuffleUHom R)
  let eLift : X ≅ (toDerivedCategory' (psShuffleU R)).obj (psGraphShuffleU R n) :=
    (derivedRestriction (psShuffleUHom R)).preimageIso
      (hX ≪≫ ((toDerivedCategory' (puncturedSquareFD R).toDGA).mapIso
          (psGraphShuffleU_restrictIso R n)).symm ≪≫
        (derivedRestrictionObjIso (psShuffleUHom R) (psGraphShuffleU R n)).symm)
  obtain ⟨eAdv⟩ := psSucc_rHom_psGraphShuffleU_iso R n
  exact ⟨(derivedRestriction (psShuffleVHom R)).mapIso
    ((rHomD (psSuccBim R)).mapIso eLift) ≪≫ eAdv⟩

end DerivedAdvance

end IntegralARC.PuncturedSquare
