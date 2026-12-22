/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.Variation

/-! # Derived Hom between crossing graph modules over a field

The map in degree three in the long exact sequence of the variation
triangle factors through the six-term calculation. This computes the
derived Hom groups in Proposition 4.7 over a field.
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

/-- The square of restriction and localization is the composite of the
corresponding squares for passage to homotopy and for localization there. -/
def derivedRestrictComparison (R : Type) [CommRing R]
    {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B) :
    restrictScalarsFunctor φ ⋙ toDerivedCategory' A ≅ toDerivedCategory' B ⋙ derivedRestriction φ :=
  Functor.isoWhiskerRight (restrictScalarsHomotopyFunctorIso φ).symm (quasiIsomorphisms' A).Q ≪≫
    Functor.isoWhiskerLeft (toHomotopyCategory B) (derivedRestrictionFactorization φ).symm

/-- Base-change natural isomorphism `(toDerivedCategory' A).obj (restrictScalars φ N) ≅
(derivedRestriction φ).obj ((toDerivedCategory' B).obj N)` over an arbitrary commutative ring. -/
def toDerivedRestrictIsoR (R : Type 0) [CommRing R]
    {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    (N : DifferentialGradedModule.{0, 0, 0} B) :
    (toDerivedCategory' A).obj (restrictScalars φ N) ≅
      (derivedRestriction φ).obj ((toDerivedCategory' B).obj N) :=
  (derivedRestrictComparison R φ).app N

lemma toDerivedRestrictIsoR_naturality (R : Type 0) [CommRing R]
    {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    {M N : DifferentialGradedModule.{0, 0, 0} B} (f : M ⟶ N) :
    (toDerivedCategory' A).map ((restrictScalarsFunctor φ).map f) ≫
        (toDerivedRestrictIsoR R φ N).hom =
      (toDerivedRestrictIsoR R φ M).hom ≫
        (derivedRestriction φ).map ((toDerivedCategory' B).map f) :=
  (derivedRestrictComparison R φ).hom.naturality f

section FieldProp47

variable (k : Type) [Field k]

/-- Restricting a homotopy along a DGA map `φ : A → B`. -/
def restrictScalarsHomotopy {A B : DifferentialGradedAlgebra.{0, 0} k} (φ : A.Hom B)
    {M N : DifferentialGradedModule.{0, 0, 0} B} {f g : M ⟶ N} (H : Homotopy f g) :
    Homotopy ((restrictScalarsFunctor φ).map f) ((restrictScalarsFunctor φ).map g) where
  toLinearMap :=
    { toFun := fun x ↦ H.toLinearMap x
      map_add' := H.toLinearMap.map_add'
      map_smul' := fun a x ↦ H.toLinearMap.map_smul (op (φ.toAlgebraHom a.unop)) x }
  map_grading := H.map_grading
  homotopy_eq := H.homotopy_eq

/-- Unit `M ⟶ (M ⊗_A B)|_A` of the extension-restriction adjunction sending `x ↦ x ⊗ 1`. -/
def regularUnit {A B : DifferentialGradedAlgebra.{0, 0} k} (φ : A.Hom B)
    (M : DifferentialGradedModule.{0, 0, 0} A) :
    M ⟶ restrictScalars φ (tensorObj (Bimodule.regular φ) M) where
  toFun := (tensorPure (Bimodule.regular φ) M).toLinearMap.flip
    ((1 : B.A) : (Bimodule.regular φ).rightModule.M)
  map_smul x a := by
    let N := Bimodule.regular φ
    change (tensorPure N M).toLinearMap (let _ := M.rmodule; op a • x) (1 : B.A) =
      (let _ := (tensorObj N M).rmodule; op (φ.toAlgebraHom a) • (tensorPure N M).toLinearMap x (1 : B.A))
    rw [tensorPure_bal_regular, mul_one, ← (tensorPure N M).map_right x (1 : B.A) (φ.toAlgebraHom a)]
    change (tensorPure N M).toLinearMap x (φ.toAlgebraHom a) =
      (tensorPure N M).toLinearMap x ((1 : B.A) * φ.toAlgebraHom a)
    rw [one_mul]
  map_grading n x hx := by
    have hone : (1 : B.A) ∈ B.grading 0 := SetLike.GradedOne.one_mem
    have h := (tensorPure (Bimodule.regular φ) M).map_grading n 0 ⟨x, hx⟩
      ⟨((1 : B.A) : (Bimodule.regular φ).rightModule.M), hone⟩
    rwa [add_zero] at h
  map_d := LinearMap.ext (tensorPure_d_one φ M)

lemma regularLift_unit {A B : DifferentialGradedAlgebra.{0, 0} k} (φ : A.Hom B)
    {M : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
    (g : tensorObj (Bimodule.regular φ) M ⟶ N) :
    regularLift φ (regularUnit k φ M ≫ (restrictScalarsFunctor φ).map g) = g := by
  apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro z
  let P := regularLift φ (regularUnit k φ M ≫ (restrictScalarsFunctor φ).map g)
  refine tensorObj_induction (Bimodule.regular φ) M (P := fun w ↦ P.toFun w = g.toFun w)
    (by rw [map_zero, map_zero])
    (fun w₁ w₂ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
    (fun r w hw ↦ by rw [map_smul, map_smul, hw]) (fun x b ↦ ?_) z
  let b' : B.A := b
  change (regularLift φ (regularUnit k φ M ≫ (restrictScalarsFunctor φ).map g)).toFun
      ((tensorPure (Bimodule.regular φ) M).toLinearMap x b') = _
  rw [regularLift_pure]
  change (let _ := N.rmodule; op b' • g.toFun ((tensorPure (Bimodule.regular φ) M).toLinearMap x (1 : B.A))) = _
  rw [← g.map_smul, ← (tensorPure (Bimodule.regular φ) M).map_right x (1 : B.A) b']
  congr 1; change (tensorPure (Bimodule.regular φ) M).toLinearMap x ((1 : B.A) * b') = _
  rw [one_mul]

/-- Extension of a degree-`-1` homotopy `H : Homotopy f g` along `φ : A → B`. -/
def regularLiftHomotopy {A B : DifferentialGradedAlgebra.{0, 0} k} (φ : A.Hom B)
    {M : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
    {f g : M ⟶ restrictScalars φ N} (H : Homotopy f g) :
    Homotopy (regularLift φ f) (regularLift φ g) := by
  let N0 : DifferentialGradedModule.{0, 0, 0} (degreeZero k k) := restrictScalars B.baseHom N
  letI := N.rmodule; letI := N.isScalarTower; letI := M.rmodule; letI := M.decomposition
  let hLin : M.M →ₗ[k] N.M :=
    { toFun := fun x ↦ H.toLinearMap x
      map_add' := H.toLinearMap.map_add'
      map_smul' := fun r x ↦ by
        let := M.isScalarTower; let := (restrictScalars φ N).isScalarTower
        let := (restrictScalars φ N).rmodule
        change H.toLinearMap (r • x) = r • H.toLinearMap x
        rw [← algebraMap_smul A.Aᵐᵒᵖ r x, H.toLinearMap.map_smul, algebraMap_smul] }
  let bil : M.M →ₗ[k] B.A →ₗ[k] N0.M :=
    { toFun := fun x ↦
        { toFun := fun b ↦ op b • hLin x
          map_add' := fun b₁ b₂ ↦ by rw [MulOpposite.op_add, add_smul]
          map_smul' := fun r b ↦ by rw [MulOpposite.op_smul, smul_assoc]; rfl }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun b ↦ by
        change op b • hLin (x₁ + x₂) = op b • hLin x₁ + op b • hLin x₂
        rw [map_add, smul_add]
      map_smul' := fun r x ↦ LinearMap.ext fun b ↦ by
        change op b • hLin (r • x) = r • (op b • hLin x)
        rw [map_smul, smul_comm] }
  let N0m := DifferentialGradedModule.shift N0 (-1)
  have hL := exists_liftTensorGradedBil k φ M N0m bil
    (fun p q x b hx hb ↦ by
      have hm := N.smul_mem (p - 1) q _ b (H.map_grading p x hx) hb
      change op b • hLin x ∈ N.grading (p + q + -1)
      convert hm using 2; omega)
    (fun a x b ↦ by
      change op b • hLin (op a • x) = op (φ.toAlgebraHom a * b) • hLin x
      have hsm : hLin (op a • x) = op (φ.toAlgebraHom a) • hLin x :=
        H.toLinearMap.map_smul (op a) x
      rw [hsm, ← mul_smul, ← MulOpposite.op_mul])
  let FN : (tensorObj (Bimodule.regular φ) M).M →ₗ[k] N.M :=
    { toFun := fun z ↦ hL.choose z
      map_add' := hL.choose.map_add'
      map_smul' := hL.choose.map_smul' }
  have hF_gr : ∀ (n : ℤ) (z : (tensorObj (Bimodule.regular φ) M).M),
      z ∈ (tensorObj (Bimodule.regular φ) M).grading n → FN z ∈ N.grading (n - 1) :=
    fun n z hz ↦ by
      have h := hL.choose_spec.1 n z hz
      change FN z ∈ N.grading (n + -1) at h
      rwa [show n - 1 = n + -1 by omega]
  have hF_pure : ∀ (x : M.M) (b : B.A),
      FN ((tensorPure (Bimodule.regular φ) M).toLinearMap x b) = op b • hLin x :=
    hL.choose_spec.2
  refine
    { toLinearMap :=
        { toFun := FN
          map_add' := FN.map_add'
          map_smul' := fun b z ↦ by
            let := (tensorObj (Bimodule.regular φ) M).rmodule
            refine tensorObj_induction (Bimodule.regular φ) M
              (P := fun w ↦ FN (b • w) = b • FN w)
              (by rw [smul_zero, map_zero, smul_zero])
              (fun w₁ w₂ h₁ h₂ ↦ by rw [smul_add, map_add, map_add, smul_add, h₁, h₂])
              (fun r w hw ↦ by
                let := (tensorObj (Bimodule.regular φ) M).isScalarTower
                rw [smul_comm b r, FN.map_smul r, FN.map_smul r, smul_comm b r, hw]) (fun x b₀ ↦ ?_) z
            rcases b with ⟨b⟩; let b₀' : B.A := b₀
            have hp1 := hF_pure x (b₀' * b)
            have hp2 := hF_pure x b₀'
            change FN (op b • (tensorPure (Bimodule.regular φ) M).toLinearMap x b₀') =
              op b • FN ((tensorPure (Bimodule.regular φ) M).toLinearMap x b₀')
            rw [← (tensorPure (Bimodule.regular φ) M).map_right x b₀' b]
            change FN ((tensorPure (Bimodule.regular φ) M).toLinearMap x (b₀' * b)) = _
            rw [hp1, hp2, MulOpposite.op_mul, mul_smul] }
      map_grading := hF_gr
      homotopy_eq := fun z ↦ by
        refine tensorObj_induction (Bimodule.regular φ) M
          (P := fun w ↦ (regularLift φ f).toFun w - (regularLift φ g).toFun w =
            N.d (FN w) + FN ((tensorObj (Bimodule.regular φ) M).d w))
          (by rw [map_zero, map_zero, sub_self, map_zero, map_zero, map_zero, FN.map_zero, add_zero])
          (fun w₁ w₂ h₁ h₂ ↦ by
            simp only [map_add]
            calc (regularLift φ f).toFun w₁ + (regularLift φ f).toFun w₂ -
                    ((regularLift φ g).toFun w₁ + (regularLift φ g).toFun w₂)
                = ((regularLift φ f).toFun w₁ - (regularLift φ g).toFun w₁) +
                  ((regularLift φ f).toFun w₂ - (regularLift φ g).toFun w₂) := by abel
              _ = _ := by rw [h₁, h₂]; abel)
          (fun r w hw ↦ by
            simp only [map_smul, ← smul_sub, ← smul_add, hw]) (fun x b ↦ ?_) z
        let b' : B.A := b
        induction x using DirectSum.Decomposition.inductionOn M.grading with
        | zero =>
          simp only [map_zero (tensorPure (Bimodule.regular φ) M).toLinearMap, LinearMap.zero_apply,
            map_zero, sub_self, add_zero]
        | add x₁ x₂ h₁ h₂ =>
          simp only [map_add (tensorPure (Bimodule.regular φ) M).toLinearMap, LinearMap.add_apply,
            map_add]
          calc _ = ((regularLift φ f).toFun ((tensorPure (Bimodule.regular φ) M).toLinearMap x₁ b') -
                    (regularLift φ g).toFun ((tensorPure (Bimodule.regular φ) M).toLinearMap x₁ b')) +
                  ((regularLift φ f).toFun ((tensorPure (Bimodule.regular φ) M).toLinearMap x₂ b') -
                    (regularLift φ g).toFun ((tensorPure (Bimodule.regular φ) M).toLinearMap x₂ b')) := by abel
            _ = _ := by rw [h₁, h₂]; abel
        | @homogeneous p x =>
          rw [regularLift_pure, regularLift_pure, (tensorPure (Bimodule.regular φ) M).map_d p x b',
            map_add, map_zsmul]
          let fx : N.M := f.toFun x.1
          let gx : N.M := g.toFun x.1
          change op b' • fx - op b' • gx =
            N.d (FN ((tensorPure (Bimodule.regular φ) M).toLinearMap x.1 b')) +
              (FN ((tensorPure (Bimodule.regular φ) M).toLinearMap (M.d x.1) b') +
                (p.negOnePow : ℤ) • FN ((tensorPure (Bimodule.regular φ) M).toLinearMap x.1 (B.d b')))
          rw [hF_pure x.1 b', hF_pure (M.d x.1) b', hF_pure x.1 (B.d b'),
            dgMod_leibniz_all N ⟨hLin x.1, H.map_grading p x.1 x.2⟩ b']
          have hheq : fx - gx = N.d (hLin x.1) + hLin (M.d x.1) := H.homotopy_eq x.1
          have hsgn : ((p - 1).negOnePow : ℤ) + (p.negOnePow : ℤ) = 0 := by
            have : p = (p - 1) + 1 := by omega
            conv_rhs => rw [← add_neg_cancel ((p - 1).negOnePow : ℤ)]
            conv_lhs => rhs; rw [this, Int.negOnePow_succ, Units.val_neg]
          rw [← smul_sub, hheq, smul_add]
          calc op b' • N.d (hLin x.1) + op b' • hLin (M.d x.1)
              = (op b' • N.d (hLin x.1) + op b' • hLin (M.d x.1)) +
                  (((p - 1).negOnePow : ℤ) + (p.negOnePow : ℤ)) • (op (B.d b') • hLin x.1) := by
                rw [hsgn, zero_smul, add_zero]
            _ = _ := by rw [add_smul]; abel }

lemma leftOrthogonal_regularTensor {A B : DifferentialGradedAlgebra.{0, 0} k} (φ : A.Hom B)
    {P : DifferentialGradedModule.{0, 0, 0} A}
    (hP : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P)) :
    (acyclic' B).leftOrthogonal
      ((toHomotopyCategory B).obj (tensorObj (Bimodule.regular φ) P)) := by
  refine (General.leftOrthogonal_acyclic_iff _).2 fun N hN g ↦ ?_
  have hN' : (restrictScalars φ N).toCochainComplex.Acyclic := hN
  obtain ⟨H⟩ := (General.leftOrthogonal_acyclic_iff P).1 hP (restrictScalars φ N) hN'
    (regularUnit k φ P ≫ (restrictScalarsFunctor φ).map g)
  have hL := regularLiftHomotopy k φ H
  rw [regularLift_unit k φ g] at hL
  have h0 : regularLift φ (0 : P ⟶ restrictScalars φ N) = 0 := by
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro z
    refine tensorObj_induction (Bimodule.regular φ) P
      (P := fun w ↦ (regularLift φ (0 : P ⟶ restrictScalars φ N)).toFun w = 0)
      (map_zero _) (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
      (fun _ _ hw ↦ by rw [map_smul, hw, smul_zero]) (fun x b ↦ ?_) z
    let b' : B.A := b
    rw [regularLift_pure φ (0 : P ⟶ restrictScalars φ N) x b']
    exact smul_zero _
  rw [h0] at hL
  exact ⟨hL⟩

/-- Precomposition of a homotopy on the left. -/
def homotopyCompLeft {A : DifferentialGradedAlgebra.{0, 0} k}
    {L M N : DifferentialGradedModule.{0, 0, 0} A} (u : L ⟶ M) {f g : M ⟶ N} (H : Homotopy f g) :
    Homotopy (u ≫ f) (u ≫ g) where
  toLinearMap :=
    { toFun := fun x ↦ H.toLinearMap (u.toFun x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun a x ↦ by
        rcases a with ⟨a⟩
        change H.toLinearMap (u.toFun (let _ := L.rmodule; op a • x)) = _
        rw [u.map_smul]; exact H.toLinearMap.map_smul (op a) (u.toFun x) }
  map_grading n x hx := H.map_grading n (u.toFun x) (u.map_grading n x hx)
  homotopy_eq x := by
    have hd := LinearMap.congr_fun u.map_d x
    simp only [LinearMap.comp_apply] at hd
    have hx := H.homotopy_eq (u.toFun x)
    change f.toFun (u.toFun x) - g.toFun (u.toFun x) =
      N.d (H.toLinearMap (u.toFun x)) + H.toLinearMap (u.toFun (L.d x))
    rw [hd]; exact hx

lemma crossingInflateK_leftOrthogonal (i : ℕ) :
    (acyclic' (crossingFD k).toDGA).leftOrthogonal
      ((toHomotopyCategory (crossingFD k).toDGA).obj (crossingInflateK k i)) :=
  ObjectProperty.prop_of_iso _
    ((toHomotopyCategory _).mapIso (crossingInflateKExtIso k i))
    (leftOrthogonal_regularTensor k (crossingInclC k) (crossingKTensor_leftOrthogonal k i))

/-- Explicit adjunction bijection `Hom_{D(A)}(P, N|_A) ≃ Hom_{D(B)}(P ⊗_A B, N)` for homotopically
projective `P`. -/
def regularDerivedHomEquiv {A B : DifferentialGradedAlgebra.{0, 0} k} (φ : A.Hom B)
    {P : DifferentialGradedModule.{0, 0, 0} A}
    (hP : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P))
    (N : DifferentialGradedModule.{0, 0, 0} B) :
    ((toD k A).obj P ⟶ (toD k A).obj (restrictScalars φ N)) ≃
      ((toD k B).obj (tensorObj (Bimodule.regular φ) P) ⟶ (toD k B).obj N) := by
  have hPB := leftOrthogonal_regularTensor k φ hP
  let toFun := fun u : (toD k A).obj P ⟶ (toD k A).obj (restrictScalars φ N) ↦
    (toD k B).map (regularLift φ (Classical.choose (exists_map_eq hP u)))
  let invFun := fun v : (toD k B).obj (tensorObj (Bimodule.regular φ) P) ⟶ (toD k B).obj N ↦
    (toD k A).map (regularUnit k φ P ≫
      (restrictScalarsFunctor φ).map (Classical.choose (exists_map_eq hPB v)))
  have hto : ∀ f : P ⟶ restrictScalars φ N,
      toFun ((toD k A).map f) = (toD k B).map (regularLift φ f) := fun f ↦ by
    obtain ⟨H⟩ := homotopic_of_map_eq hP (Classical.choose_spec (exists_map_eq hP ((toD k A).map f)))
    exact map_eq_of_homotopic ⟨regularLiftHomotopy k φ H⟩
  have hinv : ∀ g : tensorObj (Bimodule.regular φ) P ⟶ N,
      invFun ((toD k B).map g) =
        (toD k A).map (regularUnit k φ P ≫ (restrictScalarsFunctor φ).map g) := fun g ↦ by
    obtain ⟨H⟩ := homotopic_of_map_eq hPB (Classical.choose_spec (exists_map_eq hPB ((toD k B).map g)))
    exact map_eq_of_homotopic ⟨homotopyCompLeft k (regularUnit k φ P) (restrictScalarsHomotopy k φ H)⟩
  refine ⟨toFun, invFun, fun u ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := exists_map_eq hP u
    rw [hto, hinv]; congr 1
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
    let fx : N.M := f.toFun x
    change (regularLift φ f).toFun ((tensorPure (Bimodule.regular φ) P).toLinearMap x (1 : B.A)) = fx
    rw [regularLift_pure]
    exact one_smul B.Aᵐᵒᵖ fx
  · obtain ⟨g, rfl⟩ := exists_map_eq hPB v
    rw [hinv, hto, regularLift_unit]

lemma regularDerivedHomEquiv_map {A B : DifferentialGradedAlgebra.{0, 0} k} (φ : A.Hom B)
    {P : DifferentialGradedModule.{0, 0, 0} A}
    (hP : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P))
    (N : DifferentialGradedModule.{0, 0, 0} B) (f : P ⟶ restrictScalars φ N) :
    regularDerivedHomEquiv k φ hP N ((toD k A).map f) = (toD k B).map (regularLift φ f) := by
  dsimp only [regularDerivedHomEquiv, Equiv.coe_fn_mk]
  obtain ⟨H⟩ := homotopic_of_map_eq hP (Classical.choose_spec (exists_map_eq hP ((toD k A).map f)))
  exact map_eq_of_homotopic ⟨regularLiftHomotopy k φ H⟩

lemma regularDerivedHomEquiv_symm_map {A B : DifferentialGradedAlgebra.{0, 0} k} (φ : A.Hom B)
    {P : DifferentialGradedModule.{0, 0, 0} A}
    (hP : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P))
    (N : DifferentialGradedModule.{0, 0, 0} B)
    (g : tensorObj (Bimodule.regular φ) P ⟶ N) :
    (regularDerivedHomEquiv k φ hP N).symm ((toD k B).map g) =
      (toD k A).map (regularUnit k φ P ≫ (restrictScalarsFunctor φ).map g) := by
  have hPB := leftOrthogonal_regularTensor k φ hP
  dsimp only [regularDerivedHomEquiv, Equiv.coe_fn_symm_mk]
  obtain ⟨H⟩ := homotopic_of_map_eq hPB (Classical.choose_spec (exists_map_eq hPB ((toD k B).map g)))
  exact map_eq_of_homotopic ⟨homotopyCompLeft k (regularUnit k φ P) (restrictScalarsHomotopy k φ H)⟩

lemma crossingInflateK_hom_subsingleton (i j : ℕ) (l : ℤ)
    (hex : ExactAt (crossingKHomComplex k i j) l) :
    Subsingleton ((toD k (crossingFD k).toDGA).obj (crossingInflateK k i) ⟶
      ((toD k (crossingFD k).toDGA).obj (crossingGraphMod k j))⟦l⟧) := by
  let C := (puncturedSquareFD k).toDGA
  let B := (crossingFD k).toDGA
  have hC := derivedHom_subsingleton_of_exactAt (crossingKTensor_leftOrthogonal k i) hex
  let e1 := (toD k B).mapIso (crossingInflateKExtIso k i)
  let e2 := ((toD k B).commShiftIso l).app (crossingGraphMod k j)
  let e3 := ((toD k C).commShiftIso l).app (psGraphMod k j)
  let adj := regularDerivedHomEquiv k (crossingInclC k) (crossingKTensor_leftOrthogonal k i)
    (DifferentialGradedModule.shift (crossingGraphMod k j) l)
  let eU : restrictScalars (crossingInclC k) (DifferentialGradedModule.shift (crossingGraphMod k j) l) ≅
      DifferentialGradedModule.shift (psGraphMod k j) l := Iso.refl _
  refine ⟨fun u v ↦ (cancel_epi e1.hom).mp ((cancel_mono e2.inv).mp ?_)⟩
  apply adj.symm.injective
  apply (cancel_mono ((toD k C).map eU.hom)).mp
  apply (cancel_mono e3.hom).mp
  exact hC.elim _ _

/-- Base-change comparison `M ⊗_C B ⟶ (M ⊗_C C⟨θ⟩)|_B` induced by `crossingProjTheta : B → C⟨θ⟩`. -/
def extToThetaMap (M : DifferentialGradedModule.{0, 0, 0} (puncturedSquareFD k).toDGA) :
    tensorObj (Bimodule.regular (crossingInclC k)) M ⟶
      restrictScalars (crossingProjTheta k)
        (tensorObj (Bimodule.regular (psThetaIncl k)) M) :=
  regularLift (crossingInclC k)
    { toFun := (tensorPure (Bimodule.regular (psThetaIncl k)) M).toLinearMap.flip
        ((1 : (PSTheta.toDGA k).A) : (Bimodule.regular (psThetaIncl k)).rightModule.M)
      map_smul := fun x c ↦ by
        let NT := Bimodule.regular (psThetaIncl k)
        let oneT : (PSTheta.toDGA k).A := 1
        change (tensorPure NT M).toLinearMap (let _ := M.rmodule; op c • x) oneT =
          (let _ := (tensorObj NT M).rmodule;
            op ((crossingProjTheta k).toAlgebraHom ((crossingInclC k).toAlgebraHom c)) •
              (tensorPure NT M).toLinearMap x oneT)
        rw [show (crossingProjTheta k).toAlgebraHom ((crossingInclC k).toAlgebraHom c) =
            (psThetaIncl k).toAlgebraHom c from
          congrArg (fun φ ↦ φ.toAlgebraHom c) (crossingProjTheta_comp_inclC k),
          tensorPure_bal_regular, mul_one,
          ← (tensorPure NT M).map_right x oneT ((psThetaIncl k).toAlgebraHom c)]
        congr 1; exact (one_mul ((psThetaIncl k).toAlgebraHom c)).symm
      map_grading := fun n x hx ↦ by
        have hone : (1 : (PSTheta.toDGA k).A) ∈ (PSTheta.toDGA k).grading 0 :=
          SetLike.GradedOne.one_mem
        have h := (tensorPure (Bimodule.regular (psThetaIncl k)) M).map_grading n 0 ⟨x, hx⟩
          ⟨((1 : (PSTheta.toDGA k).A) : (Bimodule.regular (psThetaIncl k)).rightModule.M), hone⟩
        rwa [add_zero] at h
      map_d := LinearMap.ext (tensorPure_d_one (psThetaIncl k) M) }

lemma extToThetaMap_pure (M : DifferentialGradedModule.{0, 0, 0} (puncturedSquareFD k).toDGA)
    (x : M.M) (b : (crossingFD k).toDGA.A) :
    (extToThetaMap k M).toFun
        ((tensorPure (Bimodule.regular (crossingInclC k)) M).toLinearMap x b) =
      (tensorPure (Bimodule.regular (psThetaIncl k)) M).toLinearMap x
        ((crossingProjTheta k).toAlgebraHom b) := by
  rw [extToThetaMap, regularLift_pure]
  let NT := Bimodule.regular (psThetaIncl k)
  let oneT : (PSTheta.toDGA k).A := 1
  change (let _ := (tensorObj NT M).rmodule;
    op ((crossingProjTheta k).toAlgebraHom b) • (tensorPure NT M).toLinearMap x oneT) = _
  rw [← (tensorPure NT M).map_right x oneT ((crossingProjTheta k).toAlgebraHom b)]
  congr 1; exact one_mul ((crossingProjTheta k).toAlgebraHom b)

lemma psCoeff44_eq_zero_of_ne_zero (i : ℕ) {p : ℤ} (hp : p ≠ 0) {y : (psGraphMod k i).M}
    (hy : y ∈ (psGraphMod k i).grading p) : psCoeff44 k i y = 0 := by
  let Y := psGraphMod k i
  let _ := Y.rmodule
  have hmem : psCoeff44 k i y • psGen44 k i ∈ Y.grading p := by
    rw [← psIdem44_act k i y]
    have h := Y.smul_mem p 0 y
      ((puncturedSquareFD k).idem (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)) : Fin 64))
      hy ((puncturedSquareFD k).idem_deg0 _)
    rwa [add_zero] at h
  have hmem0 : psCoeff44 k i y • psGen44 k i ∈ Y.grading 0 :=
    Submodule.smul_mem _ _ (psGen44_mem k i)
  have := Y.decomposition
  have hz : psCoeff44 k i y • psGen44 k i = 0 := by
    have h1 := DirectSum.decompose_of_mem Y.grading hmem
    have h2 := DirectSum.decompose_of_mem Y.grading hmem0
    have h3 := congrArg (fun d ↦ (d 0).1) (h1.symm.trans h2)
    rw [DirectSum.of_eq_of_ne _ _ _ hp.symm, DirectSum.of_eq_same] at h3
    exact h3.symm
  have hc := congrArg (psCoeff44 k i) hz
  rw [map_smul, psCoeff44_gen44, smul_eq_mul, mul_one, map_zero] at hc
  exact hc

/-- Evaluation map `Y_i →ₗ[k] Env.E C →ₗ[k] e_{(5,5)} C⟨θ⟩` sending
`y ⊗ pt c₁ c₂ ↦ psCoeff44(op c₁ • modTw y) • (e_{(5,5)} * psThetaIncl c₂)`. -/
def xyToThetaBil (i : ℕ) (y : (psGraphMod k i).M) :
    (puncturedSquareFD k).toDGA.A →ₗ[k] (puncturedSquareFD k).toDGA.A →ₗ[k] (psThetaVProj55 k).M :=
  let Y := psGraphMod k i
  let g55 : (psThetaVProj55 k).M := psThetaVProj55Gen k
  { toFun := fun c₁ ↦
      { toFun := fun c₂ ↦
          let _ := Y.rmodule; let _ := (psThetaVProj55 k).rmodule
          psCoeff44 k i (op c₁ • modTw Y 1 y) • (op ((psThetaIncl k).toAlgebraHom c₂) • g55)
        map_add' := fun a b ↦ by
          let _ := (psThetaVProj55 k).rmodule
          simp only [map_add, MulOpposite.op_add, add_smul, smul_add]
        map_smul' := fun r a ↦ by
          let _ := (psThetaVProj55 k).rmodule; let _ := (psThetaVProj55 k).isScalarTower
          simp only [map_smul, MulOpposite.op_smul, smul_assoc, smul_comm _ r, RingHom.id_apply] }
    map_add' := fun a b ↦ LinearMap.ext fun c₂ ↦ by
      let _ := Y.rmodule
      simp only [MulOpposite.op_add, add_smul, map_add, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.add_apply]
    map_smul' := fun r a ↦ LinearMap.ext fun c₂ ↦ by
      let _ := Y.rmodule; let _ := Y.isScalarTower
      simp only [MulOpposite.op_smul, smul_assoc, map_smul, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply] }

def xyToThetaEnv (i : ℕ) :
    (psGraphMod k i).M →ₗ[k] (E (puncturedSquareFD k).toDGA).A →ₗ[k] (psThetaVProj55 k).M :=
  let C := (puncturedSquareFD k).toDGA
  let Y := psGraphMod k i
  { toFun := fun y ↦ liftE C (xyToThetaBil k i y)
    map_add' := fun y₁ y₂ ↦ LinearMap.ext fun u ↦ by
      induction u using induction_pt C with
      | h0 => simp [map_zero]
      | hadd u₁ u₂ h₁ h₂ =>
        change liftE C (xyToThetaBil k i (y₁ + y₂)) (u₁ + u₂) =
          liftE C (xyToThetaBil k i y₁) (u₁ + u₂) + liftE C (xyToThetaBil k i y₂) (u₁ + u₂)
        dsimp only [LinearMap.add_apply] at h₁ h₂
        rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, h₁, h₂]; abel
      | hpt _ _ c₁ c₂ _ _ =>
        let _ := Y.rmodule
        change liftE C (xyToThetaBil k i (y₁ + y₂)) (pt C c₁ c₂) =
          liftE C (xyToThetaBil k i y₁) (pt C c₁ c₂) + liftE C (xyToThetaBil k i y₂) (pt C c₁ c₂)
        rw [liftE_pt, liftE_pt, liftE_pt]
        let _ := (psThetaVProj55 k).rmodule
        let rhs : (psThetaVProj55 k).M := op ((psThetaIncl k).toAlgebraHom c₂) • psThetaVProj55Gen k
        change psCoeff44 k i (op c₁ • modTw Y 1 (y₁ + y₂)) • rhs =
          psCoeff44 k i (op c₁ • modTw Y 1 y₁) • rhs + psCoeff44 k i (op c₁ • modTw Y 1 y₂) • rhs
        rw [map_add (modTw Y 1), smul_add, map_add (psCoeff44 k i), add_smul]
    map_smul' := fun r y ↦ LinearMap.ext fun u ↦ by
      induction u using induction_pt C with
      | h0 => simp [map_zero]
      | hadd u₁ u₂ h₁ h₂ =>
        change liftE C (xyToThetaBil k i (r • y)) (u₁ + u₂) =
          r • liftE C (xyToThetaBil k i y) (u₁ + u₂)
        dsimp only [LinearMap.smul_apply, RingHom.id_apply] at h₁ h₂
        rw [LinearMap.map_add, LinearMap.map_add, smul_add, h₁, h₂]
      | hpt _ _ c₁ c₂ _ _ =>
        let _ := Y.rmodule; let _ := Y.isScalarTower
        change liftE C (xyToThetaBil k i (r • y)) (pt C c₁ c₂) =
          r • liftE C (xyToThetaBil k i y) (pt C c₁ c₂)
        rw [liftE_pt, liftE_pt]
        let _ := (psThetaVProj55 k).rmodule
        let rhs : (psThetaVProj55 k).M := op ((psThetaIncl k).toAlgebraHom c₂) • psThetaVProj55Gen k
        change psCoeff44 k i (op c₁ • modTw Y 1 (r • y)) • rhs =
          r • (psCoeff44 k i (op c₁ • modTw Y 1 y) • rhs)
        rw [(modTw Y 1).map_smul, smul_comm (op c₁) r, (psCoeff44 k i).map_smul, smul_assoc] }

lemma xyToThetaEnv_pt (i : ℕ) (y : (psGraphMod k i).M) (c₁ c₂ : (puncturedSquareFD k).toDGA.A) :
    xyToThetaEnv k i y (pt (puncturedSquareFD k).toDGA c₁ c₂) =
      (let _ := (psGraphMod k i).rmodule; let _ := (psThetaVProj55 k).rmodule
       psCoeff44 k i (op c₁ • modTw (psGraphMod k i) 1 y) •
         (op ((psThetaIncl k).toAlgebraHom c₂) • psThetaVProj55Gen k)) :=
  liftE_pt _ _ c₁ c₂

lemma xyToThetaEnv_left (i : ℕ) {r d : ℤ} {c : (puncturedSquareFD k).toDGA.A}
    (hc : c ∈ (puncturedSquareFD k).toDGA.grading r)
    {p : ℤ} {y : (psGraphMod k i).M} (hy : y ∈ (psGraphMod k i).grading p)
    {u : (E (puncturedSquareFD k).toDGA).A}
    (hu : u ∈ (E (puncturedSquareFD k).toDGA).grading d) :
    xyToThetaEnv k i y (u * pt (puncturedSquareFD k).toDGA c 1) =
      (((d * r + r).negOnePow : ℤ)) •
        xyToThetaEnv k i (let _ := (psGraphMod k i).rmodule; op c • y) u := by
  let C := (puncturedSquareFD k).toDGA
  let Y := psGraphMod k i
  let _ := Y.rmodule
  change u ∈ DifferentialGradedAlgebra.tensorProductGrading (oppAlgebra C) C d at hu
  refine Submodule.span_induction (p := fun w _ ↦
      xyToThetaEnv k i y (w * pt C c 1) =
        ((d * r + r).negOnePow : ℤ) • xyToThetaEnv k i (op c • y) w)
    ?_ (by simp [zero_mul, map_zero])
    (fun w₁ w₂ _ _ h₁ h₂ ↦ by simp only [add_mul, map_add, smul_add, h₁, h₂])
    (fun s w _ hw ↦ by simp only [smul_mul_assoc, map_smul, smul_comm s, hw]) hu
  rintro _ ⟨q₁, q₂, a', b, ha', hb, hq, rfl⟩
  obtain ⟨a, rfl⟩ := (lo C).surjective a'
  have ha : a ∈ C.grading q₁ := by
    have := ((opposite k C).mem_grading_iff q₁ (lo C a)).mp ha'
    rwa [equiv_lo] at this
  let y' : (psGraphMod k i).M := op c • y
  change xyToThetaEnv k i y (pt C a b * pt C c 1) =
    ((d * r + r).negOnePow : ℤ) • xyToThetaEnv k i y' (pt (puncturedSquareFD k).toDGA a b)
  rw [pt_mul C ha hb hc SetLike.GradedOne.one_mem, Units.smul_def, map_zsmul, mul_one,
    xyToThetaEnv_pt k i y (c * a) b, xyToThetaEnv_pt k i y' a b]
  dsimp only
  rw [modTw_of_mem Y 1 hy, modTw_of_mem Y 1 (Y.smul_mem p r y c hy hc),
    one_mul, one_mul, smul_comm (op (c * a)) (p.negOnePow : ℤ),
    smul_comm (op a) ((p + r).negOnePow : ℤ), map_zsmul, map_zsmul, MulOpposite.op_mul, mul_smul,
    smul_assoc, smul_assoc, smul_smul, smul_smul, smul_smul]
  congr 1
  simp only [← Units.val_mul, ← Int.negOnePow_add]
  exact negOnePow_val_eq_of_even_sub ⟨-r, by rw [← hq]; ring⟩

lemma xyToThetaEnv_mem (i : ℕ) {p q : ℤ} {y : (psGraphMod k i).M}
    (hy : y ∈ (psGraphMod k i).grading p)
    {u : (E (puncturedSquareFD k).toDGA).A}
    (hu : u ∈ (E (puncturedSquareFD k).toDGA).grading (q - (-3))) :
    xyToThetaEnv k i y u ∈ (psThetaVProj55 k).grading (p + q + 3) := by
  let C := (puncturedSquareFD k).toDGA
  let Y := psGraphMod k i
  let _ := Y.rmodule
  change u ∈ DifferentialGradedAlgebra.tensorProductGrading (oppAlgebra C) C (q - (-3)) at hu
  refine Submodule.span_induction (p := fun w _ ↦
      xyToThetaEnv k i y w ∈ (psThetaVProj55 k).grading (p + q + 3))
    ?_ (by simp [map_zero])
    (fun w₁ w₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun s w _ hw ↦ by rw [map_smul]; exact Submodule.smul_mem _ s hw) hu
  rintro _ ⟨q₁, q₂, a', b, ha', hb, hq, rfl⟩
  obtain ⟨a, rfl⟩ := (lo C).surjective a'
  have ha : a ∈ C.grading q₁ := by
    have := ((opposite k C).mem_grading_iff q₁ (lo C a)).mp ha'
    rwa [equiv_lo] at this
  change xyToThetaEnv k i y (pt C a b) ∈ _
  rw [xyToThetaEnv_pt]; dsimp only
  rw [modTw_of_mem Y 1 hy, one_mul, smul_comm (op a), map_zsmul]
  by_cases h0 : p + q₁ = 0
  · refine Submodule.smul_mem _ _ ?_
    have hg55 : psThetaVProj55Gen k ∈ (psThetaVProj55 k).grading 0 :=
      ⟨(puncturedSquareFD k).idem_deg0 _, zero_mem _⟩
    have hm := (psThetaVProj55 k).smul_mem 0 q₂ (psThetaVProj55Gen k)
      ((psThetaIncl k).toAlgebraHom b) hg55 ((psThetaIncl k).map_grading q₂ b hb)
    convert hm using 2; omega
  · rw [psCoeff44_eq_zero_of_ne_zero k i h0 (Y.smul_mem p q₁ y a hy ha), smul_zero, zero_smul]
    exact zero_mem _

lemma xyToThetaEnv_d (i : ℕ) {p : ℤ} {y : (psGraphMod k i).M}
    (hy : y ∈ (psGraphMod k i).grading p) (u : (E (puncturedSquareFD k).toDGA).A) :
    (3 : ℤ).negOnePow • (psThetaVProj55 k).d (xyToThetaEnv k i y u) =
      (p.negOnePow : ℤ) • xyToThetaEnv k i y (-((E (puncturedSquareFD k).toDGA).d u)) := by
  let C := (puncturedSquareFD k).toDGA
  let Y := psGraphMod k i
  let P := psThetaVProj55 k
  let _ := Y.rmodule; let _ := P.rmodule
  have hg55 : psThetaVProj55Gen k ∈ P.grading 0 := ⟨(puncturedSquareFD k).idem_deg0 _, zero_mem _⟩
  have hdg55 : P.d (psThetaVProj55Gen k) = 0 := Subtype.ext (by
    change PSTheta.diff k ⟨(puncturedSquareFD k).idem _, 0⟩ = 0
    have h := ((psThetaIncl k).map_d ((puncturedSquareFD k).idem
      (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64))).symm
    rw [(puncturedSquareFD k).idem_d, map_zero] at h; exact h)
  induction u using induction_pt C with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, neg_add, smul_add, h₁, h₂]
  | hpt q₁ q₂ a b ha hb =>
    rw [pt_d C ha b, neg_add, map_add, map_neg, map_neg, map_zsmul, xyToThetaEnv_pt,
      xyToThetaEnv_pt, xyToThetaEnv_pt]
    dsimp only
    rw [modTw_of_mem Y 1 hy, one_mul, smul_comm (op a), smul_comm (op (C.d a)), map_zsmul, map_zsmul]
    have hda : op (C.d a) • y = 0 := by
      have hleib := Y.leibniz p q₁ y a hy ha
      rw [psGraphMod_d_eq_zero, psGraphMod_d_eq_zero, smul_zero, zero_add] at hleib
      have h2 := congrArg (fun w : Y.M ↦ p.negOnePow • w) hleib.symm
      rw [← Units.smul_def, smul_smul, Int.units_mul_self, one_smul, smul_zero] at h2; exact h2
    rw [hda, map_zero, smul_zero, zero_smul, neg_zero, zero_add, map_smul,
      P.leibniz 0 q₂ (psThetaVProj55Gen k) ((psThetaIncl k).toAlgebraHom b) hg55
        ((psThetaIncl k).map_grading q₂ b hb),
      hdg55, smul_zero, zero_add, Int.negOnePow_zero, Units.val_one, one_smul, ← (psThetaIncl k).map_d b]
    by_cases h0 : p + q₁ = 0
    · rw [smul_comm (3 : ℤ).negOnePow, show (3 : ℤ).negOnePow = -1 by decide, Units.neg_smul,
        one_smul, smul_neg, smul_neg, smul_smul]
      have hs : (((p.negOnePow : ℤ) * (q₁.negOnePow : ℤ)) : ℤ) = 1 := by
        rw [← Units.val_mul, ← Int.negOnePow_add, h0, Int.negOnePow_zero]; rfl
      rw [hs, one_smul]
    · rw [psCoeff44_eq_zero_of_ne_zero k i h0 (Y.smul_mem p q₁ y a hy ha)]
      simp only [smul_zero, zero_smul, neg_zero]

/-- Balanced bilinear map `Y_i × P_{(4,4),(5,5)}[3] → (e_{(5,5)} C⟨θ⟩[3])|_C`. -/
def crossingXYToThetaBil (i : ℕ) :
    BalancedBilinearMap (psGraphMod k i)
      (bimOf (TwistCol.module (crossingXYData k)))
      (restrictScalars (psThetaIncl k) (DifferentialGradedModule.shift (psThetaVProj55 k) 3)) where
  toLinearMap :=
    { toFun := fun y ↦ (xyToThetaEnv k i y).comp (TwistCol.coord (crossingXYData k) .unit)
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun z ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
      map_smul' := fun r y ↦ LinearMap.ext fun z ↦ by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply] }
  map_right y z c := by
    let C := (puncturedSquareFD k).toDGA
    let P := psThetaVProj55 k
    let _ := P.rmodule; let _ := P.isScalarTower
    change xyToThetaEnv k i y (ent (crossingXYData k)
        (rightMulLin (bimOf (TwistCol.module (crossingXYData k))).rightModule c z) .unit) =
      op ((psThetaIncl k).toAlgebraHom c) • xyToThetaEnv k i y (ent (crossingXYData k) z .unit)
    rw [bimOf_rightMul]
    change xyToThetaEnv k i y (ent (crossingXYData k) z .unit * pt C 1 c) = _
    generalize ent (crossingXYData k) z .unit = u
    induction u using induction_pt C with
    | h0 => simp [zero_mul, map_zero, smul_zero]
    | hadd u₁ u₂ h₁ h₂ => simp only [add_mul, map_add, smul_add, h₁, h₂]
    | hpt _ _ c₁ c₂ _ _ =>
      rw [pt_mul_pt_one, xyToThetaEnv_pt, xyToThetaEnv_pt]; dsimp only
      rw [map_mul, MulOpposite.op_mul, mul_smul, smul_comm]
  balance p q r y z c := by
    let C := (puncturedSquareFD k).toDGA
    let Y := psGraphMod k i
    let KX := TwistCol.module (crossingXYData k)
    let _ := Y.rmodule
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
    change xyToThetaEnv k i (op c.1 • y.1) (ent (crossingXYData k) z.1 .unit) =
      xyToThetaEnv k i y.1 (ent (crossingXYData k) _ .unit)
    have hact : ∀ (u : (bimOf KX).rightModule.M),
        u = leftActionTotal C C (bimOf KX).rightModule (bimOf KX).leftAction.val c.1 z.1 →
        xyToThetaEnv k i (op c.1 • y.1) (ent (crossingXYData k) z.1 .unit) =
          xyToThetaEnv k i y.1 (ent (crossingXYData k) u .unit) := by
      rintro _ rfl
      rw [bimOf_leftAction KX c z.2]
      change _ = xyToThetaEnv k i y.1 ((r * q).negOnePow • (ent (crossingXYData k) z.1 .unit * pt C c.1 1))
      rw [Units.smul_def, map_zsmul]
      have hzu : ent (crossingXYData k) z.1 .unit ∈ (E C).grading (q - (-3)) := z.2 .unit
      rw [xyToThetaEnv_left k i c.2 y.2 hzu, smul_smul]
      have hs : (((r * q).negOnePow : ℤ) * (((q - -3) * r + r).negOnePow : ℤ)) = 1 := by
        rw [← Units.val_mul, ← Int.negOnePow_add,
          Int.negOnePow_even _ ⟨r * q + 2 * r, by ring⟩]; rfl
      rw [hs, one_smul]
    refine hact _ ?_
    rw [leftActionTotal_apply C C (bimOf KX).rightModule (bimOf KX).leftAction.val r c,
      totalizeCochain_apply_of_eq C (bimOf KX).rightModule r q (q + r) rfl
        ((bimOf KX).leftAction.val.action r c) z]
    rfl
  map_grading p q y z := xyToThetaEnv_mem k i y.2 (z.2 .unit)
  map_d p y z := by
    let C := (puncturedSquareFD k).toDGA
    let KX := TwistCol.module (crossingXYData k)
    have hzd : ent (crossingXYData k) (KX.d z) .unit = -((E C).d (ent (crossingXYData k) z .unit)) := by
      rw [ent_d, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
      change (0 : (E C).A) * _ + ((-3 : ℤ).negOnePow : ℤ) • _ = _
      rw [zero_mul, zero_add, show ((-3 : ℤ).negOnePow : ℤ) = -1 by decide, neg_one_smul]
    change (3 : ℤ).negOnePow • (psThetaVProj55 k).d (xyToThetaEnv k i y.1 (ent (crossingXYData k) z .unit)) =
      xyToThetaEnv k i ((psGraphMod k i).d y.1) (ent (crossingXYData k) z .unit) +
        (p.negOnePow : ℤ) • xyToThetaEnv k i y.1 (ent (crossingXYData k) (KX.d z) .unit)
    rw [psGraphMod_d_eq_zero, map_zero, LinearMap.zero_apply, zero_add, hzd]
    exact xyToThetaEnv_d k i y.2 (ent (crossingXYData k) z .unit)

/-- Canonical DG `C`-map `Y_i ⊗_C P_{(4,4),(5,5)}[3] ⟶ (e_{(5,5)} C⟨θ⟩[3])|_C`. -/
def crossingXYToTheta (i : ℕ) :
    tensorObj (bimOf (TwistCol.module (crossingXYData k))) (psGraphMod k i) ⟶
      restrictScalars (psThetaIncl k) (DifferentialGradedModule.shift (psThetaVProj55 k) 3) :=
  Classical.choose ((tensorDGFunctor (bimOf (TwistCol.module (crossingXYData k)))).universal
    (psGraphMod k i) _ (crossingXYToThetaBil k i))

lemma crossingXYToTheta_pure (i : ℕ) (y : (psGraphMod k i).M)
    (z : (bimOf (TwistCol.module (crossingXYData k))).rightModule.M) :
    (crossingXYToTheta k i).toFun
        ((tensorPure (bimOf (TwistCol.module (crossingXYData k))) (psGraphMod k i)).toLinearMap y z) =
      xyToThetaEnv k i y (ent (crossingXYData k) z .unit) :=
  (Classical.choose_spec ((tensorDGFunctor _).universal _ _ (crossingXYToThetaBil k i))).1 y z

/-- Exact factorization `crossingTriIncl ≫ extToThetaMap = (id ⊗ crossingKProj) ≫ crossingXYToTheta ≫ psThetaTriangleIncl`. -/
lemma crossingTriIncl_extToTheta_factor (i : ℕ) (y : (psGraphMod k i).M)
    (m : (crossingKBim k).rightModule.M) :
    (extToThetaMap k (psGraphMod k i)).toFun
        ((crossingTriIncl k i).toFun
          ((tensorPure (crossingKBim k) (psGraphMod k i)).toLinearMap y m)) =
      (psThetaTriangleIncl k i).toFun
        ((crossingXYToTheta k i).toFun
          ((tensorHomOfBimoduleHom (bimHom (TwistCol.map (crossingKProj k))) (psGraphMod k i)).toFun
            ((tensorPure (crossingKBim k) (psGraphMod k i)).toLinearMap y m))) := by
  let C := (puncturedSquareFD k).toDGA
  let T := PSTheta.toDGA k
  let Y := psGraphMod k i
  let NT := Bimodule.regular (psThetaIncl k)
  let _ := Y.rmodule; let := Y.decomposition
  rw [crossingTriIncl_pure, extToThetaMap_pure, tensorHomOfBimoduleHom_pure, crossingXYToTheta_pure]
  have hproj : ent (crossingXYData k)
      ((bimHom (TwistCol.map (crossingKProj k))).rightHom.toFun m) .unit =
      ent (crossingKData k) m .xy := by
    have hspec := (tensorFunctorFullyFaithful C C).map_preimage
      ((toTensorModuleOfTensorModuleIso _ _ _).hom ≫ TwistCol.map (crossingKProj k) ≫
        (toTensorModuleOfTensorModuleIso _ _ _).inv)
    have hbim : (bimHom (TwistCol.map (crossingKProj k))).rightHom.toFun m =
        (TwistCol.map (crossingKProj k)).toFun m :=
      LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun hspec) m
    rw [hbim]
    change ent (crossingXYData k) (mapLin (crossingKProj k) m) .unit = _
    rw [ent_mapLin, Finset.sum_eq_single .xy]
    · simp only [crossingKProj, ↓reduceIte]
      rw [show (crossingXYData k).f .unit = (crossingKData k).f .xy from (p1SliceEnv_pt_idem k 4 5).symm,
        f_ent]
    · intro l _ hl; simp [crossingKProj, hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hproj]
  change (tensorPure NT Y).toLinearMap y ⟨0, envThetaSandwich k (ent (crossingKData k) m .xy)⟩ =
    (tensorPure NT Y).toLinearMap (psGen44 k i)
      (psThetaArrow k * (xyToThetaEnv k i y (ent (crossingKData k) m .xy)).1)
  generalize ent (crossingKData k) m .xy = u
  induction y using DirectSum.Decomposition.inductionOn Y.grading with
  | zero =>
    simp only [map_zero, LinearMap.zero_apply, ZeroMemClass.coe_zero, mul_zero]
  | add y₁ y₂ h₁ h₂ =>
    rw [map_add (tensorPure NT Y).toLinearMap, LinearMap.add_apply,
      map_add (xyToThetaEnv k i), LinearMap.add_apply, Submodule.coe_add, mul_add, map_add, h₁, h₂]
  | @homogeneous p y =>
  induction u using induction_pt C with
  | h0 =>
    rw [map_zero (envThetaSandwich k), map_zero (xyToThetaEnv k i y.1), ZeroMemClass.coe_zero, mul_zero,
      map_zero]
    exact map_zero ((tensorPure NT Y).toLinearMap y.1)
  | hadd u₁ u₂ h₁ h₂ =>
    rw [map_add, map_add, Submodule.coe_add, mul_add, map_add, ← h₁, ← h₂]
    rw [show (⟨0, envThetaSandwich k u₁ + envThetaSandwich k u₂⟩ : T.A) =
        ⟨0, envThetaSandwich k u₁⟩ + ⟨0, envThetaSandwich k u₂⟩ from
      PSTheta.ext_val (add_zero _).symm rfl, map_add]
  | hpt q₁ q₂ c₁ c₂ hc₁ hc₂ =>
    have hsand : (⟨0, envThetaSandwich k (pt C c₁ c₂)⟩ : T.A) =
        (q₁.negOnePow : ℤ) • ((psThetaIncl k).toAlgebraHom c₁ * psThetaArrow k *
          (psThetaIncl k).toAlgebraHom c₂) := by
      refine PSTheta.ext_val ?_ ?_
      · change (0 : PSAlg k) = (q₁.negOnePow : ℤ) • ((psVal k c₁ * 0) * psVal k c₂)
        rw [mul_zero, zero_mul, smul_zero]
      · rw [envThetaSandwich_pt]
        change (psVal k c₁).d0.1 * p1EtaEta k * (psVal k c₂).d0.1 =
          (q₁.negOnePow : ℤ) •
            (aaKoszul k (psVal k c₁ * 0).d0.1 * (0 : (p1AA k).A) +
              (aaKoszul k (psVal k c₁).d0.1 * p1EtaEta k + (0 : (p1AA k).A) * (0 : PSAlg k).d0.1) *
                (psVal k c₂).d0.1)
        rw [aaKoszul_of_mem k hc₁.1, mul_zero, zero_mul, zero_add, add_zero, smul_mul_assoc,
          smul_mul_assoc, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    rw [hsand, map_zsmul, mul_assoc, ← tensorPure_bal_regular, xyToThetaEnv_pt]
    dsimp only
    rw [modTw_of_mem Y 1 y.2, one_mul, smul_comm (op c₁), map_zsmul]
    have hθ44 : psThetaArrow k = (psThetaIncl k).toAlgebraHom
        ((puncturedSquareFD k).idem (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)) : Fin 64)) *
        psThetaArrow k := by
      refine PSTheta.ext_val (mul_zero _).symm ?_
      change p1EtaEta k = aaKoszul k (psIdem k (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)))).d0.1 *
          p1EtaEta k + (0 : (p1AA k).A) * (0 : PSAlg k).d0.1
      have h4_mem : (psIdem k (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)))).d0.1 ∈ (p1AA k).grading 0 :=
        ((puncturedSquareFD k).idem_deg0 (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)))).1
      rw [aaKoszul_of_mem k h4_mem, Int.negOnePow_zero, Units.val_one,
        one_smul, zero_mul, add_zero]
      have h4 : (psIdem k (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)))).d0.1 =
          aaOf k ((p1PinFD k).idem ((4 : Fin 8) : Fin (p1PinFD k).numVertices) ⊗ₜ[k]
            (p1PinFD k).idem ((4 : Fin 8) : Fin (p1PinFD k).numVertices)) := by
        dsimp only [psIdem]; rw [Equiv.symm_apply_apply]; rfl
      rw [h4, p1EtaEta_idem_left]
    have hθ55 : psThetaArrow k * (psThetaIncl k).toAlgebraHom
        ((puncturedSquareFD k).idem (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64)) =
        psThetaArrow k := by
      refine PSTheta.ext_val (zero_mul _) ?_
      change aaKoszul k (0 : PSAlg k).d0.1 * (0 : (p1AA k).A) +
          p1EtaEta k * (psIdem k (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)))).d0.1 = p1EtaEta k
      rw [mul_zero, zero_add]
      have h5 : (psIdem k (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)))).d0.1 =
          aaOf k ((p1PinFD k).idem ((5 : Fin 8) : Fin (p1PinFD k).numVertices) ⊗ₜ[k]
            (p1PinFD k).idem ((5 : Fin 8) : Fin (p1PinFD k).numVertices)) := by
        dsimp only [psIdem]; rw [Equiv.symm_apply_apply]; rfl
      rw [h5, p1EtaEta_idem_right]
    conv_lhs => rw [hθ44, mul_assoc, ← tensorPure_bal_regular, psIdem44_act]
    rw [show (tensorPure NT Y).toLinearMap (psCoeff44 k i (op c₁ • y.1) • psGen44 k i) _ =
        psCoeff44 k i (op c₁ • y.1) • (tensorPure NT Y).toLinearMap (psGen44 k i) _ from
      congrArg (fun g : T.A →ₗ[k] _ ↦ g _) ((tensorPure NT Y).toLinearMap.map_smul _ _)]
    change (q₁.negOnePow : ℤ) • (psCoeff44 k i (op c₁ • y.1) • _) =
      (tensorPure NT Y).toLinearMap (psGen44 k i)
        (psThetaArrow k * (((p.negOnePow : ℤ) • psCoeff44 k i (op c₁ • y.1)) •
          ((psThetaIncl k).toAlgebraHom
            ((puncturedSquareFD k).idem (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64)) *
            (psThetaIncl k).toAlgebraHom c₂)))
    let y1 : (psGraphMod k i).M := op c₁ • y.1
    let g44 : Y.M := psGen44 k i
    let lin : T.A →ₗ[k] (tensorObj NT Y).M := (tensorPure NT Y).toLinearMap g44
    rw [mul_smul_comm, ← mul_assoc, hθ55]
    change (q₁.negOnePow : ℤ) • (psCoeff44 k i y1 • lin _) =
      lin (((p.negOnePow : ℤ) • psCoeff44 k i y1) • _)
    rw [lin.map_smul, smul_assoc]
    by_cases h0 : p + q₁ = 0
    · have hs : q₁.negOnePow = p.negOnePow :=
        Units.ext (negOnePow_val_eq_of_even_sub ⟨-p, by omega⟩)
      rw [hs]
    · have hc0 : psCoeff44 k i y1 = 0 := psCoeff44_eq_zero_of_ne_zero k i h0 (Y.smul_mem p q₁ y.1 c₁ y.2 hc₁)
      rw [hc0, zero_smul, smul_zero, smul_zero]

lemma toDerivedRestrictIso_naturality {A B : DifferentialGradedAlgebra.{0, 0} k}
    (φ : A.Hom B) {M N : DifferentialGradedModule.{0, 0, 0} B} (f : M ⟶ N) :
    (toD k A).map ((restrictScalarsFunctor φ).map f) ≫ (toDerivedRestrictIso k φ N).hom =
      (toDerivedRestrictIso k φ M).hom ≫ (derivedRestriction φ).map ((toD k B).map f) :=
  toDerivedRestrictIsoR_naturality k φ f

/-- Precomposition along `crossingTriIncl k i` in degree `3` is bijective on `Hom_{D(B)}(-, U_i⟦3⟧)`. -/
theorem crossingTriIncl_precomp_bijective_three (i : ℕ) :
    Function.Bijective (fun g :
        (toD k (crossingFD k).toDGA).obj
          (tensorObj (Bimodule.regular (crossingInclC k)) (psGraphMod k i)) ⟶
        ((toD k (crossingFD k).toDGA).obj (crossingGraphMod k i))⟦(3 : ℤ)⟧ ↦
      (toD k (crossingFD k).toDGA).map (crossingTriIncl k i) ≫ g) := by
  let C := (puncturedSquareFD k).toDGA
  let B := (crossingFD k).toDGA
  let T := PSTheta.toDGA k
  let Y := psGraphMod k i
  let U := crossingGraphMod k i
  let Z := psThetaGraphMod k i
  -- Step 1: Resolve `Y` by a finite vertex-cell `C`-module `qY : P ⟶ Y`.
  obtain ⟨P, qY, hPcell, hqY_qi⟩ := exists_finiteVertexCell_qiso_of_bdd k (puncturedSquareFD k)
    (fun q hq ↦ (puncturedSquareFD_isSupportedIn k).grading_eq_bot q (Or.inr hq)) Y 0 2
    (fun q hq ↦ psGraphMod_grading_eq_bot k i hq)
  have hP := hPcell.leftOrthogonal_acyclic
  let qB := tensorModuleHom C B (Bimodule.regular (crossingInclC k)) qY
  let qT := tensorModuleHom C T (Bimodule.regular (psThetaIncl k)) qY
  have : IsIso ((toD k B).map qB) :=
    (isIso_q_map_toHomotopyCategory_map_iff B qB).mpr
      (tensorPreservesQuasiIso_crossingInclC k qY hqY_qi)
  have : IsIso ((toD k T).map qT) :=
    (isIso_q_map_toHomotopyCategory_map_iff T qT).mpr
      (tensorPreservesQuasiIso_psThetaIncl k qY hqY_qi)
  let eqB := asIso ((toD k B).map qB)
  let eqT := asIso ((toD k T).map qT)
  -- Step 2: Build strict-shift target isos and adjunction bijections.
  let shB := ((toD k B).commShiftIso 3).app U
  let shT := toDerivedShiftIso k Z 3
  let adjB := regularDerivedHomEquiv k (crossingInclC k) hP (DifferentialGradedModule.shift U 3)
  let adjT := regularDerivedHomEquiv k (psThetaIncl k) hP (DifferentialGradedModule.shift Z 3)
  let adjK := regularDerivedHomEquiv k (crossingInclC k) (crossingKTensor_leftOrthogonal k i)
    (DifferentialGradedModule.shift U 3)
  let eExtK := (toD k B).mapIso (crossingInflateKExtIso k i)
  -- Map `α : Hom_{D(C)}(P, Y[3]) ≃ Hom_{D(T)}(Y ⊗ T, Z[3])`
  let α : ((toD k C).obj P ⟶ (toD k C).obj (DifferentialGradedModule.shift Y 3)) ≃
      ((toD k T).obj (tensorObj (Bimodule.regular (psThetaIncl k)) Y) ⟶
        (toD k T).obj (DifferentialGradedModule.shift Z 3)) :=
    (Iso.homCongr (Iso.refl _) (Iso.refl _)).trans
      (adjT.trans (Iso.homCongr eqT (Iso.refl _)))
  -- Map `β : Hom_{D(C)}(P, Y[3]) ≃ Hom_{D(B)}(Y ⊗ B, U⟦3⟧)`
  let β : ((toD k C).obj P ⟶ (toD k C).obj (DifferentialGradedModule.shift Y 3)) ≃
      ((toD k B).obj (tensorObj (Bimodule.regular (crossingInclC k)) Y) ⟶
        ((toD k B).obj U)⟦(3 : ℤ)⟧) :=
    (Iso.homCongr (Iso.refl _) (Iso.refl _)).trans
      (adjB.trans (Iso.homCongr eqB shB))
  -- Map `γ : Hom_{D(B)}(inflateK, U⟦3⟧) ≃ Hom_{D(C)}(Y ⊗ K, Y[3])`
  let γ : ((toD k B).obj (crossingInflateK k i) ⟶ ((toD k B).obj U)⟦(3 : ℤ)⟧) ≃
      ((toD k C).obj (tensorObj (crossingKBim k) Y) ⟶
        (toD k C).obj (DifferentialGradedModule.shift Y 3)) :=
    (Iso.homCongr eExtK.symm shB.symm).trans
      (adjK.symm.trans (Iso.homCongr (Iso.refl _) (Iso.refl _)))
  -- It suffices to show `γ ∘ (crossingTriIncl*) ∘ β` is bijective!
  suffices htot : Function.Bijective
      (fun u ↦ γ ((toD k B).map (crossingTriIncl k i) ≫ β u)) by
    exact (Function.Bijective.of_comp_iff' γ.bijective _).mp
      ((Function.Bijective.of_comp_iff _ β.bijective).mp htot)
  -- Factor through `Hom_{D(T)}(e55 T[3], Z[3])` → `Hom_{D(C)}(Y ⊗ P_xy, Y[3])` → `Hom_{D(C)}(Y ⊗ K, Y[3])`.
  -- Step 3a: `psThetaTriangleIncl*` is bijective by `psOmegaRes_bijective`.
  have h1_bij : Function.Bijective (fun gT :
      (toD k T).obj (tensorObj (Bimodule.regular (psThetaIncl k)) Y) ⟶
        (toD k T).obj (DifferentialGradedModule.shift Z 3) ↦
      (toD k T).map (psThetaTriangleIncl k i) ≫ gT) := by
    let eBC := derivedBaseChangeHomEquiv k (psThetaIncl k) (tensorPreservesQuasiIso_psThetaIncl k) Y Z 3
    let eSh := Iso.homCongr
      (Iso.refl ((PuncturedSquare.toD k T).obj (tensorObj (Bimodule.regular (psThetaIncl k)) Y))) shT
    let eEv := psThetaVProj55EvalEquiv k i
    have hcomp : ∀ u, eEv ((toD k T).map (psThetaTriangleIncl k i) ≫ eSh.symm (eBC u)) =
        psOmegaRes k i i u := by
      intro u
      change eEv ((toD k T).map (psThetaTriangleIncl k i) ≫
          ((Iso.refl _).hom ≫ eBC u ≫ shT.inv)) =
        eEv ((toD k T).map (psThetaTriangleIncl k i) ≫ eBC u ≫ shT.inv)
      rw [Iso.refl_hom, Category.id_comp]
    have hbij0 : Function.Bijective (fun u ↦
        (toD k T).map (psThetaTriangleIncl k i) ≫ eSh.symm (eBC u)) :=
      (Function.Bijective.of_comp_iff' eEv.bijective _).mp (by
        change Function.Bijective (fun u ↦ eEv ((toD k T).map (psThetaTriangleIncl k i) ≫ eSh.symm (eBC u)))
        rw [show (fun u ↦ eEv ((toD k T).map (psThetaTriangleIncl k i) ≫ eSh.symm (eBC u))) =
            psOmegaRes k i i from funext hcomp]
        exact psOmegaRes_bijective k i)
    exact (Function.Bijective.of_comp_iff _ (eBC.toEquiv.trans eSh.symm).bijective).mp hbij0
  -- Step 3b: `crossingXYToTheta*` is bijective (both sides are `k`, matching generators!).
  let eP55 := (psThetaVProj55EvalEquiv k i).toEquiv
  let eXY := derivedHomEquivOfSingleIso (crossingXYTensor_leftOrthogonal k i)
    (crossingXYHomIsoSingle k i i)
  let eResT := derivedRestriction (psThetaIncl k)
  let step2 : ((toD k T).obj (DifferentialGradedModule.shift (psThetaVProj55 k) 3) ⟶
        (toD k T).obj (DifferentialGradedModule.shift Z 3)) →
      ((toD k C).obj (tensorObj (bimOf (TwistCol.module (crossingXYData k))) Y) ⟶
        (toD k C).obj (DifferentialGradedModule.shift Y 3)) :=
    fun h ↦ (toD k C).map (crossingXYToTheta k i) ≫
      (toDerivedRestrictIso k (psThetaIncl k) _).hom ≫
      eResT.map h ≫ (toDerivedRestrictIso k (psThetaIncl k) _).inv
  have h2_bij : Function.Bijective step2 := by
    suffices hlin : ∀ c : k, eXY (step2 (eP55.symm c)) = c by
      refine (Function.Bijective.of_comp_iff' eXY.bijective _).mp
        ((Function.Bijective.of_comp_iff _ eP55.symm.bijective).mp ?_)
      change Function.Bijective (fun c ↦ eXY (step2 (eP55.symm c)))
      rw [show (fun c ↦ eXY (step2 (eP55.symm c))) = id from funext hlin]
      exact Function.bijective_id
    intro c
    -- Write `eP55.symm c = (toD k T).map φ` with `φ (psThetaVProj55Gen k) = c • psGen55 k i`.
    obtain ⟨φ, hφ⟩ := exists_map_eq (leftOrthogonal_acyclic_shift_psThetaVProj55 k) (eP55.symm c)
    have hφ_gen : psCoeff55 k i (φ.toFun (psThetaVProj55Gen k)) = c := by
      -- By definition of `psThetaVProj55EvalEquiv`, `eP55.symm c` maps `z ↦ op z.1 • (c • psGen55 k i)`.
      let mkC : DifferentialGradedModule.shift (psThetaVProj55 k) 3 ⟶
          DifferentialGradedModule.shift Z 3 :=
        { toFun :=
            { toFun := fun z ↦ let _ := Z.rmodule; let v : Z.M := c • psGen55 k i; op z.1 • v
              map_add' := fun z₁ z₂ ↦ by
                let _ := Z.rmodule; let v : Z.M := c • psGen55 k i
                change op (z₁.1 + z₂.1) • v = op z₁.1 • v + op z₂.1 • v
                rw [MulOpposite.op_add, add_smul]
              map_smul' := fun r z ↦ by
                let _ := Z.rmodule; let _ := Z.isScalarTower; let v : Z.M := c • psGen55 k i
                change op (r • z.1) • v = r • (op z.1 • v)
                rw [MulOpposite.op_smul, smul_assoc] }
          map_smul := fun z t ↦ by
            let _ := Z.rmodule; let v : Z.M := c • psGen55 k i
            change op (z.1 * t) • v = op t • (op z.1 • v); rw [MulOpposite.op_mul, mul_smul]
          map_grading := fun n z hz ↦ by
            have hm := Z.smul_mem 0 (n + 3) (c • psGen55 k i) z.1
              (Submodule.smul_mem _ c (psGen55_mem k i)) hz
            rwa [zero_add] at hm
          map_d := LinearMap.ext fun z ↦ by
            let _ := Z.rmodule; let v : Z.M := c • psGen55 k i
            change op ((3 : ℤ).negOnePow • T.d z.1) • v = (3 : ℤ).negOnePow • Z.d (op z.1 • v)
            have hdv : Z.d v = 0 := by
              change Y.d (c • psGen55 k i) = 0
              rw [map_smul, psGraphMod_d_eq_zero, smul_zero]
            have hleib := dgMod_leibniz_all Z ⟨v, Submodule.smul_mem _ c (psGen55_mem k i)⟩ z.1
            dsimp only at hleib
            rw [hdv, smul_zero, zero_add, Int.negOnePow_zero, Units.val_one, one_smul] at hleib
            rw [hleib, show (3 : ℤ).negOnePow = -1 by decide, Units.neg_smul, one_smul,
              MulOpposite.op_neg, neg_smul, Units.neg_smul, one_smul] }
      have hmk : eP55.symm c = (toD k T).map mkC := rfl
      rw [hmk] at hφ
      obtain ⟨H⟩ := homotopic_of_map_eq (leftOrthogonal_acyclic_shift_psThetaVProj55 k) hφ
      have hH := H.homotopy_eq (psThetaVProj55Gen k)
      have hgen_mem : psThetaVProj55Gen k ∈ (DifferentialGradedModule.shift (psThetaVProj55 k) 3).grading (-3) :=
        ⟨(puncturedSquareFD k).idem_deg0 _, zero_mem _⟩
      have hH_mem := H.map_grading (-3) (psThetaVProj55Gen k) hgen_mem
      have hbot : (DifferentialGradedModule.shift Z 3).grading (-3 - 1) = ⊥ :=
        psGraphMod_grading_eq_bot k i (by omega)
      rw [hbot, Submodule.mem_bot] at hH_mem
      have hdgen : (DifferentialGradedModule.shift (psThetaVProj55 k) 3).d (psThetaVProj55Gen k) = 0 := by
        apply Subtype.ext
        change (3 : ℤ).negOnePow • T.d (psThetaVProj55Gen k).1 = 0
        have h : T.d (psThetaVProj55Gen k).1 = 0 := by
          have h0 := ((psThetaIncl k).map_d ((puncturedSquareFD k).idem
            (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64))).symm
          rw [(puncturedSquareFD k).idem_d, map_zero] at h0; exact h0
        rw [h, smul_zero]
      rw [hdgen, hH_mem, map_zero, map_zero, add_zero, sub_eq_zero] at hH
      have hmk_val : mkC.toFun (psThetaVProj55Gen k) = c • psGen55 k i := by
        let _ := Z.rmodule; let v : Z.M := c • psGen55 k i
        change op ((psThetaIncl k).toAlgebraHom _) • v = v
        rw [show op ((psThetaIncl k).toAlgebraHom _) • v = psCoeff55 k i v • psGen55 k i from
            psIdem55_act k i v,
          show psCoeff55 k i v = c * psCoeff55 k i (psGen55 k i) from (psCoeff55 k i).map_smul c _,
          psCoeff55_gen55, mul_one]
      rw [hH, hmk_val, map_smul, psCoeff55_gen55, smul_eq_mul, mul_one]
    have hstep_eq : step2 (eP55.symm c) =
        (toD k C).map (crossingXYToTheta k i ≫ (restrictScalarsFunctor (psThetaIncl k)).map φ) := by
      rw [← hφ]
      dsimp only [step2]
      have hnat : (toDerivedRestrictIso k (psThetaIncl k) _).hom ≫
            eResT.map ((toD k T).map φ) ≫ (toDerivedRestrictIso k (psThetaIncl k) _).inv =
          (toD k C).map ((restrictScalarsFunctor (psThetaIncl k)).map φ) := by
        rw [← Category.assoc, ← toDerivedRestrictIso_naturality k (psThetaIncl k) φ,
          Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [hnat, ← (toD k C).map_comp]
    rw [hstep_eq, derivedHomEquivOfSingleIso_map]
    change graphCoord k i 5 rfl (tensorCoordProj k i 5 rfl
      ((((twistPairHomIso (crossingXYData k) Y Y).e 3
          (homToCocycle (crossingXYToTheta k i ≫ (restrictScalarsFunctor (psThetaIncl k)).map φ))).1
        .unit).1 (graphUnit k i 4 rfl ⊗ₜ[k] graphUnit k i 4 rfl))) = c
    have h44_mem : (graphUnit k i 4 rfl ⊗ₜ[k] graphUnit k i 4 rfl : Y.M) ∈ Y.grading 0 := by
      have h := dgExtTmul_mem (graphModPin k i) (graphModPin k i)
        (graphUnit_mem k i 4 rfl) (graphUnit_mem k i 4 rfl)
      rwa [add_zero] at h
    let φXY : HomogeneousMap C
        (tensorObj (bimOf (TwistCol.module (crossingXYData k))) Y) Y 3 :=
      homToCocycle (crossingXYToTheta k i ≫ (restrictScalarsFunctor (psThetaIncl k)).map φ)
    change graphCoord k i 5 rfl (tensorCoordProj k i 5 rfl
      ((((twistPairHomIso (crossingXYData k) Y Y).e 3 φXY).1 PUnit.unit).1
        (graphUnit k i 4 rfl ⊗ₜ[k] graphUnit k i 4 rfl))) = c
    rw [twistPairHomIso_apply (crossingXYData k) Y Y 3 φXY PUnit.unit 0 _ h44_mem,
      mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
    have hgu4 : graphUnit k i 4 rfl = graphGen4 k i := by
      funext v; by_cases hv : v = 4
      · subst hv; ext j <;> simp [graphUnit, graphGen4, rawBasis0, Fin.eq_zero]
      · simp [graphUnit, graphGen4, rawBasis0, hv]
    have hstep_val : φXY.1
        (((bimOf (TwistCol.module (crossingXYData k))).tensorDGFunctor.pure Y).toLinearMap
          (graphUnit k i 4 rfl ⊗ₜ[k] graphUnit k i 4 rfl)
          (gen (crossingXYData k) PUnit.unit)) =
        φ.toFun ((crossingXYToTheta k i).toFun
          ((tensorPure (bimOf (TwistCol.module (crossingXYData k))) (psGraphMod k i)).toLinearMap
            (psGen44 k i) (gen (crossingXYData k) PUnit.unit))) := by
      rw [hgu4]; rfl
    rw [hstep_val, crossingXYToTheta_pure, ent_gen, Pi.single_eq_same,
      show (crossingXYData k).f .unit = pt C
        ((puncturedSquareFD k).idem (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)) : Fin 64))
        ((puncturedSquareFD k).idem (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64)) from rfl,
      xyToThetaEnv_pt]
    dsimp only
    rw [modTw_of_mem Y 1 (psGen44_mem k i), mul_zero, Int.negOnePow_zero, Units.val_one, one_smul,
      psIdem44_act, psCoeff44_gen44, one_smul, psCoeff44_gen44, one_smul,
      show (let _ := (psThetaVProj55 k).rmodule;
        op ((psThetaIncl k).toAlgebraHom
          ((puncturedSquareFD k).idem (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64))) •
          psThetaVProj55Gen k) = psThetaVProj55Gen k from Subtype.ext (psThetaIdem55_idem k)]
    have hcoeff55 : ∀ v : (psGraphMod k i).M,
        graphCoord k i 5 rfl (tensorCoordProj k i 5 rfl v) = psCoeff55 k i v := by
      intro v
      induction v using TensorProduct.inductionOn with
      | tmul v₁ v₂ =>
        change graphCoord k i 5 rfl (graphCoord k i 5 rfl v₂ • v₁) =
          graphCoeff5 k i v₁ * graphCoeff5 k i v₂
        rw [map_smul, smul_eq_mul, mul_comm]; rfl
      | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    exact (hcoeff55 _).trans hφ_gen
  -- Step 3c: `crossingKProj*` is bijective by `crossingKProjHomMap_isQuasiIsoAt_three`.
  have h3_bij := precomp_derivedHom_bijective_of_isQuasiIsoAt
    (crossingKTensor_leftOrthogonal k i) (crossingXYTensor_leftOrthogonal k i)
    (W := Y) (tensorHomOfBimoduleHom (bimHom (TwistCol.map (crossingKProj k))) Y)
    (crossingKProjHomMap_isQuasiIsoAt_three k i)
  -- Step 3d: Identify `γ (crossingTriIncl ≫ β u)` with `step3 (step2 (step1 (α u)))`.
  have hfac : ∀ u, γ ((toD k B).map (crossingTriIncl k i) ≫ β u) =
      (toD k C).map (tensorHomOfBimoduleHom (bimHom (TwistCol.map (crossingKProj k))) Y) ≫
        step2 ((toD k T).map (psThetaTriangleIncl k i) ≫ α u) := by
    intro u
    obtain ⟨f, rfl⟩ := exists_map_eq hP u
    have hα : eqT.hom ≫ α ((toD k C).map f) = (toD k T).map (regularLift (psThetaIncl k) f) := by
      dsimp only [α, Equiv.trans_apply]
      rw [Iso.homCongr_apply, Iso.homCongr_apply]
      simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id, Iso.hom_inv_id_assoc]
      exact regularDerivedHomEquiv_map k (psThetaIncl k) hP (DifferentialGradedModule.shift Z 3) f
    have hβ : eqB.hom ≫ β ((toD k C).map f) ≫ shB.inv = (toD k B).map (regularLift (crossingInclC k) f) := by
      dsimp only [β, Equiv.trans_apply]
      rw [Iso.homCongr_apply, Iso.homCongr_apply]
      simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id, Iso.hom_inv_id_assoc,
        Category.assoc, Iso.hom_inv_id]
      exact regularDerivedHomEquiv_map k (crossingInclC k) hP (DifferentialGradedModule.shift U 3) f
    -- Show `β u ≫ shB.inv = (toD k B).map (extToThetaMap k Y) ≫ (restrict (α u))`.
    have hnat_q : qB ≫ extToThetaMap k Y =
        extToThetaMap k P ≫ (restrictScalarsFunctor (crossingProjTheta k)).map qT := by
      apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro z
      refine tensorObj_induction (Bimodule.regular (crossingInclC k)) P
        (P := fun w ↦ (extToThetaMap k Y).toFun (qB.toFun w) =
          qT.toFun ((extToThetaMap k P).toFun w))
        (by rw [map_zero, map_zero, map_zero, map_zero])
        (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, map_add, map_add, h₁, h₂])
        (fun _ _ hw ↦ by rw [map_smul, map_smul, map_smul, map_smul, hw]) (fun x b ↦ ?_) z
      let b' : B.A := b
      change (extToThetaMap k Y).toFun (qB.toFun ((tensorPure _ P).toLinearMap x b')) =
        qT.toFun ((extToThetaMap k P).toFun ((tensorPure _ P).toLinearMap x b'))
      rw [tensorModuleHom_pure, extToThetaMap_pure, extToThetaMap_pure, tensorModuleHom_pure]
    have hnat_f : regularLift (crossingInclC k) (N := DifferentialGradedModule.shift U 3) f =
        extToThetaMap k P ≫
          (restrictScalarsFunctor (crossingProjTheta k)).map
            (regularLift (psThetaIncl k) (N := DifferentialGradedModule.shift Z 3) f) := by
      apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro z
      refine tensorObj_induction (Bimodule.regular (crossingInclC k)) P
        (P := fun w ↦ (regularLift (crossingInclC k) (N := DifferentialGradedModule.shift U 3) f).toFun w =
          (regularLift (psThetaIncl k) (N := DifferentialGradedModule.shift Z 3) f).toFun
            ((extToThetaMap k P).toFun w))
        (by rw [map_zero, map_zero, map_zero])
        (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, map_add, h₁, h₂])
        (fun _ _ hw ↦ by rw [map_smul, map_smul, map_smul, hw]) (fun x b ↦ ?_) z
      let b' : B.A := b
      rw [extToThetaMap_pure, regularLift_pure (crossingInclC k) (N := DifferentialGradedModule.shift U 3),
        regularLift_pure (psThetaIncl k) (N := DifferentialGradedModule.shift Z 3)]
      rfl
    let rQ := derivedRestriction (crossingProjTheta k)
    let rC := derivedRestriction (crossingInclC k)
    let isoR (X : DifferentialGradedModule.{0, 0, 0} T) :=
      toDerivedRestrictIso k (crossingProjTheta k) X
    have hβ_eq : β ((toD k C).map f) ≫ shB.inv =
        (toD k B).map (extToThetaMap k Y) ≫
          (isoR _).hom ≫ rQ.map (α ((toD k C).map f)) ≫ (isoR _).inv := by
      apply (cancel_epi eqB.hom).mp
      rw [hβ]
      -- Simplify RHS using `hnat_q` and `hα`.
      rw [← Category.assoc, ← Category.assoc,
        show eqB.hom ≫ (toD k B).map (extToThetaMap k Y) = (toD k B).map (qB ≫ extToThetaMap k Y) from
          ((toD k B).map_comp qB _).symm,
        hnat_q, (toD k B).map_comp, Category.assoc, Category.assoc]
      rw [← Category.assoc ((toD k B).map ((restrictScalarsFunctor _).map qT))]
      erw [toDerivedRestrictIso_naturality k (crossingProjTheta k) qT]
      rw [Category.assoc]
      change _ = _ ≫ _ ≫ rQ.map ((toD k T).map qT) ≫ rQ.map (α ((toD k C).map f)) ≫ _
      rw [← Category.assoc (rQ.map _), ← rQ.map_comp]
      have hα' : ((toD k T).map qT) ≫ α ((toD k C).map f) =
          (toD k T).map (regularLift (psThetaIncl k) f) := hα
      rw [hα', ← Category.assoc ((toDerivedRestrictIso k (crossingProjTheta k) _).hom)]
      erw [← toDerivedRestrictIso_naturality k (crossingProjTheta k)
        (regularLift (psThetaIncl k) (N := DifferentialGradedModule.shift Z 3) f)]
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, ← (toD k B).map_comp, ← hnat_f]
    -- Apply `γ` and use `crossingTriIncl_extToTheta_factor`!
    dsimp only [γ, Equiv.trans_apply]
    rw [Iso.homCongr_apply]
    erw [Iso.homCongr_apply]
    simp only [Iso.symm_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id]
    rw [Category.id_comp, Category.assoc ((toD k B).map (crossingTriIncl k i))]
    erw [hβ_eq]
    -- Pull `crossingTriIncl` to `crossingTriIncl ≫ extToThetaMap`.
    rw [← Category.assoc ((toD k B).map (crossingTriIncl k i)) ((toD k B).map (extToThetaMap k Y)),
      ← (toD k B).map_comp]
    -- Relate `adjK.symm` to `rC` and compose `rQ` with `rC` into `eResT`.
    have hcomp_res : ∀ (g : (toD k T).obj (tensorObj (Bimodule.regular (psThetaIncl k)) Y) ⟶
        (toD k T).obj (DifferentialGradedModule.shift Z 3)),
        adjK.symm (eExtK.hom ≫ (toD k B).map (crossingTriIncl k i ≫ extToThetaMap k Y) ≫
            (isoR _).hom ≫ rQ.map g ≫ (isoR _).inv) =
          (toD k C).map (tensorHomOfBimoduleHom (bimHom (TwistCol.map (crossingKProj k))) Y) ≫
            step2 ((toD k T).map (psThetaTriangleIncl k i) ≫ g) := by
      intro g
      -- By `crossingTriIncl_extToTheta_factor`, on the strict DG level:
      have hfac_strict : regularUnit k (crossingInclC k) (tensorObj (crossingKBim k) Y) ≫
            (restrictScalarsFunctor (crossingInclC k)).map
              ((crossingInflateKExtIso k i).hom ≫ crossingTriIncl k i ≫ extToThetaMap k Y) =
          tensorHomOfBimoduleHom (bimHom (TwistCol.map (crossingKProj k))) Y ≫
            crossingXYToTheta k i ≫
            (restrictScalarsFunctor (psThetaIncl k)).map (psThetaTriangleIncl k i) := by
        apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro z
        refine tensorObj_induction (crossingKBim k) Y
          (P := fun w ↦
            (extToThetaMap k Y).toFun ((crossingTriIncl k i).toFun
              ((crossingInflateKExtIso k i).hom.toFun
                ((tensorPure (Bimodule.regular (crossingInclC k)) _).toLinearMap w (1 : B.A)))) =
            (psThetaTriangleIncl k i).toFun ((crossingXYToTheta k i).toFun
              ((tensorHomOfBimoduleHom (bimHom (TwistCol.map (crossingKProj k))) Y).toFun w)))
          (by simp only [map_zero (tensorPure _ _).toLinearMap, LinearMap.zero_apply, map_zero])
          (fun _ _ h₁ h₂ ↦ by simp only [map_add (tensorPure _ _).toLinearMap, LinearMap.add_apply, map_add, h₁, h₂])
          (fun _ _ hw ↦ by simp only [map_smul (tensorPure _ _).toLinearMap, LinearMap.smul_apply, map_smul, hw])
          (fun y m ↦ ?_) z
        have hinv := LinearMap.congr_fun
          (congrArg DifferentialGradedModule.Hom.toFun (crossingInflateKExtIso k i).inv_hom_id)
          ((tensorPure (crossingKBim k) Y).toLinearMap y m)
        change (crossingInflateKExtIso k i).hom.toFun
            ((tensorPure (Bimodule.regular (crossingInclC k)) _).toLinearMap
              ((tensorPure (crossingKBim k) Y).toLinearMap y m) (1 : B.A)) = _ at hinv
        rw [hinv]
        exact crossingTriIncl_extToTheta_factor k i y m
      -- Compute `adjK.symm` via `derivedRestriction` factorization (since `P ⊗ T` represents `g`!).
      obtain ⟨hT, hhT⟩ := exists_map_eq
        (leftOrthogonal_regularTensor k (psThetaIncl k) hP) (eqT.hom ≫ g)
      have hres_nat : ∀ {A₁ B₁ : DifferentialGradedAlgebra.{0, 0} k} (ψ : A₁.Hom B₁)
          {X₁ Y₁ : DifferentialGradedModule.{0, 0, 0} B₁} (s : X₁ ⟶ Y₁),
          (toDerivedRestrictIso k ψ X₁).hom ≫ (derivedRestriction ψ).map ((toD k B₁).map s) =
            (toD k A₁).map ((restrictScalarsFunctor ψ).map s) ≫
              (toDerivedRestrictIso k ψ Y₁).hom :=
        fun {_ _} ψ {_ _} s ↦ (toDerivedRestrictIso_naturality k ψ s).symm
      have hres_inv : ∀ {A₁ B₁ : DifferentialGradedAlgebra.{0, 0} k} (ψ : A₁.Hom B₁)
          {X₁ Y₁ : DifferentialGradedModule.{0, 0, 0} B₁} (s : X₁ ⟶ Y₁)
          [IsIso ((toD k B₁).map s)] [IsIso ((toD k A₁).map ((restrictScalarsFunctor ψ).map s))],
          (toDerivedRestrictIso k ψ Y₁).hom ≫
              (derivedRestriction ψ).map (inv ((toD k B₁).map s)) =
            inv ((toD k A₁).map ((restrictScalarsFunctor ψ).map s)) ≫
              (toDerivedRestrictIso k ψ X₁).hom := by
        intro A₁ B₁ ψ X₁ Y₁ s _ _
        rw [IsIso.eq_inv_comp, ← Category.assoc, ← hres_nat ψ s, Category.assoc,
          ← (derivedRestriction ψ).map_comp, IsIso.hom_inv_id, (derivedRestriction ψ).map_id,
          Category.comp_id]
      have hadj_restrict : ∀ (v : (toD k B).obj (tensorObj (Bimodule.regular (crossingInclC k))
            (tensorObj (crossingKBim k) Y)) ⟶
            (toD k B).obj (DifferentialGradedModule.shift U 3)),
          adjK.symm v = (toD k C).map (regularUnit k (crossingInclC k) _) ≫
            (toDerivedRestrictIso k (crossingInclC k) _).hom ≫
            rC.map v ≫ (toDerivedRestrictIso k (crossingInclC k) _).inv := by
        intro v
        obtain ⟨vg, hv⟩ := exists_map_eq
          (leftOrthogonal_regularTensor k (crossingInclC k) (crossingKTensor_leftOrthogonal k i)) v
        rw [← hv]
        have hs := regularDerivedHomEquiv_symm_map k (crossingInclC k)
          (crossingKTensor_leftOrthogonal k i) (DifferentialGradedModule.shift U 3) vg
        erw [hs]
        rw [(toD k C).map_comp]
        congr 1
        have h := hres_nat (crossingInclC k) vg
        dsimp only [rC] at h ⊢
        rw [← Category.assoc ((toDerivedRestrictIso k (crossingInclC k) _).hom), h, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      have hg_eq : g = eqT.inv ≫ (toD k T).map hT := by rw [hhT, Iso.inv_hom_id_assoc]
      have hqT_qi := tensorPreservesQuasiIso_psThetaIncl k qY hqY_qi
      have : IsIso ((toD k B).map ((restrictScalarsFunctor (crossingProjTheta k)).map qT)) :=
        (isIso_q_map_toHomotopyCategory_map_iff B _).mpr hqT_qi
      have : IsIso ((toD k C).map ((restrictScalarsFunctor (crossingInclC k)).map
          ((restrictScalarsFunctor (crossingProjTheta k)).map qT))) :=
        (isIso_q_map_toHomotopyCategory_map_iff C _).mpr hqT_qi
      have : IsIso ((toD k C).map ((restrictScalarsFunctor (psThetaIncl k)).map qT)) :=
        (isIso_q_map_toHomotopyCategory_map_iff C _).mpr hqT_qi
      have : IsIso ((toD k T).map qT) :=
        (isIso_q_map_toHomotopyCategory_map_iff T qT).mpr hqT_qi
      have hgB : (isoR _).hom ≫ rQ.map g ≫ (isoR _).inv =
          inv ((toD k B).map ((restrictScalarsFunctor (crossingProjTheta k)).map qT)) ≫
            (toD k B).map ((restrictScalarsFunctor (crossingProjTheta k)).map hT) := by
        rw [hg_eq, rQ.map_comp]
        have hi := hres_inv (crossingProjTheta k) qT
        have hn := hres_nat (crossingProjTheta k) hT
        change (toDerivedRestrictIso k (crossingProjTheta k) _).hom ≫
            ((derivedRestriction (crossingProjTheta k)).map (inv ((toD k T).map qT)) ≫
              (derivedRestriction (crossingProjTheta k)).map ((toD k T).map hT)) ≫
            (toDerivedRestrictIso k (crossingProjTheta k) _).inv = _
        rw [← Category.assoc, ← Category.assoc]
        erw [hi]
        rw [Category.assoc, Category.assoc, ← Category.assoc ((toDerivedRestrictIso k (crossingProjTheta k) _).hom)]
        erw [hn]
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have hgC : (toDerivedRestrictIso k (psThetaIncl k) _).hom ≫ eResT.map g ≫
            (toDerivedRestrictIso k (psThetaIncl k) _).inv =
          inv ((toD k C).map ((restrictScalarsFunctor (psThetaIncl k)).map qT)) ≫
            (toD k C).map ((restrictScalarsFunctor (psThetaIncl k)).map hT) := by
        rw [hg_eq, eResT.map_comp]
        have hi := hres_inv (psThetaIncl k) qT
        have hn := hres_nat (psThetaIncl k) hT
        change (toDerivedRestrictIso k (psThetaIncl k) _).hom ≫
            ((derivedRestriction (psThetaIncl k)).map (inv ((toD k T).map qT)) ≫
              (derivedRestriction (psThetaIncl k)).map ((toD k T).map hT)) ≫
            (toDerivedRestrictIso k (psThetaIncl k) _).inv = _
        rw [← Category.assoc, ← Category.assoc]
        erw [hi]
        rw [Category.assoc, Category.assoc, ← Category.assoc ((toDerivedRestrictIso k (psThetaIncl k) _).hom)]
        erw [hn]
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have hLHS_simp : adjK.symm (eExtK.hom ≫
            (toD k B).map (crossingTriIncl k i ≫ extToThetaMap k Y) ≫
            (isoR _).hom ≫ rQ.map g ≫ (isoR _).inv) =
          (toD k C).map (regularUnit k (crossingInclC k) (tensorObj (crossingKBim k) Y) ≫
              (restrictScalarsFunctor (crossingInclC k)).map
                ((crossingInflateKExtIso k i).hom ≫ crossingTriIncl k i ≫ extToThetaMap k Y)) ≫
            inv ((toD k C).map ((restrictScalarsFunctor (crossingInclC k)).map
              ((restrictScalarsFunctor (crossingProjTheta k)).map qT))) ≫
            (toD k C).map ((restrictScalarsFunctor (crossingInclC k)).map
              ((restrictScalarsFunctor (crossingProjTheta k)).map hT)) := by
        rw [hgB, hadj_restrict, show eExtK.hom = (toD k B).map (crossingInflateKExtIso k i).hom from rfl,
          ← Category.assoc ((toD k B).map (crossingInflateKExtIso k i).hom), ← (toD k B).map_comp,
          rC.map_comp, rC.map_comp, (toD k C).map_comp, Category.assoc]
        have h1 := hres_nat (crossingInclC k)
          ((crossingInflateKExtIso k i).hom ≫ crossingTriIncl k i ≫ extToThetaMap k Y)
        have h2 := hres_inv (crossingInclC k) ((restrictScalarsFunctor (crossingProjTheta k)).map qT)
        have h3 := hres_nat (crossingInclC k) ((restrictScalarsFunctor (crossingProjTheta k)).map hT)
        have hmid :
            (toDerivedRestrictIso k (crossingInclC k) _).hom ≫
                (rC.map ((toD k B).map ((crossingInflateKExtIso k i).hom ≫
                    crossingTriIncl k i ≫ extToThetaMap k Y)) ≫
                  rC.map (inv ((toD k B).map ((restrictScalarsFunctor (crossingProjTheta k)).map qT))) ≫
                  rC.map ((toD k B).map ((restrictScalarsFunctor (crossingProjTheta k)).map hT))) ≫
                (toDerivedRestrictIso k (crossingInclC k) _).inv =
              (toD k C).map ((restrictScalarsFunctor (crossingInclC k)).map
                  ((crossingInflateKExtIso k i).hom ≫ crossingTriIncl k i ≫ extToThetaMap k Y)) ≫
                inv ((toD k C).map ((restrictScalarsFunctor (crossingInclC k)).map
                  ((restrictScalarsFunctor (crossingProjTheta k)).map qT))) ≫
                (toD k C).map ((restrictScalarsFunctor (crossingInclC k)).map
                  ((restrictScalarsFunctor (crossingProjTheta k)).map hT)) := by
          calc (toDerivedRestrictIso k (crossingInclC k) _).hom ≫
                (rC.map ((toD k B).map ((crossingInflateKExtIso k i).hom ≫
                    crossingTriIncl k i ≫ extToThetaMap k Y)) ≫
                  rC.map (inv ((toD k B).map ((restrictScalarsFunctor (crossingProjTheta k)).map qT))) ≫
                  rC.map ((toD k B).map ((restrictScalarsFunctor (crossingProjTheta k)).map hT))) ≫
                (toDerivedRestrictIso k (crossingInclC k) _).inv
              = ((toDerivedRestrictIso k (crossingInclC k) _).hom ≫
                  (derivedRestriction (crossingInclC k)).map ((toD k B).map
                    ((crossingInflateKExtIso k i).hom ≫ crossingTriIncl k i ≫ extToThetaMap k Y))) ≫
                (rC.map (inv ((toD k B).map ((restrictScalarsFunctor (crossingProjTheta k)).map qT))) ≫
                  rC.map ((toD k B).map ((restrictScalarsFunctor (crossingProjTheta k)).map hT)) ≫
                  (toDerivedRestrictIso k (crossingInclC k) _).inv) := by simp only [Category.assoc]; rfl
            _ = (toD k C).map ((restrictScalarsFunctor (crossingInclC k)).map
                  ((crossingInflateKExtIso k i).hom ≫ crossingTriIncl k i ≫ extToThetaMap k Y)) ≫
                ((toDerivedRestrictIso k (crossingInclC k) _).hom ≫
                  (derivedRestriction (crossingInclC k)).map
                    (inv ((toD k B).map ((restrictScalarsFunctor (crossingProjTheta k)).map qT)))) ≫
                (rC.map ((toD k B).map ((restrictScalarsFunctor (crossingProjTheta k)).map hT)) ≫
                  (toDerivedRestrictIso k (crossingInclC k) _).inv) := by
                rw [h1]; simp only [Category.assoc]; rfl
            _ = (toD k C).map ((restrictScalarsFunctor (crossingInclC k)).map
                  ((crossingInflateKExtIso k i).hom ≫ crossingTriIncl k i ≫ extToThetaMap k Y)) ≫
                inv ((toD k C).map ((restrictScalarsFunctor (crossingInclC k)).map
                  ((restrictScalarsFunctor (crossingProjTheta k)).map qT))) ≫
                ((toDerivedRestrictIso k (crossingInclC k) _).hom ≫
                  (derivedRestriction (crossingInclC k)).map ((toD k B).map
                    ((restrictScalarsFunctor (crossingProjTheta k)).map hT))) ≫
                (toDerivedRestrictIso k (crossingInclC k) _).inv := by
                erw [h2]; simp only [Category.assoc]; rfl
            _ = _ := by
                rw [h3, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        simp only [Category.assoc] at hmid ⊢
        exact CategoryTheory.whisker_eq
          ((toD k C).map (regularUnit k (crossingInclC k) (tensorObj (crossingKBim k) Y))) hmid
      have hRHS_simp : (toD k C).map (tensorHomOfBimoduleHom (bimHom (TwistCol.map (crossingKProj k))) Y) ≫
            step2 ((toD k T).map (psThetaTriangleIncl k i) ≫ g) =
          (toD k C).map (tensorHomOfBimoduleHom (bimHom (TwistCol.map (crossingKProj k))) Y ≫
              crossingXYToTheta k i ≫
              (restrictScalarsFunctor (psThetaIncl k)).map (psThetaTriangleIncl k i)) ≫
            inv ((toD k C).map ((restrictScalarsFunctor (psThetaIncl k)).map qT)) ≫
            (toD k C).map ((restrictScalarsFunctor (psThetaIncl k)).map hT) := by
        dsimp only [step2]
        rw [eResT.map_comp, (toD k C).map_comp, (toD k C).map_comp, Category.assoc, Category.assoc]
        have h1 := hres_nat (psThetaIncl k) (psThetaTriangleIncl k i)
        have hmid :
            (toDerivedRestrictIso k (psThetaIncl k) _).hom ≫
                (eResT.map ((toD k T).map (psThetaTriangleIncl k i)) ≫ eResT.map g) ≫
                (toDerivedRestrictIso k (psThetaIncl k) _).inv =
              (toD k C).map ((restrictScalarsFunctor (psThetaIncl k)).map (psThetaTriangleIncl k i)) ≫
                inv ((toD k C).map ((restrictScalarsFunctor (psThetaIncl k)).map qT)) ≫
                (toD k C).map ((restrictScalarsFunctor (psThetaIncl k)).map hT) := by
          calc (toDerivedRestrictIso k (psThetaIncl k) _).hom ≫
                (eResT.map ((toD k T).map (psThetaTriangleIncl k i)) ≫ eResT.map g) ≫
                (toDerivedRestrictIso k (psThetaIncl k) _).inv
              = ((toDerivedRestrictIso k (psThetaIncl k) _).hom ≫
                  (derivedRestriction (psThetaIncl k)).map ((toD k T).map (psThetaTriangleIncl k i))) ≫
                (eResT.map g ≫ (toDerivedRestrictIso k (psThetaIncl k) _).inv) := by
                simp only [Category.assoc]; rfl
            _ = (toD k C).map ((restrictScalarsFunctor (psThetaIncl k)).map (psThetaTriangleIncl k i)) ≫
                ((toDerivedRestrictIso k (psThetaIncl k) _).hom ≫ eResT.map g ≫
                  (toDerivedRestrictIso k (psThetaIncl k) _).inv) := by rw [h1, Category.assoc]
            _ = _ := by rw [hgC]
        simp only [Category.assoc] at hmid ⊢
        exact CategoryTheory.whisker_eq
          ((toD k C).map (tensorHomOfBimoduleHom (bimHom (TwistCol.map (crossingKProj k))) Y))
          (CategoryTheory.whisker_eq ((toD k C).map (crossingXYToTheta k i)) hmid)
      rw [hLHS_simp, hRHS_simp, hfac_strict]
      rfl
    exact hcomp_res (α ((toD k C).map f))
  have h123 : Function.Bijective (fun u ↦
      (toD k C).map (tensorHomOfBimoduleHom (bimHom (TwistCol.map (crossingKProj k))) Y) ≫
        step2 ((toD k T).map (psThetaTriangleIncl k i) ≫ α u)) :=
    h3_bij.comp (h2_bij.comp (h1_bij.comp α.bijective))
  simpa only [← hfac] using h123

/-- **Proposition 4.7 (off-diagonal, over a field `k`)**: for `i ≠ j` and all `l : ℤ`,
`Hom_{D(B)}(U_i, U_j⟦l⟧) = 0`. -/
theorem crossingGraphMod_hom_subsingleton_ne_field (i j : ℕ) (hij : i ≠ j) (l : ℤ) :
    Subsingleton ((toD k (crossingFD k).toDGA).obj (crossingGraphMod k i) ⟶
      ((toD k (crossingFD k).toDGA).obj (crossingGraphMod k j))⟦l⟧) := by
  let C := (puncturedSquareFD k).toDGA
  let B := (crossingFD k).toDGA
  obtain ⟨δ, hT⟩ := exists_crossing_distTriang k i
  let eBC := derivedBaseChangeHomEquiv k (crossingInclC k)
    (tensorPreservesQuasiIso_crossingInclC k) (psGraphMod k i) (crossingGraphMod k j) l
  have hYB : Subsingleton ((toD k B).obj
      (tensorObj (Bimodule.regular (crossingInclC k)) (psGraphMod k i)) ⟶
      ((toD k B).obj (crossingGraphMod k j))⟦l⟧) := by
    have := psGraphMod_hom_subsingleton_ne k i j hij l
    let eR : (toD k C).obj (restrictScalars (crossingInclC k) (crossingGraphMod k j)) ≅
        (toD k C).obj (psGraphMod k j) := Iso.refl _
    let : Subsingleton ((toD k C).obj (psGraphMod k i) ⟶
        ((toD k C).obj (restrictScalars (crossingInclC k) (crossingGraphMod k j)))⟦l⟧) :=
      subsingleton_hom_of_iso (Iso.refl _) ((CategoryTheory.shiftFunctor _ l).mapIso eR.symm) inferInstance
    exact eBC.symm.injective.subsingleton
  have hK : Subsingleton (((toD k B).obj (crossingInflateK k i))⟦(1 : ℤ)⟧ ⟶
      ((toD k B).obj (crossingGraphMod k j))⟦l⟧) := by
    have h := crossingInflateK_hom_subsingleton k i j (l - 1) (crossingKHom_isAcyclic_ne hij (l - 1))
    exact subsingleton_hom_of_iso (Iso.refl _)
      ((shiftFunctorAdd' (derivedCategory' B) (l - 1) 1 l (by ring)).app _).symm
      (subsingleton_hom_shift _ _ 1 h)
  have hz : ∀ f : (toD k B).obj (crossingGraphMod k i) ⟶ ((toD k B).obj (crossingGraphMod k j))⟦l⟧,
      f = 0 := by
    intro f
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hT f (hYB.elim _ _)
    rw [hg, hK.elim g 0, Limits.comp_zero]
  exact ⟨fun a b ↦ (hz a).trans (hz b).symm⟩

/-- **Proposition 4.7 (diagonal vanishing, over a field `k`)**: for `l ∉ {0, -1}`,
`Hom_{D(B)}(U_i, U_i⟦l⟧) = 0`. -/
theorem crossingGraphMod_hom_subsingleton_diag_field (i : ℕ) (l : ℤ) (h0 : l ≠ 0) (hm1 : l ≠ -1) :
    Subsingleton ((toD k (crossingFD k).toDGA).obj (crossingGraphMod k i) ⟶
      ((toD k (crossingFD k).toDGA).obj (crossingGraphMod k i))⟦l⟧) := by
  let B := (crossingFD k).toDGA
  obtain ⟨δ, hT⟩ := exists_crossing_distTriang k i
  let eBC (m : ℤ) := derivedBaseChangeHomEquiv k (crossingInclC k)
    (tensorPreservesQuasiIso_crossingInclC k) (psGraphMod k i) (crossingGraphMod k i) m
  have hYB_ne : ∀ m : ℤ, m ≠ 0 → m ≠ 3 → Subsingleton ((toD k B).obj
      (tensorObj (Bimodule.regular (crossingInclC k)) (psGraphMod k i)) ⟶
      ((toD k B).obj (crossingGraphMod k i))⟦m⟧) := fun m hm0 hm3 ↦ by
    have h0' := psGraphMod_hom_subsingleton_diag k i m hm0 hm3
    let eR : (toD k (puncturedSquareFD k).toDGA).obj
          (restrictScalars (crossingInclC k) (crossingGraphMod k i)) ≅
        (toD k (puncturedSquareFD k).toDGA).obj (psGraphMod k i) := Iso.refl _
    let : Subsingleton ((toD k (puncturedSquareFD k).toDGA).obj (psGraphMod k i) ⟶
        ((toD k (puncturedSquareFD k).toDGA).obj (restrictScalars (crossingInclC k) (crossingGraphMod k i)))⟦m⟧) :=
      subsingleton_hom_of_iso (Iso.refl _) ((CategoryTheory.shiftFunctor _ m).mapIso eR.symm) h0'
    exact (eBC m).symm.injective.subsingleton
  have hz : ∀ f : (toD k B).obj (crossingGraphMod k i) ⟶ ((toD k B).obj (crossingGraphMod k i))⟦l⟧,
      f = 0 := by
    intro f
    by_cases hl3 : l = 3
    · subst hl3
      have hcomp : (toD k B).map (crossingTriIncl k i) ≫
          ((toD k B).map (crossingTriProj k i) ≫ f) = 0 := by
        rw [← Category.assoc]
        exact (congrArg (· ≫ f) (comp_distTriang_mor_zero₁₂ _ hT)).trans Limits.zero_comp
      have hpf : (toD k B).map (crossingTriProj k i) ≫ f = 0 :=
        (crossingTriIncl_precomp_bijective_three k i).1 (hcomp.trans Limits.comp_zero.symm)
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hT f hpf
      have hK : Subsingleton (((toD k B).obj (crossingInflateK k i))⟦(1 : ℤ)⟧ ⟶
          ((toD k B).obj (crossingGraphMod k i))⟦(3 : ℤ)⟧) := by
        have h := crossingInflateK_hom_subsingleton k i i 2
          (crossingKHom_exactAt_diag k i (by omega) (by omega))
        exact subsingleton_hom_of_iso (Iso.refl _)
          ((shiftFunctorAdd' (derivedCategory' B) 2 1 3 (by ring)).app _).symm
          (subsingleton_hom_shift _ _ 1 h)
      rw [hg, hK.elim g 0, Limits.comp_zero]
    · obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hT f ((hYB_ne l h0 hl3).elim _ _)
      by_cases hl4 : l = 4
      · subst hl4
        let eSh := (shiftFunctorAdd' (derivedCategory' B) 3 1 4 (by ring)).app
          ((toD k B).obj (crossingGraphMod k i))
        let g' : (toD k B).obj (crossingInflateK k i) ⟶
            ((toD k B).obj (crossingGraphMod k i))⟦(3 : ℤ)⟧ :=
          (CategoryTheory.shiftEquiv (derivedCategory' B) 1).fullyFaithfulFunctor.preimage (g ≫ eSh.hom)
        obtain ⟨u, hu⟩ := (crossingTriIncl_precomp_bijective_three k i).2 g'
        dsimp only at hu
        have hg_fac : g = ((toD k B).map (crossingTriIncl k i))⟦(1 : ℤ)⟧' ≫ (u⟦(1 : ℤ)⟧' ≫ eSh.inv) := by
          rw [← Category.assoc, ← Functor.map_comp, hu]
          change g = ((CategoryTheory.shiftEquiv (derivedCategory' B) 1).functor.map g') ≫ eSh.inv
          rw [Functor.FullyFaithful.map_preimage, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rw [hg, hg_fac, ← Category.assoc]
        have hcomp0 := comp_distTriang_mor_zero₁₂ _ (rot_of_distTriang _ (rot_of_distTriang _ hT))
        have hneg : δ ≫ ((toD k B).map (crossingTriIncl k i))⟦(1 : ℤ)⟧' = 0 := by
          change δ ≫ (-(((toD k B).map (crossingTriIncl k i))⟦(1 : ℤ)⟧')) = 0 at hcomp0
          rw [Preadditive.comp_neg, neg_eq_zero] at hcomp0; exact hcomp0
        change (δ ≫ ((toD k B).map (crossingTriIncl k i))⟦(1 : ℤ)⟧') ≫ _ = 0
        rw [hneg, Limits.zero_comp]
      · have hK : Subsingleton (((toD k B).obj (crossingInflateK k i))⟦(1 : ℤ)⟧ ⟶
            ((toD k B).obj (crossingGraphMod k i))⟦l⟧) := by
          have h := crossingInflateK_hom_subsingleton k i i (l - 1)
            (crossingKHom_exactAt_diag k i (by omega) (by omega))
          exact subsingleton_hom_of_iso (Iso.refl _)
            ((shiftFunctorAdd' (derivedCategory' B) (l - 1) 1 l (by ring)).app _).symm
            (subsingleton_hom_shift _ _ 1 h)
        rw [hg, hK.elim g 0, Limits.comp_zero]
  exact ⟨fun a b ↦ (hz a).trans (hz b).symm⟩

/-- **Proposition 4.7 (degree-0 endomorphisms, over a field `k`)**: `c ↦ dgSmulR k c (U_i)` is
a bijection `k ≃ End_{D(B)}(U_i)`. -/
theorem crossingGraphMod_scalarEnd_bijective_field (i : ℕ) :
    Function.Bijective (fun c : k ↦
      (toD k (crossingFD k).toDGA).map (dgSmulR k c (crossingGraphMod k i))) := by
  let C := (puncturedSquareFD k).toDGA
  let B := (crossingFD k).toDGA
  obtain ⟨δ, hT⟩ := exists_crossing_distTriang k i
  let eBC := derivedBaseChangeHomEquiv k (crossingInclC k)
    (tensorPreservesQuasiIso_crossingInclC k) (psGraphMod k i) (crossingGraphMod k i) 0
  let s0C := (shiftFunctorZero (derivedCategory' C) ℤ).app ((toD k C).obj (psGraphMod k i))
  let s0B := (shiftFunctorZero (derivedCategory' B) ℤ).app ((toD k B).obj (crossingGraphMod k i))
  let prePi : ((toD k B).obj (crossingGraphMod k i) ⟶ (toD k B).obj (crossingGraphMod k i)) →ₗ[k]
      ((toD k B).obj (tensorObj (Bimodule.regular (crossingInclC k)) (psGraphMod k i)) ⟶
        (toD k B).obj (crossingGraphMod k i)) :=
    { toFun := fun g ↦ (toD k B).map (crossingTriProj k i) ≫ g
      map_add' := fun g₁ g₂ ↦ Preadditive.comp_add _ _ _ _ g₁ g₂
      map_smul' := fun r g ↦ Linear.comp_smul _ _ _ _ r g }
  have hprePi_bij : Function.Bijective prePi := by
    have hK0 : Subsingleton ((toD k B).obj (crossingInflateK k i) ⟶
        (toD k B).obj (crossingGraphMod k i)) :=
      subsingleton_hom_of_iso (Iso.refl _) s0B
        (crossingInflateK_hom_subsingleton k i i 0 (crossingKHom_exactAt_diag k i (by omega) (by omega)))
    have hK1 : Subsingleton (((toD k B).obj (crossingInflateK k i))⟦(1 : ℤ)⟧ ⟶
        (toD k B).obj (crossingGraphMod k i)) :=
      subsingleton_hom_of_iso (Iso.refl _)
        (((shiftFunctorAdd' (derivedCategory' B) (-1) 1 0 (by ring)).app _).symm ≪≫ s0B)
        (subsingleton_hom_shift _ _ 1
          (crossingInflateK_hom_subsingleton k i i (-1) (crossingKHom_exactAt_diag k i (by omega) (by omega))))
    constructor
    · intro g₁ g₂ hg
      have hsub : (toD k B).map (crossingTriProj k i) ≫ (g₁ - g₂) = 0 := by
        rw [Preadditive.comp_sub, sub_eq_zero]; exact hg
      obtain ⟨h, hh⟩ := Triangle.yoneda_exact₃ _ hT (g₁ - g₂) hsub
      rw [hK1.elim h 0, Limits.comp_zero] at hh
      exact sub_eq_zero.mp hh
    · intro f
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hT f (hK0.elim _ _)
      exact ⟨g, hg.symm⟩
  let e1 : k ≃ₗ[k] ((toD k C).obj (psGraphMod k i) ⟶ (toD k C).obj (psGraphMod k i)) :=
    LinearEquiv.ofBijective
      { toFun := fun c ↦ (toD k C).map (dgSmulR k c (psGraphMod k i))
        map_add' := fun c₁ c₂ ↦ by
          rw [← toD_map_add]; congr 1
          exact DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ add_smul c₁ c₂ _)
        map_smul' := fun r c ↦ by
          change (toD k C).map (dgSmulR k (r * c) (psGraphMod k i)) =
            r • (toD k C).map (dgSmulR k c (psGraphMod k i))
          rw [← toD_map_smul]; congr 1
          exact DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ mul_smul r c _) }
      (psGraphMod_scalarEnd_bijective k i)
  let eR0 : ((toD k C).obj (restrictScalars (crossingInclC k) (crossingGraphMod k i))) ≅
      (toD k C).obj (psGraphMod k i) := Iso.refl _
  let eB : ((toD k B).obj (crossingGraphMod k i) ⟶ (toD k B).obj (crossingGraphMod k i)) ≃ₗ[k] k :=
    { toFun := fun f ↦ e1.symm (eBC.symm (prePi f ≫ s0B.inv) ≫ s0C.hom)
      invFun := fun c ↦ (LinearEquiv.ofBijective prePi hprePi_bij).symm (eBC (e1 c ≫ s0C.inv) ≫ s0B.hom)
      left_inv := fun f ↦ by
        change (LinearEquiv.ofBijective prePi hprePi_bij).symm
          (eBC (e1 (e1.symm (eBC.symm (prePi f ≫ s0B.inv) ≫ s0C.hom)) ≫ s0C.inv) ≫ s0B.hom) = f
        rw [LinearEquiv.apply_symm_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id,
          LinearEquiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact (LinearEquiv.ofBijective prePi hprePi_bij).symm_apply_apply f
      right_inv := fun c ↦ by
        change e1.symm (eBC.symm (prePi ((LinearEquiv.ofBijective prePi hprePi_bij).symm
          (eBC (e1 c ≫ s0C.inv) ≫ s0B.hom)) ≫ s0B.inv) ≫ s0C.hom) = c
        rw [show prePi ((LinearEquiv.ofBijective prePi hprePi_bij).symm _) = _ from
            (LinearEquiv.ofBijective prePi hprePi_bij).apply_symm_apply _,
          Category.assoc, Iso.hom_inv_id, Category.comp_id, LinearEquiv.symm_apply_apply,
          Category.assoc, Iso.inv_hom_id, Category.comp_id, LinearEquiv.symm_apply_apply]
      map_add' := fun f₁ f₂ ↦ by
        simp only [map_add, Preadditive.add_comp]
      map_smul' := fun r f ↦ by
        simp only [map_smul, Linear.smul_comp, RingHom.id_apply] }
  have hsmul_eq : ∀ c : k, (toD k B).map (dgSmulR k c (crossingGraphMod k i)) =
      c • (𝟙 ((toD k B).obj (crossingGraphMod k i))) := fun c ↦ by
    rw [show 𝟙 ((toD k B).obj (crossingGraphMod k i)) = (toD k B).map (𝟙 (crossingGraphMod k i)) from
      ((toD k B).map_id _).symm, ← toD_map_smul]; rfl
  have hid_ne : eB (𝟙 ((toD k B).obj (crossingGraphMod k i))) ≠ 0 := by
    intro h0
    have hid0 : 𝟙 ((toD k B).obj (crossingGraphMod k i)) = 0 := eB.injective (h0.trans (map_zero eB).symm)
    have h1 : eB.symm (1 : k) = 0 := by
      calc eB.symm 1 = eB.symm 1 ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = 0 := by rw [hid0, Limits.comp_zero]
    exact one_ne_zero (eB.symm.injective (h1.trans (map_zero eB.symm).symm))
  constructor
  · intro c₁ c₂ hc
    dsimp only at hc
    rw [hsmul_eq c₁, hsmul_eq c₂] at hc
    have h := congrArg eB hc
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
    exact mul_right_cancel₀ hid_ne h
  · intro f
    refine ⟨eB f * (eB (𝟙 _))⁻¹, eB.injective ?_⟩
    dsimp only
    rw [hsmul_eq, map_smul, smul_eq_mul, inv_mul_cancel_right₀ hid_ne]

/-- **Proposition 4.7 (nonvanishing, over a field `k`)**: `U_i` is nonzero in `D(B)`. -/
theorem crossingGraphMod_not_isZero_field (i : ℕ) :
    ¬ IsZero ((toD k (crossingFD k).toDGA).obj (crossingGraphMod k i)) := by
  intro hz
  have h01 : (toD k (crossingFD k).toDGA).map (dgSmulR k 0 (crossingGraphMod k i)) =
      (toD k (crossingFD k).toDGA).map (dgSmulR k 1 (crossingGraphMod k i)) := hz.eq_of_src _ _
  exact zero_ne_one ((crossingGraphMod_scalarEnd_bijective_field k i).1 h01)

end FieldProp47

end IntegralARC.Crossing
