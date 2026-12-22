/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.SixMaps
public import IntegralARC.PuncturedSquare.JoinHom
public import IntegralARC.Kernel.StrictStab
public import IntegralARC.Lift.QuiverBaseChange
public import IntegralARC.Lift.SquareZeroBaseChange
public import IntegralARC.Lift.BaseChangeQuasiIso
public import IntegralARC.BaseChange.SplitExactZ

/-! # Derived Hom out of homotopically projective DG modules

A degree-`s` cocycle gives a map into the shift by `s`. Coboundaries
correspond to null-homotopic maps. This tests both vanishing and the
effect of precomposition on derived Hom.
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

local instance (priority := high) altAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) altModModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

section DerivedHomComplex

variable {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}

/-- Convert a degree-`s` DG morphism `P ⟶ W.shift s` into a degree-`s` cocycle in
`homGradedComplex A P W`. -/
def homToCocycle {P W : DifferentialGradedModule.{0, 0, 0} A} {s : ℤ}
    (f : P ⟶ DifferentialGradedModule.shift W s) : HomogeneousMap A P W s :=
  ⟨f.toFun, fun n x hx ↦ f.map_grading n x hx, fun a x ↦ f.map_smul x a⟩

lemma homToCocycle_d {P W : DifferentialGradedModule.{0, 0, 0} A} {s : ℤ}
    (f : P ⟶ DifferentialGradedModule.shift W s) :
    (homGradedComplex A P W).d s (homToCocycle f) = 0 := by
  let _ := W.module
  apply Subtype.ext; apply LinearMap.ext; intro x
  let y : W.M := f.toFun x
  let yd : W.M := f.toFun (P.d x)
  have hd := LinearMap.congr_fun f.map_d x
  change yd = s.negOnePow • W.d y at hd
  change W.d y - gradedSign R s • yd = 0
  rw [hd, gradedSign_smul_eq, smul_smul, Int.units_mul_self, one_smul, sub_self]

/-- Convert a degree-`s` cocycle in `homGradedComplex A P W` into a DG morphism `P ⟶ W.shift s`. -/
def cocycleToHom {P W : DifferentialGradedModule.{0, 0, 0} A} {s : ℤ}
    (φ : HomogeneousMap A P W s) (hφ : (homGradedComplex A P W).d s φ = 0) :
    P ⟶ DifferentialGradedModule.shift W s where
  toFun := φ.1
  map_smul x a := φ.2.2 a x
  map_grading n x hx := φ.2.1 n x hx
  map_d := LinearMap.ext fun x ↦ by
    have h0 := LinearMap.congr_fun (congrArg Subtype.val hφ) x
    change W.d (φ.1 x) - gradedSign R s • φ.1 (P.d x) = 0 at h0
    have heq : W.d (φ.1 x) = gradedSign R s • φ.1 (P.d x) := sub_eq_zero.mp h0
    change φ.1 (P.d x) = s.negOnePow • W.d (φ.1 x)
    rw [heq, gradedSign_smul_eq, smul_smul, Int.units_mul_self, one_smul]

lemma homToCocycle_cocycleToHom {P W : DifferentialGradedModule.{0, 0, 0} A} {s : ℤ}
    (φ : HomogeneousMap A P W s) (hφ : (homGradedComplex A P W).d s φ = 0) :
    homToCocycle (cocycleToHom φ hφ) = φ := rfl

lemma cocycleToHom_homToCocycle {P W : DifferentialGradedModule.{0, 0, 0} A} {s : ℤ}
    (f : P ⟶ DifferentialGradedModule.shift W s) :
    cocycleToHom (homToCocycle f) (homToCocycle_d f) = f := rfl

lemma isCoboundary_iff_homotopic_zero {P W : DifferentialGradedModule.{0, 0, 0} A} {s : ℤ}
    (f : P ⟶ DifferentialGradedModule.shift W s) :
    (homGradedComplex A P W).IsCoboundary (homToCocycle f) ↔ Homotopic f 0 := by
  let _ := P.module; let _ := W.module; let _ := P.rmodule; let _ := W.rmodule
  let _ := P.isScalarTower; let _ := W.isScalarTower
  constructor
  · rintro ⟨ψ, hψ⟩
    let L : P.M →ₗ[(A.A)ᵐᵒᵖ] (DifferentialGradedModule.shift W s).M :=
      { toFun := fun x ↦ (s.negOnePow : ℤ) • ψ.1 x
        map_add' := fun x y ↦ by rw [map_add, smul_add]
        map_smul' := fun a x ↦ by
          change (s.negOnePow : ℤ) • ψ.1 (op a.unop • x) = op a.unop • ((s.negOnePow : ℤ) • ψ.1 x)
          rw [ψ.2.2, smul_comm] }
    refine ⟨{
      toLinearMap := L
      map_grading := fun n x hx ↦ by
        change (s.negOnePow : ℤ) • ψ.1 x ∈ W.grading (n - 1 + s)
        rw [show n - 1 + s = n + (s - 1) by omega]
        exact zsmul_mem (ψ.2.1 n x hx) _
      homotopy_eq := fun x ↦ by
        have hx := congrArg (fun g : HomogeneousMap A P W s ↦ g.1 x) hψ.symm
        change f.toFun x = ((homGradedComplex A P W).cast (sub_add_cancel s 1)
            ((homGradedComplex A P W).d (s - 1) ψ)).1 x at hx
        have hcast : ∀ {a b : ℤ} (hab : a = b) (g : HomogeneousMap A P W a),
            ((homGradedComplex A P W).cast hab g).1 x = g.1 x := by
          rintro a _ rfl g; rfl
        rw [hcast] at hx
        change f.toFun x = W.d (ψ.1 x) - gradedSign R (s - 1) • ψ.1 (P.d x) at hx
        change (f.toFun x : W.M) - 0 = s.negOnePow • W.d ((s.negOnePow : ℤ) • ψ.1 x) +
          (s.negOnePow : ℤ) • ψ.1 (P.d x)
        rw [sub_zero, map_zsmul, ← Units.smul_def, smul_smul, Int.units_mul_self, one_smul, hx]
        have hs1 : (s - 1).negOnePow = -s.negOnePow := by
          have : s = (s - 1) + 1 := by omega
          conv_rhs => rw [this, Int.negOnePow_succ]
          rw [neg_neg]
        rw [gradedSign_smul_eq, hs1, Units.neg_smul, sub_neg_eq_add, Units.smul_def] }⟩
  · rintro ⟨H⟩
    let hLin : P.M →ₗ[R] W.M :=
      { toFun := H.toLinearMap
        map_add' := H.toLinearMap.map_add'
        map_smul' := fun r x ↦ by
          rw [RingHom.id_apply, ← algebraMap_smul (MulOpposite A.A) r x,
            ← algebraMap_smul (MulOpposite A.A) r (H.toLinearMap x)]
          exact H.toLinearMap.map_smul (algebraMap R (MulOpposite A.A) r) x }
    let ψ : HomogeneousMap A P W (s - 1) :=
      ⟨(s.negOnePow : ℤ) • hLin,
       fun n x hx ↦ by
        have h := H.map_grading n x hx
        change H.toLinearMap x ∈ W.grading (n - 1 + s) at h
        rw [show n + (s - 1) = n - 1 + s by omega]
        exact zsmul_mem h _,
       fun a x ↦ by
        change (s.negOnePow : ℤ) • H.toLinearMap (op a • x) =
          op a • ((s.negOnePow : ℤ) • H.toLinearMap x)
        rw [H.toLinearMap.map_smul, smul_comm]⟩
    refine ⟨ψ, Subtype.ext (LinearMap.ext fun x ↦ ?_)⟩
    have hcast : ∀ {a b : ℤ} (hab : a = b) (g : HomogeneousMap A P W a),
        ((homGradedComplex A P W).cast hab g).1 x = g.1 x := by
      rintro a _ rfl g; rfl
    change ((homGradedComplex A P W).cast (sub_add_cancel s 1)
        ((homGradedComplex A P W).d (s - 1) ψ)).1 x = f.toFun x
    rw [hcast]
    let fx : W.M := f.toFun x
    let hx0 : W.M := H.toLinearMap x
    let hdpx : W.M := H.toLinearMap (P.d x)
    change W.d ((s.negOnePow : ℤ) • hx0) -
        gradedSign R (s - 1) • ((s.negOnePow : ℤ) • hdpx) = fx
    let z0 : W.M := 0
    have hx : fx - z0 = s.negOnePow • W.d hx0 + hdpx := H.homotopy_eq x
    rw [sub_zero] at hx
    have hs1 : (s - 1).negOnePow = -s.negOnePow := by
      have : s = (s - 1) + 1 := by omega
      conv_rhs => rw [this, Int.negOnePow_succ]
      rw [neg_neg]
    rw [map_zsmul, ← Units.smul_def, gradedSign_smul_eq, hs1, Units.neg_smul, sub_neg_eq_add,
      ← Units.smul_def, smul_smul, Int.units_mul_self, one_smul, ← hx]

section

variable {P M : DifferentialGradedModule.{0, 0, 0} A}
  (hP : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P))

include hP in
/-- Equality of two derived maps is the boundary condition on the difference
of their representing cocycles. -/
lemma derivedHom_eq_iff {s : ℤ} (f g : P ⟶ DifferentialGradedModule.shift M s) :
    (toDerivedCategory' A).map f = (toDerivedCategory' A).map g ↔
      (homGradedComplex A P M).IsCoboundary (homToCocycle g - homToCocycle f) := by
  have hs : homToCocycle (g - f) = homToCocycle g - homToCocycle f := by
    simp only [sub_eq_add_neg]
    rfl
  rw [← hs]
  rw [isCoboundary_iff_homotopic_zero, eq_comm, ← sub_eq_zero, ← Functor.map_sub]
  exact ⟨fun h ↦ homotopic_of_map_eq hP (h.trans (Functor.map_zero _ _ _).symm),
    fun h ↦ (map_eq_of_homotopic h).trans (Functor.map_zero _ _ _)⟩

include hP in
/-- A parametrization of derived Hom is bijective precisely when every
cycle agrees with a unique parameter modulo boundaries. -/
lemma derivedHom_bijective_iff {s : ℤ} {ι : Type*}
    (f : ι → (P ⟶ DifferentialGradedModule.shift M s)) :
    Function.Bijective (fun c ↦ (toDerivedCategory' A).map (f c)) ↔
      ∀ z : HomogeneousMap A P M s, (homGradedComplex A P M).d s z = 0 →
        ∃! c, (homGradedComplex A P M).IsCoboundary (z - homToCocycle (f c)) := by
  rw [Function.bijective_iff_existsUnique]
  constructor
  · intro h z hz
    simpa only [derivedHom_eq_iff hP, homToCocycle_cocycleToHom] using
      h ((toDerivedCategory' A).map (cocycleToHom z hz))
  · intro h u
    obtain ⟨g, rfl⟩ := exists_map_eq hP u
    simpa only [derivedHom_eq_iff hP] using h (homToCocycle g) (homToCocycle_d g)

end

lemma derivedHom_subsingleton_of_exactAt {P W : DifferentialGradedModule.{0, 0, 0} A}
    (hP : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P)) {s : ℤ}
    (hex : ExactAt (homGradedComplex A P W) s) :
    Subsingleton ((toDerivedCategory' A).obj P ⟶ ((toDerivedCategory' A).obj W)⟦s⟧) := by
  let e := ((toDerivedCategory' A).commShiftIso s).app W
  refine ⟨fun u v ↦ (cancel_mono e.inv).mp ?_⟩
  have hzero : ∀ w : (toDerivedCategory' A).obj P ⟶ (toDerivedCategory' A).obj (W.shift s), w = 0 := by
    intro w
    obtain ⟨f, rfl⟩ := exists_map_eq hP w
    have hht := (isCoboundary_iff_homotopic_zero f).mp (hex (homToCocycle f) (homToCocycle_d f))
    exact (map_eq_of_homotopic hht).trans (Functor.map_zero _ _ _)
  exact (hzero (u ≫ e.inv)).trans (hzero (v ≫ e.inv)).symm

/-- Precomposition along `p : P₁ ⟶ P₂` as a `GCMap` on `homGradedComplex`. -/
def precompGCMap {P₁ P₂ W : DifferentialGradedModule.{0, 0, 0} A} (p : P₁ ⟶ P₂) :
    GCMap (homGradedComplex A P₂ W) (homGradedComplex A P₁ W) where
  f s :=
    { toFun := fun φ ↦
        ⟨φ.1.comp p.toFun,
         fun n x hx ↦ φ.2.1 n _ (p.map_grading n x hx),
         fun a x ↦ by simp only [LinearMap.comp_apply, p.map_smul, φ.2.2]⟩
      map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl) }
  comm s φ := Subtype.ext (LinearMap.ext fun x ↦ by
    have hd := LinearMap.congr_fun p.map_d x
    simp only [LinearMap.comp_apply] at hd
    change W.d (φ.1 (p.toFun x)) - gradedSign R s • φ.1 (p.toFun (P₁.d x)) =
      W.d (φ.1 (p.toFun x)) - gradedSign R s • φ.1 (P₂.d (p.toFun x))
    rw [← hd])

lemma precomp_derivedHom_bijective_of_isQuasiIsoAt {P₁ P₂ W : DifferentialGradedModule.{0, 0, 0} A}
    (hP₁ : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P₁))
    (hP₂ : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P₂))
    (p : P₁ ⟶ P₂) {s : ℤ}
    (hq : IsQuasiIsoAt (precompGCMap (W := W) p) s) :
    Function.Bijective (fun g : (toDerivedCategory' A).obj P₂ ⟶
        (toDerivedCategory' A).obj (DifferentialGradedModule.shift W s) ↦
      (toDerivedCategory' A).map p ≫ g) := by
  constructor
  · intro g₁ g₂ hg
    dsimp only at hg
    obtain ⟨f₁, rfl⟩ := exists_map_eq hP₂ g₁
    obtain ⟨f₂, rfl⟩ := exists_map_eq hP₂ g₂
    rw [← Functor.map_comp, ← Functor.map_comp, derivedHom_eq_iff hP₁] at hg
    apply (derivedHom_eq_iff hP₂ _ _).mpr
    apply hq.2 _ (by rw [map_sub, homToCocycle_d, homToCocycle_d, sub_zero])
    rw [map_sub]
    exact hg
  · intro u
    obtain ⟨g, rfl⟩ := exists_map_eq hP₁ u
    obtain ⟨φ, hφ, hcb⟩ := hq.1 (homToCocycle g) (homToCocycle_d g)
    refine ⟨(toDerivedCategory' A).map (cocycleToHom φ hφ), ?_⟩
    dsimp only
    rw [← Functor.map_comp, eq_comm, derivedHom_eq_iff hP₁]
    exact hcb

/-- The unique cocycle for a prescribed scalar in a one-term Hom complex. -/
def singleRepresentative {P W : DifferentialGradedModule.{0, 0, 0} A} {s : ℤ}
    (e : GradedIso (homGradedComplex A P W) (SDR.singleComplex s R)) (c : R) :
    P ⟶ DifferentialGradedModule.shift W s :=
  cocycleToHom ((e.e s).symm (fun _ ↦ c)) (by
    apply (e.e (s + 1)).injective
    rw [map_zero, ← e.comm]
    funext h
    exact absurd h.down (by omega))

lemma singleRepresentative_eval {P W : DifferentialGradedModule.{0, 0, 0} A} {s : ℤ}
    (e : GradedIso (homGradedComplex A P W) (SDR.singleComplex s R))
    (f : P ⟶ DifferentialGradedModule.shift W s) :
    singleRepresentative e (e.e s (homToCocycle f) ⟨rfl⟩) = f := by
  have h : (fun _ : PLift (s = s) ↦ e.e s (homToCocycle f) ⟨rfl⟩) = e.e s (homToCocycle f) :=
    funext fun _ ↦ rfl
  apply DifferentialGradedModule.Hom.ext
  exact congrArg Subtype.val ((congrArg (e.e s).symm h).trans ((e.e s).symm_apply_apply _))

/-- If `e : homGradedComplex A P W ≅ SDR.singleComplex s R` and `P` is homotopically projective,
then `Hom_{D(A)}(P, W.shift s) ≃ R` via `e`. -/
def derivedHomEquivOfSingleIso {P W : DifferentialGradedModule.{0, 0, 0} A}
    (hP : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P)) {s : ℤ}
    (e : GradedIso (homGradedComplex A P W) (SDR.singleComplex s R)) :
    ((toDerivedCategory' A).obj P ⟶
      (toDerivedCategory' A).obj (DifferentialGradedModule.shift W s)) ≃ R := by
  refine (Equiv.ofBijective (fun c ↦ (toDerivedCategory' A).map (singleRepresentative e c))
    ⟨?_, ?_⟩).symm
  · intro a b h
    obtain ⟨u, hu⟩ := (derivedHom_eq_iff hP (singleRepresentative e a) (singleRepresentative e b)).mp h
    have hu0 : u = 0 := by
      apply (e.e (s - 1)).injective
      exact funext fun h ↦ absurd h.down (by omega)
    rw [hu0, map_zero, map_zero, eq_comm, sub_eq_zero] at hu
    change (e.e s).symm (fun _ ↦ b) = (e.e s).symm (fun _ ↦ a) at hu
    exact congrFun ((e.e s).symm.injective hu.symm) ⟨rfl⟩
  · intro u
    obtain ⟨f, rfl⟩ := exists_map_eq hP u
    exact ⟨_, congrArg (toDerivedCategory' A).map (singleRepresentative_eval e f)⟩

/-- If `e : homGradedComplex A P W ≅ SDR.singleComplex s R` and `f : P ⟶ W.shift s`, then
`derivedHomEquivOfSingleIso hP e ((toDerivedCategory' A).map f) = e.e s (homToCocycle f) ⟨rfl⟩`. -/
lemma derivedHomEquivOfSingleIso_map {P W : DifferentialGradedModule.{0, 0, 0} A}
    (hP : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P)) {s : ℤ}
    (e : GradedIso (homGradedComplex A P W) (SDR.singleComplex s R))
    (f : P ⟶ DifferentialGradedModule.shift W s) :
    derivedHomEquivOfSingleIso hP e ((toDerivedCategory' A).map f) =
      e.e s (homToCocycle f) ⟨rfl⟩ := by
  apply (derivedHomEquivOfSingleIso hP e).symm.injective
  rw [Equiv.symm_apply_apply]
  exact (congrArg (toDerivedCategory' A).map (singleRepresentative_eval e f)).symm

end DerivedHomComplex

/-- Converse to `derivedHom_subsingleton_of_exactAt`: when `P` is homotopically projective and
`Hom_{D(A)}(P, W⟦s⟧)` is subsingleton, `homGradedComplex A P W` is exact in degree `s`. -/
lemma exactAt_of_derivedHom_subsingleton {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R}
    {P W : DifferentialGradedModule.{0, 0, 0} A}
    (hP : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P)) {s : ℤ}
    (hsub : Subsingleton ((toDerivedCategory' A).obj P ⟶ ((toDerivedCategory' A).obj W)⟦s⟧)) :
    ExactAt (homGradedComplex A P W) s := by
  intro φ hφ
  let e := ((toDerivedCategory' A).commShiftIso s).app W
  let f : P ⟶ DifferentialGradedModule.shift W s := cocycleToHom φ hφ
  have hf0 : (toDerivedCategory' A).map f = 0 := by
    apply (cancel_mono e.hom).mp
    exact @Subsingleton.elim _ hsub _ _
  have hht := homotopic_of_map_eq hP (hf0.trans (Functor.map_zero _ _ _).symm)
  exact (isCoboundary_iff_homotopic_zero f).mpr hht

end IntegralARC.Crossing
