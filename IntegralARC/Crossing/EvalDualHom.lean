/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.EvalDual
public import IntegralARC.Kernel.GroundCell
public import IntegralARC.Kernel.TwistedEnd
public import IntegralARC.Kernel.ProjectiveRestriction
public import StacksFrontier.Algebra.DifferentialGraded.Module.PropertyP
public import StacksFrontier.Algebra.DifferentialGraded.Module.PropertyI
public import StacksFrontier.Algebra.DifferentialGraded.Module.PropertyIResolutionExists
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomPrecompositionQuasiIso
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryProducts

/-! # Hom-complex factorization and single-unit reduction for `evalDual`

Packages `TwistBim data M` as a right differential graded `Env.E (TwistEnd.dga data)`-module
`twistBimDGM data M`, defines the swapped enveloping DG module `regEnv B` and the degreewise
Hom complex `homDGM B N P : DifferentialGradedModule.{0, 0, 0} (groundDGA R)`, and factors
`evalDual L hf` through precomposition with the lifted `Env.E B`-module map
`twistColLiftMap L : TwistCol.module T_E ⟶ twistBimDGM data (TwistCol.module T_U)`.

The main theorem `evalDualQI_of_single` reduces `EvalDualQI L hf` (for any strictly weighted
finite `TwistCol.Data (Env.E A) ι` whose lift `twistColLiftMap L` is a quasi-isomorphism) to the
single-unit pairing `singleEvalToHom data` after postcomposition with a K-injective replacement
`regEnv B ⟶ I`. The proof passes first to idempotent direct summands via the adjointness
`evalDualPairE (f * u) v = evalDualPairE u (envSwapLin f * v)`, and then inducts over the
weight filtration of `T` by the five-lemma on graded-split short exact sequences.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite
open IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.Env
open scoped TensorProduct DirectSum GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

local instance (priority := high) edhAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) edhModModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) edhModRModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module A.Aᵐᵒᵖ M.M := M.rmodule

/-! ## Section 1: `DGMQuasiIso` algebra, five-lemma, and `homDGM` -/

section QITools

variable {R : Type} [CommRing R]

lemma dgmQuasiIso_iff_isQuasiIsomorphism {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (f : M ⟶ N) :
    DGMQuasiIso f ↔ IsQuasiIsomorphism f := by
  constructor
  · intro ⟨hs, hi⟩ n
    refine ⟨fun y hy hdy ↦ ?_, fun x hx hdx ⟨z, hz, hdz⟩ ↦ ?_⟩
    · obtain ⟨x, h, hxm, hdx, hhm, hdh⟩ := hs n y hy hdy
      exact ⟨x, hxm, hdx, -h, Submodule.neg_mem _ hhm, by rw [map_neg, hdh, neg_sub]⟩
    · have hzm : z ∈ N.grading (n - 1) := hz
      have hxm : x ∈ M.grading (n - 1 + 1) := by rwa [sub_add_cancel]
      obtain ⟨u, hum, hdu⟩ := hi (n - 1) x hxm hdx ⟨z, hzm, hdz⟩
      exact ⟨u, hum, hdu⟩
  · intro h
    refine ⟨fun m y hy hdy ↦ ?_, fun m x hx hdx ⟨y, hy, hdy⟩ ↦ ?_⟩
    · obtain ⟨x, hxm, hdx, z, hzm, hdz⟩ := (h m).1 y hy hdy
      exact ⟨x, -z, hxm, hdx, Submodule.neg_mem _ hzm, by rw [map_neg, hdz, neg_sub]⟩
    · have hym : y ∈ N.grading (m + 1 - 1) := by rwa [add_sub_cancel_right]
      obtain ⟨u, hum, hdu⟩ := (h (m + 1)).2 x hx hdx ⟨y, hym, hdy⟩
      exact ⟨u, by rwa [add_sub_cancel_right] at hum, hdu⟩

lemma dgmQuasiIso_of_isQuasiIsomorphism {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} {f : M ⟶ N} (h : IsQuasiIsomorphism f) :
    DGMQuasiIso f := (dgmQuasiIso_iff_isQuasiIsomorphism f).2 h

lemma isQuasiIsomorphism_of_dgmQuasiIso {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} {f : M ⟶ N} (h : DGMQuasiIso f) :
    IsQuasiIsomorphism f := (dgmQuasiIso_iff_isQuasiIsomorphism f).1 h

lemma quasiIso_of_dgmQuasiIso {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} {f : M ⟶ N} (h : DGMQuasiIso f) :
    QuasiIso ((forgetToCochainComplex A).map f) :=
  quasiIso_of_isQuasiIsomorphism f (isQuasiIsomorphism_of_dgmQuasiIso h)

lemma dgmQuasiIso_of_quasiIso {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} {f : M ⟶ N}
    (h : QuasiIso ((forgetToCochainComplex A).map f)) : DGMQuasiIso f :=
  dgmQuasiIso_of_isQuasiIsomorphism (isQuasiIsomorphism_of_quasiIso f h)

lemma dgmQuasiIso_id {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) : DGMQuasiIso (𝟙 M) :=
  ⟨fun _ y hy hdy ↦ ⟨y, 0, hy, hdy, Submodule.zero_mem _, by rw [map_zero]; exact (sub_self y).symm⟩,
   fun _ _ _ _ h ↦ h⟩

lemma dgmQuasiIso_of_iso {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (e : M ≅ N) : DGMQuasiIso e.hom :=
  dgmQuasiIso_of_quasiIso (by
    haveI : IsIso ((forgetToCochainComplex A).map e.hom) :=
      Functor.map_isIso (forgetToCochainComplex A) e.hom
    infer_instance)

lemma dgmQuasiIso_of_bijective {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (f : M ⟶ N)
    (hf : Function.Bijective f.toFun) : DGMQuasiIso f :=
  dgmQuasiIso_of_iso (Hom.isoOfBijective f hf)

lemma dgmQuasiIso_comp {A : DifferentialGradedAlgebra.{0, 0} R}
    {L M N : DifferentialGradedModule.{0, 0, 0} A} {f : L ⟶ M} {g : M ⟶ N}
    (hf : DGMQuasiIso f) (hg : DGMQuasiIso g) : DGMQuasiIso (f ≫ g) := by
  haveI := quasiIso_of_dgmQuasiIso hf
  haveI := quasiIso_of_dgmQuasiIso hg
  exact dgmQuasiIso_of_quasiIso (by rw [Functor.map_comp]; exact quasiIso_comp _ _)

lemma dgmQuasiIso_of_comp_right {A : DifferentialGradedAlgebra.{0, 0} R}
    {L M N : DifferentialGradedModule.{0, 0, 0} A} {f : L ⟶ M} {g : M ⟶ N}
    (hg : DGMQuasiIso g) (hfg : DGMQuasiIso (f ≫ g)) : DGMQuasiIso f := by
  have := quasiIso_of_dgmQuasiIso hg
  have : QuasiIso ((forgetToCochainComplex A).map f ≫ (forgetToCochainComplex A).map g) := by
    rw [← Functor.map_comp]; exact quasiIso_of_dgmQuasiIso hfg
  exact dgmQuasiIso_of_quasiIso (quasiIso_of_comp_right
    ((forgetToCochainComplex A).map f) ((forgetToCochainComplex A).map g))

lemma dgmQuasiIso_of_comp_left {A : DifferentialGradedAlgebra.{0, 0} R}
    {L M N : DifferentialGradedModule.{0, 0, 0} A} {f : L ⟶ M} {g : M ⟶ N}
    (hf : DGMQuasiIso f) (hfg : DGMQuasiIso (f ≫ g)) : DGMQuasiIso g := by
  have := quasiIso_of_dgmQuasiIso hf
  have : QuasiIso ((forgetToCochainComplex A).map f ≫ (forgetToCochainComplex A).map g) := by
    rw [← Functor.map_comp]; exact quasiIso_of_dgmQuasiIso hfg
  exact dgmQuasiIso_of_quasiIso (quasiIso_of_comp_left
    ((forgetToCochainComplex A).map f) ((forgetToCochainComplex A).map g))

lemma dgmQuasiIso_restrict {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    {M N : DifferentialGradedModule.{0, 0, 0} B} {f : M ⟶ N} :
    DGMQuasiIso ((restrictScalarsFunctor φ).map f) ↔ DGMQuasiIso f := Iff.rfl

lemma dgmQuasiIso_of_toFun_eq {A B : DifferentialGradedAlgebra.{0, 0} R}
    {M₁ N₁ : DifferentialGradedModule.{0, 0, 0} A} {f₁ : M₁ ⟶ N₁}
    {M₂ N₂ : DifferentialGradedModule.{0, 0, 0} B} {f₂ : M₂ ⟶ N₂}
    (h : DGMQuasiIso f₁) (eM : M₁.M ≃ₗ[R] M₂.M) (eN : N₁.M ≃ₗ[R] N₂.M)
    (heMg : ∀ n x, x ∈ M₁.grading n ↔ eM x ∈ M₂.grading n)
    (heNg : ∀ n y, y ∈ N₁.grading n ↔ eN y ∈ N₂.grading n)
    (heMd : ∀ x, eM (M₁.d x) = M₂.d (eM x))
    (heNd : ∀ y, eN (N₁.d y) = N₂.d (eN y))
    (hef : ∀ x, eN (f₁.toFun x) = f₂.toFun (eM x)) : DGMQuasiIso f₂ := by
  refine ⟨fun m y hy hdy ↦ ?_, fun m x hx hdx ⟨y, hy, hdy⟩ ↦ ?_⟩
  · have hy' : eN.symm y ∈ N₁.grading m := (heNg m _).2 (by simpa using hy)
    have hdy' : N₁.d (eN.symm y) = 0 := eN.injective (by rw [map_zero, heNd, eN.apply_symm_apply, hdy])
    obtain ⟨x, z, hxm, hdx, hzm, hdz⟩ := h.1 m _ hy' hdy'
    refine ⟨eM x, eN z, (heMg m x).1 hxm, by rw [← heMd, hdx, map_zero],
      (heNg (m - 1) z).1 hzm, by rw [← heNd, hdz, map_sub, hef, eN.apply_symm_apply]⟩
  · have hx' : eM.symm x ∈ M₁.grading (m + 1) := (heMg _ _).2 (by simpa using hx)
    have hdx' : M₁.d (eM.symm x) = 0 := eM.injective (by rw [map_zero, heMd, eM.apply_symm_apply, hdx])
    have hy' : eN.symm y ∈ N₁.grading m := (heNg _ _).2 (by simpa using hy)
    have hdy' : N₁.d (eN.symm y) = f₁.toFun (eM.symm x) :=
      eN.injective (by rw [heNd, eN.apply_symm_apply, hdy, hef, eM.apply_symm_apply])
    obtain ⟨u, hum, hdu⟩ := h.2 m _ hx' hdx' ⟨_, hy', hdy'⟩
    exact ⟨eM u, (heMg m u).1 hum, by rw [← heMd, hdu, eM.apply_symm_apply]⟩

/-- Retract of a quasi-isomorphism (with strict commuting squares) is a quasi-isomorphism. -/
lemma dgmQuasiIso_of_retract {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N M' N' : DifferentialGradedModule.{0, 0, 0} A}
    {f : M ⟶ N} {f' : M' ⟶ N'}
    (iM : M ⟶ M') (rM : M' ⟶ M) (hiM : Homotopic (iM ≫ rM) (𝟙 M))
    (iN : N ⟶ N') (rN : N' ⟶ N) (hiN : Homotopic (iN ≫ rN) (𝟙 N))
    (h1 : Homotopic (f ≫ iN) (iM ≫ f'))
    (h2 : Homotopic (f' ≫ rN) (rM ≫ f))
    (hf' : DGMQuasiIso f') : DGMQuasiIso f := by
  obtain ⟨sM⟩ := hiM; obtain ⟨sN⟩ := hiN; obtain ⟨s1⟩ := h1; obtain ⟨s2⟩ := h2
  have hd : ∀ {X Y : DifferentialGradedModule.{0, 0, 0} A} (g : X ⟶ Y) (x : X.M),
      Y.d (g.toFun x) = g.toFun (X.d x) := fun {X Y} g x ↦
    (congrArg (fun k : X.M →ₗ[R] Y.M ↦ k x) g.map_d).symm
  refine ⟨fun m y hy hdy ↦ ?_, fun m x hx hdx ⟨y, hy, hdy⟩ ↦ ?_⟩
  · obtain ⟨x', h', hx'm, hdx', hh'm, hdh'⟩ := hf'.1 m (iN.toFun y) (iN.map_grading m y hy)
      (by rw [hd, hdy, map_zero])
    refine ⟨rM.toFun x', rN.toFun h' + sN.toLinearMap y - s2.toLinearMap x',
      rM.map_grading m x' hx'm, by rw [hd, hdx', map_zero],
      sub_mem (add_mem (rN.map_grading _ _ hh'm) (sN.map_grading m y hy)) (s2.map_grading m x' hx'm), ?_⟩
    have hsN := sN.homotopy_eq y
    change rN.toFun (iN.toFun y) - y = N.d (sN.toLinearMap y) + sN.toLinearMap (N.d y) at hsN
    rw [hdy, map_zero, add_zero] at hsN
    have hs2 := s2.homotopy_eq x'
    change rN.toFun (f'.toFun x') - f.toFun (rM.toFun x') =
      N.d (s2.toLinearMap x') + s2.toLinearMap (M'.d x') at hs2
    rw [hdx', map_zero, add_zero] at hs2
    rw [map_sub, map_add, hd, hdh', map_sub, ← hsN, ← hs2]; abel
  · have hy' : N'.d (iN.toFun y - s1.toLinearMap x) = f'.toFun (iM.toFun x) := by
      have hs1 := s1.homotopy_eq x
      change iN.toFun (f.toFun x) - f'.toFun (iM.toFun x) =
        N'.d (s1.toLinearMap x) + s1.toLinearMap (M.d x) at hs1
      rw [hdx, map_zero, add_zero] at hs1
      rw [map_sub, hd, hdy, ← hs1]; abel
    obtain ⟨u', hu'm, hdu'⟩ := hf'.2 m (iM.toFun x) (iM.map_grading _ x hx)
      (by rw [hd, hdx, map_zero])
      ⟨iN.toFun y - s1.toLinearMap x, sub_mem (iN.map_grading m y hy)
        (by simpa [add_sub_cancel_right] using s1.map_grading (m + 1) x hx), hy'⟩
    have hsM := sM.homotopy_eq x
    change rM.toFun (iM.toFun x) - x = M.d (sM.toLinearMap x) + sM.toLinearMap (M.d x) at hsM
    rw [hdx, map_zero, add_zero] at hsM
    refine ⟨rM.toFun u' - sM.toLinearMap x, sub_mem (rM.map_grading m u' hu'm)
      (by simpa [add_sub_cancel_right] using sM.map_grading (m + 1) x hx), ?_⟩
    rw [map_sub, hd, hdu', ← hsM]; abel

/-- Degreewise five-lemma for a morphism of short exact sequences of DG modules. -/
lemma dgmQuasiIso_of_shortExact {A : DifferentialGradedAlgebra.{0, 0} R}
    {M₁ M₂ M₃ N₁ N₂ N₃ : DifferentialGradedModule.{0, 0, 0} A}
    (iM : M₁ ⟶ M₂) (pM : M₂ ⟶ M₃) (iN : N₁ ⟶ N₂) (pN : N₂ ⟶ N₃)
    (hiM : Function.Injective iM.toFun)
    (hpM : ∀ n z, z ∈ M₃.grading n → ∃ y ∈ M₂.grading n, pM.toFun y = z)
    (hexM : ∀ y, pM.toFun y = 0 ↔ ∃ x, iM.toFun x = y)
    (hgrM : ∀ n x, iM.toFun x ∈ M₂.grading n → x ∈ M₁.grading n)
    (hiN : Function.Injective iN.toFun)
    (hpN : ∀ n z, z ∈ N₃.grading n → ∃ y ∈ N₂.grading n, pN.toFun y = z)
    (hexN : ∀ y, pN.toFun y = 0 ↔ ∃ x, iN.toFun x = y)
    (hgrN : ∀ n x, iN.toFun x ∈ N₂.grading n → x ∈ N₁.grading n)
    (f₁ : M₁ ⟶ N₁) (f₂ : M₂ ⟶ N₂) (f₃ : M₃ ⟶ N₃)
    (hsq1 : iM ≫ f₂ = f₁ ≫ iN) (hsq2 : pM ≫ f₃ = f₂ ≫ pN)
    (hf₁ : DGMQuasiIso f₁) (hf₃ : DGMQuasiIso f₃) : DGMQuasiIso f₂ := by
  have hd_iM : ∀ x, M₂.d (iM.toFun x) = iM.toFun (M₁.d x) := fun x ↦
    (congrArg (fun g : M₁.M →ₗ[R] M₂.M ↦ g x) iM.map_d).symm
  have hd_pM : ∀ y, M₃.d (pM.toFun y) = pM.toFun (M₂.d y) := fun y ↦
    (congrArg (fun g : M₂.M →ₗ[R] M₃.M ↦ g y) pM.map_d).symm
  have hd_iN : ∀ x, N₂.d (iN.toFun x) = iN.toFun (N₁.d x) := fun x ↦
    (congrArg (fun g : N₁.M →ₗ[R] N₂.M ↦ g x) iN.map_d).symm
  have hd_pN : ∀ y, N₃.d (pN.toFun y) = pN.toFun (N₂.d y) := fun y ↦
    (congrArg (fun g : N₂.M →ₗ[R] N₃.M ↦ g y) pN.map_d).symm
  have hd_f₁ : ∀ x, N₁.d (f₁.toFun x) = f₁.toFun (M₁.d x) := fun x ↦
    (congrArg (fun g : M₁.M →ₗ[R] N₁.M ↦ g x) f₁.map_d).symm
  have hd_f₂ : ∀ y, N₂.d (f₂.toFun y) = f₂.toFun (M₂.d y) := fun y ↦
    (congrArg (fun g : M₂.M →ₗ[R] N₂.M ↦ g y) f₂.map_d).symm
  have hd_f₃ : ∀ z, N₃.d (f₃.toFun z) = f₃.toFun (M₃.d z) := fun z ↦
    (congrArg (fun g : M₃.M →ₗ[R] N₃.M ↦ g z) f₃.map_d).symm
  have h1 : ∀ x, f₂.toFun (iM.toFun x) = iN.toFun (f₁.toFun x) := fun x ↦
    congrArg (fun g : M₁ ⟶ N₂ ↦ g.toFun x) hsq1
  have h2 : ∀ y, f₃.toFun (pM.toFun y) = pN.toFun (f₂.toFun y) := fun y ↦
    congrArg (fun g : M₂ ⟶ N₃ ↦ g.toFun y) hsq2
  have hddM2 : ∀ y, M₂.d (M₂.d y) = 0 := fun y ↦ congrArg (fun g : M₂.M →ₗ[R] M₂.M ↦ g y) M₂.d_comp_d
  have hddN2 : ∀ y, N₂.d (N₂.d y) = 0 := fun y ↦ congrArg (fun g : N₂.M →ₗ[R] N₂.M ↦ g y) N₂.d_comp_d
  refine ⟨fun m y hy hdy ↦ ?_, fun m x hx hdx ⟨y, hy, hdy⟩ ↦ ?_⟩
  · -- Surjectivity on `H^m`
    obtain ⟨z, c, hzm, hdz, hcm, hdc⟩ := hf₃.1 m (pN.toFun y) (pN.map_grading m y hy) (by rw [hd_pN, hdy, map_zero])
    obtain ⟨x₀, hx₀m, hpx₀⟩ := hpM m z hzm
    obtain ⟨b, hbm, hpb⟩ := hpN (m - 1) c hcm
    have hpx₀_d : pM.toFun (M₂.d x₀) = 0 := by rw [← hd_pM, hpx₀, hdz]
    obtain ⟨a, hia⟩ := (hexM _).1 hpx₀_d
    have ham : a ∈ M₁.grading (m + 1) := hgrM _ _ (hia.symm ▸ M₂.d_mem m x₀ hx₀m)
    have hda : M₁.d a = 0 := hiM (by rw [map_zero, ← hd_iM, hia, hddM2])
    have hp_diff : pN.toFun (f₂.toFun x₀ - y - N₂.d b) = 0 := by
      rw [map_sub, map_sub, ← h2, hpx₀, ← hd_pN, hpb, hdc, sub_self]
    obtain ⟨w, hiw⟩ := (hexN _).1 hp_diff
    have hwm : w ∈ N₁.grading m := hgrN _ _ (hiw.symm ▸ sub_mem (sub_mem (f₂.map_grading m x₀ hx₀m) hy)
      (by simpa [sub_add_cancel] using N₂.d_mem (m - 1) b hbm))
    have hdw : N₁.d w = f₁.toFun a := hiN (by
      rw [← hd_iN, hiw, map_sub, map_sub, hddN2, sub_zero, hdy, sub_zero, hd_f₂, ← hia, h1])
    obtain ⟨a', ha'm, hda'⟩ := hf₁.2 m a ham hda ⟨w, hwm, hdw⟩
    let x₁ := x₀ - iM.toFun a'
    have hx₁m : x₁ ∈ M₂.grading m := sub_mem hx₀m (iM.map_grading m a' ha'm)
    have hdx₁ : M₂.d x₁ = 0 := by rw [map_sub, hd_iM, hda', hia, sub_self]
    have hdw' : N₁.d (w - f₁.toFun a') = 0 := by rw [map_sub, hdw, hd_f₁, hda', sub_self]
    obtain ⟨u, v, hum, hdu, hvm, hdv⟩ := hf₁.1 m (w - f₁.toFun a') (sub_mem hwm (f₁.map_grading m a' ha'm)) hdw'
    refine ⟨x₁ - iM.toFun u, b - iN.toFun v, sub_mem hx₁m (iM.map_grading m u hum),
      by rw [map_sub, hdx₁, hd_iM, hdu, map_zero, sub_self],
      sub_mem hbm (iN.map_grading (m - 1) v hvm), ?_⟩
    rw [map_sub, map_sub, h1, hd_iN, hdv, map_sub, map_sub]
    have hhiw : f₂.toFun x₀ - y - N₂.d b = iN.toFun w := hiw.symm
    have h1' : f₂.toFun (x₀ - iM.toFun a') = f₂.toFun x₀ - iN.toFun (f₁.toFun a') := by rw [map_sub, h1]
    exact sub_eq_zero.mp (by
      dsimp only [x₁]; rw [h1', ← hhiw]
      abel)
  · -- Injectivity on `H^{m+1}`
    obtain ⟨z, hzm, hdz⟩ := hf₃.2 m (pM.toFun x) (pM.map_grading _ x hx)
      (by rw [hd_pM, hdx, map_zero]) ⟨pN.toFun y, pN.map_grading _ y hy, by rw [hd_pN, hdy, h2]⟩
    obtain ⟨u₀, hu₀m, hpu₀⟩ := hpM m z hzm
    have hpx' : pM.toFun (x - M₂.d u₀) = 0 := by rw [map_sub, ← hd_pM, hpu₀, hdz, sub_self]
    obtain ⟨a, hia⟩ := (hexM _).1 hpx'
    have ham : a ∈ M₁.grading (m + 1) := hgrM _ _ (hia.symm ▸ sub_mem hx (M₂.d_mem m u₀ hu₀m))
    have hda : M₁.d a = 0 := hiM (by rw [map_zero, ← hd_iM, hia, map_sub, hdx, hddM2, sub_self])
    have hpd : N₃.d (pN.toFun (y - f₂.toFun u₀)) = 0 := by
      rw [hd_pN, map_sub, hdy, hd_f₂, ← map_sub, ← h2, ← hia, (hexM _).2 ⟨a, rfl⟩, map_zero]
    obtain ⟨c, d', hcm, hdc, hd'm, hdd'⟩ := hf₃.1 m (pN.toFun (y - f₂.toFun u₀))
      (pN.map_grading _ _ (sub_mem hy (f₂.map_grading _ _ hu₀m))) hpd
    obtain ⟨c0, hc0m, hpc0⟩ := hpM m c hcm
    obtain ⟨e, hem, hpe⟩ := hpN (m - 1) d' hd'm
    have hpc0_d : pM.toFun (M₂.d c0) = 0 := by rw [← hd_pM, hpc0, hdc]
    obtain ⟨q, hiq⟩ := (hexM _).1 hpc0_d
    have hqm : q ∈ M₁.grading (m + 1) := hgrM _ _ (hiq.symm ▸ M₂.d_mem m c0 hc0m)
    have hp_rem : pN.toFun (y - f₂.toFun u₀ - f₂.toFun c0 + N₂.d e) = 0 := by
      rw [map_add, map_sub, ← h2, hpc0, ← hd_pN, hpe, hdd']; abel
    obtain ⟨w, hiw⟩ := (hexN _).1 hp_rem
    have hwm : w ∈ N₁.grading m := hgrN _ _ (hiw.symm ▸ add_mem
      (sub_mem (sub_mem hy (f₂.map_grading _ _ hu₀m)) (f₂.map_grading _ _ hc0m))
      (by simpa [sub_add_cancel] using N₂.d_mem (m - 1) e hem))
    have hdw : N₁.d w = f₁.toFun (a - q) := hiN (by
      rw [← hd_iN, hiw, map_add, map_sub, map_sub, hddN2, add_zero, hdy, hd_f₂, hd_f₂,
        map_sub, map_sub, ← h1, ← h1, hia, hiq, map_sub])
    obtain ⟨a', ha'm, hda'⟩ := hf₁.2 m (a - q) (sub_mem ham hqm)
      (hiM (by rw [map_zero, ← hd_iM, map_sub, hia, hiq, map_sub, map_sub, hdx, hddM2, hddM2]; abel))
      ⟨w, hwm, hdw⟩
    refine ⟨u₀ + c0 + iM.toFun a', add_mem (add_mem hu₀m hc0m) (iM.map_grading _ _ ha'm), ?_⟩
    rw [map_add, map_add, hd_iM, hda', map_sub, hia, hiq]; abel

lemma exists_rightOrthogonal_acyclic {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) :
    ∃ (I : DifferentialGradedModule.{0, 0, 0} A) (ι : M ⟶ I),
      DGMQuasiIso ι ∧ (acyclic' A).rightOrthogonal ((toHomotopyCategory A).obj I) := by
  obtain ⟨I, ι, hι, ⟨hPI⟩⟩ := exists_propertyI_resolution A M
  exact ⟨I, ι, dgmQuasiIso_of_quasiIso hι, rightOrthogonal_acyclic_of_propertyI hPI⟩

/-- A cochain complex of `R`-modules built from a `ℤ`-graded family `(F n)_{n : ℤ}` with a
degree-`+1` differential `dF n : F n →ₗ[R] F (n + 1)` squaring to zero, packaged as a right DG
module over `groundDGA R`. -/
def groundDGM {F : ℤ → Type} [∀ n, AddCommGroup (F n)] [∀ n, Module R (F n)]
    (dF : ∀ n, F n →ₗ[R] F (n + 1)) (hdd : ∀ n x, dF (n + 1) (dF n x) = 0) :
    DifferentialGradedModule.{0, 0, 0} (groundDGA R) :=
  let φ : (groundDGA R).Aᵐᵒᵖ →+* Module.End R (⨁ n, F n) :=
    { toFun := fun r ↦ ((unop r : R)) • LinearMap.id
      map_one' := by ext x; simp
      map_mul' := fun x y ↦ LinearMap.ext fun z ↦ by
        change ((unop y : R) * (unop x : R)) • z = (unop x : R) • ((unop y : R) • z)
        rw [mul_comm, mul_smul]
      map_zero' := by ext x; simp
      map_add' := fun x y ↦ by ext z; simp [add_smul] }
  letI : Module (groundDGA R).Aᵐᵒᵖ (⨁ n, F n) := Module.compHom (⨁ n, F n) φ
  letI : IsScalarTower R (groundDGA R).Aᵐᵒᵖ (⨁ n, F n) := ⟨fun c r x ↦ by
    change φ (c • r) x = c • φ r x
    change ((unop (c • r) : R)) • x = c • ((unop r : R) • x)
    rw [MulOpposite.unop_smul, smul_eq_mul, mul_smul]⟩
  { M := ⨁ n, F n
    grading := DirectSum.rangeGrading R F
    decomposition := DirectSum.rangeGradingDecomposition R F
    d := DirectSum.toModule R ℤ _ fun n ↦ (DirectSum.lof R ℤ F (n + 1)).comp (dF n)
    d_comp_d := LinearMap.ext fun x ↦ by
      induction x using DirectSum.induction_on with
      | zero => simp
      | of n v =>
        rw [← DirectSum.lof_eq_of R]
        simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.zero_apply, hdd n v, map_zero]
      | add u v hu hv => simp [map_add, hu, hv]
    d_mem := fun n x hx ↦ by
      obtain ⟨v, rfl⟩ := hx
      exact ⟨dF n v, by simp only [DirectSum.toModule_lof, LinearMap.comp_apply]⟩
    smul_mem := fun n m x r hx hr ↦ by
      by_cases hm : m = 0
      · subst hm; rw [add_zero]
        change (show R from r) • x ∈ DirectSum.rangeGrading R F n
        exact Submodule.smul_mem _ _ hx
      · have hr0 : r = 0 := ground_eq_zero hm hr
        rw [hr0, MulOpposite.op_zero, zero_smul]; exact Submodule.zero_mem _
    leibniz := fun n m x r _ hr ↦ by
      by_cases hm : m = 0
      · subst hm
        change DirectSum.toModule R ℤ _ _ ((show R from r) • x) =
          (show R from r) • DirectSum.toModule R ℤ _ _ x +
          (n.negOnePow : ℤ) • ((show R from (groundDGA R).d r) • x)
        rw [show (groundDGA R).d r = 0 from rfl, map_smul,
          show (show R from (0 : (groundDGA R).A)) = 0 from rfl,
          zero_smul, smul_zero, add_zero]
      · have hr0 : r = 0 := ground_eq_zero hm hr
        rw [hr0, map_zero, MulOpposite.op_zero, zero_smul, map_zero, zero_smul, smul_zero, add_zero] }

/-- Degreewise graded map between two `groundDGM`s. -/
def groundDGMMap {F G : ℤ → Type} [∀ n, AddCommGroup (F n)] [∀ n, Module R (F n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module R (G n)]
    {dF : ∀ n, F n →ₗ[R] F (n + 1)} {hddF : ∀ n x, dF (n + 1) (dF n x) = 0}
    {dG : ∀ n, G n →ₗ[R] G (n + 1)} {hddG : ∀ n x, dG (n + 1) (dG n x) = 0}
    (φ : ∀ n, F n →ₗ[R] G n) (hφd : ∀ n x, φ (n + 1) (dF n x) = dG n (φ n x)) :
    groundDGM dF hddF ⟶ groundDGM dG hddG where
  toFun := DirectSum.toModule R ℤ _ fun n ↦ (DirectSum.lof R ℤ G n).comp (φ n)
  map_smul x r := map_smul (DirectSum.toModule R ℤ _ _) (show R from r) x
  map_grading n x hx := by
    obtain ⟨v, rfl⟩ := hx
    exact ⟨φ n v, by
      change DirectSum.lof R ℤ G n (φ n v) =
        DirectSum.toModule R ℤ (⨁ i, G i) (fun k ↦ (DirectSum.lof R ℤ G k).comp (φ k)) (DirectSum.lof R ℤ F n v)
      rw [DirectSum.toModule_lof, LinearMap.comp_apply]⟩
  map_d := LinearMap.ext fun x ↦ by
    change DirectSum.toModule R ℤ (⨁ i, G i) (fun k ↦ (DirectSum.lof R ℤ G k).comp (φ k))
        (DirectSum.toModule R ℤ (⨁ i, F i) (fun k ↦ (DirectSum.lof R ℤ F (k + 1)).comp (dF k)) x) =
      DirectSum.toModule R ℤ (⨁ i, G i) (fun k ↦ (DirectSum.lof R ℤ G (k + 1)).comp (dG k))
        (DirectSum.toModule R ℤ (⨁ i, G i) (fun k ↦ (DirectSum.lof R ℤ G k).comp (φ k)) x)
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n v =>
      rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof, LinearMap.comp_apply,
        DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.toModule_lof,
        LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.comp_apply, hφd n v]
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

lemma groundDGM_of_mem {F : ℤ → Type} [∀ n, AddCommGroup (F n)] [∀ n, Module R (F n)]
    {dF : ∀ n, F n →ₗ[R] F (n + 1)} {hdd : ∀ n x, dF (n + 1) (dF n x) = 0}
    (n : ℤ) (v : F n) :
    DirectSum.of F n v ∈ (groundDGM dF hdd).grading n := ⟨v, rfl⟩

lemma groundDGM_of_d {F : ℤ → Type} [∀ n, AddCommGroup (F n)] [∀ n, Module R (F n)]
    {dF : ∀ n, F n →ₗ[R] F (n + 1)} {hdd : ∀ n x, dF (n + 1) (dF n x) = 0}
    (n : ℤ) (v : F n) :
    (groundDGM dF hdd).d (DirectSum.of F n v) = DirectSum.of F (n + 1) (dF n v) := by
  change DirectSum.toModule R ℤ (⨁ i, F i) (fun k ↦ (DirectSum.lof R ℤ F (k + 1)).comp (dF k))
      (DirectSum.lof R ℤ F n v) = DirectSum.lof R ℤ F (n + 1) (dF n v)
  rw [DirectSum.toModule_lof, LinearMap.comp_apply]

lemma groundDGMMap_of {F G : ℤ → Type} [∀ n, AddCommGroup (F n)] [∀ n, Module R (F n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module R (G n)]
    {dF : ∀ n, F n →ₗ[R] F (n + 1)} {hddF : ∀ n x, dF (n + 1) (dF n x) = 0}
    {dG : ∀ n, G n →ₗ[R] G (n + 1)} {hddG : ∀ n x, dG (n + 1) (dG n x) = 0}
    (φ : ∀ n, F n →ₗ[R] G n) (hφd : ∀ n x, φ (n + 1) (dF n x) = dG n (φ n x))
    (n : ℤ) (v : F n) :
    (groundDGMMap (R := R) (dF := dF) (hddF := hddF) (dG := dG) (hddG := hddG) φ hφd).toFun
      (DirectSum.of F n v) = DirectSum.of G n (φ n v) := by
  change DirectSum.toModule R ℤ (⨁ i, G i) (fun k ↦ (DirectSum.lof R ℤ G k).comp (φ k))
      (DirectSum.lof R ℤ F n v) = DirectSum.lof R ℤ G n (φ n v)
  rw [DirectSum.toModule_lof, LinearMap.comp_apply]

/-- The Hom complex `⨁_n HomogeneousMap B N P n` as a right DG module over `groundDGA R`. -/
abbrev homDGM (B : DifferentialGradedAlgebra.{0, 0} R)
    (N P : DifferentialGradedModule.{0, 0, 0} B) :
    DifferentialGradedModule.{0, 0, 0} (groundDGA R) :=
  groundDGM (fun n ↦ homogeneousMapDifferentialₗ B (L := N) (M := P) n)
    (fun n f ↦ by
      refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
      simp only [homogeneousMapDifferentialₗ, LinearMap.coe_mk, AddHom.coe_mk,
        homogeneousMapDifferential, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.zero_apply, map_sub, map_smul, smul_sub]
      have hdP := LinearMap.congr_fun P.d_comp_d (f.val x)
      have hdN := LinearMap.congr_fun N.d_comp_d x
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdP hdN
      have hgs : ∀ (z : ℤ) (v : P.M), DifferentialGraded.gradedSign R z • v = (z.negOnePow : ℤ) • v :=
        fun z v ↦ by
          rw [DifferentialGraded.gradedSign, ← Int.cast_smul_eq_zsmul R]
          rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · have h1 : ((k + k).negOnePow : ℤ) = 1 := by
              rw [dlp_negOnePow_eq (b := 0) ⟨k, by ring⟩]; rfl
            have h2 : Even (k + k).natAbs := ⟨k.natAbs, by omega⟩
            rw [h1, Int.cast_one, one_smul, h2.neg_one_pow, one_smul]
          · have h1 : ((2 * k + 1).negOnePow : ℤ) = -1 := by
              rw [dlp_negOnePow_eq (b := 1) ⟨k, by ring⟩]; rfl
            have h2 : Odd (2 * k + 1).natAbs := ⟨(2 * k + 1).natAbs / 2, by omega⟩
            rw [h1, Int.cast_neg, Int.cast_one, h2.neg_one_pow]
      rw [hdP, hdN, map_zero, smul_zero, smul_zero, sub_zero, zero_sub, hgs, hgs,
        Int.negOnePow_succ, Units.val_neg, neg_smul, sub_neg_eq_add, neg_add_cancel]; rfl)

/-- Precomposition on `homDGM` along `f : N₁ ⟶ N₂`. -/
def homDGMPrecomp {B : DifferentialGradedAlgebra.{0, 0} R}
    {N₁ N₂ P : DifferentialGradedModule.{0, 0, 0} B} (f : N₁ ⟶ N₂) :
    homDGM B N₂ P ⟶ homDGM B N₁ P :=
  groundDGMMap
    (fun n ↦
      { toFun := fun g ↦ ⟨g.val.comp f.toFun, fun i x hx ↦ g.property.1 i _ (f.map_grading i x hx),
          fun b x ↦ by simp only [LinearMap.comp_apply, f.map_smul, g.property.2]⟩
        map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
        map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl) })
    (fun n g ↦ Subtype.ext (LinearMap.ext fun x ↦ by
      change P.d (g.val (f.toFun x)) - DifferentialGraded.gradedSign R n • g.val (N₂.d (f.toFun x)) =
        P.d (g.val (f.toFun x)) - DifferentialGraded.gradedSign R n • g.val (f.toFun (N₁.d x))
      rw [show N₂.d (f.toFun x) = f.toFun (N₁.d x) from
        (congrArg (fun h : N₁.M →ₗ[R] N₂.M ↦ h x) f.map_d).symm]))

lemma homDGMPrecomp_of {B : DifferentialGradedAlgebra.{0, 0} R}
    {N₁ N₂ P : DifferentialGradedModule.{0, 0, 0} B} (f : N₁ ⟶ N₂)
    (n : ℤ) (g : HomogeneousMap B N₂ P n) :
    (homDGMPrecomp f).toFun (DirectSum.of (fun k ↦ ↥(HomogeneousMap B N₂ P k)) n g) =
      DirectSum.of (fun k ↦ ↥(HomogeneousMap B N₁ P k)) n
        ⟨g.val.comp f.toFun, fun i x hx ↦ g.property.1 i _ (f.map_grading i x hx),
         fun b x ↦ by simp only [LinearMap.comp_apply, f.map_smul, g.property.2]⟩ := by
  dsimp only [homDGMPrecomp, groundDGMMap]
  rw [← DirectSum.lof_eq_of R]
  exact DirectSum.toModule_lof (M := fun k ↦ ↥(HomogeneousMap B N₂ P k)) R n g

/-- Postcomposition on `homDGM` along `g : P₁ ⟶ P₂`. -/
def homDGMPostcomp {B : DifferentialGradedAlgebra.{0, 0} R}
    {N P₁ P₂ : DifferentialGradedModule.{0, 0, 0} B} (g : P₁ ⟶ P₂) :
    homDGM B N P₁ ⟶ homDGM B N P₂ :=
  groundDGMMap
    (fun n ↦
      { toFun := fun f ↦ ⟨g.toFun.comp f.val, fun i x hx ↦ g.map_grading _ _ (f.property.1 i x hx),
          fun b x ↦ by simp only [LinearMap.comp_apply, f.property.2, g.map_smul]⟩
        map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ map_add g.toFun _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ map_smul g.toFun _ _) })
    (fun n f ↦ Subtype.ext (LinearMap.ext fun x ↦ by
      change g.toFun (P₁.d (f.val x) - DifferentialGraded.gradedSign R n • f.val (N.d x)) =
        P₂.d (g.toFun (f.val x)) - DifferentialGraded.gradedSign R n • g.toFun (f.val (N.d x))
      rw [map_sub, map_smul, show P₂.d (g.toFun (f.val x)) = g.toFun (P₁.d (f.val x)) from
        (congrArg (fun h : P₁.M →ₗ[R] P₂.M ↦ h _) g.map_d).symm]))

lemma homDGMPostcomp_of {B : DifferentialGradedAlgebra.{0, 0} R}
    {N P₁ P₂ : DifferentialGradedModule.{0, 0, 0} B} (g : P₁ ⟶ P₂)
    (n : ℤ) (f : HomogeneousMap B N P₁ n) :
    (homDGMPostcomp g).toFun (DirectSum.of (fun k ↦ ↥(HomogeneousMap B N P₁ k)) n f) =
      DirectSum.of (fun k ↦ ↥(HomogeneousMap B N P₂ k)) n
        ⟨g.toFun.comp f.val, fun i x hx ↦ g.map_grading _ _ (f.property.1 i x hx),
         fun b x ↦ by simp only [LinearMap.comp_apply, f.property.2, g.map_smul]⟩ := by
  dsimp only [homDGMPostcomp, groundDGMMap]
  rw [← DirectSum.lof_eq_of R]
  exact DirectSum.toModule_lof (M := fun k ↦ ↥(HomogeneousMap B N P₁ k)) R n f

lemma homDGMPrecomp_comp_postcomp {B : DifferentialGradedAlgebra.{0, 0} R}
    {N₁ N₂ P₁ P₂ : DifferentialGradedModule.{0, 0, 0} B} (f : N₁ ⟶ N₂) (g : P₁ ⟶ P₂) :
    homDGMPrecomp f ≫ homDGMPostcomp g = homDGMPostcomp g ≫ homDGMPrecomp f :=
  DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n h =>
      change (homDGMPostcomp g).toFun ((homDGMPrecomp f).toFun (DirectSum.of _ n h)) =
        (homDGMPrecomp f).toFun ((homDGMPostcomp g).toFun (DirectSum.of _ n h))
      unfold homDGMPrecomp homDGMPostcomp
      rw [groundDGMMap_of, groundDGMMap_of, groundDGMMap_of, groundDGMMap_of]; rfl
    | add u v hu hv => simp [map_add, hu, hv])

lemma homDGMPrecomp_id {B : DifferentialGradedAlgebra.{0, 0} R}
    (N P : DifferentialGradedModule.{0, 0, 0} B) :
    homDGMPrecomp (P := P) (𝟙 N) = 𝟙 (homDGM B N P) :=
  DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n h =>
      change (homDGMPrecomp (P := P) (𝟙 N)).toFun (DirectSum.of (fun k ↦ ↥(HomogeneousMap B N P k)) n h) =
        DirectSum.of (fun k ↦ ↥(HomogeneousMap B N P k)) n h
      rw [homDGMPrecomp, groundDGMMap_of]; rfl
    | add u v hu hv => simp [map_add, hu, hv])

lemma homDGMPrecomp_comp {B : DifferentialGradedAlgebra.{0, 0} R}
    {N₁ N₂ N₃ P : DifferentialGradedModule.{0, 0, 0} B} (f : N₁ ⟶ N₂) (g : N₂ ⟶ N₃) :
    homDGMPrecomp (P := P) (f ≫ g) = homDGMPrecomp g ≫ homDGMPrecomp f :=
  DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n h =>
      change (homDGMPrecomp (P := P) (f ≫ g)).toFun (DirectSum.of (fun k ↦ ↥(HomogeneousMap B N₃ P k)) n h) =
        (homDGMPrecomp f).toFun ((homDGMPrecomp g).toFun (DirectSum.of (fun k ↦ ↥(HomogeneousMap B N₃ P k)) n h))
      unfold homDGMPrecomp
      rw [groundDGMMap_of, groundDGMMap_of, groundDGMMap_of]; rfl
    | add u v hu hv => simp [map_add, hu, hv])

lemma homDGMPrecomp_homotopic {B : DifferentialGradedAlgebra.{0, 0} R}
    {N₁ N₂ P : DifferentialGradedModule.{0, 0, 0} B} {f₁ f₂ : N₁ ⟶ N₂} (hh : Homotopic f₁ f₂) :
    Homotopic (homDGMPrecomp (P := P) f₁) (homDGMPrecomp (P := P) f₂) := by
  obtain ⟨h⟩ := hh
  let sR : (homDGM B N₂ P).M →ₗ[R] (homDGM B N₁ P).M :=
    DirectSum.toModule R ℤ _ fun n ↦
      (DirectSum.lof R ℤ (fun k ↦ ↥(HomogeneousMap B N₁ P k)) (n - 1)).comp
        ({ toFun := fun g ↦
            ⟨(DifferentialGraded.gradedSign R n) • (g.val.comp (h.toLinearMap.restrictScalars R)),
             fun i x hx ↦ Submodule.smul_mem _ _ (by
               have := g.property.1 (i - 1) (h.toLinearMap x) (h.map_grading i x hx)
               rwa [show i - 1 + n = i + (n - 1) from by omega] at this),
             fun b x ↦ by
               change (DifferentialGraded.gradedSign R n) • g.val (h.toLinearMap (op b • x)) =
                 op b • ((DifferentialGraded.gradedSign R n) • g.val (h.toLinearMap x))
               rw [h.toLinearMap.map_smul, g.property.2, smul_comm]⟩
           map_add' := fun g₁ g₂ ↦ Subtype.ext (LinearMap.ext fun y ↦
             smul_add (DifferentialGraded.gradedSign R n) (g₁.val (h.toLinearMap y)) (g₂.val (h.toLinearMap y)))
           map_smul' := fun c g ↦ Subtype.ext (LinearMap.ext fun y ↦
             smul_comm (DifferentialGraded.gradedSign R n) c (g.val (h.toLinearMap y))) } :
          ↥(HomogeneousMap B N₂ P n) →ₗ[R] ↥(HomogeneousMap B N₁ P (n - 1)))
  let sL : (homDGM B N₂ P).M →ₗ[(groundDGA R).Aᵐᵒᵖ] (homDGM B N₁ P).M :=
    { toFun := sR
      map_add' := sR.map_add
      map_smul' := fun r x ↦ by
        change sR ((show R from unop r) • x) = (show R from unop r) • sR x
        exact sR.map_smul _ x }
  refine ⟨⟨sL,
    fun n x hx ↦ by
      obtain ⟨g, rfl⟩ := hx
      exact ⟨_, by
        change DirectSum.lof R ℤ (fun k ↦ ↥(HomogeneousMap B N₁ P k)) (n - 1) _ =
          DirectSum.toModule R ℤ (⨁ k, ↥(HomogeneousMap B N₁ P k)) _
            (DirectSum.lof R ℤ (fun k ↦ ↥(HomogeneousMap B N₂ P k)) n g)
        rw [DirectSum.toModule_lof]; rfl⟩,
    fun x ↦ by
      change (homDGMPrecomp (P := P) f₁).toFun x - (homDGMPrecomp (P := P) f₂).toFun x =
        (homDGM B N₁ P).d (sR x) + sR ((homDGM B N₂ P).d x)
      induction x using DirectSum.induction_on with
      | zero => simp
      | add u v hu hv =>
        simp only [map_add] at hu hv ⊢
        rw [add_sub_add_comm, hu, hv]; abel
      | of n g =>
        have hgs : ∀ (z : ℤ) (v : P.M), DifferentialGraded.gradedSign R z • v = (z.negOnePow : ℤ) • v :=
          fun z v ↦ by
            rw [DifferentialGraded.gradedSign, ← Int.cast_smul_eq_zsmul R]
            rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · have h1 : ((k + k).negOnePow : ℤ) = 1 := by
                rw [dlp_negOnePow_eq (b := 0) ⟨k, by ring⟩]; rfl
              have h2 : Even (k + k).natAbs := ⟨k.natAbs, by omega⟩
              rw [h1, Int.cast_one, one_smul, h2.neg_one_pow, one_smul]
            · have h1 : ((2 * k + 1).negOnePow : ℤ) = -1 := by
                rw [dlp_negOnePow_eq (b := 1) ⟨k, by ring⟩]; rfl
              have h2 : Odd (2 * k + 1).natAbs := ⟨(2 * k + 1).natAbs / 2, by omega⟩
              rw [h1, Int.cast_neg, Int.cast_one, h2.neg_one_pow]
        have hcast : ∀ (a b : ℤ) (hab : a = b) (u : HomogeneousMap B N₁ P a) (v : HomogeneousMap B N₁ P b),
            u.val = v.val → DirectSum.of (fun k ↦ ↥(HomogeneousMap B N₁ P k)) a u =
              DirectSum.of (fun k ↦ ↥(HomogeneousMap B N₁ P k)) b v := by
          rintro a _ rfl u v huv; exact congrArg _ (Subtype.ext huv)
        let u1 : HomogeneousMap B N₁ P (n - 1) :=
          ⟨(DifferentialGraded.gradedSign R n) • (g.val.comp (h.toLinearMap.restrictScalars R)),
           fun i y hy ↦ Submodule.smul_mem _ _ (by
             have := g.property.1 (i - 1) (h.toLinearMap y) (h.map_grading i y hy)
             rwa [show i - 1 + n = i + (n - 1) from by omega] at this),
           fun b y ↦ by
             change (DifferentialGraded.gradedSign R n) • g.val (h.toLinearMap (op b • y)) =
               op b • ((DifferentialGraded.gradedSign R n) • g.val (h.toLinearMap y))
             rw [h.toLinearMap.map_smul, g.property.2, smul_comm]⟩
        let u2 : HomogeneousMap B N₁ P (n + 1 - 1) :=
          ⟨(DifferentialGraded.gradedSign R (n + 1)) • ((homogeneousMapDifferential B g).val.comp (h.toLinearMap.restrictScalars R)),
           fun i y hy ↦ Submodule.smul_mem _ _ (by
             have := (homogeneousMapDifferential B g).property.1 (i - 1) (h.toLinearMap y) (h.map_grading i y hy)
             rwa [show i - 1 + (n + 1) = i + (n + 1 - 1) from by omega] at this),
           fun b y ↦ by
             change (DifferentialGraded.gradedSign R (n + 1)) •
                 (homogeneousMapDifferential B g).val (h.toLinearMap (op b • y)) =
               op b • ((DifferentialGraded.gradedSign R (n + 1)) •
                 (homogeneousMapDifferential B g).val (h.toLinearMap y))
             rw [h.toLinearMap.map_smul, (homogeneousMapDifferential B g).property.2, smul_comm]⟩
        let v1 : HomogeneousMap B N₁ P n := homogeneousMapCongr (sub_add_cancel n 1) (homogeneousMapDifferential B u1)
        let v2 : HomogeneousMap B N₁ P n := homogeneousMapCongr (add_sub_cancel_right n 1) u2
        have hsr1 : sR (DirectSum.of (fun k ↦ ↥(HomogeneousMap B N₂ P k)) n g) =
            DirectSum.of (fun k ↦ ↥(HomogeneousMap B N₁ P k)) (n - 1) u1 := by
          change DirectSum.toModule R ℤ (⨁ k, ↥(HomogeneousMap B N₁ P k)) _
            (DirectSum.lof R ℤ (fun k ↦ ↥(HomogeneousMap B N₂ P k)) n g) = _
          rw [DirectSum.toModule_lof]; rfl
        have hsr2 : sR ((homDGM B N₂ P).d (DirectSum.of (fun k ↦ ↥(HomogeneousMap B N₂ P k)) n g)) =
            DirectSum.of (fun k ↦ ↥(HomogeneousMap B N₁ P k)) (n + 1 - 1) u2 := by
          rw [groundDGM_of_d]
          change DirectSum.toModule R ℤ (⨁ k, ↥(HomogeneousMap B N₁ P k)) _
            (DirectSum.lof R ℤ (fun k ↦ ↥(HomogeneousMap B N₂ P k)) (n + 1) _) = _
          rw [DirectSum.toModule_lof]; rfl
        rw [homDGMPrecomp, homDGMPrecomp, groundDGMMap_of, groundDGMMap_of, hsr1, groundDGM_of_d, hsr2]
        rw [hcast (n - 1 + 1) n (sub_add_cancel n 1) (homogeneousMapDifferentialₗ B (n - 1) u1) v1 rfl,
          hcast (n + 1 - 1) n (add_sub_cancel_right n 1) u2 v2 rfl,
          ← map_sub (DirectSum.of (fun k ↦ ↥(HomogeneousMap B N₁ P k)) n),
          ← map_add (DirectSum.of (fun k ↦ ↥(HomogeneousMap B N₁ P k)) n)]
        refine congrArg _ (Subtype.ext (LinearMap.ext fun y ↦ ?_))
        change g.val (f₁.toFun y) - g.val (f₂.toFun y) =
          (P.d ((DifferentialGraded.gradedSign R n) • g.val (h.toLinearMap y)) -
            DifferentialGraded.gradedSign R (n - 1) • ((DifferentialGraded.gradedSign R n) • g.val (h.toLinearMap (N₁.d y)))) +
          (DifferentialGraded.gradedSign R (n + 1)) •
            (P.d (g.val (h.toLinearMap y)) - DifferentialGraded.gradedSign R n • g.val (N₂.d (h.toLinearMap y)))
        simp only [hgs, map_zsmul, smul_sub, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
        have hs1 : (((n - 1 + n).negOnePow : ℤ)) = -1 := by
          rw [dlp_negOnePow_eq (b := 1) ⟨n - 1, by ring⟩]; rfl
        have hs2 : (((n + 1 + n).negOnePow : ℤ)) = -1 := by
          rw [dlp_negOnePow_eq (b := 1) ⟨n, by ring⟩]; rfl
        have hs3 : (((n + 1).negOnePow : ℤ)) = -(n.negOnePow : ℤ) := by
          rw [Int.negOnePow_succ, Units.val_neg]
        have hhe := congrArg g.val (h.homotopy_eq y)
        rw [map_sub, map_add] at hhe
        rw [hhe, hs1, hs2, hs3, neg_smul, neg_smul, one_zsmul, neg_smul, one_zsmul, sub_neg_eq_add, sub_neg_eq_add]
        abel⟩⟩

/-- Precomposition on `homDGM` along a quasi-isomorphism is a quasi-isomorphism when the target is
right-orthogonal to `acyclic' B`. -/
lemma homDGMPrecomp_quasiIso_of_rightOrthogonal {B : DifferentialGradedAlgebra.{0, 0} R}
    {N₁ N₂ I : DifferentialGradedModule.{0, 0, 0} B} (f : N₁ ⟶ N₂) (hf : DGMQuasiIso f)
    (hI : (acyclic' B).rightOrthogonal ((toHomotopyCategory B).obj I)) :
    DGMQuasiIso (homDGMPrecomp (P := I) f) := by
  haveI : IsIso ((toDerivedCategory' B).map f) :=
    isIso_q_map_toHomotopyCategory_map f (quasiIso_of_dgmQuasiIso hf)
  have hbij : ∀ n : ℤ, Function.Bijective (fun G : (toHomotopyCategory B).obj N₂ ⟶
      (toHomotopyCategory B).obj (shift I n) ↦ (toHomotopyCategory B).map f ≫ G) := fun n ↦ by
    have hIn : (acyclic' B).rightOrthogonal ((toHomotopyCategory B).obj (shift I n)) := by
      have hshift : (((toHomotopyCategory B).obj I)⟦n⟧) = (toHomotopyCategory B).obj (shift I n) :=
        CategoryTheory.Quotient.functor_obj_shift (homotopyRel B) ℤ I n
      rw [← hshift]
      exact ObjectProperty.le_shift (acyclic' B).rightOrthogonal n _ hI
    have hlocal : (quasiIsomorphisms' B).isLocal ((toHomotopyCategory B).obj (shift I n)) := by
      rw [← acyclic_trW_eq_quasiIsomorphisms', ObjectProperty.isLocal_trW]
      exact hIn
    exact hlocal _ ((quasiIsomorphisms_map_iff' B f).2 (quasiIso_of_dgmQuasiIso hf))
  refine ⟨fun m y hy hdy ↦ ?_, fun m x hx hdx ⟨y, hy, hdy⟩ ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := hy
    rw [DirectSum.lof_eq_of, groundDGM_of_d] at hdy
    have hdg : homogeneousMapDifferential B g = 0 :=
      DirectSum.of_injective (β := fun k ↦ ↥(HomogeneousMap B N₁ I k)) (m + 1)
        (hdy.trans (map_zero _).symm)
    obtain ⟨G, hG⟩ := (homogeneousMapDifferential_eq_zero_iff_exists_hom_shift B N₁ I m g).1 hdg
    obtain ⟨F_K, hFK⟩ := (hbij m).2 ((toHomotopyCategory B).map G)
    obtain ⟨F, rfl⟩ : ∃ F : N₂ ⟶ shift I m, (toHomotopyCategory B).map F = F_K :=
      Quot.inductionOn F_K fun g ↦ ⟨g, rfl⟩
    have hFmem : F.toFun ∈ homogeneousMapSubmodule B N₂ I m :=
      ⟨fun i z hz ↦ F.map_grading i z hz, fun b z ↦ F.map_smul z b⟩
    let fg : HomogeneousMap B N₂ I m := ⟨F.toFun, hFmem⟩
    have hdfg : homogeneousMapDifferential B fg = 0 :=
      (homogeneousMapDifferential_eq_zero_iff_exists_hom_shift B N₂ I m fg).2 ⟨F, rfl⟩
    have hhom : Homotopic (f ≫ F - G) 0 := (toHomotopyCategory_map_eq_zero_iff (f ≫ F - G)).1 (by
      dsimp only at hFK
      rw [Functor.map_sub, Functor.map_comp, hFK, sub_self])
    let diffg : HomogeneousMap B N₁ I m :=
      ⟨(f ≫ F - G).toFun, fun i z hz ↦ (f ≫ F - G).map_grading i z hz,
       fun b z ↦ (f ≫ F - G).map_smul z b⟩
    obtain ⟨k, hk⟩ := (homotopic_zero_iff_exists_homogeneousMapDifferential B diffg (f ≫ F - G) rfl).1 hhom
    refine ⟨DirectSum.of _ m fg, DirectSum.of _ (m - 1) k, ⟨fg, rfl⟩,
      by rw [groundDGM_of_d]; simp [hdfg], ⟨k, rfl⟩, ?_⟩
    rw [groundDGM_of_d, homDGMPrecomp, groundDGMMap_of, DirectSum.lof_eq_of]
    rw [← map_sub (DirectSum.of (fun n ↦ ↥(HomogeneousMap B N₁ I n)) m)]
    have hcast : ∀ (a b : ℤ) (hab : a = b) (u : HomogeneousMap B N₁ I a) (v : HomogeneousMap B N₁ I b),
        u.val = v.val → DirectSum.of (fun k ↦ ↥(HomogeneousMap B N₁ I k)) a u =
          DirectSum.of (fun k ↦ ↥(HomogeneousMap B N₁ I k)) b v := by
      rintro a _ rfl u v huv; exact congrArg _ (Subtype.ext huv)
    exact hcast (m - 1 + 1) m (sub_add_cancel m 1) _ _ (hk.trans (LinearMap.ext fun z ↦ by
      have hGz : (show I.M from G.toFun z) = g.val z := congrArg (fun h : N₁.M →ₗ[R] I.M ↦ h z) hG
      dsimp only [diffg]; rw [Hom.hom_sub_toFun, Submodule.coe_sub, LinearMap.sub_apply]
      let y0 : I.M := F.toFun (f.toFun z)
      let g0 : I.M := G.toFun z
      change y0 - g0 = y0 - g.val z
      exact congrArg (fun w : I.M ↦ y0 - w) hGz))
  · obtain ⟨g, rfl⟩ := hx
    obtain ⟨k, rfl⟩ := hy
    rw [DirectSum.lof_eq_of] at hdx hdy
    rw [groundDGM_of_d] at hdx
    have hdg : homogeneousMapDifferential B g = 0 :=
      DirectSum.of_injective (β := fun k ↦ ↥(HomogeneousMap B N₂ I k)) (m + 1 + 1)
        (hdx.trans (map_zero _).symm)
    obtain ⟨G, hG⟩ := (homogeneousMapDifferential_eq_zero_iff_exists_hom_shift B N₂ I (m + 1) g).1 hdg
    rw [groundDGM_of_d, DirectSum.lof_eq_of, homDGMPrecomp, groundDGMMap_of] at hdy
    have hk' : (homogeneousMapDifferential B k).val =
        (⟨g.val.comp f.toFun, fun i z hz ↦ g.property.1 i _ (f.map_grading i z hz),
          fun b z ↦ by simp [f.map_smul, g.property.2]⟩ : HomogeneousMap B N₁ I (m + 1)).val :=
      congrArg Subtype.val (DirectSum.of_injective (β := fun k ↦ ↥(HomogeneousMap B N₁ I k)) (m + 1) hdy)
    have hhom : Homotopic (f ≫ G) 0 :=
      (homotopic_zero_iff_exists_homogeneousMapDifferential B
        ⟨g.val.comp f.toFun, fun i z hz ↦ g.property.1 i _ (f.map_grading i z hz),
          fun b z ↦ by simp [f.map_smul, g.property.2]⟩
        (f ≫ G) (LinearMap.ext fun z ↦ congrArg (fun h : N₂.M →ₗ[R] I.M ↦ h (f.toFun z)) hG)).2
        ⟨homogeneousMapCongr (add_sub_cancel_right m 1).symm k, by
          refine LinearMap.ext fun z ↦ ?_
          have h := congrArg (fun l : N₁.M →ₗ[R] I.M ↦ l z) hk'
          have hm : m + 1 - 1 = m := add_sub_cancel_right m 1
          simpa [homogeneousMapCongr, homogeneousMapDifferential, hm] using h⟩
    have hG0 : Homotopic G 0 := (toHomotopyCategory_map_eq_zero_iff G).1 ((hbij (m + 1)).1 (by
      change (toHomotopyCategory B).map f ≫ (toHomotopyCategory B).map G = (toHomotopyCategory B).map f ≫ 0
      rw [Limits.comp_zero, ← Functor.map_comp]
      exact (toHomotopyCategory_map_eq_zero_iff (f ≫ G)).2 hhom))
    obtain ⟨u, hu⟩ := (homotopic_zero_iff_exists_homogeneousMapDifferential B g G hG).1 hG0
    have hum : m + 1 - 1 = m := add_sub_cancel_right m 1
    let u' : HomogeneousMap B N₂ I m := homogeneousMapCongr hum u
    exact ⟨DirectSum.of _ m u', ⟨u', rfl⟩, by
      rw [groundDGM_of_d]
      exact congrArg _ (Subtype.ext (LinearMap.ext fun z ↦ by
        have := congrArg (fun h : N₂.M →ₗ[R] I.M ↦ h z) hu
        simpa [u', homogeneousMapCongr, homogeneousMapDifferential, hum] using this))⟩

/-- Postcomposition on `homDGM` along a quasi-isomorphism is a quasi-isomorphism when the source is
homotopically projective over `B`. -/
lemma homDGMPostcomp_quasiIso_of_leftOrthogonal {B : DifferentialGradedAlgebra.{0, 0} R}
    {N P₁ P₂ : DifferentialGradedModule.{0, 0, 0} B} (hN : kProj B N)
    (g : P₁ ⟶ P₂) (hg : DGMQuasiIso g) :
    DGMQuasiIso (homDGMPostcomp (N := N) g) := by
  haveI : IsIso ((toDerivedCategory' B).map g) :=
    isIso_q_map_toHomotopyCategory_map g (quasiIso_of_dgmQuasiIso hg)
  have hbij : ∀ n : ℤ, Function.Bijective (fun F : (toHomotopyCategory B).obj N ⟶
      (toHomotopyCategory B).obj (shift P₁ n) ↦ F ≫ (toHomotopyCategory B).map (shiftMap g n)) := fun n ↦ by
    have hshift_qi : DGMQuasiIso (shiftMap g n) := by
      refine ⟨fun m y hy hdy ↦ ?_, fun m x hx hdx ⟨y, hy, hdy⟩ ↦ ?_⟩
      · obtain ⟨x, h, hxm, hdx, hhm, hdh⟩ := hg.1 (m + n) y hy (by
          have : (n.negOnePow : ℤ) • P₂.d y = 0 := hdy
          have := congrArg ((n.negOnePow : ℤ) • ·) this
          rwa [smul_smul, dlp_negOnePow_sq, one_zsmul, smul_zero] at this)
        refine ⟨x, (n.negOnePow : ℤ) • (h : P₂.M), hxm, by
          change (n.negOnePow : ℤ) • P₁.d x = 0; rw [hdx, smul_zero],
          zsmul_mem (show h ∈ P₂.grading (m - 1 + n) from by rwa [show m - 1 + n = m + n - 1 by omega]) _, ?_⟩
        have h2 : (n.negOnePow : ℤ) • P₂.d ((n.negOnePow : ℤ) • h) =
            (shiftMap g n).toFun x - y := by
          rw [map_zsmul, smul_smul, dlp_negOnePow_sq, one_zsmul]; exact hdh
        exact h2
      · obtain ⟨u, hum, hdu⟩ := hg.2 (m + n) x (by rwa [show m + n + 1 = m + 1 + n by omega])
          (by
            have : (n.negOnePow : ℤ) • P₁.d x = 0 := hdx
            have := congrArg ((n.negOnePow : ℤ) • ·) this
            rwa [smul_smul, dlp_negOnePow_sq, one_zsmul, smul_zero] at this)
          ⟨(n.negOnePow : ℤ) • y, zsmul_mem hy _, by
            rw [map_zsmul]; exact hdy⟩
        exact ⟨(n.negOnePow : ℤ) • u, zsmul_mem hum _, by
          change (n.negOnePow : ℤ) • P₁.d ((n.negOnePow : ℤ) • u) = x
          rw [map_zsmul, smul_smul, dlp_negOnePow_sq, one_zsmul, hdu]⟩
    have hlocal : (quasiIsomorphisms' B).isColocal ((toHomotopyCategory B).obj N) := by
      rw [← acyclic_trW_eq_quasiIsomorphisms', ObjectProperty.isColocal_trW]
      exact hN
    exact hlocal _ ((quasiIsomorphisms_map_iff' B (shiftMap g n)).2 (quasiIso_of_dgmQuasiIso hshift_qi))
  refine ⟨fun m y hy hdy ↦ ?_, fun m x hx hdx ⟨y, hy, hdy⟩ ↦ ?_⟩
  · obtain ⟨h, rfl⟩ := hy
    rw [DirectSum.lof_eq_of, groundDGM_of_d] at hdy
    have hdh : homogeneousMapDifferential B h = 0 :=
      DirectSum.of_injective (β := fun k ↦ ↥(HomogeneousMap B N P₂ k)) (m + 1)
        (hdy.trans (map_zero _).symm)
    obtain ⟨H, hH⟩ := (homogeneousMapDifferential_eq_zero_iff_exists_hom_shift B N P₂ m h).1 hdh
    obtain ⟨F_K, hFK⟩ := (hbij m).2 ((toHomotopyCategory B).map H)
    obtain ⟨F, rfl⟩ : ∃ F : N ⟶ shift P₁ m, (toHomotopyCategory B).map F = F_K :=
      Quot.inductionOn F_K fun f ↦ ⟨f, rfl⟩
    have hFmem : F.toFun ∈ homogeneousMapSubmodule B N P₁ m :=
      ⟨fun i z hz ↦ F.map_grading i z hz, fun b z ↦ F.map_smul z b⟩
    let fg : HomogeneousMap B N P₁ m := ⟨F.toFun, hFmem⟩
    have hdfg : homogeneousMapDifferential B fg = 0 :=
      (homogeneousMapDifferential_eq_zero_iff_exists_hom_shift B N P₁ m fg).2 ⟨F, rfl⟩
    have hhom : Homotopic (F ≫ shiftMap g m - H) 0 := (toHomotopyCategory_map_eq_zero_iff (F ≫ shiftMap g m - H)).1 (by
      dsimp only at hFK
      rw [Functor.map_sub, Functor.map_comp, hFK, sub_self])
    let diffg : HomogeneousMap B N P₂ m :=
      ⟨(F ≫ shiftMap g m - H).toFun, fun i z hz ↦ (F ≫ shiftMap g m - H).map_grading i z hz,
       fun b z ↦ (F ≫ shiftMap g m - H).map_smul z b⟩
    obtain ⟨k, hk⟩ := (homotopic_zero_iff_exists_homogeneousMapDifferential B diffg (F ≫ shiftMap g m - H) rfl).1 hhom
    refine ⟨DirectSum.of _ m fg, DirectSum.of _ (m - 1) k, ⟨fg, rfl⟩,
      by rw [groundDGM_of_d]; simp [hdfg], ⟨k, rfl⟩, ?_⟩
    rw [groundDGM_of_d, homDGMPostcomp, groundDGMMap_of, DirectSum.lof_eq_of]
    rw [← map_sub (DirectSum.of (fun n ↦ ↥(HomogeneousMap B N P₂ n)) m)]
    have hcast : ∀ (a b : ℤ) (hab : a = b) (u : HomogeneousMap B N P₂ a) (v : HomogeneousMap B N P₂ b),
        u.val = v.val → DirectSum.of (fun k ↦ ↥(HomogeneousMap B N P₂ k)) a u =
          DirectSum.of (fun k ↦ ↥(HomogeneousMap B N P₂ k)) b v := by
      rintro a _ rfl u v huv; exact congrArg _ (Subtype.ext huv)
    exact hcast (m - 1 + 1) m (sub_add_cancel m 1) _ _ (hk.trans (LinearMap.ext fun z ↦ by
      have hHz : (show P₂.M from H.toFun z) = h.val z := congrArg (fun k : N.M →ₗ[R] P₂.M ↦ k z) hH
      dsimp only [diffg]; rw [Hom.hom_sub_toFun, Submodule.coe_sub, LinearMap.sub_apply]
      let y0 : P₂.M := g.toFun (F.toFun z)
      let h0 : P₂.M := H.toFun z
      change y0 - h0 = y0 - h.val z
      exact congrArg (fun w : P₂.M ↦ y0 - w) hHz))
  · obtain ⟨f, rfl⟩ := hx
    obtain ⟨k, rfl⟩ := hy
    rw [DirectSum.lof_eq_of] at hdx hdy
    rw [groundDGM_of_d] at hdx
    have hdf : homogeneousMapDifferential B f = 0 :=
      DirectSum.of_injective (β := fun k ↦ ↥(HomogeneousMap B N P₁ k)) (m + 1 + 1)
        (hdx.trans (map_zero _).symm)
    obtain ⟨F, hF⟩ := (homogeneousMapDifferential_eq_zero_iff_exists_hom_shift B N P₁ (m + 1) f).1 hdf
    rw [groundDGM_of_d, DirectSum.lof_eq_of, homDGMPostcomp, groundDGMMap_of] at hdy
    have hk' : (homogeneousMapDifferential B k).val =
        (⟨g.toFun.comp f.val, fun i z hz ↦ g.map_grading _ _ (f.property.1 i z hz),
          fun b z ↦ by simp [f.property.2, g.map_smul]⟩ : HomogeneousMap B N P₂ (m + 1)).val :=
      congrArg Subtype.val (DirectSum.of_injective (β := fun k ↦ ↥(HomogeneousMap B N P₂ k)) (m + 1) hdy)
    let gf_sub : HomogeneousMap B N P₂ (m + 1) :=
      ⟨g.toFun.comp f.val, fun i z hz ↦ g.map_grading _ _ (f.property.1 i z hz),
        fun b z ↦ by simp [f.property.2, g.map_smul]⟩
    let Fg : N ⟶ shift P₂ (m + 1) := F ≫ shiftMap g (m + 1)
    have hhom : Homotopic Fg 0 :=
      (homotopic_zero_iff_exists_homogeneousMapDifferential B gf_sub Fg
        (LinearMap.ext fun z ↦ congrArg g.toFun (congrArg (fun l : N.M →ₗ[R] P₁.M ↦ l z) hF))).2
        ⟨homogeneousMapCongr (add_sub_cancel_right m 1).symm k, by
          refine LinearMap.ext fun z ↦ ?_
          have h := congrArg (fun l : N.M →ₗ[R] P₂.M ↦ l z) hk'
          have hm : m + 1 - 1 = m := add_sub_cancel_right m 1
          simpa [homogeneousMapCongr, homogeneousMapDifferential, hm, gf_sub] using h⟩
    have hF0 : Homotopic F 0 := (toHomotopyCategory_map_eq_zero_iff F).1 ((hbij (m + 1)).1 (by
      change (toHomotopyCategory B).map F ≫ (toHomotopyCategory B).map (shiftMap g (m + 1)) =
        0 ≫ (toHomotopyCategory B).map (shiftMap g (m + 1))
      rw [Limits.zero_comp, ← Functor.map_comp]
      exact (toHomotopyCategory_map_eq_zero_iff _).2 hhom))
    obtain ⟨u, hu⟩ := (homotopic_zero_iff_exists_homogeneousMapDifferential B f F hF).1 hF0
    have hum : m + 1 - 1 = m := add_sub_cancel_right m 1
    let u' : HomogeneousMap B N P₁ m := homogeneousMapCongr hum u
    exact ⟨DirectSum.of _ m u', ⟨u', rfl⟩, by
      rw [groundDGM_of_d]
      exact congrArg _ (Subtype.ext (LinearMap.ext fun z ↦ by
        have := congrArg (fun h : N.M →ₗ[R] P₁.M ↦ h z) hu
        simpa [u', homogeneousMapCongr, homogeneousMapDifferential, hum] using this))⟩

end QITools

/-! ## Section 2: `twistBimDGM` and `regEnv` -/

section TwistBimAndRegEnv

variable {R : Type} [CommRing R]

private lemma edh_negOnePow_eq {a b : ℤ} (h : Even (a - b)) :
    (a.negOnePow : ℤ) = (b.negOnePow : ℤ) := dlp_negOnePow_eq h

private lemma edh_negOnePow_mul (a b : ℤ) :
    (a.negOnePow : ℤ) * (b.negOnePow : ℤ) = ((a + b).negOnePow : ℤ) := by
  rw [← Units.val_mul, ← Int.negOnePow_add]

private lemma edh_envSwapLin_mem (B : DifferentialGradedAlgebra.{0, 0} R) {d : ℤ}
    {e : (E B).A} (he : e ∈ (E B).grading d) : envSwapLin B e ∈ (E B).grading d := by
  refine ed_induction_pt_mem B (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun c _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h₁)
    (fun p q r s hr hs hpq ↦ by
      rw [envSwapLin_pt B hr hs, ← hpq, add_comm]
      exact zsmul_mem (pt_mem B hs hr) _) he

private lemma edh_envSwapLin_one (B : DifferentialGradedAlgebra.{0, 0} R) :
    envSwapLin B 1 = 1 := by
  have h1 : (1 : (E B).A) = pt B 1 1 := (pt_one_one B).symm
  rw [h1, envSwapLin_pt_deg0 B (SetLike.one_mem_graded B.grading) (SetLike.one_mem_graded B.grading)]

private lemma edh_envSwapLin_d (B : DifferentialGradedAlgebra.{0, 0} R) (e : (E B).A) :
    envSwapLin B ((E B).d e) = (E B).d (envSwapLin B e) := by
  have h := (envSwapMap B).map_d (rev (E B) e)
  simp only [envSwapMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
  rw [← rev_d, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h
  exact h

private lemma edh_envSwapLin_mul (B : DifferentialGradedAlgebra.{0, 0} R) {d₁ d₂ : ℤ}
    {e₁ e₂ : (E B).A} (h₁ : e₁ ∈ (E B).grading d₁) (h₂ : e₂ ∈ (E B).grading d₂) :
    envSwapLin B (e₁ * e₂) = ((d₁ * d₂).negOnePow : ℤ) • (envSwapLin B e₂ * envSwapLin B e₁) := by
  have h := (envSwapMap B).map_mul (rev (E B) e₂) (rev (E B) e₁)
  simp only [envSwapMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply] at h
  have hrm : rev (E B) e₂ * rev (E B) e₁ =
      ((d₁ * d₂).negOnePow : ℤ) • rev (E B) (e₁ * e₂) := by
    have hr := rev_mul (E B) h₁ h₂
    rw [hr, Units.smul_def]
  rw [hrm, map_zsmul, LinearEquiv.symm_apply_apply, map_zsmul] at h
  have := congrArg (((d₁ * d₂).negOnePow : ℤ) • ·) h
  rwa [smul_smul, dlp_negOnePow_sq, one_zsmul] at this

def twistBimActDeg {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (M : DifferentialGradedModule.{0, 0, 0} (E U)) (d : ℤ)
    (e : (E (TwistEnd.dga data)).grading d) :
    (⨁ m, TwistBim data M m) →ₗ[R] (⨁ m, TwistBim data M m) :=
  DirectSum.toModule R ℤ (⨁ m, TwistBim data M m) fun m ↦
    { toFun := fun X ↦ DirectSum.of (TwistBim data M) (m + d) (TwistBim.envAct data M X e.2)
      map_add' := fun X₁ X₂ ↦ by
        rw [← map_add]; refine congrArg _ (TwistBim.ext fun j l ↦ ?_)
        change TwistBim.envActEntry data M (X₁ + X₂) j l e.1 =
          TwistBim.envActEntry data M X₁ j l e.1 + TwistBim.envActEntry data M X₂ j l e.1
        have := TwistBim.envActEntry_sum data M (Finset.univ : Finset Bool)
          (fun b ↦ if b then X₁ else X₂) j l e.1
        simpa [Fintype.sum_bool] using this
      map_smul' := fun c X ↦ by
        rw [RingHom.id_apply, ← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, ← map_smul]
        refine congrArg _ (TwistBim.ext fun j l ↦ ?_)
        change TwistBim.envActEntry data M (c • X) j l e.1 = c • TwistBim.envActEntry data M X j l e.1
        induction e.1 using induction_pt (TwistEnd.dga data) with
        | h0 => simp [map_zero]
        | hadd u v hu hv => simp [map_add, hu, hv, smul_add]
        | hpt _ _ P Q _ _ =>
          simp only [TwistBim.envActEntry_pt, TwistBim.val_smul, bimLMul_smul_right,
            bimRMul_smul_left, ← Finset.smul_sum] }

private lemma twistBimActDeg_of {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (M : DifferentialGradedModule.{0, 0, 0} (E U)) {d m : ℤ}
    (e : (E (TwistEnd.dga data)).grading d) (X : TwistBim data M m) :
    twistBimActDeg data M d e (DirectSum.of (TwistBim data M) m X) =
      DirectSum.of (TwistBim data M) (m + d) (TwistBim.envAct data M X e.2) := by
  unfold twistBimActDeg
  rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof]; rfl

def twistBimActBil {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (M : DifferentialGradedModule.{0, 0, 0} (E U)) :
    (E (TwistEnd.dga data)).A →ₗ[R] (⨁ m, TwistBim data M m) →ₗ[R] (⨁ m, TwistBim data M m) :=
  (DirectSum.toModule R ℤ _ fun d ↦
    { toFun := twistBimActDeg data M d
      map_add' := fun e₁ e₂ ↦ LinearMap.ext fun x ↦ by
        induction x using DirectSum.induction_on with
        | zero => simp
        | add u v hu hv => simp only [LinearMap.add_apply] at hu hv ⊢; rw [map_add, map_add, map_add, hu, hv]; abel
        | of m X =>
          rw [LinearMap.add_apply, twistBimActDeg_of, twistBimActDeg_of, twistBimActDeg_of, ← map_add]
          exact congrArg _ (TwistBim.ext fun _ _ ↦ map_add _ _ _)
      map_smul' := fun c e ↦ LinearMap.ext fun x ↦ by
        induction x using DirectSum.induction_on with
        | zero => simp
        | add u v hu hv => simp only [LinearMap.smul_apply] at hu hv ⊢; rw [map_add, map_add, hu, hv, smul_add]
        | of m X =>
          rw [LinearMap.smul_apply, RingHom.id_apply, twistBimActDeg_of, twistBimActDeg_of,
            ← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, ← map_smul]
          exact congrArg _ (TwistBim.ext fun _ _ ↦ map_smul _ _ _) }).comp
    (DirectSum.decomposeLinearEquiv (E (TwistEnd.dga data)).grading).toLinearMap

/-- `TwistBim data M` packaged as a right DG module over `E (TwistEnd.dga data)`. -/
def twistBimDGM {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (M : DifferentialGradedModule.{0, 0, 0} (E U)) :
    DifferentialGradedModule.{0, 0, 0} (E (TwistEnd.dga data)) :=
  let B := TwistEnd.dga data
  have hact_of : ∀ (m d : ℤ) (X : TwistBim data M m) (e : (E B).A) (he : e ∈ (E B).grading d),
      twistBimActBil data M e (DirectSum.of (TwistBim data M) m X) =
        DirectSum.of (TwistBim data M) (m + d) (TwistBim.envAct data M X he) := fun m d X e he ↦ by
    unfold twistBimActBil
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply]
    rw [DirectSum.decompose_of_mem (E B).grading he, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
    exact twistBimActDeg_of data M ⟨e, he⟩ X
  have hof_eq : ∀ {a b : ℤ} (hab : a = b) (X : TwistBim data M a) (Y : TwistBim data M b),
      (∀ j l, X.val j l = Y.val j l) →
        DirectSum.of (TwistBim data M) a X = DirectSum.of (TwistBim data M) b Y := by
    rintro a _ rfl X Y h; exact congrArg _ (TwistBim.ext h)
  letI : Module (E B).Aᵐᵒᵖ (⨁ m, TwistBim data M m) :=
    Module.compHom _
      { toFun := fun e ↦ twistBimActBil data M (unop e)
        map_one' := LinearMap.ext fun x ↦ by
          induction x using DirectSum.induction_on with
          | zero => simp
          | add u v hu hv =>
            exact (map_add _ u v).trans (by rw [hu, hv]; rfl)
          | of m X =>
            change twistBimActBil data M 1 (DirectSum.of _ m X) = _
            rw [hact_of m 0 X 1 (SetLike.one_mem_graded _)]
            refine hof_eq (add_zero m) _ _ fun j l ↦ ?_
            change TwistBim.envActEntry data M X j l 1 = X.val j l
            rw [← pt_one_one B, TwistBim.envActEntry_pt, tw_of_mem B m (SetLike.one_mem_graded B.grading),
              zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
            rw [Finset.sum_eq_single j (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
                have h0 : TwistEnd.val data 1 j a = 0 := by
                  change Matrix.diagonal data.f j a = 0; exact Matrix.diagonal_apply_ne _ (Ne.symm ha)
                rw [h0, bimLMul_zero_left, bimRMul_zero_left]) (by simp),
              Finset.sum_eq_single l (fun b _ hb ↦ by
                have h0 : TwistEnd.val data 1 b l = 0 := by
                  change Matrix.diagonal data.f b l = 0; exact Matrix.diagonal_apply_ne _ hb
                rw [h0, bimRMul_zero_right]) (by simp)]
            have hjj : TwistEnd.val data 1 j j = data.f j := Matrix.diagonal_apply_eq data.f j
            have hll : TwistEnd.val data 1 l l = data.f l := Matrix.diagonal_apply_eq data.f l
            rw [hjj, hll, X.cut_left, X.cut_right]
        map_mul' := fun e₂ e₁ ↦ LinearMap.ext fun x ↦ by
          change twistBimActBil data M (unop e₁ * unop e₂) x =
            twistBimActBil data M (unop e₂) (twistBimActBil data M (unop e₁) x)
          induction unop e₁ using DirectSum.Decomposition.inductionOn (E B).grading with
          | zero => simp [zero_mul, map_zero]
          | add u v hu hv => simp [add_mul, map_add, hu, hv]
          | @homogeneous d₁ e₁ =>
          induction unop e₂ using DirectSum.Decomposition.inductionOn (E B).grading with
          | zero => simp [mul_zero, map_zero]
          | add u v hu hv => simp [mul_add, map_add, hu, hv]
          | @homogeneous d₂ e₂ =>
          induction x using DirectSum.induction_on with
          | zero => simp
          | add u v hu hv =>
      rw [map_add, hu, hv, map_add, map_add]
          | of m X =>
            rw [hact_of m (d₁ + d₂) X _ (SetLike.mul_mem_graded e₁.2 e₂.2),
              hact_of m d₁ X _ e₁.2, hact_of (m + d₁) d₂ _ _ e₂.2]
            exact hof_eq (add_assoc m d₁ d₂).symm _ _ fun j l ↦
              (TwistBim.envActEntry_mul data M X e₁.2 e₂.2 j l).symm
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp [map_add] }
  letI : IsScalarTower R (E B).Aᵐᵒᵖ (⨁ m, TwistBim data M m) := ⟨fun c e x ↦ by
    change twistBimActBil data M (c • unop e) x = c • twistBimActBil data M (unop e) x
    rw [map_smul]; rfl⟩
  { M := ⨁ m, TwistBim data M m
    grading := DirectSum.rangeGrading R (TwistBim data M)
    decomposition := DirectSum.rangeGradingDecomposition R (TwistBim data M)
    d := DirectSum.toModule R ℤ _ fun m ↦ (DirectSum.lof R ℤ (TwistBim data M) (m + 1)).comp (TwistBim.dLin m)
    d_comp_d := LinearMap.ext fun x ↦ by
      induction x using DirectSum.induction_on with
      | zero => simp
      | of m X =>
        rw [← DirectSum.lof_eq_of R]
        simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.zero_apply, TwistBim.dLin,
          LinearMap.coe_mk, AddHom.coe_mk, TwistBim.d_d, map_zero]
      | add u v hu hv => simp [map_add, hu, hv]
    d_mem := fun m x hx ↦ by obtain ⟨X, rfl⟩ := hx; exact ⟨TwistBim.d X, by simp only [DirectSum.toModule_lof, LinearMap.comp_apply, TwistBim.dLin, LinearMap.coe_mk, AddHom.coe_mk]⟩
    smul_mem := fun m d x e hx he ↦ by
      obtain ⟨X, rfl⟩ := hx
      exact ⟨TwistBim.envAct data M X he, (hact_of m d X e he).symm⟩
    leibniz := fun m d x e hx he ↦ by
      obtain ⟨X, rfl⟩ := hx
      change DirectSum.toModule R ℤ _ _ (twistBimActBil data M e (DirectSum.of _ m X)) =
        twistBimActBil data M e (DirectSum.toModule R ℤ _ _ (DirectSum.of _ m X)) +
          (m.negOnePow : ℤ) • twistBimActBil data M ((E B).d e) (DirectSum.of _ m X)
      have hd_of : ∀ (k : ℤ) (Z : TwistBim data M k),
          (DirectSum.toModule R ℤ (⨁ r, TwistBim data M r) fun r ↦
            (DirectSum.lof R ℤ (TwistBim data M) (r + 1)).comp (TwistBim.dLin r))
            (DirectSum.of (TwistBim data M) k Z) =
            DirectSum.of (TwistBim data M) (k + 1) (TwistBim.d Z) := fun k Z ↦ by
        rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof]; rfl
      rw [hact_of m d X e he, hd_of m X, hact_of (m + 1) d (TwistBim.d X) e he,
        hact_of m (d + 1) X ((E B).d e) ((E B).d_mem d e he), hd_of (m + d)]
      have hs1 := hof_eq (show m + 1 + d = m + d + 1 by ring)
        (TwistBim.envAct data M (TwistBim.d X) he)
        (TwistBim.castDeg (by ring) (TwistBim.envAct data M (TwistBim.d X) he))
        (fun _ _ ↦ by
          have : ∀ {a b : ℤ} (h : a = b) (Z : TwistBim data M a) j l, (TwistBim.castDeg h Z).val j l = Z.val j l := by
            rintro a _ rfl _ _ _; rfl
          exact (this _ _ _ _).symm)
      have hs2 := hof_eq (show m + (d + 1) = m + d + 1 by ring)
        (TwistBim.envAct data M X ((E B).d_mem d e he))
        (TwistBim.castDeg (by ring) (TwistBim.envAct data M X ((E B).d_mem d e he)))
        (fun _ _ ↦ by
          have : ∀ {a b : ℤ} (h : a = b) (Z : TwistBim data M a) j l, (TwistBim.castDeg h Z).val j l = Z.val j l := by
            rintro a _ rfl _ _ _; rfl
          exact (this _ _ _ _).symm)
      rw [hs1, hs2, ← map_zsmul, ← map_add]
      refine congrArg _ (TwistBim.ext fun j l ↦ ?_)
      rw [TwistBim.envAct_d data M X he j l, TwistBim.val_add, TwistBim.val_zsmul]
      have hc : ∀ {a b : ℤ} (h : a = b) (Z : TwistBim data M a), (TwistBim.castDeg h Z).val j l = Z.val j l := by
        rintro a _ rfl _; rfl
      rw [hc, hc]; rfl }

lemma twistBimDGM_of_smul {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (M : DifferentialGradedModule.{0, 0, 0} (E U)) {m d : ℤ}
    (X : TwistBim data M m) {e : (E (TwistEnd.dga data)).A}
    (he : e ∈ (E (TwistEnd.dga data)).grading d) :
    HSMul.hSMul (β := (twistBimDGM data M).M) (op e) (DirectSum.of (TwistBim data M) m X) =
      DirectSum.of (TwistBim data M) (m + d) (TwistBim.envAct data M X he) := by
  change twistBimActBil data M e (DirectSum.of (TwistBim data M) m X) = _
  unfold twistBimActBil
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply]
  rw [DirectSum.decompose_of_mem (E (TwistEnd.dga data)).grading he, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  exact twistBimActDeg_of data M ⟨e, he⟩ X

lemma twistBimDGM_of_d {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (M : DifferentialGradedModule.{0, 0, 0} (E U)) {m : ℤ} (X : TwistBim data M m) :
    (twistBimDGM data M).d (DirectSum.of (TwistBim data M) m X) =
      DirectSum.of (TwistBim data M) (m + 1) (TwistBim.d X) := by
  change DirectSum.toModule R ℤ (⨁ i, TwistBim data M i)
      (fun k ↦ (DirectSum.lof R ℤ (TwistBim data M) (k + 1)).comp (TwistBim.dLin k))
      (DirectSum.lof R ℤ (TwistBim data M) m X) = DirectSum.lof R ℤ (TwistBim data M) (m + 1) (TwistBim.d X)
  rw [DirectSum.toModule_lof]; rfl

/-- Functoriality of `twistBimDGM` in `M`. -/
def twistBimDGMMap {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    {M N : DifferentialGradedModule.{0, 0, 0} (E U)} (g : M ⟶ N) :
    twistBimDGM data M ⟶ twistBimDGM data N where
  toFun := DirectSum.toModule R ℤ _ fun m ↦ (DirectSum.lof R ℤ (TwistBim data N) m).comp (TwistBim.mapLin g m)
  map_smul x e := by
    induction e using DirectSum.Decomposition.inductionOn (E (TwistEnd.dga data)).grading with
    | zero => simp [map_zero]
    | add u v hu hv => simp [MulOpposite.op_add, add_smul, map_add, hu, hv]
    | @homogeneous d e =>
    induction x using DirectSum.induction_on with
    | zero => simp
    | add u v hu hv => simp [smul_add, map_add, hu, hv]
    | of m X =>
      rw [twistBimDGM_of_smul data M X e.2]
      change DirectSum.toModule R ℤ (⨁ k, TwistBim data N k) _ (DirectSum.lof R ℤ _ (m + d) _) =
        HSMul.hSMul (β := (twistBimDGM data N).M) (op e.1)
          (DirectSum.toModule R ℤ (⨁ k, TwistBim data N k) _ (DirectSum.lof R ℤ _ m X))
      rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
      change DirectSum.of _ (m + d) (TwistBim.map g (TwistBim.envAct data M X e.2)) =
        HSMul.hSMul (β := (twistBimDGM data N).M) (op e.1) (DirectSum.of _ m (TwistBim.map g X))
      rw [twistBimDGM_of_smul data N (TwistBim.map g X) e.2]
      refine congrArg _ (TwistBim.ext fun j l ↦ ?_)
      change g.toFun (TwistBim.envActEntry data M X j l e.1) =
        TwistBim.envActEntry data N (TwistBim.map g X) j l e.1
      induction e.1 using induction_pt (TwistEnd.dga data) with
      | h0 => simp [map_zero]
      | hadd u v hu hv => simp [map_add, hu, hv]
      | hpt _ _ P Q _ _ =>
        simp only [TwistBim.envActEntry_pt, map_sum, bimRMul_map, bimLMul_map]; rfl
  map_grading m x hx := by
    obtain ⟨X, rfl⟩ := hx
    exact ⟨TwistBim.map g X, by
      change DirectSum.lof R ℤ (TwistBim data N) m (TwistBim.map g X) =
        DirectSum.toModule R ℤ (⨁ i, TwistBim data N i)
          (fun k ↦ (DirectSum.lof R ℤ (TwistBim data N) k).comp (TwistBim.mapLin g k))
          (DirectSum.lof R ℤ (TwistBim data M) m X)
      rw [DirectSum.toModule_lof]; rfl⟩
  map_d := LinearMap.ext fun x ↦ by
    change DirectSum.toModule R ℤ (⨁ i, TwistBim data N i)
        (fun k ↦ (DirectSum.lof R ℤ (TwistBim data N) k).comp (TwistBim.mapLin g k))
        ((twistBimDGM data M).d x) =
      (twistBimDGM data N).d (DirectSum.toModule R ℤ (⨁ i, TwistBim data N i)
        (fun k ↦ (DirectSum.lof R ℤ (TwistBim data N) k).comp (TwistBim.mapLin g k)) x)
    induction x using DirectSum.induction_on with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
    | of m X =>
      rw [twistBimDGM_of_d, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof,
        ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
      change DirectSum.of (TwistBim data N) (m + 1) (TwistBim.map g (TwistBim.d X)) =
        (twistBimDGM data N).d (DirectSum.of (TwistBim data N) m (TwistBim.map g X))
      rw [twistBimDGM_of_d, TwistBim.map_d]

def regEnvActDeg (B : DifferentialGradedAlgebra.{0, 0} R) (de : ℤ)
    (e : (E B).grading de) : (E B).A →ₗ[R] (E B).A :=
  (DirectSum.toModule R ℤ (E B).A fun dx ↦
    { toFun := fun x ↦ ((dx * de).negOnePow : ℤ) • (envSwapLin B e.1 * x.1)
      map_add' := fun _ _ ↦ by simp [mul_add, smul_add]
      map_smul' := fun _ _ ↦ by simp [smul_comm] }).comp
    (DirectSum.decomposeLinearEquiv (E B).grading).toLinearMap

private lemma regEnvActDeg_of_mem (B : DifferentialGradedAlgebra.{0, 0} R) {de dx : ℤ}
    (e : (E B).grading de) {x : (E B).A} (hx : x ∈ (E B).grading dx) :
    regEnvActDeg B de e x = ((dx * de).negOnePow : ℤ) • (envSwapLin B e.1 * x) := by
  unfold regEnvActDeg
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_of_mem _ hx]
  rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof]; rfl

def regEnvActBil (B : DifferentialGradedAlgebra.{0, 0} R) :
    (E B).A →ₗ[R] (E B).A →ₗ[R] (E B).A :=
  (DirectSum.toModule R ℤ _ fun de ↦
    { toFun := regEnvActDeg B de
      map_add' := fun e₁ e₂ ↦ LinearMap.ext fun x ↦ by
        induction x using DirectSum.Decomposition.inductionOn (E B).grading with
        | zero => simp
        | add _ _ h₁ h₂ => simp only [LinearMap.add_apply] at h₁ h₂ ⊢; rw [map_add, map_add, map_add, h₁, h₂]; abel
        | @homogeneous dx x =>
          rw [LinearMap.add_apply, regEnvActDeg_of_mem B _ x.2, regEnvActDeg_of_mem B _ x.2,
            regEnvActDeg_of_mem B _ x.2, Submodule.coe_add, map_add, add_mul, smul_add]
      map_smul' := fun c e ↦ LinearMap.ext fun x ↦ by
        induction x using DirectSum.Decomposition.inductionOn (E B).grading with
        | zero => simp
        | add _ _ h₁ h₂ => simp only [LinearMap.smul_apply] at h₁ h₂ ⊢; rw [map_add, map_add, h₁, h₂, smul_add]
        | @homogeneous dx x =>
          rw [LinearMap.smul_apply, RingHom.id_apply, regEnvActDeg_of_mem B _ x.2,
            regEnvActDeg_of_mem B _ x.2, SetLike.val_smul, map_smul, smul_mul_assoc, smul_comm] }).comp
    (DirectSum.decomposeLinearEquiv (E B).grading).toLinearMap

/-- The enveloping algebra `E B` viewed as a right DG `E B`-module via the swapped left action
`x ◂ e := (-1)^{|x| |e|} envSwapLin B e * x`. -/
def regEnv (B : DifferentialGradedAlgebra.{0, 0} R) :
    DifferentialGradedModule.{0, 0, 0} (E B) :=
  have hact : ∀ {dx de : ℤ} {x e : (E B).A}, x ∈ (E B).grading dx → e ∈ (E B).grading de →
      regEnvActBil B e x = ((dx * de).negOnePow : ℤ) • (envSwapLin B e * x) := fun {dx de x e} hx he ↦ by
    unfold regEnvActBil
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_of_mem (E B).grading he, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
    exact regEnvActDeg_of_mem B ⟨e, he⟩ hx
  letI : Module (E B).Aᵐᵒᵖ (E B).A :=
    Module.compHom _
      { toFun := fun e ↦ regEnvActBil B (unop e)
        map_one' := LinearMap.ext fun x ↦ by
          change regEnvActBil B 1 x = x
          induction x using DirectSum.Decomposition.inductionOn (E B).grading with
          | zero => simp
          | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
          | @homogeneous dx x =>
            rw [hact x.2 (SetLike.one_mem_graded _), mul_zero, Int.negOnePow_zero, Units.val_one,
              one_zsmul, edh_envSwapLin_one, one_mul]
        map_mul' := fun e₂ e₁ ↦ LinearMap.ext fun x ↦ by
          change regEnvActBil B (unop e₁ * unop e₂) x =
            regEnvActBil B (unop e₂) (regEnvActBil B (unop e₁) x)
          induction unop e₁ using DirectSum.Decomposition.inductionOn (E B).grading with
          | zero => simp [zero_mul, map_zero]
          | add _ _ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
          | @homogeneous d₁ e₁ =>
          induction unop e₂ using DirectSum.Decomposition.inductionOn (E B).grading with
          | zero => simp [mul_zero, map_zero]
          | add _ _ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
          | @homogeneous d₂ e₂ =>
          induction x using DirectSum.Decomposition.inductionOn (E B).grading with
          | zero => simp
          | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
          | @homogeneous dx x =>
            rw [hact x.2 (SetLike.mul_mem_graded e₁.2 e₂.2),
              edh_envSwapLin_mul B e₁.2 e₂.2, smul_mul_assoc, smul_smul,
              hact x.2 e₁.2, map_zsmul,
              hact (by simpa [add_comm] using SetLike.mul_mem_graded (edh_envSwapLin_mem B e₁.2) x.2) e₂.2,
              smul_smul, mul_assoc, edh_negOnePow_mul, edh_negOnePow_mul]
            congr 1; exact edh_negOnePow_eq ⟨0, by ring⟩
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp [map_add] }
  letI : IsScalarTower R (E B).Aᵐᵒᵖ (E B).A := ⟨fun c e x ↦ by
    change regEnvActBil B (c • unop e) x = c • regEnvActBil B (unop e) x
    rw [map_smul]; rfl⟩
  { M := (E B).A
    grading := (E B).grading
    decomposition := inferInstance
    d := (E B).d
    d_comp_d := (E B).d_comp_d
    d_mem := (E B).d_mem
    smul_mem := fun dx de x e hx he ↦ by
      change regEnvActBil B e x ∈ (E B).grading (dx + de)
      rw [hact hx he]
      have hmul := SetLike.mul_mem_graded (edh_envSwapLin_mem B he) hx
      rw [add_comm] at hmul
      exact zsmul_mem hmul _
    leibniz := fun dx de x e hx he ↦ by
      change (E B).d (regEnvActBil B e x) =
        regEnvActBil B e ((E B).d x) + (dx.negOnePow : ℤ) • regEnvActBil B ((E B).d e) x
      rw [hact hx he, hact ((E B).d_mem dx x hx) he, hact hx ((E B).d_mem de e he),
        map_zsmul, (E B).leibniz de dx _ x (edh_envSwapLin_mem B he) hx, smul_add,
        smul_smul, smul_smul, edh_envSwapLin_d, edh_negOnePow_mul, edh_negOnePow_mul, add_comm]
      refine congrArg₂ (· + ·) (congrArg (· • _) (edh_negOnePow_eq ⟨0, by ring⟩))
        (congrArg (· • _) (edh_negOnePow_eq ⟨-dx, by ring⟩)) }

lemma regEnv_smul_of_mem (B : DifferentialGradedAlgebra.{0, 0} R) {dx de : ℤ}
    {x e : (E B).A} (hx : x ∈ (E B).grading dx) (he : e ∈ (E B).grading de) :
    HSMul.hSMul (β := (regEnv B).M) (op e) x = ((dx * de).negOnePow : ℤ) • (envSwapLin B e * x) := by
  change regEnvActBil B e x = _
  unfold regEnvActBil
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_of_mem (E B).grading he, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  exact regEnvActDeg_of_mem B ⟨e, he⟩ hx

lemma regEnv_smul_deg0 (B : DifferentialGradedAlgebra.{0, 0} R) (x : (regEnv B).M)
    {e : (E B).A} (he : e ∈ (E B).grading 0) :
    HSMul.hSMul (β := (regEnv B).M) (op e) x = envSwapLin B e * (show (E B).A from x) := by
  let xA : (E B).A := x
  change HSMul.hSMul (β := (regEnv B).M) (op e) xA = envSwapLin B e * xA
  induction xA using DirectSum.Decomposition.inductionOn (E B).grading with
  | zero => exact (smul_zero _).trans (mul_zero (envSwapLin B e)).symm
  | add a b h₁ h₂ => exact (smul_add _ _ _).trans (by rw [h₁, h₂, mul_add])
  | @homogeneous dx x =>
    exact (regEnv_smul_of_mem B x.2 he).trans (by
      rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul])

end TwistBimAndRegEnv

/-! ## Section 3: Lift morphism and `evalDual` factorization through `homDGM` -/

section EvalDualFactor

variable {R : Type} [CommRing R] {U A : DifferentialGradedAlgebra.{0, 0} R}
  {α : Type} [Fintype α] [DecidableEq α] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The `E (TwistEnd.dga data)`-linear DG module morphism `T_E ⟶ twistBimDGM data T_U` induced by a
`P1TwistLift`. -/
def twistColLiftMap {data : TwistCol.Data U α} {ρ : A.Hom (TwistEnd.dga data)}
    {ψ : A.Hom U} {T : TwistCol.Data (E A) ι} {vL vR : ι → A.A}
    {hvL : ∀ i, vL i ∈ A.grading 0} {hvR : ∀ i, vR i ∈ A.grading 0}
    (L : P1TwistLift data ρ (TwistCol.module (TwistCol.push (envMap ψ) T)) T vL vR hvL hvR)
    (hf : ∀ i, T.f i = pt A (vL i) (vR i)) :
    TwistCol.module (TwistCol.push (envMap ρ) T) ⟶
      twistBimDGM data (TwistCol.module (TwistCol.push (envMap ψ) T)) :=
  let B := TwistEnd.dga data
  let TU := TwistCol.push (envMap ψ) T
  let TB := TwistCol.push (envMap ρ) T
  { toFun :=
      { toFun := fun x ↦ ∑ j : ι, HSMul.hSMul (β := (twistBimDGM data (TwistCol.module TU)).M)
          (op (TwistCol.ent TB x j))
          (DirectSum.of (TwistBim data (TwistCol.module TU)) (T.deg j) (L.κ j))
        map_add' := fun x y ↦ by
          simp_rw [TwistCol.ent_add, Pi.add_apply, MulOpposite.op_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          rw [RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change op (c • TwistCol.ent TB x j) • _ = c • (op (TwistCol.ent TB x j) • _)
          rw [MulOpposite.op_smul, smul_assoc] }
    map_smul := fun x e ↦ by
      change ∑ j : ι, _ = op e • ∑ j : ι, _
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [TwistCol.ent_smul, op_mul, mul_smul]
    map_grading := fun m x hx ↦ Submodule.sum_mem _ fun j _ ↦ by
      have hm := (twistBimDGM data (TwistCol.module TU)).smul_mem (T.deg j) (m - T.deg j) _ _
        ⟨L.κ j, rfl⟩ (hx j)
      rwa [add_sub_cancel] at hm
    map_d := LinearMap.ext fun x ↦ by
      induction x using DirectSum.Decomposition.inductionOn (TwistCol.module TB).grading with
      | zero => simp [map_zero]
      | add u v hu hv =>
        simp only [LinearMap.comp_apply, map_add] at hu hv ⊢
        rw [hu, hv]
      | @homogeneous m x =>
        let tbOf (k : ℤ) (Z : TwistBim data (TwistCol.module TU) k) :
            (twistBimDGM data (TwistCol.module TU)).M := DirectSum.of _ k Z
        change ∑ j, op (TwistCol.ent TB ((TwistCol.module TB).d x.1) j) • tbOf (T.deg j) (L.κ j) =
          (twistBimDGM data (TwistCol.module TU)).d (∑ j, op (TwistCol.ent TB x.1 j) • tbOf (T.deg j) (L.κ j))
        rw [map_sum]
        have hR : ∀ j : ι, (twistBimDGM data (TwistCol.module TU)).d
              (op (TwistCol.ent TB x.1 j) • tbOf (T.deg j) (L.κ j)) =
            (∑ i : ι, op (TB.δ i j * TwistCol.ent TB x.1 j) • tbOf (T.deg i) (L.κ i)) +
              op (TwistCol.sgn TB j • (E B).d (TwistCol.ent TB x.1 j)) • tbOf (T.deg j) (L.κ j) := fun j ↦ by
          rw [(twistBimDGM data (TwistCol.module TU)).leibniz (T.deg j) (m - T.deg j)
              (tbOf (T.deg j) (L.κ j)) (TwistCol.ent TB x.1 j)
              (⟨L.κ j, rfl⟩) (x.2 j),
            twistBimDGM_of_d]
          have hdk : tbOf (T.deg j + 1) (TwistBim.d (L.κ j)) =
              ∑ i : ι, op (TB.δ i j) • tbOf (T.deg i) (L.κ i) := by
            have hsum_eq : TwistBim.d (L.κ j) = ∑ i : ι, TwistBim.castDeg (by ring)
                (TwistBim.envAct data (TwistCol.module TU) (L.κ i)
                  ((envMap ρ).map_grading _ _ (T.δ_mem i j))) :=
              TwistBim.ext fun a b ↦ by
                rw [L.κ_d j a b, TwistBim.val_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hcast' : ∀ {p q : ℤ} (h : p = q) (Z : TwistBim data (TwistCol.module TU) p),
                    (TwistBim.castDeg h Z).val a b = Z.val a b := by rintro p _ rfl _; rfl
                rw [hcast']; rfl
            rw [hsum_eq]; dsimp only [tbOf]; rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hmem : TB.δ i j ∈ (E B).grading (T.deg j - T.deg i + 1) := (envMap ρ).map_grading _ _ (T.δ_mem i j)
            rw [twistBimDGM_of_smul data (TwistCol.module TU) (L.κ i) hmem]
            have : ∀ {p q : ℤ} (h : p = q) (Z : TwistBim data (TwistCol.module TU) p),
                DirectSum.of (TwistBim data (TwistCol.module TU)) q (TwistBim.castDeg h Z) =
                  DirectSum.of (TwistBim data (TwistCol.module TU)) p Z := by rintro p _ rfl _; rfl
            exact this _ _
          change op (TwistCol.ent TB x.1 j) • tbOf (T.deg j + 1) (TwistBim.d (L.κ j)) + _ = _
          rw [hdk, Finset.smul_sum]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, ← op_mul]) ?_
          change ((T.deg j).negOnePow : ℤ) • op ((E B).d (TwistCol.ent TB x.1 j)) • tbOf (T.deg j) (L.κ j) =
            op (((T.deg j).negOnePow : ℤ) • (E B).d (TwistCol.ent TB x.1 j)) • tbOf (T.deg j) (L.κ j)
          rw [show op (((T.deg j).negOnePow : ℤ) • (E B).d (TwistCol.ent TB x.1 j)) =
              ((T.deg j).negOnePow : ℤ) • op ((E B).d (TwistCol.ent TB x.1 j)) from rfl, smul_assoc]
        rw [Finset.sum_congr rfl fun j _ ↦ hR j, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [TwistCol.ent_d, MulOpposite.op_add, add_smul, ← Finset.sum_smul,
          show (∑ j : ι, op (TB.δ i j * TwistCol.ent TB x.1 j)) = op (∑ j : ι, TB.δ i j * TwistCol.ent TB x.1 j) from
            (map_sum (MulOpposite.opAddEquiv (α := (E B).A)) _ _).symm] }

lemma twistColLiftMap_gen {data : TwistCol.Data U α} {ρ : A.Hom (TwistEnd.dga data)}
    {ψ : A.Hom U} {T : TwistCol.Data (E A) ι} {vL vR : ι → A.A}
    {hvL : ∀ i, vL i ∈ A.grading 0} {hvR : ∀ i, vR i ∈ A.grading 0}
    (L : P1TwistLift data ρ (TwistCol.module (TwistCol.push (envMap ψ) T)) T vL vR hvL hvR)
    (hf : ∀ i, T.f i = pt A (vL i) (vR i)) (j : ι) :
    (twistColLiftMap L hf).toFun (TwistCol.gen (TwistCol.push (envMap ρ) T) j) =
      DirectSum.of (TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) T))) (T.deg j) (L.κ j) := by
  let B := TwistEnd.dga data
  let TB := TwistCol.push (envMap ρ) T
  let TU := TwistCol.push (envMap ψ) T
  let tbOf (k : ℤ) (Z : TwistBim data (TwistCol.module TU) k) :
      (twistBimDGM data (TwistCol.module TU)).M := DirectSum.of _ k Z
  change ∑ i, op (TwistCol.ent TB (TwistCol.gen TB j) i) • tbOf (T.deg i) (L.κ i) = _
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by
      rw [TwistCol.ent_gen, Pi.single_eq_of_ne hi, MulOpposite.op_zero, zero_smul]) (by simp),
    TwistCol.ent_gen, Pi.single_eq_same]
  have hf_eq : TB.f j = pt B (ρ.toAlgebraHom (vL j)) (ρ.toAlgebraHom (vR j)) := by
    change (envMap ρ).toAlgebraHom (T.f j) = _; rw [hf j, dlp_envMap_pt]
  have hfm : TB.f j ∈ (E B).grading 0 := TB.f_mem j
  rw [twistBimDGM_of_smul data _ (L.κ j) hfm]
  have hof : ∀ {a b : ℤ} (h : a = b) (X : TwistBim data (TwistCol.module TU) a)
      (Y : TwistBim data (TwistCol.module TU) b),
      (∀ p q, X.val p q = Y.val p q) →
        DirectSum.of (TwistBim data (TwistCol.module TU)) a X =
          DirectSum.of (TwistBim data (TwistCol.module TU)) b Y := by
    rintro a _ rfl X Y h; exact congrArg _ (TwistBim.ext h)
  refine hof (add_zero _) _ _ fun p q ↦ ?_
  change TwistBim.envActEntry data _ (L.κ j) p q (TB.f j) = (L.κ j).val p q
  rw [hf_eq, ← TwistBim.lmul0_rmul0_eq_envAct data _ (L.κ j) (ρ.map_grading 0 _ (hvL j)) (ρ.map_grading 0 _ (hvR j)),
    L.κ_right j, L.κ_left j]

/-- `evalDual L hf` packaged as a morphism of right DG `E (TwistEnd.dga data)`-modules. -/
def evalDualDGM {data : TwistCol.Data U α} {ρ : A.Hom (TwistEnd.dga data)}
    {ψ : A.Hom U} {T : TwistCol.Data (E A) ι} {vL vR : ι → A.A}
    {hvL : ∀ i, vL i ∈ A.grading 0} {hvR : ∀ i, vR i ∈ A.grading 0}
    (L : P1TwistLift data ρ (TwistCol.module (TwistCol.push (envMap ψ) T)) T vL vR hvL hvR)
    (hf : ∀ i, T.f i = pt A (vL i) (vR i)) :
    twistBimDGM data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T))) ⟶
      TwistCol.module (TwistCol.push (envMap ρ) (bimDualData A T)) where
  toFun := DirectSum.toModule R ℤ _ fun m ↦ evalDual L hf m
  map_smul x e := by
    induction e using DirectSum.Decomposition.inductionOn (E (TwistEnd.dga data)).grading with
    | zero => simp [map_zero]
    | add _ _ h₁ h₂ => simp [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
    | @homogeneous de e =>
    induction x using DirectSum.induction_on with
    | zero => simp
    | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
    | of m G =>
      rw [twistBimDGM_of_smul data _ G e.2]
      change DirectSum.toModule R ℤ _ (fun k ↦ evalDual L hf k) (DirectSum.lof R ℤ _ (m + de) _) =
        op e.1 • DirectSum.toModule R ℤ _ (fun k ↦ evalDual L hf k) (DirectSum.lof R ℤ _ m G)
      rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
      exact evalDual_envAct L hf G e.2
  map_grading m x hx := by
    obtain ⟨G, rfl⟩ := hx
    change DirectSum.toModule R ℤ _ (fun k ↦ evalDual L hf k) (DirectSum.lof R ℤ _ m G) ∈ _
    rw [DirectSum.toModule_lof]; exact evalDual_mem L hf G
  map_d := LinearMap.ext fun x ↦ by
    change DirectSum.toModule R ℤ _ (fun k ↦ evalDual L hf k) ((twistBimDGM data _).d x) =
      (TwistCol.module _).d (DirectSum.toModule R ℤ _ (fun k ↦ evalDual L hf k) x)
    induction x using DirectSum.induction_on with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
    | of m G =>
      rw [twistBimDGM_of_d, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof,
        ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
      exact (evalDual_d L hf G).symm

lemma evalDualQI_iff_dgmQuasiIso {data : TwistCol.Data U α} {ρ : A.Hom (TwistEnd.dga data)}
    {ψ : A.Hom U} {T : TwistCol.Data (E A) ι} {vL vR : ι → A.A}
    {hvL : ∀ i, vL i ∈ A.grading 0} {hvR : ∀ i, vR i ∈ A.grading 0}
    (L : P1TwistLift data ρ (TwistCol.module (TwistCol.push (envMap ψ) T)) T vL vR hvL hvR)
    (hf : ∀ i, T.f i = pt A (vL i) (vR i)) :
    EvalDualQI L hf ↔ DGMQuasiIso (evalDualDGM L hf) := by
  constructor
  · intro ⟨hs, hi⟩
    refine ⟨fun m y hy hdy ↦ ?_, fun m x hx hdx hy ↦ ?_⟩
    · obtain ⟨G, h, hG, hhm, hdh⟩ := hs m y hy hdy
      refine ⟨DirectSum.of _ m G, h, ⟨G, rfl⟩, ?_, hhm, ?_⟩
      · rw [twistBimDGM_of_d, hG, map_zero]
      · exact hdh.trans (by
          change evalDual L hf m G - y = DirectSum.toModule R ℤ _ (fun k ↦ evalDual L hf k)
            (DirectSum.lof R ℤ _ m G) - y
          rw [DirectSum.toModule_lof])
    · obtain ⟨G, rfl⟩ := hx
      rw [DirectSum.lof_eq_of, twistBimDGM_of_d] at hdx
      have hG0 : TwistBim.d G = 0 := DirectSum.of_injective _ (hdx.trans (map_zero _).symm)
      obtain ⟨y, hym, hdy⟩ := hy
      obtain ⟨U₀, hU₀⟩ := hi m G y hG0 hym (hdy.trans (by
        change DirectSum.toModule R ℤ _ (fun k ↦ evalDual L hf k) (DirectSum.lof R ℤ _ (m + 1) G) = _
        rw [DirectSum.toModule_lof]))
      exact ⟨DirectSum.of _ m U₀, ⟨U₀, rfl⟩, by rw [twistBimDGM_of_d, hU₀, DirectSum.lof_eq_of]⟩
  · intro ⟨hs, hi⟩
    refine ⟨fun m y hy hdy ↦ ?_, fun m G y hG hym hdy ↦ ?_⟩
    · obtain ⟨x, h, ⟨G, rfl⟩, hdx, hhm, hdh⟩ := hs m y hy hdy
      rw [DirectSum.lof_eq_of, twistBimDGM_of_d] at hdx
      refine ⟨G, h, DirectSum.of_injective _ (hdx.trans (map_zero _).symm), hhm, hdh.trans ?_⟩
      change DirectSum.toModule R ℤ _ (fun k ↦ evalDual L hf k) (DirectSum.lof R ℤ _ m G) - y = _
      rw [DirectSum.toModule_lof]
    · obtain ⟨u, ⟨U₀, rfl⟩, hdu⟩ := hi m (DirectSum.of _ (m + 1) G) ⟨G, rfl⟩
        (by rw [twistBimDGM_of_d, hG, map_zero]) ⟨y, hym, hdy.trans (by
          change _ = DirectSum.toModule R ℤ _ (fun k ↦ evalDual L hf k) (DirectSum.lof R ℤ _ (m + 1) G)
          rw [DirectSum.toModule_lof])⟩
      rw [DirectSum.lof_eq_of, twistBimDGM_of_d] at hdu
      exact ⟨U₀, DirectSum.of_injective _ hdu⟩

def evalDualMat_lin_left {data : TwistCol.Data U α} (ψ : A.Hom U)
    (T : TwistCol.Data (E A) ι) (dj m : ℤ)
    (G : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T))) m) :
    TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) T)) dj →ₗ[R] (E (TwistEnd.dga data)).A where
  toFun X := evalDualMat data ψ T dj m X G
  map_add' X₁ X₂ := by
    unfold evalDualMat
    simp only [TwistBim.val_add, TwistCol.ent_add, Pi.add_apply, map_add, LinearMap.add_apply,
      Finset.sum_add_distrib]
  map_smul' c X := by
    unfold evalDualMat
    simp only [RingHom.id_apply, TwistBim.val_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    change evalDualPairE data dj _ _ _ _ _ (c • _) _ = c • _
    rw [map_smul, LinearMap.smul_apply]; rfl

/-- Degree-`m` homogeneous evaluation map `twistBimDGM data T_U ⟶ regEnv (TwistEnd.dga data)`. -/
def evalDualToHomDeg (data : TwistCol.Data U α) (ψ : A.Hom U) (T : TwistCol.Data (E A) ι)
    (m : ℤ) (G : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T))) m) :
    HomogeneousMap (E (TwistEnd.dga data))
      (twistBimDGM data (TwistCol.module (TwistCol.push (envMap ψ) T)))
      (regEnv (TwistEnd.dga data)) m :=
  ⟨DirectSum.toModule R ℤ _ fun dj ↦ ((m * dj).negOnePow : ℤ) • evalDualMat_lin_left ψ T dj m G,
   fun dj x hx ↦ by
     obtain ⟨X, rfl⟩ := hx
     change DirectSum.toModule R ℤ _ _ (DirectSum.lof R ℤ _ dj X) ∈ (regEnv (TwistEnd.dga data)).grading (dj + m)
     rw [DirectSum.toModule_lof]
     change ((m * dj).negOnePow : ℤ) • evalDualMat data ψ T dj m X G ∈ (E (TwistEnd.dga data)).grading (dj + m)
     rw [add_comm]
     exact zsmul_mem (evalDualMat_mem data ψ T dj m X G) _,
   fun e x ↦ by
     induction e using DirectSum.Decomposition.inductionOn (E (TwistEnd.dga data)).grading with
     | zero => simp [map_zero]
     | add _ _ h₁ h₂ => simp [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
     | @homogeneous de e =>
     induction x using DirectSum.induction_on with
     | zero => simp
     | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
     | of dj X =>
       rw [twistBimDGM_of_smul data _ X e.2]
       change DirectSum.toModule R ℤ _ _ (DirectSum.lof R ℤ _ (dj + de) _) =
         op e.1 • DirectSum.toModule R ℤ _ _ (DirectSum.lof R ℤ _ dj X)
       rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
       change ((m * (dj + de)).negOnePow : ℤ) • evalDualMat data ψ T (dj + de) m
           (TwistBim.envAct data _ X e.2) G =
         HSMul.hSMul (β := (regEnv (TwistEnd.dga data)).M) (op e.1) (((m * dj).negOnePow : ℤ) • evalDualMat data ψ T dj m X G)
       rw [evalDualMat_envAct_left data ψ T X G e.2, smul_smul, edh_negOnePow_mul,
         smul_comm (op e.1), regEnv_smul_of_mem (TwistEnd.dga data) (evalDualMat_mem data ψ T dj m X G) e.2,
         smul_smul, edh_negOnePow_mul]
       congr 1; exact edh_negOnePow_eq ⟨0, by ring⟩⟩

lemma evalDualToHomDeg_apply (data : TwistCol.Data U α) (ψ : A.Hom U) (T : TwistCol.Data (E A) ι)
    (m dj : ℤ) (G : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T))) m)
    (X : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) T)) dj) :
    (evalDualToHomDeg data ψ T m G).val
      (DirectSum.of (TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) T))) dj X) =
      ((m * dj).negOnePow : ℤ) • evalDualMat data ψ T dj m X G := by
  rw [← DirectSum.lof_eq_of R]
  exact DirectSum.toModule_lof R dj X

def evalDualToHom (data : TwistCol.Data U α) (ψ : A.Hom U) (T : TwistCol.Data (E A) ι) :
    restrictScalars (baseHom (E (TwistEnd.dga data)))
      (twistBimDGM data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T)))) ⟶
    homDGM (E (TwistEnd.dga data))
      (twistBimDGM data (TwistCol.module (TwistCol.push (envMap ψ) T)))
      (regEnv (TwistEnd.dga data)) :=
  let B := TwistEnd.dga data
  let TU := TwistCol.push (envMap ψ) T
  let TUd := TwistCol.push (envMap ψ) (bimDualData A T)
  let mkHom := evalDualToHomDeg data ψ T
  let mkHomLin (m : ℤ) : TwistBim data (TwistCol.module TUd) m →ₗ[R]
      ↥(HomogeneousMap (E B) (twistBimDGM data (TwistCol.module TU)) (regEnv B) m) :=
    { toFun := mkHom m
      map_add' := fun G₁ G₂ ↦ Subtype.ext (DirectSum.linearMap_ext R fun dj ↦ LinearMap.ext fun X ↦ by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.coe_add, LinearMap.add_apply]
          change DirectSum.toModule R ℤ (E B).A _ (DirectSum.lof R ℤ _ dj X) =
            DirectSum.toModule R ℤ (E B).A _ (DirectSum.lof R ℤ _ dj X) +
            DirectSum.toModule R ℤ (E B).A _ (DirectSum.lof R ℤ _ dj X)
          rw [DirectSum.toModule_lof, DirectSum.toModule_lof, DirectSum.toModule_lof]
          change ((m * dj).negOnePow : ℤ) • evalDualMat data ψ T dj m X (G₁ + G₂) =
            ((m * dj).negOnePow : ℤ) • evalDualMat data ψ T dj m X G₁ +
            ((m * dj).negOnePow : ℤ) • evalDualMat data ψ T dj m X G₂
          rw [← smul_add]; congr 1; unfold evalDualMat
          simp only [TwistBim.val_add, TwistCol.ent_add, Pi.add_apply, map_add, Finset.sum_add_distrib])
      map_smul' := fun c G ↦ Subtype.ext (DirectSum.linearMap_ext R fun dj ↦ LinearMap.ext fun X ↦ by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, RingHom.id_apply, SetLike.val_smul, LinearMap.smul_apply]
          change DirectSum.toModule R ℤ (E B).A _ (DirectSum.lof R ℤ _ dj X) =
            c • DirectSum.toModule R ℤ (E B).A _ (DirectSum.lof R ℤ _ dj X)
          rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
          change ((m * dj).negOnePow : ℤ) • evalDualMat data ψ T dj m X (c • G) =
            c • (((m * dj).negOnePow : ℤ) • evalDualMat data ψ T dj m X G)
          rw [smul_comm]; congr 1; unfold evalDualMat
          simp only [TwistBim.val_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          change evalDualPairE data dj _ _ _ _ _ _ (c • _) = c • _; rw [map_smul]; rfl) }
  let f : (⨁ k, TwistBim data (TwistCol.module TUd) k) →ₗ[R]
      (⨁ k, ↥(HomogeneousMap (E B) (twistBimDGM data (TwistCol.module TU)) (regEnv B) k)) :=
    DirectSum.toModule R ℤ
      (⨁ k, ↥(HomogeneousMap (E B) (twistBimDGM data (TwistCol.module TU)) (regEnv B) k))
      fun m ↦ (DirectSum.lof R ℤ
        (fun k ↦ ↥(HomogeneousMap (E B) (twistBimDGM data (TwistCol.module TU)) (regEnv B) k)) m).comp (mkHomLin m)
  have hf_of : ∀ (m : ℤ) (G : TwistBim data (TwistCol.module TUd) m),
      f (DirectSum.of (TwistBim data (TwistCol.module TUd)) m G) =
        DirectSum.of (fun k ↦ ↥(HomogeneousMap (E B) (twistBimDGM data (TwistCol.module TU)) (regEnv B) k)) m
          (mkHom m G) := fun m G ↦ by
    rw [← DirectSum.lof_eq_of R]; exact (DirectSum.toModule_lof R m G).trans rfl
  { toFun := f
    map_smul := fun x r ↦ by
      let rR : R := r
      let x0 : (twistBimDGM data (TwistCol.module TUd)).M := x
      change f (op (algebraMap R (E B).A rR) • x0) = rR • f x0
      rw [Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, smul_assoc, op_one, one_smul]
      exact f.map_smul rR x0
    map_grading := fun m x hx ↦ by
      obtain ⟨G, rfl⟩ := hx
      exact ⟨mkHom m G, (hf_of m G).symm⟩
    map_d := LinearMap.ext fun x ↦ by
      change f ((twistBimDGM data (TwistCol.module TUd)).d x) =
        (homDGM (E B) (twistBimDGM data (TwistCol.module TU)) (regEnv B)).d (f x)
      induction x using DirectSum.induction_on with
      | zero => simp [map_zero]
      | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
      | of m G =>
        rw [twistBimDGM_of_d, hf_of, hf_of, groundDGM_of_d]
        refine congrArg _ (Subtype.ext (DirectSum.linearMap_ext R fun dj ↦ LinearMap.ext fun X ↦ ?_))
        have hmk : ∀ (k r : ℤ) (Z : TwistBim data (TwistCol.module TUd) k)
            (W : TwistBim data (TwistCol.module TU) r),
            (mkHom k Z).val (DirectSum.lof R ℤ _ r W) =
              ((k * r).negOnePow : ℤ) • evalDualMat data ψ T r k W Z := fun k r Z W ↦ by
          dsimp only [mkHom]; exact (DirectSum.toModule_lof R r W).trans rfl
        rw [LinearMap.comp_apply, LinearMap.comp_apply]
        refine (hmk (m + 1) dj (TwistBim.d G) X).trans ?_
        change (((m + 1) * dj).negOnePow : ℤ) • evalDualMat data ψ T dj (m + 1) X (TwistBim.d G) =
          (regEnv B).d ((mkHom m G).val (DirectSum.lof R ℤ _ dj X)) -
            DifferentialGraded.gradedSign R m •
              (mkHom m G).val ((twistBimDGM data (TwistCol.module TU)).d (DirectSum.of _ dj X))
        rw [hmk m dj G X, twistBimDGM_of_d, ← DirectSum.lof_eq_of R, hmk m (dj + 1) G (TwistBim.d X)]
        have hgs : ∀ (z : ℤ) (v : (E B).A), DifferentialGraded.gradedSign R z • v = (z.negOnePow : ℤ) • v :=
          fun z v ↦ by
            rw [DifferentialGraded.gradedSign, ← Int.cast_smul_eq_zsmul R]
            rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · have h1 : ((k + k).negOnePow : ℤ) = 1 := by rw [dlp_negOnePow_eq (b := 0) ⟨k, by ring⟩]; rfl
              have h2 : Even (k + k).natAbs := ⟨k.natAbs, by omega⟩
              rw [h1, Int.cast_one, one_smul, h2.neg_one_pow, one_smul]
            · have h1 : ((2 * k + 1).negOnePow : ℤ) = -1 := by rw [dlp_negOnePow_eq (b := 1) ⟨k, by ring⟩]; rfl
              have h2 : Odd (2 * k + 1).natAbs := ⟨(2 * k + 1).natAbs / 2, by omega⟩
              rw [h1, Int.cast_neg, Int.cast_one, h2.neg_one_pow]
        rw [map_zsmul, hgs, smul_smul, edh_negOnePow_mul]
        have hd := congrArg ((((m + 1) * dj).negOnePow : ℤ) • ·) (evalDualMat_d data ψ T dj m X G)
        rw [smul_smul, edh_negOnePow_mul, smul_add, smul_smul, edh_negOnePow_mul] at hd
        have h1 : (((m + 1) * dj + dj).negOnePow : ℤ) = ((m * dj).negOnePow : ℤ) :=
          edh_negOnePow_eq ⟨dj, by ring⟩
        have h2 : (((m + 1) * dj + dj).negOnePow : ℤ) = ((m + m * (dj + 1)).negOnePow : ℤ) :=
          edh_negOnePow_eq ⟨dj - m, by ring⟩
        rw [h1] at hd; rw [← h1, h2]
        exact eq_sub_of_add_eq (by rw [← h2, h1]; exact hd.symm) }

/-- Degree-`m` homogeneous map `TwistCol.module T_E ⟶ regEnv B` paired with `y : (TwistCol.module T_E^∨)^m`. -/
def twistColDualToHomDeg (data : TwistCol.Data U α) (ρ : A.Hom (TwistEnd.dga data))
    (T : TwistCol.Data (E A) ι) (m : ℤ)
    (y : (TwistCol.module (TwistCol.push (envMap ρ) (bimDualData A T))).grading m) :
    HomogeneousMap (E (TwistEnd.dga data))
      (TwistCol.module (TwistCol.push (envMap ρ) T)) (regEnv (TwistEnd.dga data)) m :=
  ⟨{ toFun := fun x ↦ ∑ j : ι, ((m * T.deg j).negOnePow : ℤ) •
        (HSMul.hSMul (β := (regEnv (TwistEnd.dga data)).M)
          (op (TwistCol.ent (TwistCol.push (envMap ρ) T) x j))
          (TwistCol.ent (TwistCol.push (envMap ρ) (bimDualData A T)) y.1 j))
     map_add' := fun _ _ ↦ by
       simp_rw [TwistCol.ent_add, Pi.add_apply, MulOpposite.op_add, add_smul, smul_add, Finset.sum_add_distrib]
     map_smul' := fun c _ ↦ by
       rw [RingHom.id_apply, Finset.smul_sum]
       refine Finset.sum_congr rfl fun j _ ↦ ?_
       change ((m * T.deg j).negOnePow : ℤ) • (op (c • TwistCol.ent _ _ j) • _) = _
       rw [MulOpposite.op_smul, smul_assoc, smul_comm (((m * T.deg j).negOnePow : ℤ)) c] },
   fun dx x hx ↦ Submodule.sum_mem _ fun j _ ↦ zsmul_mem (by
     have hym : TwistCol.ent (TwistCol.push (envMap ρ) (bimDualData A T)) y.1 j ∈ (E (TwistEnd.dga data)).grading (m + T.deg j) := by
       have h := y.2 j; change _ ∈ (E (TwistEnd.dga data)).grading (m - -T.deg j) at h; rwa [sub_neg_eq_add] at h
     have hsm := (regEnv (TwistEnd.dga data)).smul_mem (m + T.deg j) (dx - T.deg j) _ _ hym (hx j)
     rwa [show m + T.deg j + (dx - T.deg j) = dx + m from by ring] at hsm) _,
   fun e x ↦ by
     change ∑ j : ι, _ = op e • ∑ j : ι, _
     rw [Finset.smul_sum]
     refine Finset.sum_congr rfl fun j _ ↦ ?_
     rw [smul_comm (op e), TwistCol.ent_smul, op_mul, mul_smul]⟩

def twistColDualToHomDegLin (data : TwistCol.Data U α) (ρ : A.Hom (TwistEnd.dga data))
    (T : TwistCol.Data (E A) ι) (m : ℤ) :
    ↥((TwistCol.module (TwistCol.push (envMap ρ) (bimDualData A T))).grading m) →ₗ[R]
      ↥(HomogeneousMap (E (TwistEnd.dga data))
        (TwistCol.module (TwistCol.push (envMap ρ) T)) (regEnv (TwistEnd.dga data)) m) where
  toFun := twistColDualToHomDeg data ρ T m
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ by
    dsimp only [twistColDualToHomDeg]; simp [TwistCol.ent_add, smul_add, Finset.sum_add_distrib])
  map_smul' c y := Subtype.ext (LinearMap.ext fun x ↦ by
    let B := TwistEnd.dga data
    let TB := TwistCol.push (envMap ρ) T
    let TBd := TwistCol.push (envMap ρ) (bimDualData A T)
    change ∑ j : ι, ((m * T.deg j).negOnePow : ℤ) •
        HSMul.hSMul (β := (regEnv B).M) (op (TwistCol.ent TB x j)) (TwistCol.ent TBd (c • y.1) j) =
      c • ∑ j : ι, ((m * T.deg j).negOnePow : ℤ) •
        HSMul.hSMul (β := (regEnv B).M) (op (TwistCol.ent TB x j)) (TwistCol.ent TBd y.1 j)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show TwistCol.ent TBd (c • y.1) j = c • TwistCol.ent TBd y.1 j from rfl]
    rw [smul_comm (op (TwistCol.ent TB x j)) c, smul_comm ((m * T.deg j).negOnePow : ℤ) c])

/-- Strict isomorphism between `TwistCol.module T_E^∨` (over `groundDGA R`) and
`homDGM (E B) (TwistCol.module T_E) (regEnv B)`. -/
def twistColDualToHomIso (data : TwistCol.Data U α) (ρ : A.Hom (TwistEnd.dga data))
    (T : TwistCol.Data (E A) ι) :
    restrictScalars (baseHom (E (TwistEnd.dga data)))
      (TwistCol.module (TwistCol.push (envMap ρ) (bimDualData A T))) ≅
    homDGM (E (TwistEnd.dga data))
      (TwistCol.module (TwistCol.push (envMap ρ) T))
      (regEnv (TwistEnd.dga data)) := by
  let B := TwistEnd.dga data
  let TB := TwistCol.push (envMap ρ) T
  let TBd := TwistCol.push (envMap ρ) (bimDualData A T)
  let fwdM := twistColDualToHomDeg data ρ T
  let fwdLin := twistColDualToHomDegLin data ρ T
  let fwdFun : (TwistCol.module TBd).M →ₗ[R]
      (⨁ k, ↥(HomogeneousMap (E B) (TwistCol.module TB) (regEnv B) k)) :=
    (DirectSum.toModule R ℤ
      (⨁ k, ↥(HomogeneousMap (E B) (TwistCol.module TB) (regEnv B) k))
      fun m ↦ (DirectSum.lof R ℤ
        (fun k ↦ ↥(HomogeneousMap (E B) (TwistCol.module TB) (regEnv B) k)) m).comp (fwdLin m)).comp
      (DirectSum.decomposeLinearEquiv (TwistCol.module TBd).grading).toLinearMap
  have hfwd_of : ∀ (k : ℤ) (z : (TwistCol.module TBd).M) (hz : z ∈ (TwistCol.module TBd).grading k),
      fwdFun z = DirectSum.of (fun r ↦ ↥(HomogeneousMap (E B) (TwistCol.module TB) (regEnv B) r)) k
        (fwdM k ⟨z, hz⟩) := fun k z hz ↦ by
    dsimp only [fwdFun]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_of_mem (TwistCol.module TBd).grading hz, ← DirectSum.lof_eq_of R]
    exact (DirectSum.toModule_lof (M := fun r ↦ ↥((TwistCol.module TBd).grading r)) R k ⟨z, hz⟩).trans rfl
  let fwd : restrictScalars (baseHom (E B)) (TwistCol.module TBd) ⟶ homDGM (E B) (TwistCol.module TB) (regEnv B) :=
    { toFun := fwdFun
      map_smul := fun x r ↦ by
        let rR : R := r
        let x0 : (TwistCol.module TBd).M := x
        change fwdFun (op (algebraMap R (E B).A rR) • x0) = rR • fwdFun x0
        rw [Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, smul_assoc, op_one, one_smul]
        exact fwdFun.map_smul rR x0
      map_grading := fun m x hx ↦ ⟨fwdM m ⟨x, hx⟩, (hfwd_of m x hx).symm⟩
      map_d := LinearMap.ext fun y ↦ by
        change fwdFun ((TwistCol.module TBd).d y) =
          (homDGM (E B) (TwistCol.module TB) (regEnv B)).d (fwdFun y)
        induction y using DirectSum.Decomposition.inductionOn (TwistCol.module TBd).grading with
        | zero => rw [map_zero, map_zero, map_zero]
        | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
        | @homogeneous m y =>
          rw [hfwd_of (m + 1) _ ((TwistCol.module TBd).d_mem m y.1 y.2), hfwd_of m y.1 y.2, groundDGM_of_d]
          refine congrArg _ (Subtype.ext (LinearMap.ext fun x ↦ ?_))
          induction x using DirectSum.Decomposition.inductionOn (TwistCol.module TB).grading with
          | zero => simp [map_zero]
          | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
          | @homogeneous dx x =>
            have hgs : ∀ (z : ℤ) (v : (E B).A), DifferentialGraded.gradedSign R z • v = (z.negOnePow : ℤ) • v :=
              fun z v ↦ by
                rw [DifferentialGraded.gradedSign, ← Int.cast_smul_eq_zsmul R]
                rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
                · have h1 : ((k + k).negOnePow : ℤ) = 1 := by rw [dlp_negOnePow_eq (b := 0) ⟨k, by ring⟩]; rfl
                  have h2 : Even (k + k).natAbs := ⟨k.natAbs, by omega⟩
                  rw [h1, Int.cast_one, one_smul, h2.neg_one_pow, one_smul]
                · have h1 : ((2 * k + 1).negOnePow : ℤ) = -1 := by rw [dlp_negOnePow_eq (b := 1) ⟨k, by ring⟩]; rfl
                  have h2 : Odd (2 * k + 1).natAbs := ⟨(2 * k + 1).natAbs / 2, by omega⟩
                  rw [h1, Int.cast_neg, Int.cast_one, h2.neg_one_pow]
            change ∑ j : ι, (((m + 1) * T.deg j).negOnePow : ℤ) •
                HSMul.hSMul (β := (regEnv B).M) (op (TwistCol.ent TB x.1 j))
                  (TwistCol.ent TBd ((TwistCol.module TBd).d y.1) j) =
              (regEnv B).d (∑ j : ι, ((m * T.deg j).negOnePow : ℤ) •
                HSMul.hSMul (β := (regEnv B).M) (op (TwistCol.ent TB x.1 j)) (TwistCol.ent TBd y.1 j)) -
              DifferentialGraded.gradedSign R m • ∑ j : ι, ((m * T.deg j).negOnePow : ℤ) •
                HSMul.hSMul (β := (regEnv B).M) (op (TwistCol.ent TB ((TwistCol.module TB).d x.1) j))
                  (TwistCol.ent TBd y.1 j)
            have hym : ∀ j, TwistCol.ent TBd y.1 j ∈ (E B).grading (m + T.deg j) := fun j ↦ by
              have h := y.2 j; change _ ∈ (E B).grading (m - -T.deg j) at h; rwa [sub_neg_eq_add] at h
            rw [map_sum, hgs, Finset.smul_sum, ← Finset.sum_sub_distrib]
            simp_rw [TwistCol.ent_d, map_zsmul]
            have hL : ∀ j, (((m + 1) * T.deg j).negOnePow : ℤ) •
                  HSMul.hSMul (β := (regEnv B).M)
                    (op (TwistCol.ent TB x.1 j))
                    (∑ i, TBd.δ j i * TwistCol.ent TBd y.1 i + TwistCol.sgn TBd j • (E B).d (TwistCol.ent TBd y.1 j)) =
                (∑ i, (((m + 1) * T.deg j).negOnePow : ℤ) •
                  HSMul.hSMul (β := (regEnv B).M) (op (TwistCol.ent TB x.1 j)) (TBd.δ j i * TwistCol.ent TBd y.1 i)) +
                ((m * T.deg j).negOnePow : ℤ) •
                  HSMul.hSMul (β := (regEnv B).M) (op (TwistCol.ent TB x.1 j)) ((E B).d (TwistCol.ent TBd y.1 j)) := fun j ↦ by
              rw [smul_add, smul_add, Finset.smul_sum, Finset.smul_sum, smul_comm (op _), smul_smul]
              congr 1; congr 1
              simp only [TwistCol.sgn, edh_negOnePow_mul]
              exact edh_negOnePow_eq ⟨0, by
                change ((m + 1) * T.deg j + -T.deg j) - m * T.deg j = _; ring⟩
            have hR : ∀ j, ((m * T.deg j).negOnePow : ℤ) • (regEnv B).d
                    (HSMul.hSMul (β := (regEnv B).M) (op (TwistCol.ent TB x.1 j)) (TwistCol.ent TBd y.1 j)) -
                  (m.negOnePow : ℤ) • ((m * T.deg j).negOnePow : ℤ) •
                    HSMul.hSMul (β := (regEnv B).M)
                      (op (∑ i, TB.δ j i * TwistCol.ent TB x.1 i + TwistCol.sgn TB j • (E B).d (TwistCol.ent TB x.1 j)))
                      (TwistCol.ent TBd y.1 j) =
                ((m * T.deg j).negOnePow : ℤ) •
                  HSMul.hSMul (β := (regEnv B).M) (op (TwistCol.ent TB x.1 j)) ((E B).d (TwistCol.ent TBd y.1 j)) -
                ∑ i, ((m + m * T.deg j).negOnePow : ℤ) •
                  HSMul.hSMul (β := (regEnv B).M) (op (TwistCol.ent TB x.1 i))
                    (HSMul.hSMul (β := (regEnv B).M) (op (TB.δ j i)) (TwistCol.ent TBd y.1 j)) := fun j ↦ by
              have hleib := (regEnv B).leibniz (m + T.deg j) (dx - T.deg j)
                (TwistCol.ent TBd y.1 j) (TwistCol.ent TB x.1 j) (hym j) (x.2 j)
              rw [hleib, smul_add, smul_smul, edh_negOnePow_mul, smul_smul, edh_negOnePow_mul,
                MulOpposite.op_add, add_smul, smul_add, TwistCol.sgn,
                show HSMul.hSMul (β := (regEnv B).M)
                    (op (((TB.deg j).negOnePow : ℤ) • (E B).d (TwistCol.ent TB x.1 j))) (TwistCol.ent TBd y.1 j) =
                  (((T.deg j).negOnePow : ℤ)) •
                    HSMul.hSMul (β := (regEnv B).M) (op ((E B).d (TwistCol.ent TB x.1 j))) (TwistCol.ent TBd y.1 j) from by
                  rw [show op (((TB.deg j).negOnePow : ℤ) • (E B).d (TwistCol.ent TB x.1 j)) =
                      ((T.deg j).negOnePow : ℤ) • op ((E B).d (TwistCol.ent TB x.1 j)) from rfl, smul_assoc],
                smul_smul, edh_negOnePow_mul,
                show ((m * T.deg j + (m + T.deg j)).negOnePow : ℤ) = ((m + m * T.deg j + T.deg j).negOnePow : ℤ) from
                  congrArg _ (by ring)]
              rw [add_sub_add_right_eq_sub, sub_eq_add_neg,
                show (∑ i, TB.δ j i * TwistCol.ent TB x.1 i) = ∑ i, TB.δ j i * TwistCol.ent TB x.1 i from rfl]
              have hsum : HSMul.hSMul (β := (regEnv B).M) (op (∑ i, TB.δ j i * TwistCol.ent TB x.1 i)) (TwistCol.ent TBd y.1 j) =
                  ∑ i, HSMul.hSMul (β := (regEnv B).M) (op (TwistCol.ent TB x.1 i))
                    (HSMul.hSMul (β := (regEnv B).M) (op (TB.δ j i)) (TwistCol.ent TBd y.1 j)) := by
                rw [show op (∑ i, TB.δ j i * TwistCol.ent TB x.1 i) = ∑ i, op (TB.δ j i * TwistCol.ent TB x.1 i) from
                  map_sum (MulOpposite.opAddEquiv (α := (E B).A)) _ _, Finset.sum_smul]
                exact Finset.sum_congr rfl fun i _ ↦ by rw [op_mul, mul_smul]
              rw [hsum, Finset.smul_sum, ← sub_eq_add_neg]; rfl
            rw [Finset.sum_congr rfl fun j _ ↦ hL j, Finset.sum_congr rfl fun j _ ↦ hR j,
              Finset.sum_add_distrib, Finset.sum_sub_distrib, add_comm, sub_eq_add_neg]
            congr 1
            rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [show TBd.δ i j = -(((T.deg i * (1 + T.deg j)).negOnePow : ℤ) • envSwapLin B (TB.δ j i)) from by
              change (envMap ρ).toAlgebraHom ((bimDualData A T).δ i j) = _
              rw [ed_bimDual_δ, map_neg, map_zsmul, ed_envMap_envSwapLin]; rfl]
            rw [neg_mul, smul_mul_assoc, smul_neg, smul_neg, smul_comm (op _), smul_smul, edh_negOnePow_mul,
              regEnv_smul_of_mem B (hym j) (TB.δ_mem j i), smul_comm (op _), smul_smul, edh_negOnePow_mul]
            congr 1; congr 1
            apply edh_negOnePow_eq
            obtain ⟨k, hk⟩ := Int.even_mul_succ_self (T.deg j)
            exact ⟨T.deg i - m + k - T.deg j, by
              change (m + 1) * T.deg i + T.deg i * (1 + T.deg j) -
                (m + m * T.deg j + (m + T.deg j) * (T.deg i - T.deg j + 1)) = _
              have hk' : T.deg j * T.deg j + T.deg j = k + k := by linear_combination hk
              linear_combination hk'⟩ }
  refine Hom.isoOfBijective fwd ⟨?_, ?_⟩
  · -- Injectivity: evaluate at `gen j`
    have hker : ∀ y, fwd.toFun y = 0 → y = 0 := fun y hy ↦ by
      classical
      refine TwistCol.ent_ext TBd (funext fun j ↦ ?_)
      have hdecomp : y = ∑ m ∈ (DirectSum.decompose (TwistCol.module TBd).grading y).support,
          (DirectSum.decompose (TwistCol.module TBd).grading y m : (TwistCol.module TBd).M) :=
        (DirectSum.sum_support_decompose (TwistCol.module TBd).grading y).symm
      rw [hdecomp, TwistCol.ent_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hm0 : fwdM m (DirectSum.decompose (TwistCol.module TBd).grading y m) = 0 := by
        have hcomp := congrArg (fun f : ⨁ k, ↥(HomogeneousMap (E B) (TwistCol.module TB) (regEnv B) k) ↦ f m) hy
        have heval : ∀ (z : ⨁ k, ↥((TwistCol.module TBd).grading k)),
            (DirectSum.toModule R ℤ (⨁ k, ↥(HomogeneousMap (E B) (TwistCol.module TB) (regEnv B) k))
              (fun k ↦ (DirectSum.lof R ℤ
                (fun r ↦ ↥(HomogeneousMap (E B) (TwistCol.module TB) (regEnv B) r)) k).comp (fwdLin k)) z) m =
              fwdLin m (z m) := fun z ↦ by
          induction z using DirectSum.induction_on with
          | zero => simp
          | add u v hu hv => rw [map_add, DirectSum.add_apply, hu, hv, DirectSum.add_apply, map_add]
          | of k w =>
            rw [← DirectSum.lof_eq_of R]
            rw [DirectSum.toModule_lof (M := fun r ↦ ↥((TwistCol.module TBd).grading r)) R k w,
              LinearMap.comp_apply]
            by_cases hk : k = m
            · subst hk; rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.lof_eq_of, DirectSum.of_eq_same]
            · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne k m _ (Ne.symm hk), DirectSum.lof_eq_of,
                DirectSum.of_eq_of_ne k m _ (Ne.symm hk), map_zero]
        exact (heval (DirectSum.decompose (TwistCol.module TBd).grading y)).symm.trans hcomp
      have hval := congrArg (fun f : HomogeneousMap (E B) (TwistCol.module TB) (regEnv B) m ↦
        f.val (TwistCol.gen TB j)) hm0
      dsimp only [fwdM] at hval
      change ∑ i : ι, ((m * T.deg i).negOnePow : ℤ) •
          HSMul.hSMul (β := (regEnv B).M) (op (TwistCol.ent TB (TwistCol.gen TB j) i)) _ = 0 at hval
      rw [Finset.sum_eq_single j (fun i _ hi ↦ by
            rw [TwistCol.ent_gen, Pi.single_eq_of_ne hi, MulOpposite.op_zero, zero_smul, smul_zero]) (by simp),
        TwistCol.ent_gen, Pi.single_eq_same, regEnv_smul_deg0 B _ (TB.f_mem j)] at hval
      have hf' : envSwapLin B (TB.f j) = TBd.f j := by
        change envSwapLin B ((envMap ρ).toAlgebraHom (T.f j)) = (envMap ρ).toAlgebraHom ((bimDualData A T).f j)
        rw [ed_bimDual_f, ed_envMap_envSwapLin]
      rw [hf', TwistCol.f_ent] at hval
      have := congrArg (((m * T.deg j).negOnePow : ℤ) • ·) hval
      rwa [smul_smul, dlp_negOnePow_sq, one_zsmul, smul_zero] at this
    exact (injective_iff_map_eq_zero fwd.toFun).2 hker
  · -- Surjectivity: reconstruct `y` from `g (gen j)`
    intro f
    induction f using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ ih₁ ih₂ =>
      obtain ⟨y₁, h₁⟩ := ih₁; obtain ⟨y₂, h₂⟩ := ih₂
      exact ⟨y₁ + y₂, by rw [map_add, h₁, h₂]⟩
    | of m g =>
      let y : (TwistCol.module TBd).M := ∑ j : ι,
        TwistCol.single TBd j (((m * T.deg j).negOnePow : ℤ) • (g.val (TwistCol.gen TB j) : (E B).A))
      have hym : y ∈ (TwistCol.module TBd).grading m := Submodule.sum_mem _ fun j _ ↦ by
        have hgm : (g.val (TwistCol.gen TB j) : (E B).A) ∈ (E B).grading (T.deg j + m) :=
          g.property.1 (T.deg j) (TwistCol.gen TB j) ((TwistCol.basis TB).gen_mem j)
        have hs := TwistCol.single_mem TBd j (zsmul_mem hgm ((m * T.deg j).negOnePow : ℤ))
        rwa [show T.deg j + m + TBd.deg j = m from by change T.deg j + m + -T.deg j = m; ring] at hs
      refine ⟨y, ?_⟩
      change fwdFun y = DirectSum.of (fun k ↦ ↥(HomogeneousMap (E B) (TwistCol.module TB) (regEnv B) k)) m g
      rw [hfwd_of m y hym]
      refine congrArg _ (Subtype.ext (LinearMap.ext fun x ↦ ?_))
      have hx : x = ∑ j : ι, op (TwistCol.ent TB x j) • TwistCol.gen TB j := by
        refine TwistCol.ent_ext TB (funext fun i ↦ ?_)
        rw [TwistCol.ent_sum, Finset.sum_apply,
          Finset.sum_eq_single i (fun j _ hj ↦ by
            rw [TwistCol.ent_smul, TwistCol.ent_gen, Pi.single_eq_of_ne hj.symm, zero_mul]) (by simp),
          TwistCol.ent_smul, TwistCol.ent_gen, Pi.single_eq_same, TwistCol.f_ent]
      conv_rhs => rw [hx, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [g.property.2]
      have hent : TwistCol.ent TBd y j = ((m * T.deg j).negOnePow : ℤ) • (g.val (TwistCol.gen TB j) : (E B).A) := by
        rw [TwistCol.ent_sum, Finset.sum_apply,
          Finset.sum_eq_single j (fun i _ hi ↦ by
            change (Pi.single i _ : ι → (E B).A) j = 0; exact Pi.single_eq_of_ne hi.symm _) (by simp)]
        change (Pi.single j _ : ι → (E B).A) j = _
        rw [Pi.single_eq_same, mul_smul_comm]
        congr 1
        have hgf : op (TB.f j) • TwistCol.gen TB j = TwistCol.gen TB j := (TwistCol.basis TB).gen_f j
        have h1 := congrArg g.val hgf.symm
        rw [g.property.2, regEnv_smul_deg0 B _ (TB.f_mem j)] at h1
        have hf' : envSwapLin B (TB.f j) = TBd.f j := by
          change envSwapLin B ((envMap ρ).toAlgebraHom (T.f j)) = (envMap ρ).toAlgebraHom ((bimDualData A T).f j)
          rw [ed_bimDual_f, ed_envMap_envSwapLin]
        rw [← hf']; exact h1.symm
      change ((m * T.deg j).negOnePow : ℤ) •
          HSMul.hSMul (β := (regEnv B).M) (op (TwistCol.ent TB x j)) (TwistCol.ent TBd y j) = _
      rw [hent, smul_comm (op _), smul_smul, dlp_negOnePow_sq, one_zsmul]

/-- The strict commutative square factoring `evalDualDGM L hf` through `evalDualToHom` and
precomposition with `twistColLiftMap L hf`. -/
lemma evalDualToHom_of (data : TwistCol.Data U α) (ψ : A.Hom U) (T : TwistCol.Data (E A) ι)
    (m : ℤ) (G : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T))) m) :
    (evalDualToHom data ψ T).toFun
      (DirectSum.of (TwistBim data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T)))) m G) =
      DirectSum.of (fun r ↦ ↥(HomogeneousMap (E (TwistEnd.dga data))
        (twistBimDGM data (TwistCol.module (TwistCol.push (envMap ψ) T))) (regEnv (TwistEnd.dga data)) r)) m
        (evalDualToHomDeg data ψ T m G) := by
  rw [← DirectSum.lof_eq_of R]
  exact DirectSum.toModule_lof R m G

lemma evalDualToHom_comp_liftMap {data : TwistCol.Data U α} {ρ : A.Hom (TwistEnd.dga data)}
    {ψ : A.Hom U} {T : TwistCol.Data (E A) ι} {vL vR : ι → A.A}
    {hvL : ∀ i, vL i ∈ A.grading 0} {hvR : ∀ i, vR i ∈ A.grading 0}
    (L : P1TwistLift data ρ (TwistCol.module (TwistCol.push (envMap ψ) T)) T vL vR hvL hvR)
    (hf : ∀ i, T.f i = pt A (vL i) (vR i)) :
    (restrictScalarsFunctor (baseHom (E (TwistEnd.dga data)))).map (evalDualDGM L hf) ≫
      (twistColDualToHomIso data ρ T).hom =
    evalDualToHom data ψ T ≫ homDGMPrecomp (twistColLiftMap L hf) := by
  let B := TwistEnd.dga data
  let TB := TwistCol.push (envMap ρ) T
  let TBd := TwistCol.push (envMap ρ) (bimDualData A T)
  refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦ ?_)
  induction z using DirectSum.induction_on with
  | zero => simp
  | add u v hu hv =>
    simp only [DifferentialGradedModule.Hom.comp_toFun_apply, map_add] at hu hv ⊢
    rw [hu, hv]
  | of m G =>
    rw [← DirectSum.lof_eq_of R]
    have h1 : (evalDualDGM L hf).toFun (DirectSum.lof R ℤ _ m G) = evalDual L hf m G :=
      DirectSum.toModule_lof R m G
    change (twistColDualToHomIso data ρ T).hom.toFun ((evalDualDGM L hf).toFun (DirectSum.lof R ℤ _ m G)) =
      (homDGMPrecomp (twistColLiftMap L hf)).toFun ((evalDualToHom data ψ T).toFun (DirectSum.lof R ℤ _ m G))
    rw [h1]
    let y : ↥((TwistCol.module TBd).grading m) := ⟨evalDual L hf m G, evalDual_mem L hf G⟩
    have hlhs : (twistColDualToHomIso data ρ T).hom.toFun y.1 =
        DirectSum.of (fun r ↦ ↥(HomogeneousMap (E B) (TwistCol.module TB) (regEnv B) r)) m
          (twistColDualToHomDeg data ρ T m y) := by
      let F := fun r ↦ ↥(HomogeneousMap (E B) (TwistCol.module TB) (regEnv B) r)
      have hdec : DirectSum.decompose (TwistCol.module TBd).grading y.1 = DirectSum.lof R ℤ _ m y := by
        rw [DirectSum.decompose_coe (TwistCol.module TBd).grading y, ← DirectSum.lof_eq_of R]
      have hfun : (twistColDualToHomIso data ρ T).hom.toFun =
          (DirectSum.toModule R ℤ (⨁ r, F r) fun r ↦
            (DirectSum.lof R ℤ F r).comp (twistColDualToHomDegLin data ρ T r)).comp
            (DirectSum.decomposeLinearEquiv (TwistCol.module TBd).grading).toLinearMap := rfl
      rw [hfun]
      change DirectSum.toModule R ℤ (⨁ r, F r) (fun r ↦ DirectSum.lof R ℤ F r ∘ₗ twistColDualToHomDegLin data ρ T r)
          (DirectSum.decompose (TwistCol.module TBd).grading y.1) = _
      rw [hdec]
      exact DirectSum.toModule_lof (M := fun r ↦ ↥((TwistCol.module TBd).grading r)) R m y
    rw [hlhs, DirectSum.lof_eq_of R, evalDualToHom_of data ψ T m G, homDGMPrecomp_of]
    refine congrArg (DirectSum.of (fun r ↦ ↥(HomogeneousMap (E B) (TwistCol.module TB) (regEnv B) r)) m)
      (Subtype.ext (LinearMap.ext fun x ↦ ?_))
    have hx : x = ∑ j : ι, op (TwistCol.ent TB x j) • TwistCol.gen TB j := by
      refine TwistCol.ent_ext TB (funext fun i ↦ ?_)
      rw [TwistCol.ent_sum, Finset.sum_apply,
        Finset.sum_eq_single i (fun j _ hj ↦ by
          rw [TwistCol.ent_smul, TwistCol.ent_gen, Pi.single_eq_of_ne hj.symm, zero_mul]) (by simp),
        TwistCol.ent_smul, TwistCol.ent_gen, Pi.single_eq_same, TwistCol.f_ent]
    change ∑ j : ι, ((m * T.deg j).negOnePow : ℤ) •
        HSMul.hSMul (β := (regEnv B).M) (op (TwistCol.ent TB x j)) (TwistCol.ent TBd (evalDual L hf m G) j) =
      (evalDualToHomDeg data ψ T m G).val ((twistColLiftMap L hf).toFun x)
    conv_rhs => rw [hx, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(twistColLiftMap L hf).map_smul, twistColLiftMap_gen L hf j]
    induction TwistCol.ent TB x j using DirectSum.Decomposition.inductionOn (E B).grading with
    | zero => simp [map_zero]
    | add u v hu hv =>
      simp only [MulOpposite.op_add, add_smul, smul_add, map_add] at hu hv ⊢; rw [hu, hv]
    | @homogeneous de e =>
      rw [twistBimDGM_of_smul data _ (L.κ j) e.2, evalDualToHomDeg_apply]
      rw [evalDualMat_envAct_left data ψ T (L.κ j) G e.2, smul_smul, edh_negOnePow_mul,
        evalDual_ent, regEnv_smul_of_mem B (evalDualMat_mem data ψ T (T.deg j) m (L.κ j) G) e.2,
        smul_smul, edh_negOnePow_mul]
      congr 1; exact edh_negOnePow_eq ⟨0, by ring⟩

end EvalDualFactor

/-! ## Section 4: Single-unit reduction via rank filtration -/

section SingleUnitReduction

variable {R : Type} [CommRing R] {U A : DifferentialGradedAlgebra.{0, 0} R}
  {α : Type} [Fintype α] [DecidableEq α] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Trivial one-generator `TwistCol.Data` on `E U` (representing `regularModule (E U)`). -/
def unitTwistData (U : DifferentialGradedAlgebra.{0, 0} R) : TwistCol.Data (E U) Unit where
  deg _ := 0
  f _ := 1
  f_mem _ := SetLike.one_mem_graded _
  f_idem _ := one_mul 1
  f_d _ := algebraDifferential_one (E U)
  δ _ _ := 0
  δ_mem _ _ := Submodule.zero_mem _
  δ_left _ _ := mul_zero _
  δ_right _ _ := zero_mul _
  mc _ _ := by simp

private def unitEvalPair (data : TwistCol.Data U α) (dj m : ℤ)
    (X : TwistBim data (regularModule (E U)) dj)
    (G : TwistBim data (regularModule (E U)) m) : (E (TwistEnd.dga data)).A :=
  ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α,
    evalDualPairE data dj 0 a b c d (X.val a b) (G.val c d)

def twistBimDGMIso {U : DifferentialGradedAlgebra.{0, 0} R} {α : Type}
    [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    {M N : DifferentialGradedModule.{0, 0, 0} (E U)} (e : M ≅ N) :
    twistBimDGM data M ≅ twistBimDGM data N where
  hom := twistBimDGMMap data e.hom
  inv := twistBimDGMMap data e.inv
  hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add u v hu hv =>
      change (twistBimDGMMap data e.inv).toFun ((twistBimDGMMap data e.hom).toFun (u + v)) = u + v
      change (twistBimDGMMap data e.inv).toFun ((twistBimDGMMap data e.hom).toFun u) = u at hu
      change (twistBimDGMMap data e.inv).toFun ((twistBimDGMMap data e.hom).toFun v) = v at hv
      rw [map_add, map_add, hu, hv]
    | of m X =>
      have h1 : (twistBimDGMMap data e.hom ≫ twistBimDGMMap data e.inv).toFun (DirectSum.lof R ℤ _ m X) =
          DirectSum.lof R ℤ _ m (TwistBim.map e.inv (TwistBim.map e.hom X)) := by
        change DirectSum.toModule R ℤ (⨁ k, TwistBim data M k)
            (fun k ↦ (DirectSum.lof R ℤ (TwistBim data M) k).comp (TwistBim.mapLin e.inv k))
            (DirectSum.toModule R ℤ (⨁ k, TwistBim data N k)
              (fun k ↦ (DirectSum.lof R ℤ (TwistBim data N) k).comp (TwistBim.mapLin e.hom k))
              (DirectSum.lof R ℤ (TwistBim data M) m X)) = _
        rw [DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.toModule_lof]; rfl
      rw [← DirectSum.lof_eq_of R, h1]
      exact congrArg _ (TwistBim.ext fun a b ↦ congrArg (fun f : M ⟶ M ↦ f.toFun (X.val a b)) e.hom_inv_id))
  inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add u v hu hv =>
      change (twistBimDGMMap data e.hom).toFun ((twistBimDGMMap data e.inv).toFun (u + v)) = u + v
      change (twistBimDGMMap data e.hom).toFun ((twistBimDGMMap data e.inv).toFun u) = u at hu
      change (twistBimDGMMap data e.hom).toFun ((twistBimDGMMap data e.inv).toFun v) = v at hv
      rw [map_add, map_add, hu, hv]
    | of m X =>
      have h1 : (twistBimDGMMap data e.inv ≫ twistBimDGMMap data e.hom).toFun (DirectSum.lof R ℤ _ m X) =
          DirectSum.lof R ℤ _ m (TwistBim.map e.hom (TwistBim.map e.inv X)) := by
        change DirectSum.toModule R ℤ (⨁ k, TwistBim data N k)
            (fun k ↦ (DirectSum.lof R ℤ (TwistBim data N) k).comp (TwistBim.mapLin e.hom k))
            (DirectSum.toModule R ℤ (⨁ k, TwistBim data M k)
              (fun k ↦ (DirectSum.lof R ℤ (TwistBim data M) k).comp (TwistBim.mapLin e.inv k))
              (DirectSum.lof R ℤ (TwistBim data N) m X)) = _
        rw [DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.toModule_lof]; rfl
      rw [← DirectSum.lof_eq_of R, h1]
      exact congrArg _ (TwistBim.ext fun a b ↦ congrArg (fun f : N ⟶ N ↦ f.toFun (X.val a b)) e.inv_hom_id))

def unitRegToDualIso (U : DifferentialGradedAlgebra.{0, 0} R) :
    regularModule (E U) ≅
      TwistCol.module (TwistCol.push (envMap (DifferentialGradedAlgebra.idHom U))
        (bimDualData U (unitTwistData U))) :=
  let T1 := unitTwistData U
  Hom.isoOfBijective
    { toFun :=
        { toFun := fun x ↦ ⟨fun _ ↦ x, fun () ↦ by
            change (envMap (DifferentialGradedAlgebra.idHom U)).toAlgebraHom ((bimDualData U T1).f ()) * x = x
            rw [ed_bimDual_f]; change (envMap (DifferentialGradedAlgebra.idHom U)).toAlgebraHom (envSwapLin U 1) * x = x
            rw [edh_envSwapLin_one, map_one, one_mul]⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ hx () ↦ by
        change _ ∈ (E U).grading (_ - -0); rwa [neg_zero, sub_zero]
      map_d := LinearMap.ext fun x ↦ TwistCol.ent_ext _ (funext fun () ↦ by
        change (E U).d x = TwistCol.ent _ ((TwistCol.module _).d _) ()
        rw [TwistCol.ent_d]
        have h0 : (TwistCol.push (envMap (DifferentialGradedAlgebra.idHom U)) (bimDualData U T1)).δ () () = 0 := by
          change (envMap _).toAlgebraHom _ = 0; rw [ed_bimDual_δ]; simp [T1, unitTwistData]
        rw [Finset.univ_unique, Finset.sum_singleton]; dsimp only
        change (E U).d x = (TwistCol.push (envMap (DifferentialGradedAlgebra.idHom U)) (bimDualData U T1)).δ () () * x +
          ((-0 : ℤ).negOnePow : ℤ) • (E U).d x
        rw [h0, zero_mul, zero_add, neg_zero, Int.negOnePow_zero, Units.val_one, one_zsmul]) }
    ⟨fun _ _ h ↦ congrArg (fun z ↦ z.1 ()) h, fun z ↦ ⟨z.1 (), Subtype.ext (funext fun () ↦ rfl)⟩⟩

def unitRegToPrimalIso (U : DifferentialGradedAlgebra.{0, 0} R) :
    regularModule (E U) ≅
      TwistCol.module (TwistCol.push (envMap (DifferentialGradedAlgebra.idHom U)) (unitTwistData U)) :=
  let T1 := unitTwistData U
  Hom.isoOfBijective
    { toFun :=
        { toFun := fun x ↦ ⟨fun _ ↦ x, fun () ↦ by
            change (envMap (DifferentialGradedAlgebra.idHom U)).toAlgebraHom 1 * x = x
            rw [map_one, one_mul]⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ hx () ↦ by
        change _ ∈ (E U).grading (_ - 0); rwa [sub_zero]
      map_d := LinearMap.ext fun x ↦ TwistCol.ent_ext _ (funext fun () ↦ by
        change (E U).d x = TwistCol.ent _ ((TwistCol.module _).d _) ()
        rw [TwistCol.ent_d]
        have h0 : (TwistCol.push (envMap (DifferentialGradedAlgebra.idHom U)) T1).δ () () = 0 := by
          change (envMap _).toAlgebraHom 0 = 0; exact map_zero _
        rw [Finset.univ_unique, Finset.sum_singleton]; dsimp only
        change (E U).d x = (TwistCol.push (envMap (DifferentialGradedAlgebra.idHom U)) T1).δ () () * x +
          ((0 : ℤ).negOnePow : ℤ) • (E U).d x
        rw [h0, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul]) }
    ⟨fun _ _ h ↦ congrArg (fun z ↦ z.1 ()) h, fun z ↦ ⟨z.1 (), Subtype.ext (funext fun () ↦ rfl)⟩⟩

/-- The canonical single-unit evaluation map
`twistBimDGM data (regularModule (E U)) ⟶ homDGM (E B) (twistBimDGM data (regularModule (E U))) (regEnv B)`. -/
def singleEvalToHom (data : TwistCol.Data U α) :
    restrictScalars (baseHom (E (TwistEnd.dga data))) (twistBimDGM data (regularModule (E U))) ⟶
      homDGM (E (TwistEnd.dga data)) (twistBimDGM data (regularModule (E U))) (regEnv (TwistEnd.dga data)) :=
  (restrictScalarsFunctor (baseHom (E (TwistEnd.dga data)))).map
      (twistBimDGMMap data (unitRegToDualIso U).hom) ≫
    evalDualToHom data (DifferentialGradedAlgebra.idHom U) (unitTwistData U) ≫
    homDGMPrecomp (twistBimDGMMap data (unitRegToPrimalIso U).hom)

/-- Adjointness of `evalDualPairE` with respect to `envSwapLin` for a degree-0 pure-tensor idempotent. -/
private lemma evalDualPairE_pt_deg0_adj (data : TwistCol.Data U α) (dj di : ℤ) (a b c d : α)
    {eL eR : U.A} (heL : eL ∈ U.grading 0) (heR : eR ∈ U.grading 0) (u v : (E U).A) :
    evalDualPairE data dj di a b c d (pt U eL eR * u) v =
      evalDualPairE data dj di a b c d u (pt U eR eL * v) := by
  induction u using induction_pt U with
  | h0 => simp [mul_zero, map_zero]
  | hadd _ _ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
  | hpt _ _ u₁ u₂ hu₁ _ =>
  induction v using induction_pt U with
  | h0 => simp [mul_zero, map_zero]
  | hadd _ _ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
  | hpt _ _ v₁ v₂ hv₁ _ =>
    rw [pt_mul_of_zero U heL heR, pt_mul_of_zero U heR heL,
      evalDualPairE_pt, evalDualPairE_pt,
      tw_of_mem U (dj + di) hv₁,
      tw_of_mem U (dj + di) (by simpa using SetLike.mul_mem_graded hv₁ heR), smul_mul_assoc,
      tw_of_mem U (1 + dj + di) hu₁,
      tw_of_mem U (1 + dj + di) (by simpa using SetLike.mul_mem_graded hu₁ heL), smul_mul_assoc,
      smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc]

/-- Adjointness of `evalDualPairE` for any degree-0 element of `E U` with respect to `envSwapLin`. -/
private lemma evalDualPairE_deg0_adj (data : TwistCol.Data U α) (dj di : ℤ) (a b c d : α)
    {f : (E U).A} (hf : ∃ vL vR : U.A, vL ∈ U.grading 0 ∧ vR ∈ U.grading 0 ∧ f = pt U vL vR)
    (u v : (E U).A) :
    evalDualPairE data dj di a b c d (f * u) v =
      evalDualPairE data dj di a b c d u (envSwapLin U f * v) := by
  obtain ⟨vL, vR, hvL, hvR, rfl⟩ := hf
  rw [envSwapLin_pt_deg0 U hvL hvR]
  exact evalDualPairE_pt_deg0_adj data dj di a b c d hvL hvR u v

/-- A single-generator `TwistCol.Data` with idempotent `f = pt A vL vR` and degree `deg₀`. -/
private def singleCornerData (A : DifferentialGradedAlgebra.{0, 0} R)
    (deg₀ : ℤ) (f : (E A).A) (hf : f ∈ (E A).grading 0) (hid : f * f = f) (hd : (E A).d f = 0) :
    TwistCol.Data (E A) Unit where
  deg _ := deg₀
  f _ := f
  f_mem _ := hf
  f_idem _ := hid
  f_d _ := hd
  δ _ _ := 0
  δ_mem _ _ := Submodule.zero_mem _
  δ_left _ _ := mul_zero _
  δ_right _ _ := zero_mul _
  mc _ _ := by simp

private def singleCornerUnitIncl {S : TwistCol.Data (E U) Unit}
    (hdeg : S.deg () = 0) (hδ : S.δ () () = 0) :
    TwistCol.module S ⟶ TwistCol.module (unitTwistData U) where
  toFun := ⟨⟨fun z ↦ ⟨fun _ ↦ z.1 (), fun () ↦ by change 1 * z.1 () = z.1 (); rw [one_mul]⟩,
    fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  map_smul _ _ := rfl
  map_grading _ _ hx _ := by have h := hx (); rwa [hdeg] at h
  map_d := LinearMap.ext fun z ↦ TwistCol.ent_ext _ (funext fun () ↦ by
    change TwistCol.ent S ((TwistCol.module S).d z) () = TwistCol.ent (unitTwistData U) ((TwistCol.module (unitTwistData U)).d _) ()
    rw [TwistCol.ent_d, TwistCol.ent_d, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton]
    simp only [hδ, zero_mul, zero_add, TwistCol.sgn, hdeg, unitTwistData, PUnit.default_eq_unit]; rfl)

private def singleCornerUnitRetr {S : TwistCol.Data (E U) Unit}
    (f : (E U).A) (hf : S.f () = f) (hdeg : S.deg () = 0) (hδ : S.δ () () = 0)
    (hfm : f ∈ (E U).grading 0) (hid : f * f = f) (hd : (E U).d f = 0) :
    TwistCol.module (unitTwistData U) ⟶ TwistCol.module S where
  toFun := ⟨⟨fun z ↦ ⟨fun _ ↦ f * z.1 (), fun () ↦ by change S.f () * (f * z.1 ()) = f * z.1 (); rw [hf, ← mul_assoc, hid]⟩,
    fun _ _ ↦ TwistCol.ent_ext _ (funext fun () ↦ mul_add _ _ _)⟩,
    fun r z ↦ TwistCol.ent_ext S (funext fun () ↦ mul_smul_comm r f (TwistCol.ent (unitTwistData U) z ()))⟩
  map_smul _ _ := TwistCol.ent_ext _ (funext fun () ↦ (mul_assoc _ _ _).symm)
  map_grading n _ hz _ := by
    have h := SetLike.mul_mem_graded hfm (hz ())
    rwa [show (0 : ℤ) + (n - (unitTwistData U).deg ()) = n - S.deg () from by
      change 0 + (n - 0) = n - S.deg (); rw [hdeg]; ring] at h
  map_d := LinearMap.ext fun z ↦ TwistCol.ent_ext _ (funext fun () ↦ by
    change f * TwistCol.ent (unitTwistData U) ((TwistCol.module (unitTwistData U)).d z) () = TwistCol.ent S ((TwistCol.module S).d _) ()
    rw [TwistCol.ent_d, TwistCol.ent_d, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton]
    simp only [hδ, zero_mul, zero_add, TwistCol.sgn, hdeg, unitTwistData, PUnit.default_eq_unit,
      Int.negOnePow_zero, Units.val_one, one_zsmul]
    change f * (E U).d (z.1 ()) = (E U).d (f * z.1 ())
    induction z.1 () using DirectSum.Decomposition.inductionOn (E U).grading with
    | zero => simp [map_zero, mul_zero]
    | add _ _ h₁ h₂ => simp [map_add, mul_add, h₁, h₂]
    | @homogeneous q x =>
      rw [(E U).leibniz 0 q _ _ hfm x.2, hd, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul])

lemma twistBimDGMMap_of (data : TwistCol.Data U α)
    {M N : DifferentialGradedModule.{0, 0, 0} (E U)} (g : M ⟶ N)
    (m : ℤ) (X : TwistBim data M m) :
    (twistBimDGMMap data g).toFun (DirectSum.of (TwistBim data M) m X) =
      DirectSum.of (TwistBim data N) m (TwistBim.map g X) := by
  rw [← DirectSum.lof_eq_of R]
  exact DirectSum.toModule_lof R m X

private lemma twistBimDGMMap_comp (data : TwistCol.Data U α)
    {M₁ M₂ M₃ : DifferentialGradedModule.{0, 0, 0} (E U)} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) :
    twistBimDGMMap data (f ≫ g) = twistBimDGMMap data f ≫ twistBimDGMMap data g :=
  DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => simp
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | of m X => rw [Hom.comp_toFun_apply, twistBimDGMMap_of, twistBimDGMMap_of, twistBimDGMMap_of]; rfl)

private lemma twistBimDGMMap_id (data : TwistCol.Data U α)
    (M : DifferentialGradedModule.{0, 0, 0} (E U)) :
    twistBimDGMMap data (𝟙 M) = 𝟙 (twistBimDGM data M) :=
  DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => simp
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | of m X => rw [twistBimDGMMap_of]; rfl)

private lemma evalDualToHom_singleCorner0_quasiIso (data : TwistCol.Data U α)
    {I : DifferentialGradedModule.{0, 0, 0} (E (TwistEnd.dga data))}
    (ι : regEnv (TwistEnd.dga data) ⟶ I)
    (hsingle : DGMQuasiIso (singleEvalToHom data ≫ homDGMPostcomp ι))
    (vL vR : U.A) (hvL : vL ∈ U.grading 0) (hvR : vR ∈ U.grading 0)
    (hid : pt U vL vR * pt U vL vR = pt U vL vR) (hd : (E U).d (pt U vL vR) = 0) :
    let Ts0 := singleCornerData U 0 (pt U vL vR) (by simpa using pt_mem U hvL hvR) hid hd
    DGMQuasiIso (evalDualToHom data (DifferentialGradedAlgebra.idHom U) Ts0 ≫ homDGMPostcomp ι) := by
  let B := TwistEnd.dga data
  let T1 := unitTwistData U
  let Ts0 := singleCornerData U 0 (pt U vL vR) (by simpa using pt_mem U hvL hvR) hid hd
  let idU := DifferentialGradedAlgebra.idHom U
  have h1_qi : DGMQuasiIso (evalDualToHom data idU T1 ≫ homDGMPostcomp ι) := by
    let eD := (restrictScalarsFunctor (baseHom (E B))).mapIso (twistBimDGMIso data (unitRegToDualIso U))
    let eP := twistBimDGMIso data (unitRegToPrimalIso U)
    have hs' : DGMQuasiIso (eD.hom ≫ (evalDualToHom data idU T1 ≫ homDGMPrecomp eP.hom ≫ homDGMPostcomp ι)) := by
      dsimp only [eD, eP, twistBimDGMIso, Functor.mapIso]
      simpa only [Category.assoc, singleEvalToHom, idU, T1] using hsingle
    have h1 := dgmQuasiIso_of_comp_left (dgmQuasiIso_of_iso eD) hs'
    rw [homDGMPrecomp_comp_postcomp, ← Category.assoc] at h1
    exact dgmQuasiIso_of_comp_right (dgmQuasiIso_of_iso
      { hom := homDGMPrecomp eP.hom, inv := homDGMPrecomp eP.inv,
        hom_inv_id := by rw [← homDGMPrecomp_comp, eP.inv_hom_id, homDGMPrecomp_id],
        inv_hom_id := by rw [← homDGMPrecomp_comp, eP.hom_inv_id, homDGMPrecomp_id] }) h1
  have hfm : pt U vL vR ∈ (E U).grading 0 := by simpa using pt_mem U hvL hvR
  have hfm' : pt U vR vL ∈ (E U).grading 0 := by simpa using pt_mem U hvR hvL
  have hid' : pt U vR vL * pt U vR vL = pt U vR vL := by
    rw [← envSwapLin_pt_deg0 U hvL hvR]
    have h := congrArg (envSwapLin U) hid
    rwa [edh_envSwapLin_mul U hfm hfm, mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
  have hd' : (E U).d (pt U vR vL) = 0 := by
    rw [← envSwapLin_pt_deg0 U hvL hvR, ← edh_envSwapLin_d, hd, map_zero]
  have hfP : (TwistCol.push (envMap idU) Ts0).f () = pt U vL vR := by
    change (envMap idU).toAlgebraHom (pt U vL vR) = _; rw [dlp_envMap_pt]; rfl
  have hfP1 : (TwistCol.push (envMap idU) T1).f () = 1 := map_one _
  have hfD : (TwistCol.push (envMap idU) (bimDualData U Ts0)).f () = pt U vR vL := by
    change (envMap idU).toAlgebraHom ((bimDualData U Ts0).f ()) = _
    rw [ed_bimDual_f, ed_envMap_envSwapLin]
    dsimp only [Ts0, singleCornerData]; rw [dlp_envMap_pt]; exact envSwapLin_pt_deg0 U hvL hvR
  have hfD1 : (TwistCol.push (envMap idU) (bimDualData U T1)).f () = 1 := by
    change (envMap idU).toAlgebraHom ((bimDualData U T1).f ()) = _
    rw [ed_bimDual_f, ed_envMap_envSwapLin]
    dsimp only [T1, unitTwistData]; rw [map_one, edh_envSwapLin_one]
  have hδD : (TwistCol.push (envMap idU) (bimDualData U Ts0)).δ () () = 0 := by
    change (envMap _).toAlgebraHom _ = 0; rw [ed_bimDual_δ]; simp [Ts0, singleCornerData]
  have hδD1 : (TwistCol.push (envMap idU) (bimDualData U T1)).δ () () = 0 := by
    change (envMap _).toAlgebraHom _ = 0; rw [ed_bimDual_δ]; simp [T1, unitTwistData]
  let iP := singleCornerUnitIncl (S := TwistCol.push (envMap idU) Ts0) rfl (map_zero _) ≫
    singleCornerUnitRetr (S := TwistCol.push (envMap idU) T1) 1 hfP1 rfl (map_zero _) (SetLike.one_mem_graded _) (one_mul 1) (E U).d_one
  let rP := singleCornerUnitIncl (S := TwistCol.push (envMap idU) T1) rfl (map_zero _) ≫
    singleCornerUnitRetr (S := TwistCol.push (envMap idU) Ts0) (pt U vL vR) hfP rfl (map_zero _) hfm hid hd
  let iD := singleCornerUnitIncl (S := TwistCol.push (envMap idU) (bimDualData U Ts0)) neg_zero hδD ≫
    singleCornerUnitRetr (S := TwistCol.push (envMap idU) (bimDualData U T1)) 1 hfD1 neg_zero hδD1 (SetLike.one_mem_graded _) (one_mul 1) (E U).d_one
  let rD := singleCornerUnitIncl (S := TwistCol.push (envMap idU) (bimDualData U T1)) neg_zero hδD1 ≫
    singleCornerUnitRetr (S := TwistCol.push (envMap idU) (bimDualData U Ts0)) (pt U vR vL) hfD neg_zero hδD hfm' hid' hd'
  have hP_ir : iP ≫ rP = 𝟙 _ := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦ TwistCol.ent_ext _ (funext fun () ↦ by
    rw [Hom.comp_toFun_apply]
    change pt U vL vR * (1 * z.1 ()) = z.1 (); rw [one_mul, ← hfP]; exact z.2 ()))
  have hD_ir : iD ≫ rD = 𝟙 _ := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦ TwistCol.ent_ext _ (funext fun () ↦ by
    rw [Hom.comp_toFun_apply]
    change pt U vR vL * (1 * z.1 ()) = z.1 (); rw [one_mul, ← hfD]; exact z.2 ()))
  have hsq1 : evalDualToHom data idU Ts0 ≫ homDGMPrecomp (twistBimDGMMap data rP) =
      (restrictScalarsFunctor (baseHom (E B))).map (twistBimDGMMap data iD) ≫ evalDualToHom data idU T1 := by
    refine DifferentialGradedModule.Hom.ext (DirectSum.linearMap_ext _ fun m ↦ LinearMap.ext fun G ↦ ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.lof_eq_of]
    change (homDGMPrecomp (twistBimDGMMap data rP)).toFun ((evalDualToHom data idU Ts0).toFun (DirectSum.of _ m G)) =
      (evalDualToHom data idU T1).toFun ((twistBimDGMMap data iD).toFun (DirectSum.of _ m G))
    let F₁ := fun r ↦ ↥(HomogeneousMap (E B) (twistBimDGM data (TwistCol.module (TwistCol.push (envMap idU) T1))) (regEnv B) r)
    rw [evalDualToHom_of data idU Ts0 m G, twistBimDGMMap_of, evalDualToHom_of data idU T1 m (TwistBim.map iD G),
      show (homDGMPrecomp (twistBimDGMMap data rP)).toFun (DirectSum.of _ m (evalDualToHomDeg data idU Ts0 m G)) =
        DirectSum.of F₁ m _ from groundDGMMap_of _ _ m _]
    refine congrArg (DirectSum.of F₁ m) (Subtype.ext (DirectSum.linearMap_ext _ fun dj ↦ LinearMap.ext fun X ↦ ?_))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.lof_eq_of]
    change (evalDualToHomDeg data idU Ts0 m G).val ((twistBimDGMMap data rP).toFun (DirectSum.of _ dj X)) =
      (evalDualToHomDeg data idU T1 m (TwistBim.map iD G)).val (DirectSum.of _ dj X)
    rw [twistBimDGMMap_of, evalDualToHomDeg_apply, evalDualToHomDeg_apply]
    refine congrArg (((m * dj).negOnePow : ℤ) • ·) ?_
    unfold evalDualMat
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun () _ ↦ ?_
    change evalDualPairE data dj 0 a b c d (pt U vL vR * (X.val a b).1 ()) ((G.val c d).1 ()) =
      evalDualPairE data dj 0 a b c d ((X.val a b).1 ()) (1 * (G.val c d).1 ())
    rw [one_mul, evalDualPairE_pt_deg0_adj data dj 0 a b c d hvL hvR, ← hfD, (G.val c d).2 ()]
  have hsq2 : evalDualToHom data idU T1 ≫ homDGMPrecomp (twistBimDGMMap data iP) =
      (restrictScalarsFunctor (baseHom (E B))).map (twistBimDGMMap data rD) ≫ evalDualToHom data idU Ts0 := by
    refine DifferentialGradedModule.Hom.ext (DirectSum.linearMap_ext _ fun m ↦ LinearMap.ext fun G ↦ ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.lof_eq_of]
    change (homDGMPrecomp (twistBimDGMMap data iP)).toFun ((evalDualToHom data idU T1).toFun (DirectSum.of _ m G)) =
      (evalDualToHom data idU Ts0).toFun ((twistBimDGMMap data rD).toFun (DirectSum.of _ m G))
    let F₀ := fun r ↦ ↥(HomogeneousMap (E B) (twistBimDGM data (TwistCol.module (TwistCol.push (envMap idU) Ts0))) (regEnv B) r)
    rw [evalDualToHom_of data idU T1 m G, twistBimDGMMap_of, evalDualToHom_of data idU Ts0 m (TwistBim.map rD G),
      show (homDGMPrecomp (twistBimDGMMap data iP)).toFun (DirectSum.of _ m (evalDualToHomDeg data idU T1 m G)) =
        DirectSum.of F₀ m _ from groundDGMMap_of _ _ m _]
    refine congrArg (DirectSum.of F₀ m) (Subtype.ext (DirectSum.linearMap_ext _ fun dj ↦ LinearMap.ext fun X ↦ ?_))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.lof_eq_of]
    change (evalDualToHomDeg data idU T1 m G).val ((twistBimDGMMap data iP).toFun (DirectSum.of _ dj X)) =
      (evalDualToHomDeg data idU Ts0 m (TwistBim.map rD G)).val (DirectSum.of _ dj X)
    rw [twistBimDGMMap_of, evalDualToHomDeg_apply, evalDualToHomDeg_apply]
    refine congrArg (((m * dj).negOnePow : ℤ) • ·) ?_
    unfold evalDualMat
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun () _ ↦ ?_
    change evalDualPairE data dj 0 a b c d (1 * (X.val a b).1 ()) ((G.val c d).1 ()) =
      evalDualPairE data dj 0 a b c d ((X.val a b).1 ()) (pt U vR vL * (G.val c d).1 ())
    rw [one_mul, ← evalDualPairE_pt_deg0_adj data dj 0 a b c d hvL hvR, ← hfP, (X.val a b).2 ()]
  exact dgmQuasiIso_of_retract
    ((restrictScalarsFunctor (baseHom (E B))).map (twistBimDGMMap data iD))
    ((restrictScalarsFunctor (baseHom (E B))).map (twistBimDGMMap data rD))
    (by
      rw [← CategoryTheory.Functor.map_comp, ← twistBimDGMMap_comp, hD_ir, twistBimDGMMap_id, CategoryTheory.Functor.map_id]
      exact Homotopic.refl _)
    (homDGMPrecomp (twistBimDGMMap data rP))
    (homDGMPrecomp (twistBimDGMMap data iP))
    (by
      rw [← homDGMPrecomp_comp, ← twistBimDGMMap_comp, hP_ir, twistBimDGMMap_id, homDGMPrecomp_id]
      exact Homotopic.refl _)
    (by
      have h := congrArg (· ≫ homDGMPostcomp ι) hsq1
      simp only [Category.assoc] at h ⊢
      rw [homDGMPrecomp_comp_postcomp] at h
      exact h ▸ Homotopic.refl _)
    (by
      have h := congrArg (· ≫ homDGMPostcomp ι) hsq2
      simp only [Category.assoc] at h ⊢
      rw [homDGMPrecomp_comp_postcomp] at h
      exact h ▸ Homotopic.refl _)
    h1_qi

private def shiftTBUnitEnt {T₁ T₂ : TwistCol.Data (E U) Unit} (hf' : T₂.f () = T₁.f ())
    (s : ℤ) (z : (TwistCol.module T₁).M) : (TwistCol.module T₂).M :=
  s • (⟨fun _ ↦ TwistCol.ent T₁ z (), fun () ↦ by rw [hf']; exact TwistCol.f_ent T₁ z ()⟩ : TwistCol.sub T₂)

private lemma shiftTBUnitEnt_ent {T₁ T₂ : TwistCol.Data (E U) Unit} (hf' : T₂.f () = T₁.f ())
    (s : ℤ) (z : (TwistCol.module T₁).M) :
    TwistCol.ent T₂ (shiftTBUnitEnt hf' s z) () = s • TwistCol.ent T₁ z () := rfl

private def shiftTBUnit (data : TwistCol.Data U α)
    {S₀ S₁ : TwistCol.Data (E U) Unit} (k : ℤ)
    (hdeg : S₁.deg () = S₀.deg () + k) (hf : S₁.f () = S₀.f ()) (m : ℤ) :
    TwistBim data (TwistCol.module S₁) m ≃ₗ[R] TwistBim data (TwistCol.module S₀) (m - k) where
  toFun X :=
    { val := fun a b ↦ shiftTBUnitEnt hf.symm ((data.deg a * k).negOnePow : ℤ) (X.val a b)
      mem := fun a b () ↦ by
        change ((data.deg a * k).negOnePow : ℤ) • TwistCol.ent S₁ (X.val a b) () ∈ _
        refine zsmul_mem ?_ _
        have h : TwistCol.ent S₁ (X.val a b) () ∈ (E U).grading (m + data.deg b - data.deg a - S₁.deg ()) := X.mem a b ()
        rwa [show m + data.deg b - data.deg a - S₁.deg () = m - k + data.deg b - data.deg a - S₀.deg () from by omega] at h
      cut := fun a b ↦ TwistCol.ent_ext S₀ (funext fun () ↦ by
        have hc : TwistCol.ent S₁ (X.val a b) () * pt U (data.f a) (data.f b) = TwistCol.ent S₁ (X.val a b) () :=
          congrArg (fun z ↦ TwistCol.ent S₁ z ()) (X.cut a b)
        change TwistCol.ent S₀ (shiftTBUnitEnt hf.symm _ (X.val a b)) () * pt U (data.f a) (data.f b) =
          TwistCol.ent S₀ (shiftTBUnitEnt hf.symm _ (X.val a b)) ()
        rw [shiftTBUnitEnt_ent, smul_mul_assoc, hc]) }
  invFun X :=
    { val := fun a b ↦ shiftTBUnitEnt hf ((data.deg a * k).negOnePow : ℤ) (X.val a b)
      mem := fun a b () ↦ by
        change ((data.deg a * k).negOnePow : ℤ) • TwistCol.ent S₀ (X.val a b) () ∈ _
        refine zsmul_mem ?_ _
        have h : TwistCol.ent S₀ (X.val a b) () ∈ (E U).grading (m - k + data.deg b - data.deg a - S₀.deg ()) := X.mem a b ()
        rwa [show m - k + data.deg b - data.deg a - S₀.deg () = m + data.deg b - data.deg a - S₁.deg () from by omega] at h
      cut := fun a b ↦ TwistCol.ent_ext S₁ (funext fun () ↦ by
        have hc : TwistCol.ent S₀ (X.val a b) () * pt U (data.f a) (data.f b) = TwistCol.ent S₀ (X.val a b) () :=
          congrArg (fun z ↦ TwistCol.ent S₀ z ()) (X.cut a b)
        change TwistCol.ent S₁ (shiftTBUnitEnt hf _ (X.val a b)) () * pt U (data.f a) (data.f b) =
          TwistCol.ent S₁ (shiftTBUnitEnt hf _ (X.val a b)) ()
        rw [shiftTBUnitEnt_ent, smul_mul_assoc, hc]) }
  map_add' X Y := TwistBim.ext fun a b ↦ TwistCol.ent_ext S₀ (funext fun () ↦ by
    change TwistCol.ent S₀ (shiftTBUnitEnt hf.symm _ (X.val a b + Y.val a b)) () =
      TwistCol.ent S₀ (shiftTBUnitEnt hf.symm _ (X.val a b)) () +
      TwistCol.ent S₀ (shiftTBUnitEnt hf.symm _ (Y.val a b)) ()
    rw [shiftTBUnitEnt_ent, shiftTBUnitEnt_ent, shiftTBUnitEnt_ent, TwistCol.ent_add, Pi.add_apply, smul_add])
  map_smul' c X := TwistBim.ext fun a b ↦ TwistCol.ent_ext S₀ (funext fun () ↦ by
    change TwistCol.ent S₀ (shiftTBUnitEnt hf.symm _ (c • X.val a b)) () =
      c • TwistCol.ent S₀ (shiftTBUnitEnt hf.symm _ (X.val a b)) ()
    rw [shiftTBUnitEnt_ent, shiftTBUnitEnt_ent]
    exact smul_comm ((data.deg a * k).negOnePow : ℤ) c (TwistCol.ent S₁ (X.val a b) ()))
  left_inv X := TwistBim.ext fun a b ↦ TwistCol.ent_ext S₁ (funext fun () ↦ by
    dsimp only; rw [shiftTBUnitEnt_ent, shiftTBUnitEnt_ent, smul_smul, dlp_negOnePow_sq, one_zsmul])
  right_inv X := TwistBim.ext fun a b ↦ TwistCol.ent_ext S₀ (funext fun () ↦ by
    dsimp only; rw [shiftTBUnitEnt_ent, shiftTBUnitEnt_ent, smul_smul, dlp_negOnePow_sq, one_zsmul])

private lemma shiftTBUnit_d (data : TwistCol.Data U α)
    {S₀ S₁ : TwistCol.Data (E U) Unit} (k : ℤ)
    (hdeg : S₁.deg () = S₀.deg () + k) (hf : S₁.f () = S₀.f ()) (hδ0 : S₀.δ () () = 0) (hδ1 : S₁.δ () () = 0)
    (m : ℤ) (X : TwistBim data (TwistCol.module S₁) m) (a b : α) :
    (TwistBim.d (shiftTBUnit data k hdeg hf m X)).val a b =
      (k.negOnePow : ℤ) • (shiftTBUnit data k hdeg hf (m + 1) (TwistBim.d X)).val a b := by
  refine TwistCol.ent_ext S₀ (funext fun () ↦ ?_)
  dsimp only [TwistBim.d, shiftTBUnit, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [TwistCol.ent_zsmul, Pi.smul_apply, shiftTBUnitEnt_ent, ed_ent_sub, TwistCol.ent_add, Pi.add_apply,
    TwistCol.ent_sum, Finset.sum_apply, TwistCol.ent_d, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, hδ0, hδ1, zero_mul, zero_add]
  simp_rw [ed_bimLMul_twistCol S₀ (data.δ_mem a _), ed_bimLMul_twistCol S₁ (data.δ_mem a _),
    ed_bimRMul_twistCol S₀, ed_bimRMul_twistCol S₁, shiftTBUnitEnt_ent]
  simp only [smul_mul_assoc, map_zsmul, smul_sub, smul_add, Finset.smul_sum, smul_smul]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_) (Finset.sum_congr rfl fun i _ ↦ ?_)
  · refine congrArg (· • _) ?_; simp only [edh_negOnePow_mul]; exact edh_negOnePow_eq ⟨-k, by ring⟩
  · refine congrArg (· • _) ?_; simp only [TwistCol.sgn, hdeg, edh_negOnePow_mul]; exact edh_negOnePow_eq ⟨-k, by ring⟩
  · refine congrArg (· • _) ?_; simp only [edh_negOnePow_mul]; exact edh_negOnePow_eq ⟨-k, by ring⟩

private lemma shiftTBUnit_act (data : TwistCol.Data U α)
    {S₀ S₁ : TwistCol.Data (E U) Unit} (k : ℤ)
    (hdeg : S₁.deg () = S₀.deg () + k) (hf : S₁.f () = S₀.f ())
    (m de : ℤ) (X : TwistBim data (TwistCol.module S₁) m)
    {e : (E (TwistEnd.dga data)).A} (he : e ∈ (E (TwistEnd.dga data)).grading de) (a b : α) :
    (TwistBim.envAct data _ (shiftTBUnit data k hdeg hf m X) he).val a b =
      (shiftTBUnit data k hdeg hf (m + de) (TwistBim.envAct data _ X he)).val a b := by
  let B := TwistEnd.dga data
  refine ed_induction_pt_mem_mat data
    (TwistCol.ent_ext S₀ (funext fun () ↦ by
      dsimp only [TwistBim.envAct, shiftTBUnit, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [shiftTBUnitEnt_ent, map_zero, map_zero]
      change (0 : (E U).A) = ((data.deg a * k).negOnePow : ℤ) • (0 : (E U).A); simp))
    (fun _ _ _ _ h₁ h₂ ↦ TwistCol.ent_ext S₀ (funext fun () ↦ by
      have e1 := congrArg (fun z ↦ TwistCol.ent S₀ z ()) h₁
      have e2 := congrArg (fun z ↦ TwistCol.ent S₀ z ()) h₂
      dsimp only [TwistBim.envAct, shiftTBUnit, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at e1 e2 ⊢
      rw [shiftTBUnitEnt_ent] at e1 e2 ⊢
      rw [map_add, map_add, TwistCol.ent_add, TwistCol.ent_add, Pi.add_apply, Pi.add_apply, smul_add, e1, e2]))
    (fun c _ _ h₁ ↦ TwistCol.ent_ext S₀ (funext fun () ↦ by
      have e1 := congrArg (fun z ↦ TwistCol.ent S₀ z ()) h₁
      dsimp only [TwistBim.envAct, shiftTBUnit, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at e1 ⊢
      rw [shiftTBUnitEnt_ent] at e1 ⊢
      rw [map_smul, map_smul]
      change c • TwistCol.ent S₀ (TwistBim.envActEntry data _ _ a b _) () =
        ((data.deg a * k).negOnePow : ℤ) • (c • TwistCol.ent S₁ (TwistBim.envActEntry data _ _ a b _) ())
      rw [smul_comm ((data.deg a * k).negOnePow : ℤ) c, e1]))
    (fun tp _ P Q hP _ _ ↦ TwistCol.ent_ext S₀ (funext fun () ↦ by
      dsimp only [TwistBim.envAct, shiftTBUnit, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [shiftTBUnitEnt_ent]
      simp only [TwistBim.envActEntry_pt, tw_of_mem (TwistEnd.dga data) _ hP, TwistCol.ent_sum, Finset.sum_apply,
        dlp_twistEnd_val_zsmul, bimLMul_zsmul_left, bimRMul_zsmul_left, Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [TwistCol.ent_zsmul, TwistCol.ent_zsmul, Pi.smul_apply, Pi.smul_apply,
        ed_bimRMul_twistCol S₀, ed_bimRMul_twistCol S₁,
        ed_bimLMul_twistCol S₀ (hP a u), ed_bimLMul_twistCol S₁ (hP a u), shiftTBUnitEnt_ent]
      simp only [TwistCol.ent_zsmul, Pi.smul_apply, smul_mul_assoc, smul_smul, edh_negOnePow_mul]
      exact congrArg (· • _) (edh_negOnePow_eq ⟨-tp * k, by ring⟩))) he

/-- If `singleEvalToHom data ≫ homDGMPostcomp ι` is a quasi-isomorphism, then so is the
single-corner evaluation map for any pure-tensor degree-0 idempotent `f = pt U vL vR` and degree
`deg₀`. -/
private lemma twistBim_castDeg_val {data : TwistCol.Data U α} {M : DifferentialGradedModule.{0, 0, 0} (E U)}
    {p q : ℤ} (h : p = q) (Z : TwistBim data M p) (a b : α) :
    (TwistBim.castDeg h Z).val a b = Z.val a b := by subst h; rfl

private lemma twistBim_castDeg_d {data : TwistCol.Data U α} {M : DifferentialGradedModule.{0, 0, 0} (E U)}
    {p q : ℤ} (h : p = q) (Z : TwistBim data M p) (a b : α) :
    (TwistBim.d (TwistBim.castDeg h Z)).val a b = (TwistBim.d Z).val a b := by subst h; rfl

private def shiftTBUnitEquiv (data : TwistCol.Data U α)
    {S₀ S₁ : TwistCol.Data (E U) Unit} (k : ℤ)
    (hdeg : S₁.deg () = S₀.deg () + k) (hf : S₁.f () = S₀.f ()) :
    (twistBimDGM data (TwistCol.module S₁)).M ≃ₗ[R] (twistBimDGM data (TwistCol.module S₀)).M :=
  let φ := shiftTBUnit data k hdeg hf
  let M₁ := TwistCol.module S₁
  let M₀ := TwistCol.module S₀
  let invDeg (dj : ℤ) : TwistBim data M₀ dj →ₗ[R] TwistBim data M₁ (dj + k) :=
    { toFun := fun X ↦ (φ (dj + k)).symm (TwistBim.castDeg (add_sub_cancel_right dj k).symm X)
      map_add' := fun X Y ↦ TwistBim.ext fun a b ↦ by
        have h : TwistBim.castDeg (add_sub_cancel_right dj k).symm (X + Y) =
            TwistBim.castDeg (add_sub_cancel_right dj k).symm X +
            TwistBim.castDeg (add_sub_cancel_right dj k).symm Y :=
          TwistBim.ext fun _ _ ↦ by rw [twistBim_castDeg_val]; rfl
        rw [h, map_add]
      map_smul' := fun c X ↦ TwistBim.ext fun a b ↦ by
        have h : TwistBim.castDeg (add_sub_cancel_right dj k).symm (c • X) =
            c • TwistBim.castDeg (add_sub_cancel_right dj k).symm X :=
          TwistBim.ext fun _ _ ↦ by rw [twistBim_castDeg_val]; rfl
        rw [h, map_smul]; rfl }
  let fwdAll : (⨁ i, TwistBim data M₁ i) →ₗ[R] (⨁ i, TwistBim data M₀ i) :=
    DirectSum.toModule R ℤ (⨁ i, TwistBim data M₀ i) fun dj ↦ (DirectSum.lof R ℤ (TwistBim data M₀) (dj - k)).comp (φ dj).toLinearMap
  let invAll : (⨁ i, TwistBim data M₀ i) →ₗ[R] (⨁ i, TwistBim data M₁ i) :=
    DirectSum.toModule R ℤ (⨁ i, TwistBim data M₁ i) fun dj ↦ (DirectSum.lof R ℤ (TwistBim data M₁) (dj + k)).comp (invDeg dj)
  have hfwd : ∀ dj X, fwdAll (DirectSum.lof R ℤ (TwistBim data M₁) dj X) =
      DirectSum.of (TwistBim data M₀) (dj - k) (φ dj X) := fun dj X ↦ DirectSum.toModule_lof R dj X
  have hinv : ∀ dj X, invAll (DirectSum.lof R ℤ (TwistBim data M₀) dj X) =
      DirectSum.of (TwistBim data M₁) (dj + k) (invDeg dj X) := fun dj X ↦ DirectSum.toModule_lof R dj X
  LinearEquiv.ofLinearMap fwdAll invAll
    (DirectSum.linearMap_ext R fun dj ↦ LinearMap.ext fun X ↦ by
      change fwdAll (invAll (DirectSum.lof R ℤ (TwistBim data M₀) dj X)) = DirectSum.of (TwistBim data M₀) dj X
      rw [hinv, ← DirectSum.lof_eq_of R, hfwd]
      have hof : ∀ {p q : ℤ} (h : p = q) (u : TwistBim data M₀ p) (v : TwistBim data M₀ q),
          (∀ a b, u.val a b = v.val a b) → DirectSum.of (TwistBim data M₀) p u = DirectSum.of (TwistBim data M₀) q v := by
        rintro p _ rfl u v h; exact congrArg _ (TwistBim.ext h)
      refine hof (add_sub_cancel_right dj k) _ _ fun a b ↦ ?_
      change ((φ (dj + k)) ((φ (dj + k)).symm (TwistBim.castDeg (add_sub_cancel_right dj k).symm X))).val a b = X.val a b
      rw [(φ (dj + k)).apply_symm_apply, twistBim_castDeg_val])
    (DirectSum.linearMap_ext R fun dj ↦ LinearMap.ext fun X ↦ by
      change invAll (fwdAll (DirectSum.lof R ℤ (TwistBim data M₁) dj X)) = DirectSum.of (TwistBim data M₁) dj X
      rw [hfwd, ← DirectSum.lof_eq_of R, hinv]
      have hof : ∀ {p q : ℤ} (h : p = q) (u : TwistBim data M₁ p) (v : TwistBim data M₁ q),
          (∀ a b, u.val a b = v.val a b) → DirectSum.of (TwistBim data M₁) p u = DirectSum.of (TwistBim data M₁) q v := by
        rintro p _ rfl u v h; exact congrArg _ (TwistBim.ext h)
      refine hof (sub_add_cancel dj k) _ _ fun a b ↦ TwistCol.ent_ext S₁ (funext fun () ↦ ?_)
      change TwistCol.ent S₁ (shiftTBUnitEnt hf ((data.deg a * k).negOnePow : ℤ) _) () = TwistCol.ent S₁ (X.val a b) ()
      rw [shiftTBUnitEnt_ent, twistBim_castDeg_val]
      change ((data.deg a * k).negOnePow : ℤ) • TwistCol.ent S₀ (shiftTBUnitEnt hf.symm ((data.deg a * k).negOnePow : ℤ) (X.val a b)) () = _
      rw [shiftTBUnitEnt_ent, smul_smul, dlp_negOnePow_sq, one_zsmul])

private lemma shiftTBUnitEquiv_of (data : TwistCol.Data U α)
    {S₀ S₁ : TwistCol.Data (E U) Unit} (k : ℤ)
    (hdeg : S₁.deg () = S₀.deg () + k) (hf : S₁.f () = S₀.f ()) (dj : ℤ)
    (X : TwistBim data (TwistCol.module S₁) dj) :
    shiftTBUnitEquiv data k hdeg hf (DirectSum.of (TwistBim data (TwistCol.module S₁)) dj X) =
      DirectSum.of (TwistBim data (TwistCol.module S₀)) (dj - k) (shiftTBUnit data k hdeg hf dj X) := by
  rw [← DirectSum.lof_eq_of R]
  exact DirectSum.toModule_lof (M := TwistBim data (TwistCol.module S₁)) R dj X

private lemma shiftTBUnitEquiv_symm_of (data : TwistCol.Data U α)
    {S₀ S₁ : TwistCol.Data (E U) Unit} (k : ℤ)
    (hdeg : S₁.deg () = S₀.deg () + k) (hf : S₁.f () = S₀.f ()) (dj : ℤ)
    (X : TwistBim data (TwistCol.module S₀) dj) :
    (shiftTBUnitEquiv data k hdeg hf).symm (DirectSum.of (TwistBim data (TwistCol.module S₀)) dj X) =
      DirectSum.of (TwistBim data (TwistCol.module S₁)) (dj + k)
        ((shiftTBUnit data k hdeg hf (dj + k)).symm (TwistBim.castDeg (add_sub_cancel_right dj k).symm X)) := by
  rw [← DirectSum.lof_eq_of R]
  exact DirectSum.toModule_lof (M := TwistBim data (TwistCol.module S₀)) R dj X

private lemma evalDualToHom_singleCorner_quasiIso (data : TwistCol.Data U α)
    {I : DifferentialGradedModule.{0, 0, 0} (E (TwistEnd.dga data))}
    (ι : regEnv (TwistEnd.dga data) ⟶ I)
    (hsingle : DGMQuasiIso (singleEvalToHom data ≫ homDGMPostcomp ι))
    (deg₀ : ℤ) (vL vR : U.A) (hvL : vL ∈ U.grading 0) (hvR : vR ∈ U.grading 0)
    (hid : pt U vL vR * pt U vL vR = pt U vL vR) (hd : (E U).d (pt U vL vR) = 0) :
    let Ts := singleCornerData U deg₀ (pt U vL vR) (by simpa using pt_mem U hvL hvR) hid hd
    DGMQuasiIso (evalDualToHom data (DifferentialGradedAlgebra.idHom U) Ts ≫ homDGMPostcomp ι) := by
  let B := TwistEnd.dga data
  let Ts0 := singleCornerData U 0 (pt U vL vR) (by simpa using pt_mem U hvL hvR) hid hd
  let Ts := singleCornerData U deg₀ (pt U vL vR) (by simpa using pt_mem U hvL hvR) hid hd
  let idU := DifferentialGradedAlgebra.idHom U
  have hTs0 : DGMQuasiIso (evalDualToHom data idU Ts0 ≫ homDGMPostcomp ι) :=
    evalDualToHom_singleCorner0_quasiIso data ι hsingle vL vR hvL hvR hid hd
  have hP_deg : (TwistCol.push (envMap idU) Ts).deg () = (TwistCol.push (envMap idU) Ts0).deg () + deg₀ := by
    change deg₀ = 0 + deg₀; omega
  have hP_f : (TwistCol.push (envMap idU) Ts).f () = (TwistCol.push (envMap idU) Ts0).f () := rfl
  have hP_δ0 : (TwistCol.push (envMap idU) Ts0).δ () () = 0 := map_zero _
  have hP_δ1 : (TwistCol.push (envMap idU) Ts).δ () () = 0 := map_zero _
  have hD_deg : (TwistCol.push (envMap idU) (bimDualData U Ts)).deg () =
      (TwistCol.push (envMap idU) (bimDualData U Ts0)).deg () + (-deg₀) := by
    change -deg₀ = -0 + -deg₀; omega
  have hD_f : (TwistCol.push (envMap idU) (bimDualData U Ts)).f () =
      (TwistCol.push (envMap idU) (bimDualData U Ts0)).f () := rfl
  have hD_δ0 : (TwistCol.push (envMap idU) (bimDualData U Ts0)).δ () () = 0 := by
    change (envMap _).toAlgebraHom _ = 0; rw [ed_bimDual_δ]; simp [Ts0, singleCornerData]
  have hD_δ1 : (TwistCol.push (envMap idU) (bimDualData U Ts)).δ () () = 0 := by
    change (envMap _).toAlgebraHom _ = 0; rw [ed_bimDual_δ]; simp [Ts, singleCornerData]
  let φP := shiftTBUnit data deg₀ hP_deg hP_f
  let φD := shiftTBUnit data (-deg₀) hD_deg hD_f
  let shP := shiftTBUnitEquiv data deg₀ hP_deg hP_f
  have hshP_symm_smul : ∀ (e : (E B).A) (z : (twistBimDGM data (TwistCol.module (TwistCol.push (envMap idU) Ts0))).M),
      shP.symm (op e • z) = op e • shP.symm z := fun e z ↦ by
    apply shP.injective; rw [shP.apply_symm_apply]
    induction e using DirectSum.Decomposition.inductionOn (E B).grading with
    | zero => simp [map_zero] | add _ _ h₁ h₂ => simp [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
    | @homogeneous de e =>
    induction z using DirectSum.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
    | of i Z =>
      rw [twistBimDGM_of_smul data _ Z e.2, shiftTBUnitEquiv_symm_of,
        twistBimDGM_of_smul data _ _ e.2, shiftTBUnitEquiv_of]
      have hof : ∀ {a b : ℤ} (hab : a = b) (u : TwistBim data _ a) (v : TwistBim data _ b),
          (∀ p q, u.val p q = v.val p q) → DirectSum.of (TwistBim data (TwistCol.module (TwistCol.push (envMap idU) Ts0))) a u =
            DirectSum.of (TwistBim data (TwistCol.module (TwistCol.push (envMap idU) Ts0))) b v := by
        rintro a _ rfl u v h; exact congrArg _ (TwistBim.ext h)
      refine hof (by ring) _ _ fun a b ↦ ?_
      rw [← shiftTBUnit_act data deg₀ hP_deg hP_f (i + deg₀) de _ e.2 a b,
        (shiftTBUnit data deg₀ hP_deg hP_f (i + deg₀)).apply_symm_apply]
      have hce : ∀ {p q : ℤ} (h : p = q) (W : TwistBim data (TwistCol.module (TwistCol.push (envMap idU) Ts0)) p),
          (TwistBim.envAct data _ (TwistBim.castDeg h W) e.2).val a b = (TwistBim.envAct data _ W e.2).val a b := by
        rintro p _ rfl _; rfl
      exact (hce _ Z).symm
  let mk0 (k : ℤ) (f : HomogeneousMap (E B) (twistBimDGM data (TwistCol.module (TwistCol.push (envMap idU) Ts))) I k) :
      HomogeneousMap (E B) (twistBimDGM data (TwistCol.module (TwistCol.push (envMap idU) Ts0))) I (k + deg₀) :=
    ⟨((k * deg₀).negOnePow : ℤ) • f.val.comp shP.symm.toLinearMap,
     fun i z hz ↦ zsmul_mem (by
       obtain ⟨Z, rfl⟩ := hz
       rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.lof_eq_of, shiftTBUnitEquiv_symm_of]
       have hm := f.property.1 (i + deg₀) _ ⟨(φP (i + deg₀)).symm (TwistBim.castDeg (add_sub_cancel_right i deg₀).symm Z), by rw [DirectSum.lof_eq_of R]⟩
       rwa [show i + deg₀ + k = i + (k + deg₀) from by ring] at hm) _,
     fun e z ↦ by
       rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
         LinearEquiv.coe_toLinearMap, hshP_symm_smul, f.property.2, smul_comm ((k * deg₀).negOnePow : ℤ) (op e)]⟩
  let mk1 (k : ℤ) (f : HomogeneousMap (E B) (twistBimDGM data (TwistCol.module (TwistCol.push (envMap idU) Ts0))) I (k + deg₀)) :
      HomogeneousMap (E B) (twistBimDGM data (TwistCol.module (TwistCol.push (envMap idU) Ts))) I k :=
    ⟨((k * deg₀).negOnePow : ℤ) • f.val.comp shP.toLinearMap,
     fun i x hx ↦ zsmul_mem (by
       obtain ⟨X, rfl⟩ := hx
       rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.lof_eq_of, shiftTBUnitEquiv_of]
       have hm := f.property.1 (i - deg₀) _ ⟨φP i X, by rw [DirectSum.lof_eq_of R]⟩
       rwa [show i - deg₀ + (k + deg₀) = i + k from by ring] at hm) _,
     fun e x ↦ by
       have hsm : shP (op e • x) = op e • shP x := by
         apply shP.symm.injective; rw [shP.symm_apply_apply, hshP_symm_smul, shP.symm_apply_apply]
       rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
         LinearEquiv.coe_toLinearMap, hsm, f.property.2, smul_comm ((k * deg₀).negOnePow : ℤ) (op e)]⟩
  have hmk_inv1 : ∀ k f, mk1 k (mk0 k f) = f := fun k f ↦ Subtype.ext (LinearMap.ext fun x ↦ by
    simp only [mk0, mk1, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      shP.symm_apply_apply, smul_smul, dlp_negOnePow_sq, one_zsmul])
  have hmk_inv0 : ∀ k f, mk0 k (mk1 k f) = f := fun k f ↦ Subtype.ext (LinearMap.ext fun z ↦ by
    simp only [mk0, mk1, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      shP.apply_symm_apply, smul_smul, dlp_negOnePow_sq, one_zsmul])
  have hmk0_inj : ∀ k {f₁ f₂}, mk0 k f₁ = mk0 k f₂ → f₁ = f₂ := fun k {f₁ f₂} h ↦ by
    rw [← hmk_inv1 k f₁, ← hmk_inv1 k f₂, h]
  have hmk0_d : ∀ (k : ℤ) (f : HomogeneousMap (E B) _ I k),
      (homogeneousMapDifferential (E B) (mk0 k f)).val =
        (deg₀.negOnePow : ℤ) • (mk0 (k + 1) (homogeneousMapDifferential (E B) f)).val := fun k f ↦ by
    refine DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun Z ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, DirectSum.lof_eq_of]
    have hgs : ∀ (z : ℤ) (v : I.M), DifferentialGraded.gradedSign R z • v = (z.negOnePow : ℤ) • v :=
      fun z v ↦ by
        rw [DifferentialGraded.gradedSign, ← Int.cast_smul_eq_zsmul R]
        rcases Int.even_or_odd z with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have h1 : ((t + t).negOnePow : ℤ) = 1 := by rw [dlp_negOnePow_eq (b := 0) ⟨t, by ring⟩]; rfl
          have h2 : Even (t + t).natAbs := ⟨t.natAbs, by omega⟩
          rw [h1, Int.cast_one, one_smul, h2.neg_one_pow, one_smul]
        · have h1 : ((2 * t + 1).negOnePow : ℤ) = -1 := by rw [dlp_negOnePow_eq (b := 1) ⟨t, by ring⟩]; rfl
          have h2 : Odd (2 * t + 1).natAbs := ⟨(2 * t + 1).natAbs / 2, by omega⟩
          rw [h1, Int.cast_neg, Int.cast_one, h2.neg_one_pow]
    have hds : shP.symm (DirectSum.of _ (i + 1) (TwistBim.d Z)) =
        (deg₀.negOnePow : ℤ) • (twistBimDGM data _).d (shP.symm (DirectSum.of _ i Z)) := by
      apply shP.injective
      rw [shP.apply_symm_apply, map_zsmul, shiftTBUnitEquiv_symm_of, twistBimDGM_of_d,
        shiftTBUnitEquiv_of, ← map_zsmul (DirectSum.of (TwistBim data (TwistCol.module (TwistCol.push (envMap idU) Ts0))) _)]
      have hof : ∀ {a b : ℤ} (hab : a = b) (u : TwistBim data _ a) (v : TwistBim data _ b),
          (∀ p q, u.val p q = v.val p q) → DirectSum.of (TwistBim data (TwistCol.module (TwistCol.push (envMap idU) Ts0))) a u =
            DirectSum.of (TwistBim data (TwistCol.module (TwistCol.push (envMap idU) Ts0))) b v := by
        rintro a _ rfl u v h; exact congrArg _ (TwistBim.ext h)
      refine hof (by ring) _ _ fun a b ↦ ?_
      change (TwistBim.d Z).val a b = (deg₀.negOnePow : ℤ) • (shiftTBUnit data deg₀ hP_deg hP_f (i + deg₀ + 1) _).val a b
      rw [← shiftTBUnit_d data deg₀ hP_deg hP_f hP_δ0 hP_δ1 (i + deg₀) _ a b,
        (shiftTBUnit data deg₀ hP_deg hP_f (i + deg₀)).apply_symm_apply, twistBim_castDeg_d]
    change I.d (((k * deg₀).negOnePow : ℤ) • f.val (shP.symm (DirectSum.of _ i Z))) -
        DifferentialGraded.gradedSign R (k + deg₀) • (((k * deg₀).negOnePow : ℤ) •
          f.val (shP.symm ((twistBimDGM data (TwistCol.module (TwistCol.push (envMap idU) Ts0))).d (DirectSum.of _ i Z)))) =
      (deg₀.negOnePow : ℤ) • (((k + 1) * deg₀).negOnePow : ℤ) • (I.d (f.val (shP.symm (DirectSum.of _ i Z))) -
        DifferentialGraded.gradedSign R k • f.val ((twistBimDGM data _).d (shP.symm (DirectSum.of _ i Z))))
    rw [twistBimDGM_of_d, hds, map_zsmul, map_zsmul, hgs, hgs, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    simp only [edh_negOnePow_mul]
    exact congrArg₂ (· - ·) (congrArg (· • _) (edh_negOnePow_eq ⟨-deg₀, by ring⟩))
      (congrArg (· • _) (edh_negOnePow_eq ⟨0, by ring⟩))
  have htw_even : ∀ (a b : ℤ), Even (a - b) → tw U a = tw U b := fun a b hab ↦
    LinearMap.ext fun u ↦ by
      induction u using DirectSum.Decomposition.inductionOn U.grading with
      | zero => simp [map_zero] | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
      | @homogeneous p u =>
        rw [tw_of_mem U a u.2, tw_of_mem U b u.2]
        obtain ⟨k, hk⟩ := hab
        exact congrArg (· • u.1) (edh_negOnePow_eq ⟨k * p, by linear_combination p * hk⟩)
  let postEval (T : TwistCol.Data (E U) Unit) (m : ℤ)
      (G : TwistBim data (TwistCol.module (TwistCol.push (envMap idU) (bimDualData U T))) m) :
      ↥(HomogeneousMap (E B) (twistBimDGM data (TwistCol.module (TwistCol.push (envMap idU) T))) I m) :=
    ⟨ι.toFun.comp (evalDualToHomDeg data idU T m G).val,
     fun i x hx ↦ ι.map_grading _ _ ((evalDualToHomDeg data idU T m G).property.1 i x hx),
     fun e x ↦ by
       rw [LinearMap.comp_apply, LinearMap.comp_apply, (evalDualToHomDeg data idU T m G).property.2]
       exact ι.map_smul _ e⟩
  have hpostEval_of : ∀ (T : TwistCol.Data (E U) Unit) (m : ℤ)
      (G : TwistBim data (TwistCol.module (TwistCol.push (envMap idU) (bimDualData U T))) m),
      (evalDualToHom data idU T ≫ homDGMPostcomp ι).toFun (DirectSum.of _ m G) =
        DirectSum.of (fun r ↦ ↥(HomogeneousMap (E B) (twistBimDGM data (TwistCol.module (TwistCol.push (envMap idU) T))) I r)) m
          (postEval T m G) := fun T m G ↦ by
    change (homDGMPostcomp ι).toFun ((evalDualToHom data idU T).toFun (DirectSum.of _ m G)) = _
    rw [evalDualToHom_of data idU T m G]
    dsimp only [homDGMPostcomp, groundDGMMap]
    rw [← DirectSum.lof_eq_of R]
    exact DirectSum.toModule_lof (M := fun r ↦ ↥(HomogeneousMap (E B) (twistBimDGM data (TwistCol.module (TwistCol.push (envMap idU) T))) (regEnv B) r)) R m (evalDualToHomDeg data idU T m G)
  have hev_compat : ∀ (m : ℤ) (G₁ : TwistBim data (TwistCol.module (TwistCol.push (envMap idU) (bimDualData U Ts))) m),
      mk0 m (postEval Ts m G₁) = postEval Ts0 (m + deg₀) (TwistBim.castDeg (by ring) (φD m G₁)) := fun m G₁ ↦ by
    refine Subtype.ext (DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun Z ↦ ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.lof_eq_of]
    change ((m * deg₀).negOnePow : ℤ) • ι.toFun ((evalDualToHomDeg data idU Ts m G₁).val (shP.symm (DirectSum.of _ i Z))) =
      ι.toFun ((evalDualToHomDeg data idU Ts0 (m + deg₀) (TwistBim.castDeg (by ring) (φD m G₁))).val (DirectSum.of _ i Z))
    rw [shiftTBUnitEquiv_symm_of, evalDualToHomDeg_apply, evalDualToHomDeg_apply,
      ← map_zsmul]
    refine congrArg ι.toFun ?_
    rw [smul_smul, edh_negOnePow_mul]; unfold evalDualMat
    simp_rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun () _ ↦ ?_
    change ((m * deg₀ + m * (i + deg₀)).negOnePow : ℤ) • evalDualPairE data (i + deg₀) deg₀ a b c d
        (TwistCol.ent _ (((φP (i + deg₀)).symm (TwistBim.castDeg _ Z)).val a b) ()) (TwistCol.ent _ (G₁.val c d) ()) =
      (((m + deg₀) * i).negOnePow : ℤ) • evalDualPairE data i 0 a b c d
        (TwistCol.ent _ (Z.val a b) ()) (TwistCol.ent _ ((TwistBim.castDeg _ (φD m G₁)).val c d) ())
    rw [twistBim_castDeg_val]
    change ((m * deg₀ + m * (i + deg₀)).negOnePow : ℤ) • evalDualPairE data (i + deg₀) deg₀ a b c d
        (TwistCol.ent _ (shiftTBUnitEnt hP_f ((data.deg a * deg₀).negOnePow : ℤ) ((TwistBim.castDeg _ Z).val a b)) ())
        (TwistCol.ent _ (G₁.val c d) ()) =
      (((m + deg₀) * i).negOnePow : ℤ) • evalDualPairE data i 0 a b c d
        (TwistCol.ent _ (Z.val a b) ())
        (TwistCol.ent _ (shiftTBUnitEnt hD_f.symm ((data.deg c * (-deg₀)).negOnePow : ℤ) (G₁.val c d)) ())
    rw [shiftTBUnitEnt_ent, shiftTBUnitEnt_ent, twistBim_castDeg_val,
      map_zsmul, LinearMap.smul_apply, map_zsmul, smul_smul, smul_smul]
    induction TwistCol.ent _ (Z.val a b) () using induction_pt U with
    | h0 => simp [map_zero]
    | hadd _ _ h₁ h₂ => simp [map_add, LinearMap.add_apply, smul_add, h₁, h₂]
    | hpt _ _ u₁ u₂ _ _ =>
    induction TwistCol.ent _ (G₁.val c d) () using induction_pt U with
    | h0 => simp [map_zero]
    | hadd _ _ h₁ h₂ => simp [map_add, smul_add, h₁, h₂]
    | hpt _ _ v₁ v₂ _ _ =>
      rw [evalDualPairE_pt, evalDualPairE_pt, smul_smul, smul_smul,
        htw_even (i + deg₀ + deg₀) (i + 0) ⟨deg₀, by ring⟩,
        htw_even (1 + (i + deg₀) + deg₀) (1 + i + 0) ⟨deg₀, by ring⟩]
      refine congrArg (· • _) ?_; simp only [edh_negOnePow_mul]
      obtain ⟨kd, hkd⟩ := Int.even_mul_succ_self deg₀
      exact edh_negOnePow_eq ⟨m * deg₀ + data.deg a * deg₀ + data.deg c * deg₀ + kd, by
        have hkd' : deg₀ * deg₀ + deg₀ = kd + kd := by linear_combination hkd
        linear_combination hkd'⟩
  -- Build a `groundDGM`-level quasi-isomorphism directly via `mk0`/`mk1` and `φD`
  let F₁ := fun r ↦ ↥(HomogeneousMap (E B) (twistBimDGM data (TwistCol.module (TwistCol.push (envMap idU) Ts))) I r)
  let F₀ := fun r ↦ ↥(HomogeneousMap (E B) (twistBimDGM data (TwistCol.module (TwistCol.push (envMap idU) Ts0))) I r)
  have hcast : ∀ {N : DifferentialGradedModule.{0, 0, 0} (E B)} {a b : ℤ} (hab : a = b)
      (u : HomogeneousMap (E B) N I a) (v : HomogeneousMap (E B) N I b),
      u.val = v.val → DirectSum.of (fun k ↦ ↥(HomogeneousMap (E B) N I k)) a u =
        DirectSum.of (fun k ↦ ↥(HomogeneousMap (E B) N I k)) b v := by
    rintro _ a _ rfl u v h; exact congrArg _ (Subtype.ext h)
  refine ⟨fun m y hy hdy ↦ ?_, fun m x hx hdx ⟨y, hy, hdy⟩ ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := hy
    rw [DirectSum.lof_eq_of R, groundDGM_of_d] at hdy
    rw [DirectSum.lof_eq_of R]
    have hdg : homogeneousMapDifferential (E B) g = 0 := by
      have h0 : DirectSum.of F₁ (m + 1) (homogeneousMapDifferentialₗ (E B) m g) = DirectSum.of F₁ (m + 1) 0 := by
        rw [map_zero]; exact hdy
      exact DirectSum.of_injective (β := F₁) (m + 1) h0
    have hdy0 : (homDGM (E B) _ I).d (DirectSum.of F₀ (m + deg₀) (mk0 m g)) = 0 := by
      rw [groundDGM_of_d]
      have h0 : homogeneousMapDifferential (E B) (mk0 m g) = 0 :=
        Subtype.ext ((hmk0_d m g).trans (by rw [hdg]; change (deg₀.negOnePow : ℤ) • (((m + 1) * deg₀).negOnePow : ℤ) • (0 : _ →ₗ[R] I.M).comp _ = 0; simp))
      rw [show homogeneousMapDifferentialₗ (E B) (m + deg₀) (mk0 m g) = 0 from h0, map_zero]
    obtain ⟨x₀, h₀, ⟨G₀, rfl⟩, hdx₀, ⟨k₀, rfl⟩, hdk₀⟩ := hTs0.1 (m + deg₀) _ ⟨mk0 m g, by rw [DirectSum.lof_eq_of R]⟩ hdy0
    rw [DirectSum.lof_eq_of R] at hdx₀ hdk₀
    rw [DirectSum.lof_eq_of R] at hdk₀
    let G₁ := (φD m).symm (TwistBim.castDeg (by ring) G₀)
    have hG₁_d : TwistBim.d G₁ = 0 := by
      change (twistBimDGM data _).d (DirectSum.of _ (m + deg₀) G₀) = 0 at hdx₀
      rw [twistBimDGM_of_d] at hdx₀
      have h0 : TwistBim.d G₀ = 0 := DirectSum.of_injective (m + deg₀ + 1) (hdx₀.trans (map_zero _).symm)
      refine (φD (m + 1)).injective (TwistBim.ext fun a b ↦ ?_)
      have hd := shiftTBUnit_d data (-deg₀) hD_deg hD_f hD_δ0 hD_δ1 m G₁ a b
      rw [(φD m).apply_symm_apply, twistBim_castDeg_d, h0] at hd
      have := congrArg ((((-deg₀).negOnePow : ℤ)) • ·) hd.symm
      rw [smul_smul, dlp_negOnePow_sq, one_zsmul] at this
      exact this.trans (by change ((-deg₀).negOnePow : ℤ) • (0 : (TwistCol.module _).M) = 0; exact smul_zero _)
    let k₁ := mk1 (m - 1) ((deg₀.negOnePow : ℤ) • homogeneousMapCongr (by ring) k₀)
    refine ⟨DirectSum.of _ m G₁, DirectSum.of F₁ (m - 1) k₁, ⟨G₁, by rw [DirectSum.lof_eq_of R]⟩,
      by change (twistBimDGM data _).d (DirectSum.of _ m G₁) = 0; rw [twistBimDGM_of_d, hG₁_d, map_zero], ⟨k₁, by rw [DirectSum.lof_eq_of R]⟩, ?_⟩
    rw [groundDGM_of_d, hpostEval_of Ts m G₁]
    change DirectSum.of F₁ (m - 1 + 1) _ = DirectSum.of F₁ m (postEval Ts m G₁) - DirectSum.of F₁ m g
    rw [← map_sub (DirectSum.of F₁ m)]
    refine hcast (sub_add_cancel m 1) _ _ (LinearMap.ext fun z ↦ ?_)
    have hdk₀' : (homogeneousMapDifferential (E B) k₀).val = (postEval Ts0 (m + deg₀) G₀ - mk0 m g).val := by
      rw [groundDGM_of_d, hpostEval_of Ts0 (m + deg₀) G₀] at hdk₀
      change DirectSum.of F₀ (m + deg₀ - 1 + 1) (homogeneousMapDifferential (E B) k₀) =
        DirectSum.of F₀ (m + deg₀) (postEval Ts0 (m + deg₀) G₀) - DirectSum.of F₀ (m + deg₀) (mk0 m g) at hdk₀
      rw [← map_sub (DirectSum.of F₀ (m + deg₀))] at hdk₀
      rw [hcast (sub_add_cancel (m + deg₀) 1) _ (homogeneousMapCongr (sub_add_cancel (m + deg₀) 1) (homogeneousMapDifferential (E B) k₀)) rfl] at hdk₀
      exact congrArg Subtype.val (DirectSum.of_injective (β := F₀) (m + deg₀) hdk₀)
    have hG₀_eq : TwistBim.castDeg (show m - -deg₀ = m + deg₀ by ring) (φD m G₁) = G₀ := by
      rw [(φD m).apply_symm_apply]; exact TwistBim.ext fun a b ↦ by rw [twistBim_castDeg_val, twistBim_castDeg_val]
    have hev := hev_compat m G₁; rw [hG₀_eq] at hev
    have hd1 : (deg₀.negOnePow : ℤ) • (homogeneousMapDifferential (E B) (mk0 (m - 1) k₁)).val =
        (mk0 (m - 1 + 1) (homogeneousMapDifferential (E B) k₁)).val := by
      rw [hmk0_d (m - 1) k₁, smul_smul, dlp_negOnePow_sq, one_zsmul]
    rw [hmk_inv0] at hd1
    have hcongr_d : (homogeneousMapDifferential (E B) (homogeneousMapCongr (show m + deg₀ - 1 = m - 1 + deg₀ by ring) k₀)).val =
        (homogeneousMapDifferential (E B) k₀).val := by
      have aux : ∀ (a b : ℤ) (h : a = b) (u : HomogeneousMap (E B) (twistBimDGM data (TwistCol.module (TwistCol.push (envMap idU) Ts0))) I a),
          (homogeneousMapDifferential (E B) (homogeneousMapCongr h u)).val = (homogeneousMapDifferential (E B) u).val := by
        rintro a _ rfl u; rfl
      exact aux _ _ _ k₀
    have heq0 : (mk0 (m - 1 + 1) (homogeneousMapDifferential (E B) k₁)).val =
        (mk0 m (postEval Ts m G₁ - g)).val := by
      rw [← hd1]
      change (deg₀.negOnePow : ℤ) • (homogeneousMapDifferentialₗ (E B) (m - 1 + deg₀)
          ((deg₀.negOnePow : ℤ) • homogeneousMapCongr _ k₀)).val = _
      rw [map_zsmul]
      change (deg₀.negOnePow : ℤ) • (deg₀.negOnePow : ℤ) •
          (homogeneousMapDifferential (E B) (homogeneousMapCongr _ k₀)).val = _
      rw [smul_smul, dlp_negOnePow_sq, one_zsmul, hcongr_d, hdk₀', ← hev]
      ext w; simp [mk0, smul_sub]
    have hpt := congrArg (fun u : _ →ₗ[R] I.M ↦ ((m * deg₀).negOnePow : ℤ) • u (shP z)) heq0
    change ((m * deg₀).negOnePow : ℤ) • (((m - 1 + 1) * deg₀).negOnePow : ℤ) •
        (homogeneousMapDifferential (E B) k₁).val (shP.symm (shP z)) =
      ((m * deg₀).negOnePow : ℤ) • ((m * deg₀).negOnePow : ℤ) •
        (postEval Ts m G₁ - g).val (shP.symm (shP z)) at hpt
    rw [show (((m - 1 + 1) * deg₀).negOnePow : ℤ) = ((m * deg₀).negOnePow : ℤ) from
        congrArg (fun t ↦ ((t * deg₀).negOnePow : ℤ)) (sub_add_cancel m 1),
      shP.symm_apply_apply, smul_smul, dlp_negOnePow_sq, one_zsmul,
      smul_smul, dlp_negOnePow_sq, one_zsmul] at hpt
    exact hpt
  · obtain ⟨G₁, rfl⟩ := hx
    obtain ⟨k₁, rfl⟩ := hy
    rw [DirectSum.lof_eq_of R] at hdx hdy ⊢
    rw [DirectSum.lof_eq_of R] at hdy
    change (twistBimDGM data _).d (DirectSum.of _ (m + 1) G₁) = 0 at hdx
    rw [twistBimDGM_of_d] at hdx
    have hG₁_d : TwistBim.d G₁ = 0 := DirectSum.of_injective (m + 1 + 1) (hdx.trans (map_zero _).symm)
    let G₀ := TwistBim.castDeg (show m + 1 - -deg₀ = m + deg₀ + 1 by ring) (φD (m + 1) G₁)
    have hG₀_d : TwistBim.d G₀ = 0 := TwistBim.ext fun a b ↦ by
      rw [twistBim_castDeg_d, shiftTBUnit_d data (-deg₀) hD_deg hD_f hD_δ0 hD_δ1 (m + 1) G₁ a b, hG₁_d, map_zero]
      exact smul_zero _
    rw [groundDGM_of_d, hpostEval_of Ts (m + 1) G₁] at hdy
    have hdk₁ : homogeneousMapDifferential (E B) k₁ = postEval Ts (m + 1) G₁ :=
      DirectSum.of_injective (β := F₁) (m + 1) hdy
    have hdy0 : (homDGM (E B) _ I).d (DirectSum.of F₀ (m + deg₀) ((deg₀.negOnePow : ℤ) • mk0 m k₁)) =
        (evalDualToHom data idU Ts0 ≫ homDGMPostcomp ι).toFun (DirectSum.of _ (m + deg₀ + 1) G₀) := by
      rw [groundDGM_of_d, hpostEval_of Ts0 (m + deg₀ + 1) G₀]
      refine congrArg (DirectSum.of F₀ (m + deg₀ + 1)) (Subtype.ext (LinearMap.ext fun z ↦ ?_))
      rw [map_zsmul]
      change (deg₀.negOnePow : ℤ) • (homogeneousMapDifferential (E B) (mk0 m k₁)).val z =
        (postEval Ts0 (m + deg₀ + 1) G₀).val z
      rw [hmk0_d m k₁]
      change (deg₀.negOnePow : ℤ) • (deg₀.negOnePow : ℤ) • (mk0 (m + 1) (homogeneousMapDifferential (E B) k₁)).val z = _
      rw [smul_smul, dlp_negOnePow_sq, one_zsmul, hdk₁, hev_compat (m + 1) G₁]
      have hce : ∀ {p q : ℤ} (h1 : m + 1 - -deg₀ = p) (h2 : m + 1 - -deg₀ = q) (hpq : p = q)
          (W : TwistBim data (TwistCol.module (TwistCol.push (envMap idU) (bimDualData U Ts0))) (m + 1 - -deg₀)),
          (evalDualToHomDeg data idU Ts0 p (TwistBim.castDeg h1 W)).val z =
            (evalDualToHomDeg data idU Ts0 q (TwistBim.castDeg h2 W)).val z := by
        rintro _ _ _ _ rfl _; rfl
      exact congrArg ι.toFun (hce _ _ (by ring) (φD (m + 1) G₁))
    obtain ⟨u₀, ⟨U₀, rfl⟩, hdu₀⟩ := hTs0.2 (m + deg₀) _ ⟨G₀, by rw [DirectSum.lof_eq_of R]⟩
      (by change (twistBimDGM data _).d (DirectSum.of _ (m + deg₀ + 1) G₀) = 0; rw [twistBimDGM_of_d, hG₀_d, map_zero]) ⟨_, ⟨_, by rw [DirectSum.lof_eq_of R]⟩, hdy0⟩
    rw [DirectSum.lof_eq_of R] at hdu₀
    change (twistBimDGM data _).d (DirectSum.of _ (m + deg₀) U₀) = DirectSum.of _ (m + deg₀ + 1) G₀ at hdu₀
    rw [twistBimDGM_of_d] at hdu₀
    have hdu₀' : TwistBim.d U₀ = G₀ := DirectSum.of_injective (m + deg₀ + 1) hdu₀
    let U₁ := (deg₀.negOnePow : ℤ) • (φD m).symm (TwistBim.castDeg (by ring) U₀)
    refine ⟨DirectSum.of _ m U₁, ⟨U₁, by rw [DirectSum.lof_eq_of R]⟩, ?_⟩
    change (twistBimDGM data _).d (DirectSum.of _ m U₁) = DirectSum.of _ (m + 1) G₁
    rw [twistBimDGM_of_d]
    refine congrArg _ ((φD (m + 1)).injective (TwistBim.ext fun a b ↦ ?_))
    have hd := shiftTBUnit_d data (-deg₀) hD_deg hD_f hD_δ0 hD_δ1 m ((φD m).symm (TwistBim.castDeg (by ring) U₀)) a b
    rw [(φD m).apply_symm_apply, twistBim_castDeg_d, hdu₀', twistBim_castDeg_val] at hd
    rw [show TwistBim.d U₁ = (deg₀.negOnePow : ℤ) • TwistBim.d ((φD m).symm (TwistBim.castDeg (by ring) U₀)) from
      map_zsmul (TwistBim.dLin m) _ _, map_zsmul, TwistBim.val_zsmul]
    have hneg : ((-deg₀).negOnePow : ℤ) = (deg₀.negOnePow : ℤ) := edh_negOnePow_eq ⟨-deg₀, by ring⟩
    rw [hneg] at hd; exact hd.symm

private def twistBimGradedLin (data : TwistCol.Data U α)
    {M N : DifferentialGradedModule.{0, 0, 0} (E U)}
    (f : M.M →ₗ[R] N.M) (hgr : ∀ n x, x ∈ M.grading n → f x ∈ N.grading n)
    (hsmul : ∀ (x : M.M) (e : (E U).A), f (op e • x) = op e • f x) (m : ℤ) :
    TwistBim data M m →ₗ[R] TwistBim data N m :=
  { toFun := fun X ↦
      { val := fun a b ↦ f (X.val a b)
        mem := fun a b ↦ hgr _ _ (X.mem a b)
        cut := fun a b ↦ by rw [← hsmul, X.cut a b] }
    map_add' := fun _ _ ↦ TwistBim.ext fun _ _ ↦ map_add f _ _
    map_smul' := fun _ _ ↦ TwistBim.ext fun _ _ ↦ map_smul f _ _ }

private def twistBimGradedMap (data : TwistCol.Data U α)
    {M N : DifferentialGradedModule.{0, 0, 0} (E U)}
    (f : M.M →ₗ[R] N.M) (hgr : ∀ n x, x ∈ M.grading n → f x ∈ N.grading n)
    (hsmul : ∀ (x : M.M) (e : (E U).A), f (op e • x) = op e • f x) :
    (twistBimDGM data M).M →ₗ[R] (twistBimDGM data N).M :=
  DirectSum.toModule R ℤ (⨁ k, TwistBim data N k) fun m ↦
    (DirectSum.lof R ℤ (TwistBim data N) m).comp (twistBimGradedLin data f hgr hsmul m)

private lemma twistBimGradedMap_of (data : TwistCol.Data U α)
    {M N : DifferentialGradedModule.{0, 0, 0} (E U)}
    (f : M.M →ₗ[R] N.M) (hgr : ∀ n x, x ∈ M.grading n → f x ∈ N.grading n)
    (hsmul : ∀ (x : M.M) (e : (E U).A), f (op e • x) = op e • f x) (m : ℤ) (X : TwistBim data M m) :
    twistBimGradedMap data f hgr hsmul (DirectSum.of (TwistBim data M) m X) =
      DirectSum.of (TwistBim data N) m (twistBimGradedLin data f hgr hsmul m X) := by
  rw [← DirectSum.lof_eq_of R]
  exact DirectSum.toModule_lof R m X

private lemma twistBimGradedMap_grading (data : TwistCol.Data U α)
    {M N : DifferentialGradedModule.{0, 0, 0} (E U)}
    (f : M.M →ₗ[R] N.M) (hgr : ∀ n x, x ∈ M.grading n → f x ∈ N.grading n)
    (hsmul : ∀ (x : M.M) (e : (E U).A), f (op e • x) = op e • f x) (m : ℤ) (x : (twistBimDGM data M).M)
    (hx : x ∈ (twistBimDGM data M).grading m) :
    twistBimGradedMap data f hgr hsmul x ∈ (twistBimDGM data N).grading m := by
  obtain ⟨X, rfl⟩ := hx
  exact ⟨twistBimGradedLin data f hgr hsmul m X, by
    rw [DirectSum.lof_eq_of R, DirectSum.lof_eq_of R, twistBimGradedMap_of]⟩

private lemma twistBimGradedMap_smul (data : TwistCol.Data U α)
    {M N : DifferentialGradedModule.{0, 0, 0} (E U)}
    (f : M.M →ₗ[R] N.M) (hgr : ∀ n x, x ∈ M.grading n → f x ∈ N.grading n)
    (hsmul : ∀ (x : M.M) (e : (E U).A), f (op e • x) = op e • f x)
    (e : (E (TwistEnd.dga data)).A) (x : (twistBimDGM data M).M) :
    twistBimGradedMap data f hgr hsmul (op e • x) = op e • twistBimGradedMap data f hgr hsmul x := by
  let B := TwistEnd.dga data
  induction e using DirectSum.Decomposition.inductionOn (E B).grading with
  | zero => simp [map_zero] | add _ _ h₁ h₂ => simp [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
  | @homogeneous de e =>
  induction x using DirectSum.induction_on with
  | zero => simp | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
  | of m X =>
    rw [twistBimDGM_of_smul data _ X e.2, twistBimGradedMap_of, twistBimGradedMap_of,
      twistBimDGM_of_smul data _ _ e.2]
    refine congrArg _ (TwistBim.ext fun j l ↦ ?_)
    change f (TwistBim.envActEntry data M X j l e.1) =
      TwistBim.envActEntry data N (twistBimGradedLin data f hgr hsmul m X) j l e.1
    have aux : ∀ w : (E B).A, f (TwistBim.envActEntry data M X j l w) =
        TwistBim.envActEntry data N (twistBimGradedLin data f hgr hsmul m X) j l w := fun w ↦ by
      induction w using induction_pt B with
      | h0 => simp [map_zero] | hadd _ _ h₁ h₂ => simp [map_add, h₁, h₂]
      | hpt _ _ P Q _ _ =>
        rw [TwistBim.envActEntry_pt, TwistBim.envActEntry_pt, map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [bimRMul, hsmul, bimLMul, twistBimGradedLin, LinearMap.coe_mk, AddHom.coe_mk]
    exact aux e.1

private def homDGMPrecompGraded {B : DifferentialGradedAlgebra.{0, 0} R}
    {N₁ N₂ P : DifferentialGradedModule.{0, 0, 0} B}
    (f : N₁.M →ₗ[R] N₂.M) (hgr : ∀ n x, x ∈ N₁.grading n → f x ∈ N₂.grading n)
    (hsmul : ∀ (e : B.A) (x : N₁.M), f (op e • x) = op e • f x) :
    (homDGM B N₂ P).M →ₗ[R] (homDGM B N₁ P).M :=
  DirectSum.toModule R ℤ (⨁ k, ↥(HomogeneousMap B N₁ P k)) fun m ↦
    (DirectSum.lof R ℤ (fun k ↦ ↥(HomogeneousMap B N₁ P k)) m).comp
      ({ toFun := fun g ↦ ⟨g.val.comp f, fun d x hx ↦ g.property.1 d _ (hgr d x hx),
          fun e x ↦ by simp only [LinearMap.comp_apply, hsmul, g.property.2]⟩
         map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
         map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl) } :
        ↥(HomogeneousMap B N₂ P m) →ₗ[R] ↥(HomogeneousMap B N₁ P m))

private lemma homDGMPrecompGraded_of {B : DifferentialGradedAlgebra.{0, 0} R}
    {N₁ N₂ P : DifferentialGradedModule.{0, 0, 0} B}
    (f : N₁.M →ₗ[R] N₂.M) (hgr : ∀ n x, x ∈ N₁.grading n → f x ∈ N₂.grading n)
    (hsmul : ∀ (e : B.A) (x : N₁.M), f (op e • x) = op e • f x) (m : ℤ) (g : HomogeneousMap B N₂ P m) :
    homDGMPrecompGraded f hgr hsmul (DirectSum.of (fun k ↦ ↥(HomogeneousMap B N₂ P k)) m g) =
      DirectSum.of (fun k ↦ ↥(HomogeneousMap B N₁ P k)) m
        ⟨g.val.comp f, fun d x hx ↦ g.property.1 d _ (hgr d x hx),
         fun e x ↦ by simp only [LinearMap.comp_apply, hsmul, g.property.2]⟩ := by
  dsimp only [homDGMPrecompGraded]
  rw [← DirectSum.lof_eq_of R (M := fun k ↦ ↥(HomogeneousMap B N₂ P k))]
  exact DirectSum.toModule_lof (M := fun k ↦ ↥(HomogeneousMap B N₂ P k)) R m g

private lemma homDGMPrecompGraded_grading {B : DifferentialGradedAlgebra.{0, 0} R}
    {N₁ N₂ P : DifferentialGradedModule.{0, 0, 0} B}
    (f : N₁.M →ₗ[R] N₂.M) (hgr : ∀ n x, x ∈ N₁.grading n → f x ∈ N₂.grading n)
    (hsmul : ∀ (e : B.A) (x : N₁.M), f (op e • x) = op e • f x) (m : ℤ) (z : (homDGM B N₂ P).M)
    (hz : z ∈ (homDGM B N₂ P).grading m) :
    homDGMPrecompGraded f hgr hsmul z ∈ (homDGM B N₁ P).grading m := by
  obtain ⟨g, rfl⟩ := hz
  exact ⟨_, by rw [DirectSum.lof_eq_of R, DirectSum.lof_eq_of R, homDGMPrecompGraded_of]⟩

private lemma dgmQuasiIso_of_gradedSplit {A : DifferentialGradedAlgebra.{0, 0} R}
    {M₁ M₂ M₃ N₁ N₂ N₃ : DifferentialGradedModule.{0, 0, 0} A}
    (iM : M₁ ⟶ M₂) (pM : M₂ ⟶ M₃) (iN : N₁ ⟶ N₂) (pN : N₂ ⟶ N₃)
    (rM : M₂.M →ₗ[R] M₁.M) (sM : M₃.M →ₗ[R] M₂.M)
    (hrM_g : ∀ n x, x ∈ M₂.grading n → rM x ∈ M₁.grading n)
    (hsM_g : ∀ n x, x ∈ M₃.grading n → sM x ∈ M₂.grading n)
    (hriM : ∀ x, rM (iM.toFun x) = x) (hpsM : ∀ z, pM.toFun (sM z) = z)
    (hpiM : ∀ x, pM.toFun (iM.toFun x) = 0) (htotM : ∀ y, iM.toFun (rM y) + sM (pM.toFun y) = y)
    (rN : N₂.M →ₗ[R] N₁.M) (sN : N₃.M →ₗ[R] N₂.M)
    (hrN_g : ∀ n x, x ∈ N₂.grading n → rN x ∈ N₁.grading n)
    (hsN_g : ∀ n x, x ∈ N₃.grading n → sN x ∈ N₂.grading n)
    (hriN : ∀ x, rN (iN.toFun x) = x) (hpsN : ∀ z, pN.toFun (sN z) = z)
    (hpiN : ∀ x, pN.toFun (iN.toFun x) = 0) (htotN : ∀ y, iN.toFun (rN y) + sN (pN.toFun y) = y)
    (f₁ : M₁ ⟶ N₁) (f₂ : M₂ ⟶ N₂) (f₃ : M₃ ⟶ N₃)
    (hsq1 : iM ≫ f₂ = f₁ ≫ iN) (hsq2 : pM ≫ f₃ = f₂ ≫ pN)
    (hf₁ : DGMQuasiIso f₁) (hf₃ : DGMQuasiIso f₃) : DGMQuasiIso f₂ :=
  dgmQuasiIso_of_shortExact iM pM iN pN
    (fun x y h ↦ by simpa [hriM] using congrArg rM h)
    (fun n z hz ↦ ⟨sM z, hsM_g n z hz, hpsM z⟩)
    (fun y ↦ ⟨fun hy ↦ ⟨rM y, by conv_rhs => rw [← htotM y, hy, map_zero, add_zero]⟩, by rintro ⟨x, rfl⟩; exact hpiM x⟩)
    (fun n x hx ↦ by simpa [hriM x] using hrM_g n _ hx)
    (fun x y h ↦ by simpa [hriN] using congrArg rN h)
    (fun n z hz ↦ ⟨sN z, hsN_g n z hz, hpsN z⟩)
    (fun y ↦ ⟨fun hy ↦ ⟨rN y, by conv_rhs => rw [← htotN y, hy, map_zero, add_zero]⟩, by rintro ⟨x, rfl⟩; exact hpiN x⟩)
    (fun n x hx ↦ by simpa [hriN x] using hrN_g n _ hx)
    f₁ f₂ f₃ hsq1 hsq2 hf₁ hf₃

private lemma evalDualToHom_comm {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (data : TwistCol.Data U α) (ψ₁ : A₁.Hom U) (ψ₂ : A₂.Hom U)
    (T₁ : TwistCol.Data (E A₁) ι₁) (T₂ : TwistCol.Data (E A₂) ι₂)
    {I : DifferentialGradedModule.{0, 0, 0} (E (TwistEnd.dga data))}
    (ι : regEnv (TwistEnd.dga data) ⟶ I)
    (fD : TwistCol.module (TwistCol.push (envMap ψ₁) (bimDualData A₁ T₁)) ⟶
          TwistCol.module (TwistCol.push (envMap ψ₂) (bimDualData A₂ T₂)))
    (fP : TwistCol.module (TwistCol.push (envMap ψ₂) T₂) ⟶
          TwistCol.module (TwistCol.push (envMap ψ₁) T₁))
    (hmat : ∀ (m d : ℤ)
      (G : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ₁) (bimDualData A₁ T₁))) m)
      (X : TwistBim data (TwistCol.module (TwistCol.push (envMap ψ₂) T₂)) d),
      evalDualMat data ψ₂ T₂ d m X (TwistBim.map fD G) =
        evalDualMat data ψ₁ T₁ d m (TwistBim.map fP X) G) :
    (restrictScalarsFunctor (baseHom (E (TwistEnd.dga data)))).map (twistBimDGMMap data fD) ≫
        (evalDualToHom data ψ₂ T₂ ≫ homDGMPostcomp ι) =
      (evalDualToHom data ψ₁ T₁ ≫ homDGMPostcomp ι) ≫
        homDGMPrecomp (P := I) (twistBimDGMMap data fP) :=
  DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | of m G =>
      change (homDGMPostcomp ι).toFun ((evalDualToHom data ψ₂ T₂).toFun ((twistBimDGMMap data fD).toFun (DirectSum.of _ m G))) =
        (homDGMPrecomp (P := I) (twistBimDGMMap data fP)).toFun
          ((homDGMPostcomp ι).toFun ((evalDualToHom data ψ₁ T₁).toFun (DirectSum.of _ m G)))
      rw [twistBimDGMMap_of, evalDualToHom_of, homDGMPostcomp_of, evalDualToHom_of, homDGMPostcomp_of, homDGMPrecomp_of]
      refine congrArg _ (Subtype.ext (DirectSum.linearMap_ext R fun d ↦ LinearMap.ext fun X ↦ ?_))
      change ι.toFun ((evalDualToHomDeg data ψ₂ T₂ m (TwistBim.map fD G)).val (DirectSum.lof R ℤ _ d X)) =
        ι.toFun ((evalDualToHomDeg data ψ₁ T₁ m G).val ((twistBimDGMMap data fP).toFun (DirectSum.lof R ℤ _ d X)))
      rw [DirectSum.lof_eq_of R (M := TwistBim data (TwistCol.module (TwistCol.push (envMap ψ₂) T₂))),
        twistBimDGMMap_of, evalDualToHomDeg_apply, evalDualToHomDeg_apply, hmat m d G X])

private lemma evalDualToHom_splitStep (data : TwistCol.Data U α) (ψ : A.Hom U)
    {I : DifferentialGradedModule.{0, 0, 0} (E (TwistEnd.dga data))}
    (ι : regEnv (TwistEnd.dga data) ⟶ I)
    {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀]
    (i₀ : ι₀) (T : TwistCol.Data (E A) ι₀) (T' : TwistCol.Data (E A) { i : ι₀ // i ≠ i₀ })
    (Ts : TwistCol.Data (E U) Unit)
    (hT'_deg : ∀ i : { i : ι₀ // i ≠ i₀ }, T'.deg i = T.deg i.1)
    (hT'_f : ∀ i : { i : ι₀ // i ≠ i₀ }, T'.f i = T.f i.1)
    (hT'_δ : ∀ i j : { i : ι₀ // i ≠ i₀ }, T'.δ i j = T.δ i.1 j.1)
    (hTs_deg : Ts.deg () = T.deg i₀)
    (hTs_f0 : Ts.f () = (envMap ψ).toAlgebraHom (T.f i₀))
    (hTs_δ : Ts.δ () () = 0)
    (hδ_max : ∀ j : ι₀, T.δ i₀ j = 0)
    (hQI_top : DGMQuasiIso (evalDualToHom data (DifferentialGradedAlgebra.idHom U) Ts ≫ homDGMPostcomp ι))
    (hQI_sub : DGMQuasiIso (evalDualToHom data ψ T' ≫ homDGMPostcomp ι)) :
    DGMQuasiIso (evalDualToHom data ψ T ≫ homDGMPostcomp ι) := by
  let ι' := { i : ι₀ // i ≠ i₀ }
  let B := TwistEnd.dga data
  let idU := DifferentialGradedAlgebra.idHom U
  let TU' := TwistCol.push (envMap ψ) T'
  let TU := TwistCol.push (envMap ψ) T
  let TsU := TwistCol.push (envMap idU) Ts
  let TU'd := TwistCol.push (envMap ψ) (bimDualData A T')
  let TUd := TwistCol.push (envMap ψ) (bimDualData A T)
  let TsUd := TwistCol.push (envMap idU) (bimDualData U Ts)
  have henv_id : ∀ x : (E U).A, (envMap idU).toAlgebraHom x = x := fun x ↦ by
    induction x using induction_pt U with
    | h0 => exact map_zero _ | hadd _ _ h₁ h₂ => rw [map_add, h₁, h₂]
    | hpt _ _ _ _ _ _ => rw [dlp_envMap_pt]; rfl
  have hTs_f : TsU.f () = TU.f i₀ := by
    change (envMap idU).toAlgebraHom (Ts.f ()) = (envMap ψ).toAlgebraHom (T.f i₀)
    rw [hTs_f0, henv_id]
  have hTsd_f : TsUd.f () = TUd.f i₀ := by
    change (envMap idU).toAlgebraHom ((bimDualData U Ts).f ()) = (envMap ψ).toAlgebraHom ((bimDualData A T).f i₀)
    rw [ed_bimDual_f, ed_bimDual_f, ed_envMap_envSwapLin, ed_envMap_envSwapLin, hTs_f0, henv_id]
  have hδU_max : ∀ j : ι₀, TU.δ i₀ j = 0 := fun j ↦ by
    change (envMap ψ).toAlgebraHom (T.δ i₀ j) = 0; rw [hδ_max j, map_zero]
  have hδUd_max : ∀ j : ι₀, TUd.δ j i₀ = 0 := fun j ↦ by
    change (envMap ψ).toAlgebraHom ((bimDualData A T).δ j i₀) = 0
    rw [ed_bimDual_δ, hδ_max j, map_zero, smul_zero, neg_zero, map_zero]
  have hTU'_d_eq : ∀ (i j : ι'), TU'.δ i j = TU.δ i.1 j.1 := fun i j ↦
    congrArg (envMap ψ).toAlgebraHom (hT'_δ i j)
  have hTU'd_d_eq : ∀ (i j : ι'), TU'd.δ i j = TUd.δ i.1 j.1 := fun i j ↦ by
    change (envMap ψ).toAlgebraHom ((bimDualData A T').δ i j) = (envMap ψ).toAlgebraHom ((bimDualData A T).δ i.1 j.1)
    rw [ed_bimDual_δ, ed_bimDual_δ, hT'_deg i, hT'_deg j, hT'_δ j i]
  have hTU'_f_eq : ∀ (i : ι'), TU'.f i = TU.f i.1 := fun i ↦ congrArg (envMap ψ).toAlgebraHom (hT'_f i)
  have hTU'd_f_eq : ∀ (i : ι'), TU'd.f i = TUd.f i.1 := fun i ↦ by
    change (envMap ψ).toAlgebraHom ((bimDualData A T').f i) = (envMap ψ).toAlgebraHom ((bimDualData A T).f i.1)
    rw [ed_bimDual_f, ed_bimDual_f, hT'_f i]
  let iP : TwistCol.module TU' ⟶ TwistCol.module TU :=
    { toFun :=
        { toFun := fun x ↦ ⟨fun j ↦ if hj : j = i₀ then 0 else x.1 ⟨j, hj⟩, fun j ↦ by
            by_cases hj : j = i₀
            · simp [hj, mul_zero]
            · simp only [hj, dite_false]; exact (hTU'_f_eq ⟨j, hj⟩) ▸ x.2 ⟨j, hj⟩⟩
          map_add' := fun a b ↦ Subtype.ext (funext fun j ↦ by
            change (if hj : j = i₀ then (0 : (E U).A) else a.1 ⟨j, hj⟩ + b.1 ⟨j, hj⟩) =
              (if hj : j = i₀ then 0 else a.1 ⟨j, hj⟩) + (if hj : j = i₀ then 0 else b.1 ⟨j, hj⟩)
            by_cases hj : j = i₀ <;> simp [hj])
          map_smul' := fun c a ↦ Subtype.ext (funext fun j ↦ by
            change (if hj : j = i₀ then (0 : (E U).A) else c • a.1 ⟨j, hj⟩) =
              c • (if hj : j = i₀ then 0 else a.1 ⟨j, hj⟩)
            by_cases hj : j = i₀ <;> simp [hj]) }
      map_smul := fun x e ↦ Subtype.ext (funext fun j ↦ by
        change (if hj : j = i₀ then (0 : (E U).A) else _ * e) = (if hj : j = i₀ then 0 else _) * e
        by_cases hj : j = i₀ <;> simp [hj, zero_mul])
      map_grading := fun m x hx j ↦ by
        change (if hj : j = i₀ then 0 else x.1 ⟨j, hj⟩) ∈ (E U).grading (m - T.deg j)
        by_cases hj : j = i₀
        · simp [hj, Submodule.zero_mem]
        · simp only [hj, dite_false]; rw [← hT'_deg ⟨j, hj⟩]; exact hx ⟨j, hj⟩
      map_d := LinearMap.ext fun x ↦ TwistCol.ent_ext TU (funext fun j ↦ by
        change (if hj : j = i₀ then 0 else TwistCol.ent TU' ((TwistCol.module TU').d x) ⟨j, hj⟩) =
          TwistCol.ent TU ((TwistCol.module TU).d _) j
        rw [TwistCol.ent_d]
        by_cases hj : j = i₀
        · subst hj; simp only [dite_true]
          rw [Finset.sum_eq_zero (fun r _ ↦ by change TU.δ j r * _ = 0; rw [hδU_max r, zero_mul]), zero_add]
          change 0 = TwistCol.sgn TU j • (E U).d (if hj' : j = j then 0 else _); simp [map_zero, smul_zero]
        · simp only [hj, dite_false, TwistCol.ent_d]; congr 1
          · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
            have h0 : TU.δ j i₀ * (if hj' : i₀ = i₀ then (0 : (E U).A) else x.1 ⟨i₀, hj'⟩) = 0 := by simp [mul_zero]
            change _ = TU.δ j i₀ * (if hj' : i₀ = i₀ then (0 : (E U).A) else x.1 ⟨i₀, hj'⟩) + _
            rw [h0, zero_add]
            exact Finset.sum_nbij (fun r ↦ r.1) (fun r _ ↦ Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h) (fun r hr ↦ ⟨⟨r, (Finset.mem_erase.mp hr).1⟩, Finset.mem_univ _, rfl⟩)
              (fun r _ ↦ by
                change TU'.δ ⟨j, hj⟩ r * x.1 r = TU.δ j r.1 * (if hj' : r.1 = i₀ then 0 else x.1 ⟨r.1, hj'⟩)
                rw [hTU'_d_eq, dif_neg r.2])
          · simp only [TwistCol.sgn]
            change ((T'.deg ⟨j, hj⟩).negOnePow : ℤ) • (E U).d (x.1 ⟨j, hj⟩) =
              ((T.deg j).negOnePow : ℤ) • (E U).d (if hj' : j = i₀ then 0 else x.1 ⟨j, hj'⟩)
            rw [hT'_deg, dif_neg hj]) }
  let pP : TwistCol.module TU ⟶ TwistCol.module TsU :=
    { toFun := ⟨⟨fun x ↦ ⟨fun _ ↦ x.1 i₀, fun () ↦ by rw [hTs_f]; exact x.2 i₀⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      map_smul := fun _ _ ↦ rfl
      map_grading := fun m x hx () ↦ by change x.1 i₀ ∈ (E U).grading (m - Ts.deg ()); rw [hTs_deg]; exact hx i₀
      map_d := LinearMap.ext fun x ↦ TwistCol.ent_ext TsU (funext fun () ↦ by
        change TwistCol.ent TU ((TwistCol.module TU).d x) i₀ = TwistCol.ent TsU ((TwistCol.module TsU).d _) ()
        rw [TwistCol.ent_d, TwistCol.ent_d]
        have h0 : TsU.δ () () = 0 := by change (envMap idU).toAlgebraHom (Ts.δ () ()) = 0; rw [hTs_δ, map_zero]
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, h0, zero_mul, zero_add]
        rw [Finset.sum_eq_zero fun r _ ↦ by rw [hδU_max r, zero_mul], zero_add]
        simp only [TwistCol.sgn]; change ((T.deg i₀).negOnePow : ℤ) • (E U).d (x.1 i₀) = ((Ts.deg ()).negOnePow : ℤ) • (E U).d (x.1 i₀); rw [hTs_deg]) }
  let sP_map : (TwistCol.module TsU).M →ₗ[R] (TwistCol.module TU).M :=
    { toFun := fun z ↦ ⟨fun j ↦ if j = i₀ then z.1 () else 0, fun j ↦ by
        by_cases hj : j = i₀
        · subst hj; simp only [ite_true, ← hTs_f]; exact z.2 ()
        · simp [hj, mul_zero]⟩
      map_add' := fun a b ↦ Subtype.ext (funext fun j ↦ by
        change (if j = i₀ then (a.1 () + b.1 ()) else 0) = (if j = i₀ then a.1 () else 0) + (if j = i₀ then b.1 () else 0)
        by_cases hj : j = i₀ <;> simp [hj])
      map_smul' := fun c a ↦ Subtype.ext (funext fun j ↦ by
        change (if j = i₀ then c • a.1 () else 0) = c • (if j = i₀ then a.1 () else 0)
        by_cases hj : j = i₀ <;> simp [hj]) }
  let rP_map : (TwistCol.module TU).M →ₗ[R] (TwistCol.module TU').M :=
    { toFun := fun x ↦ ⟨fun j ↦ x.1 j.1, fun j ↦ by rw [hTU'_f_eq]; exact x.2 j.1⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsP_g : ∀ m z, z ∈ (TwistCol.module TsU).grading m → sP_map z ∈ (TwistCol.module TU).grading m := fun m z hz j ↦ by
    change (if j = i₀ then z.1 () else 0) ∈ (E U).grading (m - T.deg j)
    by_cases hj : j = i₀
    · subst hj; simp only [ite_true, ← hTs_deg]; exact hz ()
    · simp [hj, Submodule.zero_mem]
  have hsP_s : ∀ z e, sP_map (op e • z) = op e • sP_map z := fun z e ↦ Subtype.ext (funext fun j ↦ by
    change (if j = i₀ then z.1 () * e else 0) = (if j = i₀ then z.1 () else 0) * e
    by_cases hj : j = i₀ <;> simp [hj, zero_mul])
  have hrP_g : ∀ m x, x ∈ (TwistCol.module TU).grading m → rP_map x ∈ (TwistCol.module TU').grading m := fun m x hx j ↦ by
    change x.1 j.1 ∈ (E U).grading (m - T'.deg j); rw [hT'_deg]; exact hx j.1
  let sP := twistBimGradedMap data sP_map hsP_g hsP_s
  let rP := twistBimGradedMap data rP_map hrP_g (fun _ _ ↦ rfl)
  let iD : TwistCol.module TsUd ⟶ TwistCol.module TUd :=
    { toFun :=
        { toFun := fun z ↦ ⟨fun j ↦ if j = i₀ then z.1 () else 0, fun j ↦ by
            by_cases hj : j = i₀
            · subst hj; simp only [ite_true, ← hTsd_f]; exact z.2 ()
            · simp [hj, mul_zero]⟩
          map_add' := fun a b ↦ Subtype.ext (funext fun j ↦ by
            change (if j = i₀ then (a.1 () + b.1 ()) else 0) = (if j = i₀ then a.1 () else 0) + (if j = i₀ then b.1 () else 0)
            by_cases hj : j = i₀ <;> simp [hj])
          map_smul' := fun c a ↦ Subtype.ext (funext fun j ↦ by
            change (if j = i₀ then c • a.1 () else 0) = c • (if j = i₀ then a.1 () else 0)
            by_cases hj : j = i₀ <;> simp [hj]) }
      map_smul := fun z e ↦ Subtype.ext (funext fun j ↦ by
        change (if j = i₀ then z.1 () * e else 0) = (if j = i₀ then z.1 () else 0) * e
        by_cases hj : j = i₀ <;> simp [hj, zero_mul])
      map_grading := fun m z hz j ↦ by
        change (if j = i₀ then z.1 () else 0) ∈ (E U).grading (m - -T.deg j)
        by_cases hj : j = i₀
        · subst hj; simp only [ite_true, ← hTs_deg]; exact hz ()
        · simp [hj, Submodule.zero_mem]
      map_d := LinearMap.ext fun z ↦ TwistCol.ent_ext TUd (funext fun j ↦ by
        change (if j = i₀ then TwistCol.ent TsUd ((TwistCol.module TsUd).d z) () else 0) =
          TwistCol.ent TUd ((TwistCol.module TUd).d _) j
        rw [TwistCol.ent_d]
        have hsum : ∑ r : ι₀, TUd.δ j r * (if r = i₀ then z.1 () else 0) = 0 := by
          rw [Finset.sum_eq_single i₀ (fun r _ hr ↦ by simp [hr, mul_zero]) (by simp), if_pos rfl, hδUd_max j, zero_mul]
        by_cases hj : j = i₀
        · subst hj; simp only [ite_true, TwistCol.ent_d]
          have h0 : TsUd.δ () () = 0 := by
            change (envMap idU).toAlgebraHom ((bimDualData U Ts).δ () ()) = 0
            rw [ed_bimDual_δ, hTs_δ, map_zero, smul_zero, neg_zero, map_zero]
          change (∑ r : Unit, TsUd.δ () r * z.1 r) + TwistCol.sgn TsUd () • (E U).d (z.1 ()) =
            (∑ r : ι₀, TUd.δ j r * (if r = j then z.1 () else 0)) + TwistCol.sgn TUd j • (E U).d (if j = j then z.1 () else 0)
          rw [hsum, zero_add, if_pos rfl]
          simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, h0, zero_mul, zero_add, TwistCol.sgn]
          change ((-Ts.deg ()).negOnePow : ℤ) • (E U).d (z.1 ()) = ((-T.deg j).negOnePow : ℤ) • (E U).d (z.1 ()); rw [hTs_deg]
        · simp only [hj, ite_false]
          change 0 = (∑ r : ι₀, TUd.δ j r * (if r = i₀ then z.1 () else 0)) +
            TwistCol.sgn TUd j • (E U).d (if j = i₀ then z.1 () else 0)
          rw [hsum, zero_add, if_neg hj, map_zero, smul_zero]) }
  let pD : TwistCol.module TUd ⟶ TwistCol.module TU'd :=
    { toFun := ⟨⟨fun y ↦ ⟨fun j ↦ y.1 j.1, fun j ↦ by rw [hTU'd_f_eq]; exact y.2 j.1⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      map_smul := fun _ _ ↦ rfl
      map_grading := fun m y hy j ↦ by change y.1 j.1 ∈ (E U).grading (m - -T'.deg j); rw [hT'_deg]; exact hy j.1
      map_d := LinearMap.ext fun y ↦ TwistCol.ent_ext TU'd (funext fun j ↦ by
        change TwistCol.ent TUd ((TwistCol.module TUd).d y) j.1 = TwistCol.ent TU'd ((TwistCol.module TU'd).d _) j
        rw [TwistCol.ent_d, TwistCol.ent_d]; congr 1
        · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hδUd_max j.1, zero_mul, zero_add]
          exact (Finset.sum_nbij (fun r : ι' ↦ r.1) (fun r _ ↦ Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun r hr ↦ ⟨⟨r, (Finset.mem_erase.mp hr).1⟩, Finset.mem_univ _, rfl⟩)
            (fun r _ ↦ by rw [hTU'd_d_eq]; rfl)).symm
        · simp only [TwistCol.sgn]; change ((-T.deg j.1).negOnePow : ℤ) • (E U).d (y.1 j.1) = ((-T'.deg j).negOnePow : ℤ) • (E U).d (y.1 j.1); rw [hT'_deg]) }
  let rD_map : (TwistCol.module TUd).M →ₗ[R] (TwistCol.module TsUd).M :=
    { toFun := fun y ↦ ⟨fun _ ↦ y.1 i₀, fun () ↦ by rw [hTsd_f]; exact y.2 i₀⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let sD_map : (TwistCol.module TU'd).M →ₗ[R] (TwistCol.module TUd).M :=
    { toFun := fun y ↦ ⟨fun j ↦ if hj : j = i₀ then 0 else y.1 ⟨j, hj⟩, fun j ↦ by
        by_cases hj : j = i₀
        · simp [hj, mul_zero]
        · simp only [hj, dite_false]; exact (hTU'd_f_eq ⟨j, hj⟩) ▸ y.2 ⟨j, hj⟩⟩
      map_add' := fun a b ↦ Subtype.ext (funext fun j ↦ by
        change (if hj : j = i₀ then (0 : (E U).A) else a.1 ⟨j, hj⟩ + b.1 ⟨j, hj⟩) =
          (if hj : j = i₀ then 0 else a.1 ⟨j, hj⟩) + (if hj : j = i₀ then 0 else b.1 ⟨j, hj⟩)
        by_cases hj : j = i₀ <;> simp [hj])
      map_smul' := fun c a ↦ Subtype.ext (funext fun j ↦ by
        change (if hj : j = i₀ then (0 : (E U).A) else c • a.1 ⟨j, hj⟩) =
          c • (if hj : j = i₀ then 0 else a.1 ⟨j, hj⟩)
        by_cases hj : j = i₀ <;> simp [hj]) }
  have hrD_g : ∀ m y, y ∈ (TwistCol.module TUd).grading m → rD_map y ∈ (TwistCol.module TsUd).grading m := fun m y hy () ↦ by
    change y.1 i₀ ∈ (E U).grading (m - -Ts.deg ()); rw [hTs_deg]; exact hy i₀
  have hsD_g : ∀ m y, y ∈ (TwistCol.module TU'd).grading m → sD_map y ∈ (TwistCol.module TUd).grading m := fun m y hy j ↦ by
    change (if hj : j = i₀ then 0 else y.1 ⟨j, hj⟩) ∈ (E U).grading (m - -T.deg j)
    by_cases hj : j = i₀
    · simp [hj, Submodule.zero_mem]
    · simp only [hj, dite_false, ← hT'_deg ⟨j, hj⟩]; exact hy ⟨j, hj⟩
  have hsD_s : ∀ y e, sD_map (op e • y) = op e • sD_map y := fun y e ↦ Subtype.ext (funext fun j ↦ by
    change (if hj : j = i₀ then (0 : (E U).A) else _ * e) = (if hj : j = i₀ then 0 else _) * e
    by_cases hj : j = i₀ <;> simp [hj, zero_mul])
  let rD := twistBimGradedMap data rD_map hrD_g (fun _ _ ↦ rfl)
  let sD := twistBimGradedMap data sD_map hsD_g hsD_s
  let rN := homDGMPrecompGraded (P := I) sP (twistBimGradedMap_grading data sP_map hsP_g hsP_s) (twistBimGradedMap_smul data sP_map hsP_g hsP_s)
  let sN := homDGMPrecompGraded (P := I) rP (twistBimGradedMap_grading data rP_map hrP_g _) (twistBimGradedMap_smul data rP_map hrP_g _)
  have hps : ∀ z, (twistBimDGMMap data pP).toFun (sP z) = z := fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | of m Z => rw [twistBimGradedMap_of, twistBimDGMMap_of]; exact congrArg _ (TwistBim.ext fun a b ↦ Subtype.ext (funext fun () ↦ if_pos rfl))
  have hrP_iP : ∀ x, rP ((twistBimDGMMap data iP).toFun x) = x := fun x ↦ by
    induction x using DirectSum.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | of m X => rw [twistBimDGMMap_of, twistBimGradedMap_of]; exact congrArg _ (TwistBim.ext fun a b ↦ Subtype.ext (funext fun j ↦ dif_neg j.2))
  have hpP_iP : ∀ x, (twistBimDGMMap data pP).toFun ((twistBimDGMMap data iP).toFun x) = 0 := fun x ↦ by
    induction x using DirectSum.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | of m X =>
      rw [twistBimDGMMap_of, twistBimDGMMap_of]
      exact (congrArg _ (TwistBim.ext fun a b ↦ Subtype.ext (funext fun () ↦ dif_pos rfl))).trans (map_zero _)
  have hdecP : ∀ x, sP ((twistBimDGMMap data pP).toFun x) + (twistBimDGMMap data iP).toFun (rP x) = x := fun x ↦ by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add]; rw [add_add_add_comm, hu, hv]
    | of m X =>
      rw [twistBimDGMMap_of, twistBimGradedMap_of, twistBimGradedMap_of, twistBimDGMMap_of, ← map_add (DirectSum.of _ m)]
      refine congrArg _ (TwistBim.ext fun a b ↦ Subtype.ext (funext fun j ↦ ?_))
      change (if j = i₀ then (X.val a b).1 i₀ else 0) + (if j = i₀ then 0 else (X.val a b).1 j) = (X.val a b).1 j
      by_cases hj : j = i₀ <;> simp [hj]
  refine dgmQuasiIso_of_gradedSplit
    ((restrictScalarsFunctor (baseHom (E B))).map (twistBimDGMMap data iD))
    ((restrictScalarsFunctor (baseHom (E B))).map (twistBimDGMMap data pD))
    (homDGMPrecomp (P := I) (twistBimDGMMap data pP))
    (homDGMPrecomp (P := I) (twistBimDGMMap data iP))
    rD sD (twistBimGradedMap_grading data rD_map hrD_g _) (twistBimGradedMap_grading data sD_map hsD_g hsD_s)
    (fun x ↦ by induction x using DirectSum.induction_on with
      | zero => exact (congrArg rD (twistBimDGMMap data iD).toFun.map_zero).trans rD.map_zero
      | add u v h₁ h₂ => exact (congrArg rD ((twistBimDGMMap data iD).toFun.map_add u v)).trans ((rD.map_add _ _).trans (congrArg₂ (· + ·) h₁ h₂))
      | of m G =>
        change rD ((twistBimDGMMap data iD).toFun (DirectSum.of _ m G)) = _
        rw [twistBimDGMMap_of, twistBimGradedMap_of]; exact congrArg _ (TwistBim.ext fun _ _ ↦ Subtype.ext (funext fun () ↦ if_pos rfl)))
    (fun z ↦ by induction z using DirectSum.induction_on with
      | zero => exact (congrArg (twistBimDGMMap data pD).toFun sD.map_zero).trans (twistBimDGMMap data pD).toFun.map_zero
      | add u v h₁ h₂ => exact (congrArg (twistBimDGMMap data pD).toFun (sD.map_add u v)).trans (((twistBimDGMMap data pD).toFun.map_add _ _).trans (congrArg₂ (· + ·) h₁ h₂))
      | of m G =>
        change (twistBimDGMMap data pD).toFun (sD (DirectSum.of _ m G)) = _
        rw [twistBimGradedMap_of, twistBimDGMMap_of]; exact congrArg _ (TwistBim.ext fun _ _ ↦ Subtype.ext (funext fun j ↦ dif_neg j.2)))
    (fun x ↦ by induction x using DirectSum.induction_on with
      | zero => exact (congrArg (twistBimDGMMap data pD).toFun (twistBimDGMMap data iD).toFun.map_zero).trans (twistBimDGMMap data pD).toFun.map_zero
      | add u v h₁ h₂ => exact (congrArg (twistBimDGMMap data pD).toFun ((twistBimDGMMap data iD).toFun.map_add u v)).trans (((twistBimDGMMap data pD).toFun.map_add _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans (add_zero 0)))
      | of m G =>
        change (twistBimDGMMap data pD).toFun ((twistBimDGMMap data iD).toFun (DirectSum.of _ m G)) = 0
        rw [twistBimDGMMap_of, twistBimDGMMap_of]
        exact (congrArg _ (TwistBim.ext fun _ _ ↦ Subtype.ext (funext fun j ↦ if_neg j.2))).trans (map_zero _))
    (fun y ↦ by induction y using DirectSum.induction_on with
      | zero =>
        change (twistBimDGMMap data iD).toFun (rD 0) + sD ((twistBimDGMMap data pD).toFun 0) = 0
        simp [map_zero]
      | add u v hu hv =>
        change (twistBimDGMMap data iD).toFun (rD (u + v)) + sD ((twistBimDGMMap data pD).toFun (u + v)) = u + v
        simp only [map_add]; rw [add_add_add_comm]; exact congrArg₂ (· + ·) hu hv
      | of m G =>
        change (twistBimDGMMap data iD).toFun (rD (DirectSum.of _ m G)) + sD ((twistBimDGMMap data pD).toFun (DirectSum.of _ m G)) = _
        rw [twistBimGradedMap_of, twistBimDGMMap_of, twistBimDGMMap_of, twistBimGradedMap_of, ← map_add (DirectSum.of _ m)]
        refine congrArg _ (TwistBim.ext fun c d ↦ Subtype.ext (funext fun j ↦ ?_))
        change (if j = i₀ then (G.val c d).1 i₀ else 0) + (if j = i₀ then 0 else (G.val c d).1 j) = (G.val c d).1 j
        by_cases hj : j = i₀ <;> simp [hj])
    rN sN (homDGMPrecompGraded_grading _ _ _) (homDGMPrecompGraded_grading _ _ _)
    (fun x ↦ by induction x using DirectSum.induction_on with
      | zero => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
      | of m g =>
        rw [homDGMPrecomp_of, homDGMPrecompGraded_of]
        exact congrArg _ (Subtype.ext (LinearMap.ext fun z ↦ congrArg g.val (hps z))))
    (fun z ↦ by induction z using DirectSum.induction_on with
      | zero => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
      | of m g =>
        rw [homDGMPrecompGraded_of, homDGMPrecomp_of]
        exact congrArg _ (Subtype.ext (LinearMap.ext fun x ↦ congrArg g.val (hrP_iP x))))
    (fun x ↦ by induction x using DirectSum.induction_on with
      | zero => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
      | of m g =>
        rw [homDGMPrecomp_of, homDGMPrecomp_of]
        exact (congrArg _ (Subtype.ext (LinearMap.ext fun z ↦ by
          change g.val ((twistBimDGMMap data pP).toFun ((twistBimDGMMap data iP).toFun z)) = 0
          rw [hpP_iP, map_zero]))).trans (map_zero _))
    (fun y ↦ by induction y using DirectSum.induction_on with
      | zero => simp | add u v hu hv => simp only [map_add]; rw [add_add_add_comm, hu, hv]
      | of m g =>
        rw [homDGMPrecompGraded_of, homDGMPrecomp_of, homDGMPrecomp_of, homDGMPrecompGraded_of, ← map_add (DirectSum.of _ m)]
        exact congrArg _ (Subtype.ext (LinearMap.ext fun z ↦ by
          change g.val (sP _) + g.val ((twistBimDGMMap data iP).toFun (rP z)) = g.val z
          rw [← map_add, hdecP])))
    (evalDualToHom data idU Ts ≫ homDGMPostcomp ι)
    (evalDualToHom data ψ T ≫ homDGMPostcomp ι)
    (evalDualToHom data ψ T' ≫ homDGMPostcomp ι)
    (evalDualToHom_comm data idU ψ Ts T ι iD pP fun m d G X ↦ by
      unfold evalDualMat
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d' _ ↦ ?_
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by
        change evalDualPairE data d (T.deg i) a b c d' ((X.val a b).1 i) (if i = i₀ then (G.val c d').1 () else 0) = 0
        rw [if_neg hi, map_zero]) (by simp), Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
      change evalDualPairE data d (T.deg i₀) a b c d' ((X.val a b).1 i₀) (if i₀ = i₀ then (G.val c d').1 () else 0) =
        evalDualPairE data d (Ts.deg ()) a b c d' ((X.val a b).1 i₀) ((G.val c d').1 ())
      rw [if_pos rfl, hTs_deg])
    (evalDualToHom_comm data ψ ψ T T' ι pD iP fun m d G X ↦ by
      unfold evalDualMat
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d' _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have h0 : evalDualPairE data d (T.deg i₀) a b c d' 0 ((G.val c d').1 i₀) = 0 := by
        rw [map_zero, LinearMap.zero_apply]
      change _ = evalDualPairE data d (T.deg i₀) a b c d' (if h : i₀ = i₀ then 0 else (X.val a b).1 ⟨i₀, h⟩) ((G.val c d').1 i₀) + _
      rw [dif_pos rfl, h0, zero_add]
      exact Finset.sum_nbij (fun i : ι' ↦ i.1) (fun i _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ ↦ by
          change evalDualPairE data d (T'.deg i) a b c d' ((X.val a b).1 i) ((G.val c d').1 i.1) =
            evalDualPairE data d (T.deg i.1) a b c d' (if h : i.1 = i₀ then 0 else (X.val a b).1 ⟨i.1, h⟩) ((G.val c d').1 i.1)
          rw [hT'_deg i, dif_neg i.2]))
    hQI_top hQI_sub

/-- **Single-unit reduction (evaluation map):** for any strictly weighted finite
`T : TwistCol.Data (E A) ι` with pure-tensor degree-0 vertex idempotents `T.f i = pt A (vL i) (vR i)`,
if `singleEvalToHom data ≫ homDGMPostcomp ι` is a quasi-isomorphism, then so is
`evalDualToHom data ψ T ≫ homDGMPostcomp ι`. -/
theorem evalDualToHom_quasiIso_of_single (data : TwistCol.Data U α) (ψ : A.Hom U)
    {I : DifferentialGradedModule.{0, 0, 0} (E (TwistEnd.dga data))}
    (ι : regEnv (TwistEnd.dga data) ⟶ I)
    (hsingle : DGMQuasiIso (singleEvalToHom data ≫ homDGMPostcomp ι)) :
    ∀ {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] (T : TwistCol.Data (E A) ι₀)
      (vL vR : ι₀ → A.A) (hvL : ∀ i, vL i ∈ A.grading 0) (hvR : ∀ i, vR i ∈ A.grading 0)
      (hf : ∀ i, T.f i = pt A (vL i) (vR i))
      (w : ι₀ → ℕ) (hw : ∀ i j, T.δ i j ≠ 0 → w i < w j),
      DGMQuasiIso (evalDualToHom data ψ T ≫ homDGMPostcomp ι) := by
  intro ι₀ _ _ T vL vR hvL hvR hf w hw
  induction hn : Fintype.card ι₀ generalizing ι₀ with
  | zero =>
    haveI : IsEmpty ι₀ := Fintype.card_eq_zero_iff.mp hn
    have h0P : ∀ x : (twistBimDGM data (TwistCol.module (TwistCol.push (envMap ψ) T))).M, x = 0 := fun x ↦ by
      induction x using DirectSum.induction_on with
      | zero => rfl | add _ _ h₁ h₂ => simp [h₁, h₂]
      | of m X => rw [show X = 0 from TwistBim.ext fun _ _ ↦ TwistCol.ent_ext _ (funext isEmptyElim), map_zero]
    have h0D : ∀ x : (twistBimDGM data (TwistCol.module (TwistCol.push (envMap ψ) (bimDualData A T)))).M, x = 0 := fun x ↦ by
      induction x using DirectSum.induction_on with
      | zero => rfl | add _ _ h₁ h₂ => simp [h₁, h₂]
      | of m G => rw [show G = 0 from TwistBim.ext fun _ _ ↦ TwistCol.ent_ext _ (funext isEmptyElim), map_zero]
    refine ⟨fun m y hy _ ↦ ⟨0, 0, Submodule.zero_mem _, map_zero _, Submodule.zero_mem _, by
      obtain ⟨g, rfl⟩ := hy
      rw [show g = 0 from Subtype.ext (LinearMap.ext fun x ↦ by rw [h0P x, map_zero]; rfl)]; simp⟩,
      fun m x _ _ _ ↦ ⟨0, Submodule.zero_mem _, by rw [h0D x, map_zero]⟩⟩
  | succ k ih =>
    haveI : Nonempty ι₀ := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
    have hδ_max : ∀ j : ι₀, T.δ i₀ j = 0 := fun j ↦ by
      by_contra h; exact absurd (hw i₀ j h) (not_lt.mpr (hi₀_max j (Finset.mem_univ j)))
    let ι' := { i : ι₀ // i ≠ i₀ }
    let T' : TwistCol.Data (E A) ι' :=
      { deg := fun i ↦ T.deg i.1, f := fun i ↦ T.f i.1, f_mem := fun i ↦ T.f_mem i.1
        f_idem := fun i ↦ T.f_idem i.1, f_d := fun i ↦ T.f_d i.1
        δ := fun i j ↦ T.δ i.1 j.1, δ_mem := fun i j ↦ T.δ_mem i.1 j.1
        δ_left := fun i j ↦ T.δ_left i.1 j.1, δ_right := fun i j ↦ T.δ_right i.1 j.1
        mc := fun q s ↦ by
          have hsum : (∑ r : ι', T.δ q.1 r.1 * T.δ r.1 s.1) = ∑ r : ι₀, T.δ q.1 r * T.δ r s.1 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hδ_max s.1, mul_zero, zero_add]
            exact Finset.sum_nbij (fun r ↦ r.1) (fun r _ ↦ Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h) (fun r hr ↦ ⟨⟨r, (Finset.mem_erase.mp hr).1⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [hsum]; exact T.mc q.1 s.1 }
    have hvL0 : ψ.toAlgebraHom (vL i₀) ∈ U.grading 0 := ψ.map_grading 0 _ (hvL i₀)
    have hvR0 : ψ.toAlgebraHom (vR i₀) ∈ U.grading 0 := ψ.map_grading 0 _ (hvR i₀)
    have hfi0_eq : (envMap ψ).toAlgebraHom (T.f i₀) = pt U (ψ.toAlgebraHom (vL i₀)) (ψ.toAlgebraHom (vR i₀)) := by
      rw [hf i₀, dlp_envMap_pt]
    have hfi0_id : pt U (ψ.toAlgebraHom (vL i₀)) (ψ.toAlgebraHom (vR i₀)) *
        pt U (ψ.toAlgebraHom (vL i₀)) (ψ.toAlgebraHom (vR i₀)) =
        pt U (ψ.toAlgebraHom (vL i₀)) (ψ.toAlgebraHom (vR i₀)) := by
      rw [← hfi0_eq, ← map_mul, T.f_idem i₀]
    have hfi0_d : (E U).d (pt U (ψ.toAlgebraHom (vL i₀)) (ψ.toAlgebraHom (vR i₀))) = 0 := by
      rw [← hfi0_eq, ← (envMap ψ).map_d, T.f_d i₀, map_zero]
    let Ts := singleCornerData U (T.deg i₀) _ (by simpa using pt_mem U hvL0 hvR0) hfi0_id hfi0_d
    exact evalDualToHom_splitStep data ψ ι i₀ T T' Ts (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      rfl hfi0_eq.symm rfl hδ_max
      (evalDualToHom_singleCorner_quasiIso data ι hsingle (T.deg i₀) _ _ hvL0 hvR0 hfi0_id hfi0_d)
      (ih T' (fun i ↦ vL i.1) (fun i ↦ vR i.1) (fun i ↦ hvL i.1) (fun i ↦ hvR i.1)
        (fun i ↦ hf i.1) (fun i ↦ w i.1) (fun i j h ↦ hw i.1 j.1 h) (by
          have h1 : Fintype.card ι' = Fintype.card ι₀ - Fintype.card { j : ι₀ // j = i₀ } :=
            Fintype.card_subtype_compl (fun j : ι₀ ↦ j = i₀)
          have h2 : Fintype.card { j : ι₀ // j = i₀ } = 1 := Fintype.card_unique; omega))

/-- **Main reduction of `EvalDualHom`:** `EvalDualQI L hf` holds whenever `twistColLiftMap L hf` is
a quasi-isomorphism, `T` is strictly weighted, and `singleEvalToHom data ≫ homDGMPostcomp ι` is a
quasi-isomorphism for some K-injective replacement `ι : regEnv (TwistEnd.dga data) ⟶ I`. -/
theorem evalDualQI_of_single {data : TwistCol.Data U α} {ρ : A.Hom (TwistEnd.dga data)}
    {ψ : A.Hom U} {T : TwistCol.Data (E A) ι} {vL vR : ι → A.A}
    {hvL : ∀ i, vL i ∈ A.grading 0} {hvR : ∀ i, vR i ∈ A.grading 0}
    (L : P1TwistLift data ρ (TwistCol.module (TwistCol.push (envMap ψ) T)) T vL vR hvL hvR)
    (hf : ∀ i, T.f i = pt A (vL i) (vR i))
    (w : ι → ℕ) (hw : ∀ i j, T.δ i j ≠ 0 → w i < w j)
    (hκQI : DGMQuasiIso (twistColLiftMap L hf))
    {I : DifferentialGradedModule.{0, 0, 0} (E (TwistEnd.dga data))}
    (ι : regEnv (TwistEnd.dga data) ⟶ I)
    (hι : DGMQuasiIso ι)
    (hI : (acyclic' (E (TwistEnd.dga data))).rightOrthogonal
      ((toHomotopyCategory (E (TwistEnd.dga data))).obj I))
    (hsingle : DGMQuasiIso (singleEvalToHom data ≫ homDGMPostcomp ι)) :
    EvalDualQI L hf := by
  rw [evalDualQI_iff_dgmQuasiIso L hf, ← dgmQuasiIso_restrict (baseHom (E (TwistEnd.dga data)))]
  have hT_kp : kProj (E (TwistEnd.dga data)) (TwistCol.module (TwistCol.push (envMap ρ) T)) :=
    TwistCol.leftOrthogonal (TwistCol.push (envMap ρ) T) w fun i j h ↦
      hw i j fun h0 ↦ h (by change (envMap ρ).toAlgebraHom (T.δ i j) = 0; rw [h0, map_zero])
  have hpost_TE : DGMQuasiIso (homDGMPostcomp (N := TwistCol.module (TwistCol.push (envMap ρ) T)) ι) :=
    homDGMPostcomp_quasiIso_of_leftOrthogonal hT_kp ι hι
  have hpre_κ : DGMQuasiIso (homDGMPrecomp (P := I) (twistColLiftMap L hf)) :=
    homDGMPrecomp_quasiIso_of_rightOrthogonal (twistColLiftMap L hf) hκQI hI
  have hev_T : DGMQuasiIso (evalDualToHom data ψ T ≫ homDGMPostcomp ι) :=
    evalDualToHom_quasiIso_of_single data ψ ι hsingle T vL vR hvL hvR hf w hw
  have hrhs : DGMQuasiIso ((evalDualToHom data ψ T ≫ homDGMPostcomp ι) ≫ homDGMPrecomp (twistColLiftMap L hf)) :=
    dgmQuasiIso_comp hev_T hpre_κ
  have hlhs : (restrictScalarsFunctor (baseHom (E (TwistEnd.dga data)))).map (evalDualDGM L hf) ≫
      ((twistColDualToHomIso data ρ T).hom ≫ homDGMPostcomp ι) =
      (evalDualToHom data ψ T ≫ homDGMPostcomp ι) ≫ homDGMPrecomp (twistColLiftMap L hf) := by
    rw [← Category.assoc, evalDualToHom_comp_liftMap L hf, Category.assoc,
      homDGMPrecomp_comp_postcomp, ← Category.assoc]
  rw [← hlhs] at hrhs
  exact dgmQuasiIso_of_comp_right (dgmQuasiIso_comp (dgmQuasiIso_of_iso _) hpost_TE) hrhs

end SingleUnitReduction

end IntegralARC.Crossing
