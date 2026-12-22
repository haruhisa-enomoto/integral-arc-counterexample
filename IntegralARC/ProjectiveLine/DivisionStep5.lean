/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.PuncturedSquare.SquareMoveCore
public import IntegralARC.ProjectiveLine.Successor
public import IntegralARC.ProjectiveLine.SuccModel
public import IntegralARC.ProjectiveLine.SuccPin
public import IntegralARC.Kernel.TwistedPairKernelFwd
public import IntegralARC.Kernel.ProjectiveComposition
public import IntegralARC.Lift.RegradeDerived
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionComposite

/-! # Step 5 of Proposition 3.9 and `leftIdemCut` duality for `p1SuccBim`

Over an arbitrary commutative ring `R`, this module provides the downstream consequences of the
one-coordinate derived equivalence `p1SuccBim R true` (Proposition 3.9):

1. **`p1SuccHom_bijective_cohomology`** and equivalence-criterion helpers
   (`isIso_adj_of_isEquiv_right`, `p1Succ_equiv_of_lTensor_inverse`,
   `p1Succ_equiv_of_rHom_inverse`, `p1Succ_equiv_of_bimodule_iso`).
2. **One-coordinate single-pin variation triangle** for any weighted `SinglePinExt R B D isPin`
   (`regularLeftDecomp_base`, `regularLeftDecomp_singlePin`, `spVarK`, `spVarA`, `spVarAlpha`,
   `spVarMu`, `spVarSES_exact`).
3. **`p1SuccBim_ff_of_forget` (Step 5 of Proposition 3.9):** assuming `p1SuccBim R true` is a
   derived equivalence, `rHomD (p1SuccBim R false)` is fully faithful on objects restricted from
   `derivedCategory' (p1LocU R true)` (matching the exact `hFF0` parameter of
   `PuncturedSquare.psSuccBim_isIso_counit_and_unit`).
4. **`p1Succ_leftIdemCut_twistCol_of_inverse`:** given a finite strictly weighted inverse
   twisted complex `predData : TwistCol.Data (p1LocV R true) β` with vertex-preserving left
   action `σ : p1LocU R true → TwistEnd.dga predData`, identifies `leftIdemCut (p1SuccBim R true)
   (p1LocUHom R true (eP1 R k))` in `derivedCategory' (oppAlgebra (p1LocV R true))` with the
   finite strictly weighted dual twisted complex on `{ b : β // v b = k }`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open MulOpposite TauCeti TauCeti.PathAlgebra
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Lift IntegralARC.Kernel IntegralARC.PuncturedSquare
open scoped TensorProduct GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

local instance (priority := high) ds5AlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) ds5ModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

/-! ## Section 1: Cohomology quasi-isomorphism and equivalence helpers -/

section EquivHelpers

variable (R : Type) [CommRing R]

/-- `p1SuccHom R true` induces a bijection on cohomology in every degree whenever
`p1SuccBim R true` is a derived equivalence. -/
theorem p1SuccHom_bijective_cohomology
    (hEquiv1 : IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit)
    (m : ℤ) : Function.Bijective ((p1SuccHom R true).cohomologyMap m) := by
  have hu : IsIso ((adjD (TwistEnd.bimodule (p1SuccDataU R true) (p1SuccHom R true))).unit.app
      ((quasiIsomorphisms' (p1LocV R true)).Q.obj (regK (p1LocV R true)))) := by
    have : IsIso (adjD (p1SuccBim R true)).unit := hEquiv1.2
    exact NatIso.isIso_app_of_isIso (adjD (p1SuccBim R true)).unit _
  exact bijective_cohomologyMap_of_quasiIso_dgaHom (p1SuccHom R true)
    ((twistEnd_unit_regular_iff_quasiIso (p1SuccDataU R true) SuccIdx.wt (p1SuccDataU_wt R true)
      (p1SuccHom R true)).mp hu) m

variable {R}

/-- If the right adjoint of an adjunction is an equivalence, both counit and unit are
isomorphisms. -/
lemma isIso_adj_of_isEquiv_right {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G) [G.IsEquivalence] :
    IsIso adj.counit ∧ IsIso adj.unit := by
  let e := G.asEquivalence
  let hL : L ≅ e.inverse := adj.leftAdjointUniq e.symm.toAdjunction
  have : L.IsEquivalence := Functor.isEquivalence_of_iso hL.symm
  exact isIso_adj_of_isEquiv_left adj

/-- If a functor `F` has a two-sided quasi-inverse `G`, then `F` is an equivalence. -/
lemma isEquivalence_of_comp_isos {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) (G : D ⥤ C)
    (hFG : F ⋙ G ≅ 𝟭 C) (hGF : G ⋙ F ≅ 𝟭 D) : F.IsEquivalence :=
  (CategoryTheory.Equivalence.mk F G hFG.symm hGF).isEquivalence_functor

variable (R)

/-- `p1SuccBim R true` is a derived equivalence whenever `derivedTensorFunctor (p1SuccBim R true)`
has a two-sided quasi-inverse `derivedTensorFunctor N`. -/
theorem p1Succ_equiv_of_lTensor_inverse
    (N : Bimodule (p1LocU R true) (p1LocV R true))
    (hMN : Nonempty (derivedTensorFunctor (p1SuccBim R true) ⋙ derivedTensorFunctor N ≅
      𝟭 (derivedCategory' (p1LocV R true))))
    (hNM : Nonempty (derivedTensorFunctor N ⋙ derivedTensorFunctor (p1SuccBim R true) ≅
      𝟭 (derivedCategory' (p1LocU R true)))) :
    IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit := by
  obtain ⟨eMN⟩ := hMN
  obtain ⟨eNM⟩ := hNM
  have := isEquivalence_of_comp_isos _ _ eMN eNM
  exact isIso_adj_of_isEquiv_left (adjD (p1SuccBim R true))

/-- `p1SuccBim R true` is a derived equivalence whenever `rHomD (p1SuccBim R true)` has a
two-sided quasi-inverse `rHomD N`. -/
theorem p1Succ_equiv_of_rHom_inverse
    (N : Bimodule (p1LocU R true) (p1LocV R true))
    (hMN : Nonempty (rHomD (p1SuccBim R true) ⋙ rHomD N ≅
      𝟭 (derivedCategory' (p1LocU R true))))
    (hNM : Nonempty (rHomD N ⋙ rHomD (p1SuccBim R true) ≅
      𝟭 (derivedCategory' (p1LocV R true)))) :
    IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit := by
  obtain ⟨eMN⟩ := hMN
  obtain ⟨eNM⟩ := hNM
  have := isEquivalence_of_comp_isos _ _ eMN eNM
  exact isIso_adj_of_isEquiv_right (adjD (p1SuccBim R true))

/-- `p1SuccBim R true` is a derived equivalence whenever `N` is a right homotopically projective
bimodule whose composite derived tensor functors with `p1SuccBim R true` match the regular
bimodules. -/
theorem p1Succ_equiv_of_bimodule_iso
    (N : Bimodule (p1LocU R true) (p1LocV R true))
    (hN : kProj (p1LocV R true) N.rightModule)
    (hMN : Nonempty (derivedTensorFunctor (compTensor (p1SuccBim R true) N) ≅
      derivedTensorFunctor (regular (p1LocV R true).idHom)))
    (hNM : Nonempty (derivedTensorFunctor (compTensor N (p1SuccBim R true)) ≅
      derivedTensorFunctor (regular (p1LocU R true).idHom))) :
    IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit := by
  obtain ⟨eMN⟩ := hMN
  obtain ⟨eNM⟩ := hNM
  have hM : kProj (p1LocU R true) (p1SuccBim R true).rightModule :=
    TwistCol.leftOrthogonal (p1SuccDataU R true) SuccIdx.wt (p1SuccDataU_wt R true)
  exact p1Succ_equiv_of_lTensor_inverse R N
    ⟨(projectiveCompIso (p1SuccBim R true) N hM).symm ≪≫ eMN ≪≫
      IntegralARC.Kernel.derivedTensorRegularIdIso (p1LocV R true)⟩
    ⟨(projectiveCompIso N (p1SuccBim R true) hN).symm ≪≫ eNM ≪≫
      IntegralARC.Kernel.derivedTensorRegularIdIso (p1LocU R true)⟩

end EquivHelpers

/-! ## Section 2: One-coordinate single-pin variation triangle -/

section SinglePinVar

variable {R : Type} [CommRing R]

private lemma path_addWeight_eq_cast {n : ℕ} [Q : Quiver.{0} (Fin n)] {M : Type*} [AddMonoid M]
    (w : ∀ {i j : Fin n}, Q.Hom i j → M) {a b a' b' : Fin n}
    (ha : a = a') (hb : b = b') (e : Q.Hom a b) :
    w (ha ▸ hb ▸ e) = w e := by
  subst ha; subst hb; rfl

private lemma ofArrow_eq_cast {n : ℕ} [Q : Quiver.{0} (Fin n)] {a b a' b' : Fin n}
    (ha : a = a') (hb : b = b') (e : Q.Hom a b) :
    (ofArrow (ha ▸ hb ▸ e) : pathAlgebra R (Fin n)) = ofArrow e := by
  subst ha; subst hb; rfl

/-- Left `degreeZero R R`-decomposition of a weighted quiver DG algebra `D.algebra`. -/
def regularLeftDecomp_base {n : ℕ} [Q : Quiver.{0} (Fin n)]
    [DecidableEq (TauCeti.Quiver.TotalPath (Fin n))] (D : QuiverDGData R (n := n))
    {wt : ∀ {i j : Fin n}, Q.Hom i j → ℕ} (hw : IsWeighted R wt D) :
    RegularLeftDecomp D.algebra.baseHom (TauCeti.Quiver.TotalPath (Fin n)) where
  wt p := p.2.2.addWeight wt
  deg p := p.2.2.addWeight D.degree
  idem _ := (1 : (degreeZero R R).A)
  idem_mem _ := SetLike.one_mem_graded _
  idem_d _ := rfl
  idem_idem _ := one_mul 1
  gen p := ofPath p
  gen_mem p := ofPath_mem_gradeBy (k := R) D.degree p
  idem_gen p := by rw [map_one, one_mul]
  coord p :=
    { toFun := fun s ↦ (pathAlgebraBasis R (Fin n)).repr s p
      map_add' := fun x y ↦ by rw [map_add, Finsupp.add_apply]
      map_smul' := fun r x ↦ by rw [map_smul, Finsupp.smul_apply]; rfl }
  coord_mem p m s hs := by
    by_cases hm : m - p.2.2.addWeight D.degree = 0
    · rw [hm]; exact Set.mem_univ _
    · change (pathAlgebraBasis R (Fin n)).repr s p ∈ (degreeZero R R).grading _
      have h0 : (pathAlgebraBasis R (Fin n)).repr s p = 0 := by
        by_contra hne
        exact hm (by have := mem_gradeBy_iff.mp hs p (Finsupp.mem_support_iff.mpr hne); omega)
      rw [h0]; exact Submodule.zero_mem _
  coord_left p r s := by
    change (pathAlgebraBasis R (Fin n)).repr (D.algebra.baseHom.toAlgebraHom r * s) p =
      r * (pathAlgebraBasis R (Fin n)).repr s p
    rw [show D.algebra.baseHom.toAlgebraHom r = algebraMap R (pathAlgebra R (Fin n)) r from rfl,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, Finsupp.smul_apply]
    rfl
  coord_expand s := ⟨((pathAlgebraBasis R (Fin n)).repr s).support, by
    conv_lhs => rw [← (pathAlgebraBasis R (Fin n)).linearCombination_repr s]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change ((pathAlgebraBasis R (Fin n)).repr s p : R) • (pathAlgebraBasis R (Fin n) p) =
      D.algebra.baseHom.toAlgebraHom ((pathAlgebraBasis R (Fin n)).repr s p) * ofPath p
    rw [show pathAlgebraBasis R (Fin n) p = ofPath p from congrFun (coe_pathAlgebraBasis R (Fin n)) p,
      show D.algebra.baseHom.toAlgebraHom _ = algebraMap R (pathAlgebra R (Fin n)) _ from rfl,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]⟩
  coord_gen u v := by
    change (pathAlgebraBasis R (Fin n)).repr (ofPath v) u = if u = v then (1 : R) else 0
    rw [show (ofPath v : pathAlgebra R (Fin n)) = pathAlgebraBasis R (Fin n) v from
      (congrFun (coe_pathAlgebraBasis R (Fin n)) v).symm, Module.Basis.repr_self,
      Finsupp.single_apply]
    by_cases h : u = v
    · subst h; simp
    · simp [h, Ne.symm h]
  coord_d_ge u v hle := by
    have hd : D.algebra.d (ofPath v) ∈ ltSpan R wt (v.2.2.addWeight wt) :=
      d_ofPath_mem_ltSpan wt hw v.2.2
    change (pathAlgebraBasis R (Fin n)).repr (D.algebra.d (ofPath v)) u = 0
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, Finsupp.add_apply, ha, hb, add_zero])
      (fun r _ _ ha ↦ by rw [map_smul, Finsupp.smul_apply, ha, smul_zero]) hd
    rintro _ ⟨q, hq, rfl⟩
    change (pathAlgebraBasis R (Fin n)).repr (ofPath q) u = 0
    rw [show (ofPath q : pathAlgebra R (Fin n)) = pathAlgebraBasis R (Fin n) q from
      (congrFun (coe_pathAlgebraBasis R (Fin n)) q).symm, Module.Basis.repr_self,
      Finsupp.single_apply, ite_eq_right]
    rintro rfl
    have hq' : q.2.2.addWeight wt < v.2.2.addWeight wt := hq
    omega

/-- `idemLeftBim D.algebra.baseHom e` preserves quasi-isomorphisms for any weighted quiver DGA `D`. -/
theorem tensorPreservesQuasiIso_idemLeft_base {n : ℕ} [Q : Quiver.{0} (Fin n)]
    (D : QuiverDGData R (n := n)) {wt : ∀ {i j : Fin n}, Q.Hom i j → ℕ} (hw : IsWeighted R wt D)
    (e : D.algebra.A) (he : e ∈ D.algebra.grading 0) (hid : e * e = e) (hd : D.algebra.d e = 0)
    (hcomm : ∀ r : (degreeZero R R).A, D.algebra.baseHom.toAlgebraHom r * e =
      e * D.algebra.baseHom.toAlgebraHom r) :
    TensorPreservesQuasiIso (idemLeftBim D.algebra.baseHom e he hid hd hcomm) :=
  letI := Classical.decEq (TauCeti.Quiver.TotalPath (Fin n))
  tensorPreservesQuasiIso_idemLeftBim D.algebra.baseHom e he hid hd hcomm
    (tensorPreservesQuasiIso_of_regularLeftDecomp (regularLeftDecomp_base D hw))

/-- Right-tail index for splitting a path in a single-pin extension `P` at its last (outermost)
pin arrow. -/
abbrev PinTailIdx {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {B : DifferentialGradedAlgebra.{0, 0} R} {D : QuiverDGData R (n := n)}
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (P : SinglePinExt R B D isPin) : Type :=
  Fin n ⊕ Σ i : Fin n, Quiver.Path i P.v₅

/-- Generator of `D.algebra` over `B` attached to a `PinTailIdx P`. -/
def pinTailGen {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {B : DifferentialGradedAlgebra.{0, 0} R} {D : QuiverDGData R (n := n)}
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (P : SinglePinExt R B D isPin) :
    PinTailIdx P → D.algebra.A
  | .inl v => vertexIdempotent R v
  | .inr ⟨i, r⟩ => ofPath ⟨i, P.v₄, .cons r P.η⟩

/-- Idempotent of `B` cutting a `PinTailIdx P` generator on the left. -/
def pinTailIdem {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {B : DifferentialGradedAlgebra.{0, 0} R} {D : QuiverDGData R (n := n)}
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (P : SinglePinExt R B D isPin) :
    PinTailIdx P → B.A
  | .inl v => P.idem v
  | .inr _ => P.idem P.v₄

/-- Weight of a `PinTailIdx P` generator. -/
def pinTailWt {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {B : DifferentialGradedAlgebra.{0, 0} R} {D : QuiverDGData R (n := n)}
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (P : SinglePinExt R B D isPin)
    (wt : ∀ {i j : Fin n}, Q.Hom i j → ℕ) : PinTailIdx P → ℕ
  | .inl _ => 0
  | .inr ⟨_, r⟩ => r.addWeight wt + wt P.η

/-- Degree of a `PinTailIdx P` generator. -/
def pinTailDeg {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {B : DifferentialGradedAlgebra.{0, 0} R} {D : QuiverDGData R (n := n)}
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (P : SinglePinExt R B D isPin) :
    PinTailIdx P → ℤ
  | .inl _ => 0
  | .inr ⟨_, r⟩ => r.addWeight D.degree + D.degree P.η

/-- Split a path `p : Quiver.Path a b` at its outermost pin arrow, returning the pair
`(pin-free prefix in B, PinTailIdx P)`. -/
def splitOutermostPin {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {B : DifferentialGradedAlgebra.{0, 0} R} {D : QuiverDGData R (n := n)}
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (P : SinglePinExt R B D isPin) :
    ∀ {a b : Fin n}, Quiver.Path a b → B.A × PinTailIdx P
  | a, _, .nil => (P.idem a, .inl a)
  | a, _, .cons q e =>
    if he : isPin e = true then
      (P.idem P.v₄, .inr ⟨a, (P.isPin_unique e he).choose ▸ q⟩)
    else
      let res := splitOutermostPin P q
      (P.liftArrow e (Bool.eq_false_iff.mpr he) * res.1, res.2)

private lemma splitOutermostPin_mem {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {B : DifferentialGradedAlgebra.{0, 0} R} {D : QuiverDGData R (n := n)}
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (P : SinglePinExt R B D isPin)
    {a b : Fin n} (p : Quiver.Path a b) :
    (splitOutermostPin P p).1 ∈ B.grading (p.addWeight D.degree - pinTailDeg P (splitOutermostPin P p).2) := by
  induction p with
  | nil =>
    simp only [splitOutermostPin, pinTailDeg, Quiver.Path.addWeight_nil, sub_zero]
    exact P.idem_mem _
  | @cons b c q e ih =>
    simp only [splitOutermostPin]
    split_ifs with he
    · obtain ⟨hb, hc, heq⟩ := P.isPin_unique e he
      subst hb; subst hc; subst heq
      simp only [pinTailDeg, Quiver.Path.addWeight_cons, sub_self]
      exact P.idem_mem P.v₄
    · have hm := SetLike.mul_mem_graded (P.liftArrow_mem e (Bool.eq_false_iff.mpr he)) ih
      convert hm using 2; simp only [Quiver.Path.addWeight_cons]; ring

private lemma splitOutermostPin_recon {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {B : DifferentialGradedAlgebra.{0, 0} R} {D : QuiverDGData R (n := n)}
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (P : SinglePinExt R B D isPin)
    {a b : Fin n} (p : Quiver.Path a b) :
    P.forget.toAlgebraHom (splitOutermostPin P p).1 * pinTailGen P (splitOutermostPin P p).2 =
      ofPath ⟨a, b, p⟩ := by
  induction p with
  | nil =>
    simp only [splitOutermostPin, pinTailGen, P.forget_idem, vertexIdempotent_mul_self]
    exact vertexIdempotent_eq_ofPath R _
  | @cons b c q e ih =>
    simp only [splitOutermostPin]
    split_ifs with he
    · obtain ⟨hb, hc, heq⟩ := P.isPin_unique e he
      subst hb; subst hc; subst heq
      simp only [pinTailGen, P.forget_idem]
      exact vertexIdempotent_mul_ofPath (.cons q P.η)
    · rw [map_mul, P.forget_liftArrow, mul_assoc, ih, ofPath_cons_eq]

private lemma splitOutermostPin_idem_left {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {B : DifferentialGradedAlgebra.{0, 0} R} {D : QuiverDGData R (n := n)}
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (P : SinglePinExt R B D isPin)
    {a b : Fin n} (p : Quiver.Path a b) :
    P.idem b * (splitOutermostPin P p).1 = (splitOutermostPin P p).1 := by
  refine P.forget_injective ?_
  rw [map_mul, P.forget_idem]
  cases p with
  | nil => simp [splitOutermostPin, P.forget_idem, vertexIdempotent_mul_self]
  | cons q e =>
    simp only [splitOutermostPin]
    split_ifs with he
    · obtain ⟨_, hc, _⟩ := P.isPin_unique e he; subst hc
      simp [P.forget_idem, vertexIdempotent_mul_self]
    · rw [map_mul, P.forget_liftArrow, ← mul_assoc, vertexIdempotent_mul_ofArrow, ite_eq_left rfl]

private lemma splitOutermostPin_wt_le {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {B : DifferentialGradedAlgebra.{0, 0} R} {D : QuiverDGData R (n := n)}
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (P : SinglePinExt R B D isPin)
    (wt : ∀ {i j : Fin n}, Q.Hom i j → ℕ)
    {a b : Fin n} (p : Quiver.Path a b) :
    pinTailWt P wt (splitOutermostPin P p).2 ≤ p.addWeight wt := by
  induction p with
  | nil => simp [splitOutermostPin, pinTailWt]
  | @cons b c q e ih =>
    simp only [splitOutermostPin]
    split_ifs with he
    · obtain ⟨hb, hc, heq⟩ := P.isPin_unique e he
      subst hb; subst hc; subst heq
      simp [pinTailWt, Quiver.Path.addWeight_cons]
    · simp only [Quiver.Path.addWeight_cons]; omega

private lemma splitOutermostPin_comp_pinFree {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {B : DifferentialGradedAlgebra.{0, 0} R} {D : QuiverDGData R (n := n)}
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (P : SinglePinExt R B D isPin)
    {a b c : Fin n} (p : Quiver.Path a b) (q : Quiver.Path b c) (hq : pinCount isPin q = 0) :
    splitOutermostPin P (p.comp q) =
      (P.liftPath q hq * (splitOutermostPin P p).1, (splitOutermostPin P p).2) := by
  induction q with
  | nil =>
    simp only [Quiver.Path.comp_nil, PinFreeSub.liftPath, splitOutermostPin_idem_left]
  | @cons d c' q' e ih =>
    have he : isPin e = false := by
      cases h' : isPin e
      · rfl
      · simp [pinCount_cons, h'] at hq
    have hq' : pinCount isPin q' = 0 := by simpa [pinCount_cons, he] using hq
    simp only [Quiver.Path.comp_cons, splitOutermostPin, he, Bool.false_eq_true, ↓reduceDIte,
      ih hq', PinFreeSub.liftPath, mul_assoc]

/-- Helper: `liftPath` of a pin-free path maps to `ofPath` under `P.forget`. -/
private lemma pinFreeSub_forget_liftPath {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {B : DifferentialGradedAlgebra.{0, 0} R} {D : QuiverDGData R (n := n)}
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (P : PinFreeSub R B D isPin)
    {a b : Fin n} (p : Quiver.Path a b) (hp : pinCount isPin p = 0) :
    P.forget.toAlgebraHom (P.liftPath p hp) = ofPath ⟨a, b, p⟩ := by
  induction p with
  | nil =>
    simp only [PinFreeSub.liftPath, P.forget_idem a]
    exact vertexIdempotent_eq_ofPath R a
  | @cons b c q e ih =>
    have he : isPin e = false := by
      cases h' : isPin e
      · rfl
      · simp [pinCount_cons, h'] at hp
    have hq : pinCount isPin q = 0 := by simpa [pinCount_cons, he] using hp
    simp only [PinFreeSub.liftPath, map_mul, P.forget_liftArrow, ih hq, ofPath_cons_eq]

/-- Helper: any element `x` with `IsPinFree isPin x` lies in the `R`-span of pin-free paths. -/
private lemma isPinFree_induction {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool}
    (M : Submodule R (pathAlgebra R (Fin n)))
    (hpath : ∀ (q : TauCeti.Quiver.TotalPath (Fin n)), pinCount isPin q.2.2 = 0 → ofPath q ∈ M)
    {x : pathAlgebra R (Fin n)} (hx : IsPinFree isPin x) : x ∈ M := by
  rw [← (pathAlgebraBasis R (Fin n)).linearCombination_repr x,
    Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun q hq ↦ ?_
  rw [coe_pathAlgebraBasis]
  refine Submodule.smul_mem _ _ (hpath q ?_)
  exact hx q hq

/-- Left `B`-decomposition of a weighted single-pin extension `P : SinglePinExt R B D isPin`. -/
def regularLeftDecomp_singlePin {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {B : DifferentialGradedAlgebra.{0, 0} R} {D : QuiverDGData R (n := n)}
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (P : SinglePinExt R B D isPin)
    [DecidableEq (PinTailIdx P)]
    {wt : ∀ {i j : Fin n}, Q.Hom i j → ℕ} (hw : IsWeighted R wt D) :
    RegularLeftDecomp P.forget (PinTailIdx P) := by
  let coordLin : PinTailIdx P → pathAlgebra R (Fin n) →ₗ[R] B.A := fun u ↦
    liftLinear R fun p ↦ if (splitOutermostPin P p.2.2).2 = u then (splitOutermostPin P p.2.2).1 else 0
  have hcoord_path : ∀ u (p : TauCeti.Quiver.TotalPath (Fin n)),
      coordLin u (ofPath p) =
        if (splitOutermostPin P p.2.2).2 = u then (splitOutermostPin P p.2.2).1 else 0 :=
    fun u p ↦ liftLinear_ofPath R _ p
  refine
    { wt := pinTailWt P wt
      deg := pinTailDeg P
      idem := pinTailIdem P
      idem_mem := fun u ↦ by cases u <;> exact P.idem_mem _
      idem_d := fun u ↦ by cases u <;> exact P.idem_d _
      idem_idem := fun u ↦ by cases u <;> exact P.idem_idem _
      gen := pinTailGen P
      gen_mem := fun u ↦ by
        rcases u with v | ⟨i, r⟩
        · exact vertexIdempotent_mem_gradeBy_zero D.degree v
        · simpa only [pinTailGen, pinTailDeg, Quiver.Path.addWeight_cons] using
            ofPath_mem_gradeBy (k := R) D.degree ⟨i, P.v₄, .cons r P.η⟩
      idem_gen := fun u ↦ by
        rcases u with v | ⟨i, r⟩
        · simp [pinTailIdem, pinTailGen, P.forget_idem, vertexIdempotent_mul_self]
        · simp only [pinTailIdem, pinTailGen, P.forget_idem]
          exact vertexIdempotent_mul_ofPath (.cons r P.η)
      coord := coordLin
      coord_mem := fun u m s hs ↦ by
        rw [← (pathAlgebraBasis R (Fin n)).linearCombination_repr s,
          Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
        refine Submodule.sum_mem _ fun p hp ↦ ?_
        rw [coe_pathAlgebraBasis, map_smul, hcoord_path]
        refine Submodule.smul_mem _ _ ?_
        split_ifs with hu
        · have hdeg : p.2.2.addWeight D.degree = m := mem_gradeBy_iff.mp hs p hp
          rw [← hdeg, ← hu]; exact splitOutermostPin_mem P p.2.2
        · exact Submodule.zero_mem _
      coord_left := fun u b s ↦ by
        refine P.forget_injective ?_
        induction s using induction_linear with
        | zero => simp
        | add s₁ s₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
        | single p c =>
          rw [single_eq_smul_ofPath, mul_smul_comm, map_smul, map_smul, map_smul, mul_smul_comm,
            map_smul]
          congr 1
          let sub : Submodule R (pathAlgebra R (Fin n)) :=
            { carrier := { x | P.forget.toAlgebraHom (coordLin u (x * ofPath p)) =
                x * P.forget.toAlgebraHom (coordLin u (ofPath p)) }
              zero_mem' := by simp
              add_mem' := fun hx hy ↦ by
                change P.forget.toAlgebraHom (coordLin u ((_ + _) * ofPath p)) = _
                rw [add_mul, map_add, map_add, hx, hy, add_mul]
              smul_mem' := fun r x hx ↦ by
                change P.forget.toAlgebraHom (coordLin u ((r • x) * ofPath p)) = _
                rw [smul_mul_assoc, map_smul, map_smul, hx, smul_mul_assoc] }
          have hmem : P.forget.toAlgebraHom b ∈ sub := isPinFree_induction sub (fun q hq ↦ by
            rcases p with ⟨a, b', p'⟩
            rcases q with ⟨i₀, j₀, q'⟩
            change P.forget.toAlgebraHom (coordLin u (ofPath ⟨i₀, j₀, q'⟩ * ofPath ⟨a, b', p'⟩)) = _
            by_cases hbi : b' = i₀
            · subst hbi
              rw [ofPath_mul_ofPath_of_comp, hcoord_path, hcoord_path,
                splitOutermostPin_comp_pinFree P p' q' hq]
              split_ifs
              · rw [map_mul, pinFreeSub_forget_liftPath P.toPinFreeSub q' hq]
              · simp
            · have hnc : (ofPath ⟨i₀, j₀, q'⟩ : pathAlgebra R (Fin n)) * ofPath ⟨a, b', p'⟩ = 0 :=
                ofPath_mul_ofPath_of_not_composable (by dsimp; exact hbi)
              rw [hnc, map_zero, map_zero, hcoord_path]
              split_ifs with hu
              · rw [← mul_zero (ofPath ⟨i₀, j₀, q'⟩)]
                have hid := congrArg P.forget.toAlgebraHom (splitOutermostPin_idem_left P p')
                rw [map_mul, P.forget_idem] at hid
                have hz : (ofPath ⟨i₀, j₀, q'⟩ : pathAlgebra R (Fin n)) * vertexIdempotent R b' = 0 :=
                  ofPath_mul_vertexIdempotent_of_ne ⟨i₀, j₀, q'⟩ (by dsimp; exact hbi)
                rw [← hid, ← mul_assoc, hz, zero_mul, mul_zero]
              · simp) (P.forget_isPinFree b)
          rw [map_mul P.forget.toAlgebraHom]; exact hmem
      coord_expand := fun s ↦ by
        let supp := ((pathAlgebraBasis R (Fin n)).repr s).support
        let F := supp.image fun p ↦ (splitOutermostPin P p.2.2).2
        refine ⟨F, ?_⟩
        conv_lhs => rw [← (pathAlgebraBasis R (Fin n)).linearCombination_repr s]
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        have hterm : ∀ p ∈ supp, ((pathAlgebraBasis R (Fin n)).repr s p) •
            (pathAlgebraBasis R (Fin n) p) =
            ∑ u ∈ F, P.forget.toAlgebraHom (coordLin u (((pathAlgebraBasis R (Fin n)).repr s p) •
              ofPath p)) * pinTailGen P u := fun p hp ↦ by
          rw [coe_pathAlgebraBasis, Finset.sum_eq_single (splitOutermostPin P p.2.2).2]
          · rw [map_smul, hcoord_path, if_pos rfl, map_smul, smul_mul_assoc,
              splitOutermostPin_recon P p.2.2]
          · intro u _ hne
            rw [map_smul, hcoord_path, if_neg hne.symm, smul_zero, map_zero, zero_mul]
          · intro hnot; exact (hnot (Finset.mem_image_of_mem _ hp)).elim
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_mul, ← map_sum, ← map_sum]
        congr 3
        conv_rhs => rw [← (pathAlgebraBasis R (Fin n)).linearCombination_repr s]
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [coe_pathAlgebraBasis]
      coord_gen := fun u v ↦ by
        rcases v with i | ⟨i, r⟩
        · change coordLin u (vertexIdempotent R i) = _
          rw [vertexIdempotent_eq_ofPath R i, hcoord_path]
          simp only [splitOutermostPin, pinTailIdem]
          by_cases h : (Sum.inl i : PinTailIdx P) = u
          · subst h; simp
          · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
        · change coordLin u (ofPath ⟨i, P.v₄, .cons r P.η⟩) = _
          rw [hcoord_path]
          simp only [splitOutermostPin, P.η_pin, ↓reduceDIte, pinTailIdem]
          by_cases h : (Sum.inr ⟨i, r⟩ : PinTailIdx P) = u
          · subst h; simp
          · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      coord_d_ge := fun u v hle ↦ by
        rcases v with i | ⟨i, r⟩
        · change coordLin u (liftDerivation R D.degree D.boundary (vertexIdempotent R i)) = 0
          rw [liftDerivation_vertexIdempotent, map_zero]
        · have hd : D.algebra.d (ofPath ⟨i, P.v₄, .cons r P.η⟩) ∈
              ltSpan R wt (pinTailWt P wt (.inr ⟨i, r⟩)) := by
            simpa [pinTailWt, Quiver.Path.addWeight_cons] using d_ofPath_mem_ltSpan wt hw (.cons r P.η)
          refine Submodule.span_induction ?_ (map_zero _)
            (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
            (fun c _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hd
          rintro _ ⟨q, hq, rfl⟩
          rw [hcoord_path, if_neg]
          intro heq
          have hwq := splitOutermostPin_wt_le P wt q.2.2
          rw [heq] at hwq
          change q.2.2.addWeight wt < pinTailWt P wt (.inr ⟨i, r⟩) at hq
          omega }

/-- `regular P.forget` preserves quasi-isomorphisms for any weighted single-pin extension `P`. -/
theorem tensorPreservesQuasiIso_singlePin {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {B : DifferentialGradedAlgebra.{0, 0} R} {D : QuiverDGData R (n := n)}
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (P : SinglePinExt R B D isPin)
    {wt : ∀ {i j : Fin n}, Q.Hom i j → ℕ} (hw : IsWeighted R wt D) :
    TensorPreservesQuasiIso (regular P.forget) :=
  letI := Classical.decEq (PinTailIdx P)
  tensorPreservesQuasiIso_of_regularLeftDecomp (regularLeftDecomp_singlePin P hw)

/-! ### Exact variation sequence `0 → spVarK M → spVarA M → M → 0` -/

section VarSES

variable {n : ℕ} [Q : Quiver.{0} (Fin n)]
  {B : DifferentialGradedAlgebra.{0, 0} R} {D : QuiverDGData R (n := n)}
  {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (P : SinglePinExt R B D isPin)

lemma baseHom_comm (A : DifferentialGradedAlgebra.{0, 0} R) (r : (degreeZero R R).A) (x : A.A) :
    A.baseHom.toAlgebraHom r * x = x * A.baseHom.toAlgebraHom r :=
  Algebra.commutes r x

/-- Left corner bimodule `e₅ · D` over `degreeZero R R`. -/
abbrev spCornerLeftBim : Bimodule (degreeZero R R) D.algebra :=
  idemLeftBim D.algebra.baseHom (vertexIdempotent R P.v₅)
    (vertexIdempotent_mem_gradeBy_zero D.degree P.v₅)
    (vertexIdempotent_mul_self P.v₅)
    (liftDerivation_vertexIdempotent R D.degree D.boundary P.v₅)
    (baseHom_comm D.algebra · _)

/-- Right corner module `M · e_v` over `degreeZero R R`. -/
abbrev spCornerRightMod (_ : SinglePinExt R B D isPin) (v : Fin n)
    (M : DifferentialGradedModule.{0, 0, 0} D.algebra) :
    DifferentialGradedModule.{0, 0, 0} (degreeZero R R) :=
  idemRightMod M D.algebra.baseHom (vertexIdempotent R v)
    (vertexIdempotent_mem_gradeBy_zero D.degree v)
    (vertexIdempotent_mul_self v)
    (liftDerivation_vertexIdempotent R D.degree D.boundary v)
    (baseHom_comm D.algebra · _)

/-- Middle term `M|_B ⊗_B D` of the single-pin variation SES. -/
abbrev spVarA (M : DifferentialGradedModule.{0, 0, 0} D.algebra) :
    DifferentialGradedModule.{0, 0, 0} D.algebra :=
  tensorObj (regular P.forget) (restrictScalars P.forget M)

/-- Kernel term `(M · e₄ ⊗_R e₅ · D)[1]` of the single-pin variation SES. -/
abbrev spVarK (M : DifferentialGradedModule.{0, 0, 0} D.algebra) :
    DifferentialGradedModule.{0, 0, 0} D.algebra :=
  DifferentialGradedModule.shift (tensorObj (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)) 1

/-- Convert an element `y ∈ spCornerLeftBim P` (`TwistCol.sub`) to its underlying `D.algebra.A`. -/
abbrev spCLData : TwistCol.Data D.algebra PUnit :=
  idemLeftData (vertexIdempotent R P.v₅)
    (vertexIdempotent_mem_gradeBy_zero D.degree P.v₅)
    (vertexIdempotent_mul_self P.v₅)
    (liftDerivation_vertexIdempotent R D.degree D.boundary P.v₅)

/-- Convert an element `y ∈ spCornerLeftBim P` (`TwistCol.sub`) to its underlying `D.algebra.A`. -/
abbrev spCLVal (y : (spCornerLeftBim P).rightModule.M) : D.algebra.A :=
  TwistCol.ent (spCLData P) y ()

/-- Construct an element of `spCornerRightMod P v M`. -/
abbrev spCRMk (P : SinglePinExt R B D isPin) (v : Fin n) {M : DifferentialGradedModule.{0, 0, 0} D.algebra}
    (m : M.M) (hm : M.rmodule.smul (op (vertexIdempotent R v)) m = m) :
    (spCornerRightMod P v M).M :=
  idemRightMk D.algebra.baseHom (vertexIdempotent R v)
    (vertexIdempotent_mem_gradeBy_zero D.degree v)
    (vertexIdempotent_mul_self v)
    (liftDerivation_vertexIdempotent R D.degree D.boundary v)
    (baseHom_comm D.algebra · _) m hm

/-- Underlying element of `M.M` in `spCornerRightMod P v M`. -/
abbrev spCRVal {P : SinglePinExt R B D isPin} {v : Fin n} {M : DifferentialGradedModule.{0, 0, 0} D.algebra}
    (x : (spCornerRightMod P v M).M) : M.M :=
  idemRightVal x

/-- Build an element of `spCornerLeftBim P` from `s ∈ D.algebra.A` satisfying `e₅ * s = s`. -/
def spCLMk (s : D.algebra.A) (hs : (spCLData P).f () * s = s) :
    (spCornerLeftBim P).rightModule.M :=
  (⟨fun _ ↦ s, fun _ ↦ hs⟩ : TwistCol.sub (spCLData P))

/-- Multiplication map `spVarA P M ⟶ M`. -/
def spVarMu (M : DifferentialGradedModule.{0, 0, 0} D.algebra) : spVarA P M ⟶ M :=
  bimTensorLift (regular P.forget) (restrictScalars P.forget M) M
    { toLinearMap :=
        { toFun := fun x ↦
            { toFun := fun (s : D.algebra.A) ↦ M.rmodule.smul (op s) x
              map_add' := fun (s₁ s₂ : D.algebra.A) ↦ by rw [MulOpposite.op_add]; exact M.rmodule.add_smul _ _ _
              map_smul' := fun r (s : D.algebra.A) ↦ by rw [MulOpposite.op_smul]; exact M.isScalarTower.smul_assoc r (op s) x }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun (s : D.algebra.A) ↦ M.rmodule.smul_add (op s) x₁ x₂
          map_smul' := fun r x ↦ LinearMap.ext fun (s : D.algebra.A) ↦ rmod_smul_comm_R M s r x }
      map_grading := fun p q x s ↦ M.smul_mem p q x.1 s.1 x.2 s.2
      map_right := fun x (s t : D.algebra.A) ↦ by
        change M.rmodule.smul (op (s * t)) x = M.rmodule.smul (op t) (M.rmodule.smul (op s) x)
        rw [MulOpposite.op_mul]; exact M.rmodule.mul_smul _ _ _
      balance := fun p q m x s b ↦ by
        let xm : M.M := x.1
        let s' : D.algebra.A := s.1
        change M.rmodule.smul (op s') (M.rmodule.smul (op (P.forget.toAlgebraHom b.1)) xm) =
          M.rmodule.smul (op (((regular P.forget).leftAction.val.action m b).v q (q + m) rfl s).1) xm
        erw [regularBimoduleStructure_action]
        letI := M.rmodule
        change op s' • op (P.forget.toAlgebraHom b.1) • xm = op (P.forget.toAlgebraHom b.1 * s') • xm
        rw [← mul_smul, ← MulOpposite.op_mul]
      map_d := fun p x s ↦ by
        let xm : M.M := x.1
        induction s using DirectSum.Decomposition.inductionOn D.algebra.grading with
        | zero =>
          letI := M.rmodule
          change M.d (op (0 : D.algebra.A) • xm) =
            op (0 : D.algebra.A) • M.d xm +
            (p.negOnePow : ℤ) • (op (D.algebra.d 0) • xm)
          rw [map_zero, MulOpposite.op_zero, zero_smul, zero_smul, map_zero, smul_zero, add_zero]
        | add s₁ s₂ h₁ h₂ =>
          letI := M.rmodule
          change M.d (op (s₁ + s₂) • xm) =
            op (s₁ + s₂) • M.d xm +
            (p.negOnePow : ℤ) • (op (D.algebra.d (s₁ + s₂)) • xm)
          have h1' : M.d (op s₁ • xm) = op s₁ • M.d xm +
              (p.negOnePow : ℤ) • (op (D.algebra.d s₁) • xm) := h₁
          have h2' : M.d (op s₂ • xm) = op s₂ • M.d xm +
              (p.negOnePow : ℤ) • (op (D.algebra.d s₂) • xm) := h₂
          rw [map_add D.algebra.d, MulOpposite.op_add, MulOpposite.op_add, add_smul,
            add_smul, add_smul, map_add, smul_add, h1', h2']; abel
        | @homogeneous q s =>
          let s' : D.algebra.A := s.1
          change M.d (M.rmodule.smul (op s') xm) = M.rmodule.smul (op s') (M.d xm) +
            (p.negOnePow : ℤ) • M.rmodule.smul (op (D.algebra.d s')) xm
          exact M.leibniz p q xm s' x.2 s.2 }

lemma spVarMu_pure (M : DifferentialGradedModule.{0, 0, 0} D.algebra)
    (x : M.M) (s : D.algebra.A) :
    (spVarMu P M).toFun ((tensorPure (regular P.forget) (restrictScalars P.forget M)).toLinearMap x s) =
      M.rmodule.smul (op s) x :=
  bimTensorLift_pure (regular P.forget) (restrictScalars P.forget M) M _ x s

/-- Inclusion map `spVarAlpha P M : spVarK P M ⟶ spVarA P M`, sending `x ⊗ s` (with `|x| = p`) to
`(-1)^p ((x · η) ⊗ s - x ⊗ (η * s))`. -/
def spVarAlpha (M : DifferentialGradedModule.{0, 0, 0} D.algebra) : spVarK P M ⟶ spVarA P M :=
  let pureA := (tensorPure (regular P.forget) (restrictScalars P.forget M)).toLinearMap
  let η : D.algebra.A := ofArrow P.η
  have hη_mem : η ∈ D.algebra.grading (-1) := P.η_deg ▸ ofArrow_mem_gradeBy (k := R) D.degree P.η
  have hη_d : D.algebra.d η = P.forget.toAlgebraHom P.b :=
    (liftDerivation_ofArrow R D.degree D.boundary D.boundary_right P.η).trans P.forget_b.symm
  let par := koszulParity (spCornerRightMod P P.v₄ M)
  let base : tensorObj (spCornerLeftBim P) (spCornerRightMod P P.v₄ M) ⟶
      DifferentialGradedModule.shift (spVarA P M) (-1) :=
    bimTensorLift (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)
      (DifferentialGradedModule.shift (spVarA P M) (-1))
      { toLinearMap :=
          { toFun := fun x ↦
              let px : M.M := spCRVal (par x)
              { toFun := fun y ↦ pureA (M.rmodule.smul (op η) px) (spCLVal P y) -
                  pureA px (η * spCLVal P y)
                map_add' := fun y₁ y₂ ↦ by
                  change pureA _ (spCLVal P y₁ + spCLVal P y₂) - pureA _ (η * (spCLVal P y₁ + spCLVal P y₂)) = _
                  rw [mul_add, map_add, map_add]; abel
                map_smul' := fun r y ↦ by
                  change pureA _ (r • spCLVal P y) - pureA _ (η * (r • spCLVal P y)) = _
                  rw [mul_smul_comm, map_smul, map_smul, smul_sub]; rfl }
            map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
              letI := M.rmodule
              change pureA (op η • spCRVal (par (x₁ + x₂))) _ - pureA (spCRVal (par (x₁ + x₂))) _ =
                (pureA (op η • spCRVal (par x₁)) _ - pureA (spCRVal (par x₁)) _) +
                (pureA (op η • spCRVal (par x₂)) _ - pureA (spCRVal (par x₂)) _)
              rw [map_add, show spCRVal (par x₁ + par x₂) = spCRVal (par x₁) + spCRVal (par x₂) from rfl,
                smul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]; abel
            map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
              change pureA (M.rmodule.smul (op η) (spCRVal (par (r • x)))) _ -
                pureA (spCRVal (par (r • x))) _ =
                r • (pureA (M.rmodule.smul (op η) (spCRVal (par x))) _ - pureA (spCRVal (par x)) _)
              rw [map_smul, show spCRVal (r • par x) = r • spCRVal (par x) from rfl,
                rmod_smul_comm_R M η r, map_smul, map_smul, LinearMap.smul_apply,
                LinearMap.smul_apply, smul_sub] }
        map_grading := fun p q x y ↦ by
          change pureA (M.rmodule.smul (op η) (spCRVal (par x.1))) (spCLVal P y.1) -
              pureA (spCRVal (par x.1)) (η * spCLVal P y.1) ∈ (spVarA P M).grading (p + q + -1)
          have hpx : par x.1 = (p.negOnePow : ℤ) • x.1 := koszulParity_of_mem _ x.2
          rw [hpx, show spCRVal ((p.negOnePow : ℤ) • x.1) = (p.negOnePow : ℤ) • spCRVal x.1 from rfl]
          have hsm : M.rmodule.smul (op η) ((p.negOnePow : ℤ) • spCRVal x.1) =
              (p.negOnePow : ℤ) • M.rmodule.smul (op η) (spCRVal x.1) := by
            letI := M.rmodule; have := M.isScalarTower; exact smul_comm (op η) (p.negOnePow : ℤ) _
          rw [hsm, map_zsmul, map_zsmul,
            show ((p.negOnePow : ℤ) • pureA (M.rmodule.smul (op η) (spCRVal x.1))) (spCLVal P y.1) =
              (p.negOnePow : ℤ) • pureA (M.rmodule.smul (op η) (spCRVal x.1)) (spCLVal P y.1) from rfl,
            show ((p.negOnePow : ℤ) • pureA (spCRVal x.1)) (η * spCLVal P y.1) =
              (p.negOnePow : ℤ) • pureA (spCRVal x.1) (η * spCLVal P y.1) from rfl,
            ← smul_sub]
          have hy_mem : spCLVal P y.1 ∈ D.algebra.grading q := by
            have h : spCLVal P y.1 ∈ D.algebra.grading (q - 0) := y.2 ()
            rwa [sub_zero] at h
          refine zsmul_mem (Submodule.sub_mem _ ?_ ?_) _
          · have h1 := (tensorPure (regular P.forget) (restrictScalars P.forget M)).map_grading
              (p + -1) q ⟨M.rmodule.smul (op η) (spCRVal x.1), M.smul_mem p (-1) _ _ x.2 hη_mem⟩
              ⟨spCLVal P y.1, hy_mem⟩
            convert h1 using 2; ring
          · have h2 := (tensorPure (regular P.forget) (restrictScalars P.forget M)).map_grading
              p (-1 + q) ⟨spCRVal x.1, x.2⟩
              (⟨η * spCLVal P y.1, SetLike.mul_mem_graded hη_mem hy_mem⟩ : D.algebra.grading (-1 + q))
            convert h2 using 2; ring
        map_right := fun x y t ↦ by
          change pureA (M.rmodule.smul (op η) (spCRVal (par x))) (spCLVal P y * t) -
              pureA (spCRVal (par x)) (η * (spCLVal P y * t)) =
            (spVarA P M).rmodule.smul (op t) (pureA _ (spCLVal P y) - pureA _ (η * spCLVal P y))
          rw [← mul_assoc]
          have hs : ∀ a b : (spVarA P M).M, (spVarA P M).rmodule.smul (op t) (a - b) =
              (spVarA P M).rmodule.smul (op t) a - (spVarA P M).rmodule.smul (op t) b := fun a b ↦ by
            letI := (spVarA P M).rmodule; exact smul_sub (op t) a b
          rw [hs]
          have h1 := (tensorPure (regular P.forget) (restrictScalars P.forget M)).map_right
            (M.rmodule.smul (op η) (spCRVal (par x))) (spCLVal P y) t
          have h2 := (tensorPure (regular P.forget) (restrictScalars P.forget M)).map_right
            (spCRVal (par x)) (η * spCLVal P y) t
          exact congrArg₂ (· - ·) h1 h2
        balance := fun p q m x y r ↦ by
          have hpx : par ((spCornerRightMod P P.v₄ M).rmodule.smul (op r.1) x.1) =
              (r.1 : R) • par x.1 := by
            have hsm : (spCornerRightMod P P.v₄ M).rmodule.smul (op r.1) x.1 = (r.1 : R) • x.1 := by
              apply idemRightVal_ext
              letI := M.rmodule; have := M.isScalarTower
              change op (algebraMap R D.algebra.A r.1) • spCRVal x.1 = (r.1 : R) • spCRVal x.1
              rw [Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, MulOpposite.op_one,
                smul_assoc, one_smul]
            rw [hsm, map_smul]
          have hly : spCLVal P (((spCornerLeftBim P).leftAction.val.action m r).v q (q + m) rfl y).1 =
              (r.1 : R) • spCLVal P y.1 := by
            have hact := idemLeftBim_leftAct D.algebra.baseHom (vertexIdempotent R P.v₅)
              (vertexIdempotent_mem_gradeBy_zero D.degree P.v₅)
              (vertexIdempotent_mul_self P.v₅)
              (liftDerivation_vertexIdempotent R D.degree D.boundary P.v₅)
              (baseHom_comm D.algebra · _) r y
            refine hact.trans ?_
            rw [show D.algebra.baseHom.toAlgebraHom r.1 = algebraMap R (pathAlgebra R (Fin n)) r.1 from rfl,
              Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
          change pureA (M.rmodule.smul (op η) (spCRVal (par ((spCornerRightMod P P.v₄ M).rmodule.smul (op r.1) x.1)))) (spCLVal P y.1) -
              pureA (spCRVal (par ((spCornerRightMod P P.v₄ M).rmodule.smul (op r.1) x.1))) (η * spCLVal P y.1) =
            pureA (M.rmodule.smul (op η) (spCRVal (par x.1))) (spCLVal P _) -
              pureA (spCRVal (par x.1)) (η * spCLVal P _)
          rw [hpx, hly]
          rw [show spCRVal ((r.1 : R) • par x.1) = (r.1 : R) • spCRVal (par x.1) from rfl,
            rmod_smul_comm_R M η r.1, map_smul, map_smul, LinearMap.smul_apply,
            LinearMap.smul_apply, mul_smul_comm, map_smul, map_smul]
        map_d := fun p x y ↦ by
          have hd_neg : ∀ z : (spVarA P M).M, (DifferentialGradedModule.shift (spVarA P M) (-1)).d z =
              -(spVarA P M).d z := fun z ↦ by
            change ((-1 : ℤ).negOnePow : ℤ) • (spVarA P M).d z = -(spVarA P M).d z
            rw [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul]
          induction y using DirectSum.Decomposition.inductionOn (spCornerLeftBim P).rightModule.grading with
          | zero =>
            change (DifferentialGradedModule.shift (spVarA P M) (-1)).d
              (pureA (M.rmodule.smul (op η) (spCRVal (par x.1))) (spCLVal P 0) -
                pureA (spCRVal (par x.1)) (η * spCLVal P 0)) = _
            rw [hd_neg, show spCLVal P 0 = 0 from rfl, mul_zero, map_zero, map_zero, sub_zero,
              map_zero, neg_zero]
            have h0d : (spCornerLeftBim P).rightModule.d 0 = 0 := map_zero _
            change 0 = (pureA _ 0 - pureA _ (η * 0)) + (p.negOnePow : ℤ) • (pureA _ (spCLVal P _) - pureA _ (η * spCLVal P _))
            rw [h0d, show spCLVal P 0 = 0 from rfl, mul_zero]
            simp only [map_zero, sub_self, smul_zero, add_zero]
          | add y₁ y₂ h₁ h₂ =>
            have hs : ∀ a b : (spCornerLeftBim P).rightModule.M,
                spCLVal P (a + b) = spCLVal P a + spCLVal P b := fun _ _ ↦ rfl
            change (DifferentialGradedModule.shift (spVarA P M) (-1)).d
              (pureA _ (spCLVal P (y₁ + y₂)) - pureA _ (η * spCLVal P (y₁ + y₂))) =
              (pureA _ (spCLVal P (y₁ + y₂)) - pureA _ (η * spCLVal P (y₁ + y₂))) +
              (p.negOnePow : ℤ) • (pureA _ (spCLVal P ((spCornerLeftBim P).rightModule.d (y₁ + y₂))) -
                pureA _ (η * spCLVal P ((spCornerLeftBim P).rightModule.d (y₁ + y₂))))
            have h1' : (DifferentialGradedModule.shift (spVarA P M) (-1)).d
              (pureA _ (spCLVal P y₁) - pureA _ (η * spCLVal P y₁)) =
              (pureA _ (spCLVal P y₁) - pureA _ (η * spCLVal P y₁)) +
              (p.negOnePow : ℤ) • (pureA _ (spCLVal P ((spCornerLeftBim P).rightModule.d y₁)) -
                pureA _ (η * spCLVal P ((spCornerLeftBim P).rightModule.d y₁))) := h₁
            have h2' : (DifferentialGradedModule.shift (spVarA P M) (-1)).d
              (pureA _ (spCLVal P y₂) - pureA _ (η * spCLVal P y₂)) =
              (pureA _ (spCLVal P y₂) - pureA _ (η * spCLVal P y₂)) +
              (p.negOnePow : ℤ) • (pureA _ (spCLVal P ((spCornerLeftBim P).rightModule.d y₂)) -
                pureA _ (η * spCLVal P ((spCornerLeftBim P).rightModule.d y₂))) := h₂
            simp only [hd_neg] at h1' h2' ⊢
            rw [hs, map_add (spCornerLeftBim P).rightModule.d, hs]
            simp only [mul_add, map_add, map_sub, neg_sub, smul_sub, smul_add]
            have hsum := congrArg₂ (· + ·) h1' h2'
            simp only [map_sub, neg_sub, smul_sub, smul_add] at hsum
            calc (spVarA P M).d (pureA _ (η * spCLVal P y₁)) + (spVarA P M).d (pureA _ (η * spCLVal P y₂)) -
                  ((spVarA P M).d (pureA _ (spCLVal P y₁)) + (spVarA P M).d (pureA _ (spCLVal P y₂)))
                = ((spVarA P M).d (pureA _ (η * spCLVal P y₁)) - (spVarA P M).d (pureA _ (spCLVal P y₁))) +
                  ((spVarA P M).d (pureA _ (η * spCLVal P y₂)) - (spVarA P M).d (pureA _ (spCLVal P y₂))) := by abel
              _ = _ := by rw [hsum]; abel
          | @homogeneous q y =>
          have hpx : par x.1 = (p.negOnePow : ℤ) • x.1 := koszulParity_of_mem _ x.2
          have hpdx : par ((spCornerRightMod P P.v₄ M).d x.1) =
              ((p + 1).negOnePow : ℤ) • (spCornerRightMod P P.v₄ M).d x.1 :=
            koszulParity_of_mem _ ((spCornerRightMod P P.v₄ M).d_mem p x.1 x.2)
          have hdy : spCLVal P ((spCornerLeftBim P).rightModule.d y.1) = D.algebra.d (spCLVal P y.1) := by
            change TwistCol.ent (spCLData P) ((TwistCol.module (spCLData P)).d y.1) () = _
            rw [TwistCol.ent_d]
            change ∑ _ : PUnit, (0 : D.algebra.A) * _ + ((0 : ℤ).negOnePow : ℤ) • D.algebra.d _ = _
            simp
          have hsign_p1 : ((p + 1).negOnePow : ℤ) = -(p.negOnePow : ℤ) := by
            rw [Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]
          have hsign_pm1 : ((p + -1).negOnePow : ℤ) = -(p.negOnePow : ℤ) := by
            rw [Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one, Units.val_mul, Units.val_neg,
              Units.val_one, mul_neg_one]
          change (DifferentialGradedModule.shift (spVarA P M) (-1)).d
            (pureA (M.rmodule.smul (op η) (spCRVal (par x.1))) (spCLVal P y.1) -
              pureA (spCRVal (par x.1)) (η * spCLVal P y.1)) =
            (pureA (M.rmodule.smul (op η) (spCRVal (par ((spCornerRightMod P P.v₄ M).d x.1)))) (spCLVal P y.1) -
              pureA (spCRVal (par ((spCornerRightMod P P.v₄ M).d x.1))) (η * spCLVal P y.1)) +
            (p.negOnePow : ℤ) • (pureA (M.rmodule.smul (op η) (spCRVal (par x.1))) (spCLVal P ((spCornerLeftBim P).rightModule.d y.1)) -
              pureA (spCRVal (par x.1)) (η * spCLVal P ((spCornerLeftBim P).rightModule.d y.1)))
          rw [hd_neg, hpx, hpdx, hdy, hsign_p1]
          have hy_mem : spCLVal P y.1 ∈ D.algebra.grading q := by
            have h : spCLVal P y.1 ∈ D.algebra.grading (q - 0) := y.2 ()
            rwa [sub_zero] at h
          have hdx_val : spCRVal ((spCornerRightMod P P.v₄ M).d x.1) = M.d (spCRVal x.1) := rfl
          set xv : M.M := spCRVal x.1
          set sv : D.algebra.A := spCLVal P y.1
          letI := M.rmodule; letI := M.isScalarTower
          have hd1 : (spVarA P M).d (pureA (op η • xv) sv) =
              pureA (op η • M.d xv + (p.negOnePow : ℤ) • (op (D.algebra.d η) • xv)) sv +
                ((p + -1).negOnePow : ℤ) • pureA (op η • xv) (D.algebra.d sv) := by
            rw [(tensorPure (regular P.forget) (restrictScalars P.forget M)).map_d (p + -1)
              ⟨op η • xv, M.smul_mem p (-1) xv η x.2 hη_mem⟩ sv]
            congr 1; congr 1
            rw [show (restrictScalars P.forget M).d (op η • xv) = M.d (op η • xv) from rfl,
              M.leibniz p (-1) xv η x.2 hη_mem]
          have hd2 : (spVarA P M).d (pureA xv (η * sv)) =
              pureA (M.d xv) (η * sv) +
                (p.negOnePow : ℤ) • pureA xv (D.algebra.d η * sv - η * D.algebra.d sv) := by
            rw [(tensorPure (regular P.forget) (restrictScalars P.forget M)).map_d p ⟨xv, x.2⟩ (η * sv)]
            congr 1; congr 1; congr 1
            rw [show (regular P.forget).rightModule.d (η * sv) = D.algebra.d (η * sv) from rfl,
              D.algebra.leibniz (-1) q η sv hη_mem hy_mem, Int.negOnePow_neg, Int.negOnePow_one,
              Units.val_neg, Units.val_one, neg_one_zsmul, sub_eq_add_neg]
          have hbal_dη : pureA (op (D.algebra.d η) • xv) sv = pureA xv (D.algebra.d η * sv) := by
            rw [hη_d]; exact tensorPure_balance_regular P.forget (restrictScalars P.forget M) xv P.b sv
          rw [show spCRVal ((p.negOnePow : ℤ) • x.1) = (p.negOnePow : ℤ) • xv from rfl,
            show spCRVal ((-(p.negOnePow : ℤ)) • (spCornerRightMod P P.v₄ M).d x.1) =
              (-(p.negOnePow : ℤ)) • M.d xv from rfl]
          have hzapp : ∀ (c : ℤ) (a : M.M) (b : D.algebra.A),
              pureA (c • a) b = c • pureA a b := fun c a b ↦ by rw [map_zsmul]; rfl
          have hsmz : ∀ (c : ℤ) (a : M.M), M.rmodule.smul (op η) (c • a) = c • (op η • a) :=
            fun c a ↦ smul_comm (op η) c a
          have hsm_eq : ∀ a : M.M, M.rmodule.smul (op η) a = op η • a := fun _ ↦ rfl
          have hzapp' : ∀ (c : ℤ) (f : (regular P.forget).rightModule.M →ₗ[R] (spVarA P M).M)
              (b : (regular P.forget).rightModule.M), (c • f) b = c • f b := fun _ _ _ ↦ rfl
          have hneg1 : ∀ (z : (spVarA P M).M), (-1 : ℤ) • z = -z := neg_one_zsmul
          have hneg1m : ∀ (z : M.M), (-1 : ℤ) • z = -z := neg_one_zsmul
          simp only [hsmz, hsm_eq, hzapp', map_zsmul, map_sub, smul_sub,
            hd1, hd2, map_add, LinearMap.add_apply, hbal_dη, hsign_pm1, neg_smul, smul_neg,
            smul_add, smul_smul, smc_sgn_sq, one_zsmul, hneg1, hneg1m]
          simp only [show ∀ (a : M.M) (b : (regular P.forget).rightModule.M), pureA (-a) b = -pureA a b from
            fun a b ↦ by rw [map_neg]; rfl]
          rw [smul_comm (op η) (p.negOnePow : ℤ), hzapp, hzapp]
          abel }
  { toFun := base.toFun
    map_smul := base.map_smul
    map_grading := fun m z hz ↦ by
      have h := base.map_grading (m + 1) z hz
      change _ ∈ (spVarA P M).grading (m + 1 + -1) at h
      rwa [show m + 1 + -1 = m by omega] at h
    map_d := LinearMap.ext fun z ↦ by
      have h := LinearMap.congr_fun base.map_d z
      simp only [LinearMap.comp_apply] at h
      change base.toFun (((1 : ℤ).negOnePow : ℤ) • (tensorObj (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)).d z) =
        (spVarA P M).d (base.toFun z)
      rw [map_zsmul, h]
      change ((1 : ℤ).negOnePow : ℤ) • (((-1 : ℤ).negOnePow : ℤ) • (spVarA P M).d (base.toFun z)) = _
      rw [smul_smul, Int.negOnePow_one, Int.negOnePow_neg, Int.negOnePow_one]; simp }

lemma spVarAlpha_pure (M : DifferentialGradedModule.{0, 0, 0} D.algebra)
    (x : (spCornerRightMod P P.v₄ M).M) (y : (spCornerLeftBim P).rightModule.M) :
    (spVarAlpha P M).toFun
      ((tensorPure (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)).toLinearMap x y) =
    (tensorPure (regular P.forget) (restrictScalars P.forget M)).toLinearMap
      (M.rmodule.smul (op (ofArrow P.η : D.algebra.A)) (spCRVal (koszulParity (spCornerRightMod P P.v₄ M) x)))
      (spCLVal P y) -
    (tensorPure (regular P.forget) (restrictScalars P.forget M)).toLinearMap
      (spCRVal (koszulParity (spCornerRightMod P P.v₄ M) x)) ((ofArrow P.η : D.algebra.A) * spCLVal P y) :=
  bimTensorLift_pure (spCornerLeftBim P) (spCornerRightMod P P.v₄ M) _ _ x y

theorem spVarAlpha_comp_mu (M : DifferentialGradedModule.{0, 0, 0} D.algebra) :
    spVarAlpha P M ≫ spVarMu P M = 0 := by
  refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun (z : (tensorObj (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)).M) ↦ ?_)
  change (spVarMu P M).toFun ((spVarAlpha P M).toFun z) = 0
  refine bimTensor_induction (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)
    (P := fun w ↦ (spVarMu P M).toFun ((spVarAlpha P M).toFun w) = 0)
    (by simp)
    (fun a b ha hb ↦ by
      rw [show (spVarAlpha P M).toFun (a + b) = (spVarAlpha P M).toFun a + (spVarAlpha P M).toFun b from map_add _ _ _,
        map_add, ha, hb, add_zero])
    (fun r a ha ↦ by
      rw [show (spVarAlpha P M).toFun (r • a) = r • (spVarAlpha P M).toFun a from map_smul _ _ _,
        map_smul, ha, smul_zero]) (fun x y ↦ ?_) z
  rw [spVarAlpha_pure, map_sub, spVarMu_pure, spVarMu_pure]
  letI := M.rmodule
  set px : M.M := spCRVal (koszulParity (spCornerRightMod P P.v₄ M) x)
  change op (spCLVal P y) • (op (ofArrow P.η : D.algebra.A) • px) -
    op ((ofArrow P.η : D.algebra.A) * spCLVal P y) • px = 0
  rw [← mul_smul, ← MulOpposite.op_mul, sub_self]

/-- Recursive path formula for the `R`-linear retraction `spVarA P M →ₗ[R] spVarK P M`. -/
def spRetPath (M : DifferentialGradedModule.{0, 0, 0} D.algebra) :
    ∀ {a b : Fin n}, Quiver.Path a b → M.M →ₗ[R] (tensorObj (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)).M
  | _, _, .nil => 0
  | a, _, .cons q e =>
    if he : isPin e = true then
      let q' : Quiver.Path a P.v₅ := (P.isPin_unique e he).choose ▸ q
      let yq : (spCornerLeftBim P).rightModule.M :=
        spCLMk P (ofPath ⟨a, P.v₅, q'⟩) (vertexIdempotent_mul_ofPath q')
      let mkX (m : M.M) : (spCornerRightMod P P.v₄ M).M :=
        spCRMk P P.v₄ (M.rmodule.smul (op (vertexIdempotent R P.v₄)) (koszulParity M m))
          ((M.rmodule.mul_smul (op (vertexIdempotent R P.v₄)) (op (vertexIdempotent R P.v₄))
            (koszulParity M m)).symm.trans (congrArg (fun (a : D.algebra.Aᵐᵒᵖ) ↦ M.rmodule.smul a (koszulParity M m)) (by
            rw [← MulOpposite.op_mul, vertexIdempotent_mul_self])))
      { toFun := fun m ↦
          -((tensorPure (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)).toLinearMap (mkX m) yq) +
          spRetPath M q (M.rmodule.smul (op (ofArrow e : D.algebra.A)) m)
        map_add' := fun m₁ m₂ ↦ by
          dsimp only
          have h1 : mkX (m₁ + m₂) = mkX m₁ + mkX m₂ := by
            apply idemRightVal_ext
            change M.rmodule.smul _ (koszulParity M (m₁ + m₂)) = _
            rw [map_add]; exact M.rmodule.smul_add _ _ _
          have h2 : M.rmodule.smul (op (ofArrow e : D.algebra.A)) (m₁ + m₂) =
              M.rmodule.smul (op (ofArrow e : D.algebra.A)) m₁ +
              M.rmodule.smul (op (ofArrow e : D.algebra.A)) m₂ := M.rmodule.smul_add _ _ _
          rw [h1, h2, map_add, map_add, LinearMap.add_apply]; abel
        map_smul' := fun r m ↦ by
          dsimp only
          have h1 : mkX (r • m) = r • mkX m := by
            apply idemRightVal_ext
            change M.rmodule.smul _ (koszulParity M (r • m)) = r • M.rmodule.smul _ (koszulParity M m)
            rw [map_smul]; exact rmod_smul_comm_R M (vertexIdempotent R P.v₄) r _
          have h2 : M.rmodule.smul (op (ofArrow e : D.algebra.A)) (r • m) =
              r • M.rmodule.smul (op (ofArrow e : D.algebra.A)) m := rmod_smul_comm_R M (ofArrow e) r m
          rw [h1, h2, map_smul, map_smul, LinearMap.smul_apply]
          simp only [RingHom.id_apply, smul_add, smul_neg] }
    else
      (spRetPath M q).comp
        ({ toFun := fun m ↦ M.rmodule.smul (op (ofArrow e : D.algebra.A)) m
           map_add' := fun m₁ m₂ ↦ M.rmodule.smul_add _ _ _
           map_smul' := fun r m ↦ rmod_smul_comm_R M (ofArrow e) r m } : M.M →ₗ[R] M.M)

private lemma spRetPath_mem (M : DifferentialGradedModule.{0, 0, 0} D.algebra)
    {a b : Fin n} (p : Quiver.Path a b) (d : ℤ) (m : M.M) (hm : m ∈ M.grading d) :
    spRetPath P M p m ∈
      (tensorObj (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)).grading (d + p.addWeight D.degree + 1) := by
  induction p generalizing d m with
  | nil => simp only [spRetPath, LinearMap.zero_apply]; exact Submodule.zero_mem _
  | @cons b c q e ih =>
    simp only [spRetPath]
    split_ifs with he
    · obtain ⟨hb, hc, heq⟩ := P.isPin_unique e he
      subst hb; subst hc; subst heq
      dsimp only
      refine Submodule.add_mem _ (Submodule.neg_mem _ ?_) ?_
      · have hx : spCRMk P P.v₄ (M.rmodule.smul (op (vertexIdempotent R P.v₄)) (koszulParity M m))
            ((M.rmodule.mul_smul (op (vertexIdempotent R P.v₄)) (op (vertexIdempotent R P.v₄))
              (koszulParity M m)).symm.trans (congrArg (fun a ↦ M.rmodule.smul a _) (by
              rw [← MulOpposite.op_mul, vertexIdempotent_mul_self]))) ∈
            (spCornerRightMod P P.v₄ M).grading d := by
          change M.rmodule.smul (op (vertexIdempotent R P.v₄)) (koszulParity M m) ∈ M.grading d
          rw [koszulParity_of_mem M hm]
          letI := M.rmodule; have := M.isScalarTower
          rw [show SMul.smul (op (vertexIdempotent R P.v₄)) ((d.negOnePow : ℤ) • m) =
            (d.negOnePow : ℤ) • (op (vertexIdempotent R P.v₄) • m) from smul_comm _ _ _]
          refine zsmul_mem ?_ _
          simpa using M.smul_mem d 0 m (vertexIdempotent R P.v₄) hm (vertexIdempotent_mem_gradeBy_zero D.degree P.v₄)
        have h1 := (tensorPure (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)).map_grading d
          (q.addWeight D.degree) ⟨_, hx⟩
          ⟨spCLMk P (ofPath ⟨_, P.v₅, q⟩) (vertexIdempotent_mul_ofPath q), fun () ↦ by
            have hq : (ofPath ⟨_, P.v₅, q⟩ : D.algebra.A) ∈ D.algebra.grading (q.addWeight D.degree) :=
              ofPath_mem_gradeBy D.degree ⟨_, P.v₅, q⟩
            change (ofPath ⟨_, P.v₅, q⟩ : D.algebra.A) ∈ D.algebra.grading (q.addWeight D.degree - 0)
            rwa [sub_zero]⟩
        convert h1 using 2; simp only [Quiver.Path.addWeight_cons, P.η_deg]; ring
      · have h2 := ih (d + D.degree P.η) _ (M.smul_mem d _ m (ofArrow P.η) hm (ofArrow_mem_gradeBy D.degree P.η))
        convert h2 using 2; simp only [Quiver.Path.addWeight_cons]; ring
    · have h2 := ih (d + D.degree e) _ (M.smul_mem d _ m _ hm (ofArrow_mem_gradeBy D.degree e))
      convert h2 using 2; simp only [Quiver.Path.addWeight_cons]; ring

private lemma spRetPath_idem (M : DifferentialGradedModule.{0, 0, 0} D.algebra)
    {a b : Fin n} (p : Quiver.Path a b) (v : Fin n) (m : M.M) :
    spRetPath P M p (M.rmodule.smul (op (vertexIdempotent R v)) m) =
      if b = v then spRetPath P M p m else 0 := by
  cases p with
  | nil => simp [spRetPath]
  | cons q e =>
    have hpar_v : koszulParity M (M.rmodule.smul (op (vertexIdempotent R v)) m) =
        M.rmodule.smul (op (vertexIdempotent R v)) (koszulParity M m) := by
      induction m using DirectSum.Decomposition.inductionOn M.grading with
      | zero =>
        change koszulParity M (M.rmodule.smul _ 0) = M.rmodule.smul _ (koszulParity M 0)
        rw [show M.rmodule.smul (op (vertexIdempotent R v)) (0 : M.M) = 0 from M.rmodule.smul_zero _,
          map_zero, show M.rmodule.smul (op (vertexIdempotent R v)) (0 : M.M) = 0 from M.rmodule.smul_zero _]
      | add x y hx hy =>
        change koszulParity M (M.rmodule.smul _ (x + y)) = M.rmodule.smul _ (koszulParity M (x + y))
        rw [show M.rmodule.smul (op (vertexIdempotent R v)) (x + y) =
            M.rmodule.smul (op (vertexIdempotent R v)) x + M.rmodule.smul (op (vertexIdempotent R v)) y from
            M.rmodule.smul_add _ _ _, map_add, map_add, hx, hy]
        exact (M.rmodule.smul_add _ _ _).symm
      | @homogeneous d x =>
        have hxm : M.rmodule.smul (op (vertexIdempotent R v)) x.1 ∈ M.grading d := by
          have h := M.smul_mem d 0 x.1 (vertexIdempotent R v) x.2
            (vertexIdempotent_mem_gradeBy_zero D.degree v)
          rwa [add_zero] at h
        rw [koszulParity_of_mem M x.2, koszulParity_of_mem M hxm]
        letI := M.rmodule; have := M.isScalarTower
        exact (smul_comm _ _ _).symm
    have hsm_mul : ∀ (x y : D.algebra.A) (z : M.M),
        M.rmodule.smul (op y) (M.rmodule.smul (op x) z) = M.rmodule.smul (op (x * y)) z := fun x y z ↦ by
      rw [MulOpposite.op_mul]; exact (M.rmodule.mul_smul _ _ _).symm
    simp only [spRetPath]
    by_cases he : isPin e = true
    · rw [dite_eq_left he]
      obtain ⟨hb, hc, heq⟩ := P.isPin_unique e he; subst hb; subst hc; subst heq
      by_cases hbv : P.v₄ = v
      · subst hbv; rw [ite_eq_left rfl]; simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [hsm_mul, vertexIdempotent_mul_ofArrow, ite_eq_left rfl]
        refine congrArg (· + _) (congrArg (- ·) (congrArg (fun x ↦
          (tensorPure (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)).toLinearMap x
            (spCLMk P (ofPath ⟨a, P.v₅, q⟩) _)) (idemRightVal_ext ?_)))
        change M.rmodule.smul _ (koszulParity M (M.rmodule.smul _ m)) = _
        rw [hpar_v, hsm_mul, vertexIdempotent_mul_self]
        rfl
      · rw [ite_eq_right hbv]; simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [hsm_mul, vertexIdempotent_mul_ofArrow, ite_eq_right hbv,
          MulOpposite.op_zero, show M.rmodule.smul (0 : D.algebra.Aᵐᵒᵖ) m = 0 from M.rmodule.zero_smul m,
          map_zero, add_zero]
        have hz : spCRMk P P.v₄ (M.rmodule.smul (op (vertexIdempotent R P.v₄))
            (koszulParity M (M.rmodule.smul (op (vertexIdempotent R v)) m)))
            ((M.rmodule.mul_smul (op (vertexIdempotent R P.v₄)) (op (vertexIdempotent R P.v₄)) _).symm.trans
              (congrArg (fun a ↦ M.rmodule.smul a _) (by rw [← MulOpposite.op_mul, vertexIdempotent_mul_self]))) = 0 := by
          apply idemRightVal_ext
          change M.rmodule.smul _ (koszulParity M (M.rmodule.smul _ m)) = 0
          rw [hpar_v, hsm_mul, vertexIdempotent_mul_vertexIdempotent_of_ne (Ne.symm hbv),
            MulOpposite.op_zero]; exact M.rmodule.zero_smul _
        rw [hz, map_zero, LinearMap.zero_apply, neg_zero]
    · rw [dite_eq_right he]
      change spRetPath P M q (M.rmodule.smul (op (ofArrow e : D.algebra.A))
        (M.rmodule.smul (op (vertexIdempotent R v)) m)) = if _ = v then
          spRetPath P M q (M.rmodule.smul (op (ofArrow e : D.algebra.A)) m) else 0
      rw [hsm_mul, vertexIdempotent_mul_ofArrow]
      split_ifs with hbv <;> simp_all [show M.rmodule.smul (0 : D.algebra.Aᵐᵒᵖ) m = 0 from M.rmodule.zero_smul m]

private lemma spRetPath_comp_pinFree (M : DifferentialGradedModule.{0, 0, 0} D.algebra)
    {a b c : Fin n} (p : Quiver.Path a b) (q : Quiver.Path b c) (hq : pinCount isPin q = 0) (m : M.M) :
    spRetPath P M (p.comp q) m = spRetPath P M p (M.rmodule.smul (op (ofPath ⟨b, c, q⟩)) m) := by
  induction q generalizing m with
  | nil =>
    simp only [Quiver.Path.comp_nil]
    rw [← vertexIdempotent_eq_ofPath R b, spRetPath_idem, ite_eq_left rfl]
  | @cons d c' q' e ih =>
    have he : isPin e = false := by
      cases h' : isPin e
      · rfl
      · simp [pinCount_cons, h'] at hq
    have hq' : pinCount isPin q' = 0 := by simpa [pinCount_cons, he] using hq
    simp only [Quiver.Path.comp_cons, spRetPath, he, Bool.false_eq_true, ↓reduceDIte,
      LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, ih hq', ofPath_cons_eq]
    rw [MulOpposite.op_mul]; exact congrArg (spRetPath P M p) (M.rmodule.mul_smul _ _ _).symm

private lemma spVarAlpha_comp_spRetPath (M : DifferentialGradedModule.{0, 0, 0} D.algebra)
    {a b : Fin n} (p : Quiver.Path a b) (m : M.M) :
    (spVarAlpha P M).toFun (spRetPath P M p m) =
      (tensorPure (regular P.forget) (restrictScalars P.forget M)).toLinearMap m (ofPath ⟨a, b, p⟩) -
      (tensorPure (regular P.forget) (restrictScalars P.forget M)).toLinearMap
        (M.rmodule.smul (op (ofPath ⟨a, b, p⟩)) m) (1 : D.algebra.A) := by
  let pureA := (tensorPure (regular P.forget) (restrictScalars P.forget M)).toLinearMap
  induction p generalizing m with
  | nil =>
    simp only [spRetPath, LinearMap.zero_apply]
    rw [show (spVarAlpha P M).toFun (0 : (spVarK P M).M) = 0 from map_zero _]
    rw [← vertexIdempotent_eq_ofPath R a, ← P.forget_idem a, ← mul_one (P.forget.toAlgebraHom (P.idem a)),
      ← tensorPure_balance_regular P.forget (restrictScalars P.forget M) m (P.idem a) (1 : D.algebra.A),
      mul_one]
    change (0 : (spVarA P M).M) = pureA (M.rmodule.smul (op (P.forget.toAlgebraHom (P.idem a))) m) (1 : D.algebra.A) -
      pureA (M.rmodule.smul (op (P.forget.toAlgebraHom (P.idem a))) m) (1 : D.algebra.A)
    exact (sub_self _).symm
  | @cons b c q e ih =>
    simp only [spRetPath]
    split_ifs with he
    · obtain ⟨hb, hc, heq⟩ := P.isPin_unique e he; subst hb; subst hc; subst heq
      set xq := spCRMk P P.v₄ (M.rmodule.smul (op (vertexIdempotent R P.v₄)) (koszulParity M m)) _
      set yq := spCLMk P (ofPath ⟨a, P.v₅, q⟩) (vertexIdempotent_mul_ofPath q)
      change (spVarAlpha P M).toFun (-((tensorPure (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)).toLinearMap xq yq) +
        spRetPath P M q (M.rmodule.smul (op (ofArrow P.η : D.algebra.A)) m)) = _
      rw [show (spVarAlpha P M).toFun (-((tensorPure (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)).toLinearMap xq yq) +
          spRetPath P M q (M.rmodule.smul (op (ofArrow P.η : D.algebra.A)) m)) =
          -((spVarAlpha P M).toFun ((tensorPure (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)).toLinearMap xq yq)) +
          (spVarAlpha P M).toFun (spRetPath P M q (M.rmodule.smul (op (ofArrow P.η : D.algebra.A)) m)) from
          (map_add _ _ _).trans (congrArg (· + _) (map_neg _ _)),
        spVarAlpha_pure, ih]
      have hpar_comm_mk : ∀ (u : M.M) (hu : M.rmodule.smul (op (vertexIdempotent R P.v₄)) u = u),
          spCRVal (koszulParity (spCornerRightMod P P.v₄ M) (spCRMk P P.v₄ u hu)) = koszulParity M u := by
        intro u hu
        have hgen : ∀ z : (spCornerRightMod P P.v₄ M).M,
            spCRVal (koszulParity (spCornerRightMod P P.v₄ M) z) = koszulParity M (spCRVal z) := fun z ↦ by
          induction z using DirectSum.Decomposition.inductionOn (spCornerRightMod P P.v₄ M).grading with
          | zero =>
          simp only [map_zero]
          change (0 : M.M) = koszulParity M 0
          exact (map_zero _).symm
          | add a b ha hb =>
            simp only [map_add, show spCRVal (_ + _) = spCRVal _ + spCRVal _ from rfl, ha, hb]
          | @homogeneous d a =>
            rw [koszulParity_of_mem _ a.2, koszulParity_of_mem M (show spCRVal a.1 ∈ M.grading d from a.2)]; rfl
        exact hgen (spCRMk P P.v₄ u hu)
      have hpar2 : spCRVal (koszulParity (spCornerRightMod P P.v₄ M) xq) =
          M.rmodule.smul (op (vertexIdempotent R P.v₄)) m := by
        rw [hpar_comm_mk]
        induction m using DirectSum.Decomposition.inductionOn M.grading with
        | zero =>
          simp only [map_zero, show M.rmodule.smul (op (vertexIdempotent R P.v₄)) (0 : M.M) = 0 from M.rmodule.smul_zero _]
        | add a b ha hb =>
          rw [map_add, show M.rmodule.smul (op (vertexIdempotent R P.v₄)) (koszulParity M a + koszulParity M b) =
              M.rmodule.smul (op (vertexIdempotent R P.v₄)) (koszulParity M a) +
              M.rmodule.smul (op (vertexIdempotent R P.v₄)) (koszulParity M b) from M.rmodule.smul_add _ _ _,
            map_add, ha, hb,
            show M.rmodule.smul (op (vertexIdempotent R P.v₄)) (a + b) =
              M.rmodule.smul (op (vertexIdempotent R P.v₄)) a +
              M.rmodule.smul (op (vertexIdempotent R P.v₄)) b from M.rmodule.smul_add _ _ _]
        | @homogeneous d a =>
          have hmem_a : M.rmodule.smul (op (vertexIdempotent R P.v₄)) a.1 ∈ M.grading d := by
            have h := M.smul_mem d 0 a.1 (vertexIdempotent R P.v₄) a.2
              (vertexIdempotent_mem_gradeBy_zero D.degree P.v₄)
            rwa [add_zero] at h
          rw [koszulParity_of_mem M a.2,
            show M.rmodule.smul (op (vertexIdempotent R P.v₄)) ((d.negOnePow : ℤ) • a.1) =
              (d.negOnePow : ℤ) • M.rmodule.smul (op (vertexIdempotent R P.v₄)) a.1 from by
                letI := M.rmodule; exact smul_comm _ _ _,
            map_zsmul, koszulParity_of_mem M hmem_a,
            smul_smul, smc_sgn_sq, one_zsmul]
      rw [hpar2]
      have hsm1 : M.rmodule.smul (op (ofArrow P.η : D.algebra.A))
            (M.rmodule.smul (op (vertexIdempotent R P.v₄)) m) =
          M.rmodule.smul (op (ofArrow P.η : D.algebra.A)) m := by
        rw [show M.rmodule.smul (op (ofArrow P.η : D.algebra.A)) (M.rmodule.smul (op (vertexIdempotent R P.v₄)) m) =
          M.rmodule.smul (op (vertexIdempotent R P.v₄ * ofArrow P.η : D.algebra.A)) m from by
            rw [MulOpposite.op_mul]; exact (M.rmodule.mul_smul _ _ _).symm,
          vertexIdempotent_mul_ofArrow, if_pos rfl]
      have hsm2 : pureA (M.rmodule.smul (op (vertexIdempotent R P.v₄)) m)
            ((ofArrow P.η : D.algebra.A) * spCLVal P yq) =
          pureA m (ofPath ⟨a, P.v₄, q.cons P.η⟩) := by
        rw [← P.forget_idem P.v₄]
        exact (tensorPure_balance_regular P.forget (restrictScalars P.forget M) m (P.idem P.v₄) _).trans (by
          rw [P.forget_idem P.v₄, ← mul_assoc, vertexIdempotent_mul_ofArrow, if_pos rfl]
          change pureA m (ofArrow P.η * ofPath ⟨a, P.v₅, q⟩) = _
          rw [← ofPath_cons_eq])
      have hsm3 : M.rmodule.smul (op (ofPath ⟨a, P.v₅, q⟩))
            (M.rmodule.smul (op (ofArrow P.η : D.algebra.A)) m) =
          M.rmodule.smul (op (ofPath ⟨a, P.v₄, q.cons P.η⟩)) m := by
        rw [ofPath_cons_eq, MulOpposite.op_mul]; exact (M.rmodule.mul_smul _ _ _).symm
      rw [hsm1, hsm2, hsm3]
      change -(pureA (M.rmodule.smul (op (ofArrow P.η : D.algebra.A)) m) (ofPath ⟨a, P.v₅, q⟩) -
        pureA m (ofPath ⟨a, P.v₄, q.cons P.η⟩)) +
        (pureA (M.rmodule.smul (op (ofArrow P.η : D.algebra.A)) m) (ofPath ⟨a, P.v₅, q⟩) -
        pureA (M.rmodule.smul (op (ofPath ⟨a, P.v₄, q.cons P.η⟩)) m) (1 : D.algebra.A)) = _
      abel
    · change (spVarAlpha P M).toFun (spRetPath P M q (M.rmodule.smul (op (ofArrow e : D.algebra.A)) m)) = _
      rw [ih]
      have he' := Bool.eq_false_iff.mpr he
      have hbal : pureA (M.rmodule.smul (op (ofArrow e : D.algebra.A)) m) (ofPath ⟨a, b, q⟩) =
          pureA m (ofPath ⟨a, c, q.cons e⟩) := by
        rw [← P.forget_liftArrow e he']
        exact (tensorPure_balance_regular P.forget (restrictScalars P.forget M) m (P.liftArrow e he')
          (ofPath ⟨a, b, q⟩)).trans (by rw [P.forget_liftArrow e he', ← ofPath_cons_eq])
      rw [hbal, show M.rmodule.smul (op (ofPath ⟨a, b, q⟩)) (M.rmodule.smul (op (ofArrow e : D.algebra.A)) m) =
        M.rmodule.smul (op (ofPath ⟨a, c, q.cons e⟩)) m from by
          rw [ofPath_cons_eq, MulOpposite.op_mul]; exact (M.rmodule.mul_smul _ _ _).symm]

/-- **Exactness of the single-pin variation sequence** `0 → spVarK P M → spVarA P M → M → 0`
in every degree. -/
theorem spVarSES_exact (M : DifferentialGradedModule.{0, 0, 0} D.algebra) :
    Function.Injective (spVarAlpha P M).toFun ∧
    (∀ (n : ℤ) (m : M.M), m ∈ M.grading n →
      ∃ l ∈ (spVarA P M).grading n, (spVarMu P M).toFun l = m) ∧
    (∀ (n : ℤ) (z : (spVarA P M).M), z ∈ (spVarA P M).grading n →
      (spVarMu P M).toFun z = 0 →
      ∃ w ∈ (spVarK P M).grading n, (spVarAlpha P M).toFun w = z) := by
  let pureA := (tensorPure (regular P.forget) (restrictScalars P.forget M)).toLinearMap
  let bil : (restrictScalars P.forget M).M →ₗ[R] D.algebra.A →ₗ[R]
      (forgetToBaseMod (spVarK P M)).M :=
    { toFun := fun m ↦ liftLinear R fun p ↦ spRetPath P M p.2.2 m
      map_add' := fun m₁ m₂ ↦ LinearMap.ext fun s ↦ by
        let f (m : M.M) : pathAlgebra R (Fin n) →ₗ[R] (spVarK P M).M :=
          liftLinear R fun p ↦ spRetPath P M p.2.2 m
        change f (m₁ + m₂) s = f m₁ s + f m₂ s
        induction s using induction_linear with
        | zero => simp
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; abel
        | single p c => rw [single_eq_smul_ofPath, map_smul, map_smul, map_smul]; simp only [f,
            liftLinear_ofPath]; exact (congrArg (c • ·) (map_add (spRetPath P M p.2.2) m₁ m₂)).trans (smul_add c _ _)
      map_smul' := fun r m ↦ LinearMap.ext fun s ↦ by
        let f (m : M.M) : pathAlgebra R (Fin n) →ₗ[R] (spVarK P M).M :=
          liftLinear R fun p ↦ spRetPath P M p.2.2 m
        change f (r • m) s = r • f m s
        induction s using induction_linear with
        | zero => simp
        | add a b ha hb => rw [map_add, map_add, ha, hb, smul_add]
        | single p c => rw [single_eq_smul_ofPath, map_smul, map_smul]; simp only [f,
            liftLinear_ofPath]; exact (congrArg (c • ·) (map_smul (spRetPath P M p.2.2) r m)).trans (smul_comm c r _) }
  obtain ⟨ret, hret_gr, hret_pure⟩ := exists_liftTensorGradedBilR P.forget (restrictScalars P.forget M)
    (forgetToBaseMod (spVarK P M)) bil
    (fun p q m s hm hs ↦ by
      change (liftLinear R fun t ↦ spRetPath P M t.2.2 m) s ∈ (spVarK P M).grading (p + q)
      rw [← (pathAlgebraBasis R (Fin n)).linearCombination_repr s,
        Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun t ht ↦ ?_
      rw [coe_pathAlgebraBasis, map_smul, liftLinear_ofPath]
      have hdeg : t.2.2.addWeight D.degree = q := mem_gradeBy_iff.mp hs t ht
      rw [← hdeg]; exact Submodule.smul_mem _ _ (spRetPath_mem P M t.2.2 p m hm))
    (fun b m s ↦ by
      induction s using induction_linear with
      | zero => simp
      | add a c ha hc =>
        change (bil _) (a + c) = (bil m) (P.forget.toAlgebraHom b * (a + c))
        rw [mul_add, map_add, map_add, ha, hc]
      | single t c =>
        change (bil (M.rmodule.smul (op (P.forget.toAlgebraHom b)) m)) (single t c) =
          (bil m) (P.forget.toAlgebraHom b * single t c)
        rw [single_eq_smul_ofPath, mul_smul_comm, map_smul, map_smul,
          show bil (M.rmodule.smul (op (P.forget.toAlgebraHom b)) m) (ofPath t) =
            spRetPath P M t.2.2 (M.rmodule.smul (op (P.forget.toAlgebraHom b)) m) from liftLinear_ofPath R _ t,
          show bil m (P.forget.toAlgebraHom b * ofPath t) =
            (liftLinear R fun u ↦ spRetPath P M u.2.2 m) (P.forget.toAlgebraHom b * ofPath t) from rfl]
        congr 1
        let sub : Submodule R (pathAlgebra R (Fin n)) :=
          { carrier := { x | spRetPath P M t.2.2 (M.rmodule.smul (op x) m) =
              (liftLinear R fun u ↦ spRetPath P M u.2.2 m) (x * ofPath t) }
            zero_mem' := by
              change spRetPath P M t.2.2 (M.rmodule.smul (op (0 : D.algebra.A)) m) =
                (liftLinear R fun u ↦ spRetPath P M u.2.2 m) (0 * ofPath t)
              rw [MulOpposite.op_zero, zero_mul, map_zero,
                show M.rmodule.smul (0 : D.algebra.Aᵐᵒᵖ) m = 0 from M.rmodule.zero_smul m, map_zero]
            add_mem' := fun hx hy ↦ by
              change spRetPath P M t.2.2 (M.rmodule.smul (op (_ + _)) m) = _
              rw [MulOpposite.op_add,
                show M.rmodule.smul (op _ + op _) m = M.rmodule.smul (op _) m + M.rmodule.smul (op _) m from
                  M.rmodule.add_smul _ _ _, map_add, add_mul, map_add, hx, hy]
            smul_mem' := fun r x hx ↦ by
              change spRetPath P M t.2.2 (M.rmodule.smul (op (r • x)) m) = _
              rw [MulOpposite.op_smul,
                show M.rmodule.smul (r • op x) m = r • M.rmodule.smul (op x) m from
                  M.isScalarTower.smul_assoc r (op x) m, map_smul, smul_mul_assoc, map_smul, hx] }
        exact isPinFree_induction sub (fun q hq ↦ by
          rcases t with ⟨a, b', p'⟩; rcases q with ⟨i₀, j₀, q'⟩
          change spRetPath P M p' (M.rmodule.smul (op (ofPath ⟨i₀, j₀, q'⟩)) m) =
            (liftLinear R fun u ↦ spRetPath P M u.2.2 m) (ofPath ⟨i₀, j₀, q'⟩ * ofPath ⟨a, b', p'⟩)
          by_cases hbi : b' = i₀
          · subst hbi; rw [ofPath_mul_ofPath_of_comp, liftLinear_ofPath,
              spRetPath_comp_pinFree P M p' q' hq]
          · rw [ofPath_mul_ofPath_of_not_composable (by dsimp; exact hbi), map_zero,
              ← ofPath_mul_vertexIdempotent q',
              show M.rmodule.smul (op (ofPath ⟨i₀, j₀, q'⟩ * vertexIdempotent R i₀)) m =
                M.rmodule.smul (op (vertexIdempotent R i₀)) (M.rmodule.smul (op (ofPath ⟨i₀, j₀, q'⟩)) m) from by
                  rw [MulOpposite.op_mul]; exact M.rmodule.mul_smul _ _ _,
              spRetPath_idem, if_neg hbi])
          (P.forget_isPinFree b))
  have hret_ofPath : ∀ m (t : TauCeti.Quiver.TotalPath (Fin n)),
      ret (pureA m (ofPath t)) = spRetPath P M t.2.2 m := fun m t ↦
    (hret_pure m (ofPath t)).trans (liftLinear_ofPath R _ t)
  refine ⟨?_, ?_, ?_⟩
  · -- Injectivity: `ret ∘ spVarAlpha = id`
    suffices hli : ∀ w, ret ((spVarAlpha P M).toFun w) = w from
      fun w₁ w₂ h ↦ by rw [← hli w₁, ← hli w₂, h]
    intro (w : (tensorObj (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)).M)
    refine bimTensor_induction (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)
      (P := fun w ↦ ret ((spVarAlpha P M).toFun w) = w)
      (by simp) (fun a b ha hb ↦ by
        rw [show (spVarAlpha P M).toFun (a + b) = (spVarAlpha P M).toFun a + (spVarAlpha P M).toFun b from map_add _ _ _,
          map_add, ha, hb])
      (fun r a ha ↦ by
        rw [show (spVarAlpha P M).toFun (r • a) = r • (spVarAlpha P M).toFun a from map_smul _ _ _,
          map_smul, ha]) (fun x y ↦ ?_) w
    rw [spVarAlpha_pure, map_sub]
    set px : M.M := spCRVal (koszulParity _ x)
    set s : D.algebra.A := spCLVal P y
    have hs : (vertexIdempotent R P.v₅ : pathAlgebra R (Fin n)) * s = s := (show TwistCol.sub _ from y).2 ()
    have hpx_par : spCRMk P P.v₄ (M.rmodule.smul (op (vertexIdempotent R P.v₄)) (koszulParity M px))
        ((M.rmodule.mul_smul (op (vertexIdempotent R P.v₄)) (op (vertexIdempotent R P.v₄)) _).symm.trans
          (congrArg (fun a ↦ M.rmodule.smul a _) (by rw [← MulOpposite.op_mul, vertexIdempotent_mul_self]))) = x := by
      refine idemRightVal_ext ?_
      change M.rmodule.smul (op (vertexIdempotent R P.v₄)) (koszulParity M px) = spCRVal x
      have hpar2 : koszulParity M px = spCRVal x := by
        induction x using DirectSum.Decomposition.inductionOn (spCornerRightMod P P.v₄ M).grading with
        | zero =>
          simp only [px, map_zero, show spCRVal (0 : (spCornerRightMod P P.v₄ M).M) = 0 from rfl]
        | add a b ha hb =>
          simp only [px, map_add, show spCRVal (_ + _) = spCRVal _ + spCRVal _ from rfl] at ha hb ⊢
          rw [ha, hb]
        | @homogeneous d a =>
          simp only [px]
          rw [koszulParity_of_mem _ a.2,
            show spCRVal ((d.negOnePow : ℤ) • a.1) = (d.negOnePow : ℤ) • spCRVal a.1 from rfl,
            map_zsmul, koszulParity_of_mem M (show spCRVal a.1 ∈ M.grading d from a.2),
            smul_smul, smc_sgn_sq, one_zsmul]
      rw [hpar2]; exact (show idemRightSub M _ from x).2
    have hy_eq : ∀ {a : Fin n} (q : Quiver.Path a P.v₅),
        ret (pureA (M.rmodule.smul (op (ofArrow P.η : D.algebra.A)) px) (ofPath ⟨a, P.v₅, q⟩)) -
          ret (pureA px ((ofArrow P.η : D.algebra.A) * ofPath ⟨a, P.v₅, q⟩)) =
        (tensorPure (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)).toLinearMap x
          (spCLMk P (ofPath ⟨a, P.v₅, q⟩) (vertexIdempotent_mul_ofPath q)) := fun q ↦ by
      rw [hret_ofPath, ← ofPath_cons_eq, hret_ofPath]
      simp only [spRetPath, P.η_pin, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk, hpx_par]
      abel
    have hs_exp : s = ∑ t ∈ ((pathAlgebraBasis R (Fin n)).repr s).support,
        ((pathAlgebraBasis R (Fin n)).repr s t) • ((vertexIdempotent R P.v₅ : pathAlgebra R (Fin n)) * ofPath t) := by
      conv_lhs => rw [← hs, ← (pathAlgebraBasis R (Fin n)).linearCombination_repr s]
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [coe_pathAlgebraBasis, mul_smul_comm]
    have hsplit : ∀ (t : TauCeti.Quiver.TotalPath (Fin n)),
        ret (pureA (M.rmodule.smul (op (ofArrow P.η : D.algebra.A)) px) (vertexIdempotent R P.v₅ * ofPath t)) -
          ret (pureA px (ofArrow P.η * (vertexIdempotent R P.v₅ * ofPath t))) =
        (tensorPure (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)).toLinearMap x
          (spCLMk P (vertexIdempotent R P.v₅ * ofPath t) (by
            change vertexIdempotent R P.v₅ * (vertexIdempotent R P.v₅ * ofPath t) = _
            rw [← mul_assoc, vertexIdempotent_mul_self])) := fun t ↦ by
      rcases t with ⟨a, b, q⟩
      by_cases hb : b = P.v₅
      · subst hb
        have hvp : (vertexIdempotent R P.v₅ : pathAlgebra R (Fin n)) * ofPath ⟨a, P.v₅, q⟩ = ofPath ⟨a, P.v₅, q⟩ :=
          vertexIdempotent_mul_ofPath q
        simpa only [hvp] using hy_eq q
      · have hvp : (vertexIdempotent R P.v₅ : pathAlgebra R (Fin n)) * ofPath ⟨a, b, q⟩ = 0 :=
          vertexIdempotent_mul_ofPath_of_ne ⟨a, b, q⟩ (by dsimp; exact Ne.symm hb)
        have hcl : spCLMk P (vertexIdempotent R P.v₅ * ofPath ⟨a, b, q⟩) (by
            change vertexIdempotent R P.v₅ * (vertexIdempotent R P.v₅ * ofPath ⟨a, b, q⟩) = _
            rw [← mul_assoc, vertexIdempotent_mul_self]) = 0 :=
          TwistCol.ent_ext _ (funext fun () ↦ hvp)
        rw [hcl, hvp, mul_zero, map_zero, map_zero, map_zero, map_zero, sub_self, map_zero]
    have hsum_eq : ret (pureA (M.rmodule.smul (op (ofArrow P.η : D.algebra.A)) px) s) -
          ret (pureA px (ofArrow P.η * s)) =
        ∑ t ∈ ((pathAlgebraBasis R (Fin n)).repr s).support,
          ((pathAlgebraBasis R (Fin n)).repr s t) •
            (tensorPure (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)).toLinearMap x
              (spCLMk P (vertexIdempotent R P.v₅ * ofPath t) (by
                change vertexIdempotent R P.v₅ * (vertexIdempotent R P.v₅ * ofPath t) = _
                rw [← mul_assoc, vertexIdempotent_mul_self])) := by
      conv_lhs => rw [hs_exp]
      rw [Finset.mul_sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [map_smul, map_smul, mul_smul_comm, map_smul, map_smul, ← smul_sub, hsplit t]
    rw [hsum_eq, show (∑ t ∈ ((pathAlgebraBasis R (Fin n)).repr s).support,
        ((pathAlgebraBasis R (Fin n)).repr s t) •
          (tensorPure (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)).toLinearMap x
            (spCLMk P (vertexIdempotent R P.v₅ * ofPath t) _)) =
        (tensorPure (spCornerLeftBim P) (spCornerRightMod P P.v₄ M)).toLinearMap x
          (∑ t ∈ ((pathAlgebraBasis R (Fin n)).repr s).support,
            ((pathAlgebraBasis R (Fin n)).repr s t) • spCLMk P (vertexIdempotent R P.v₅ * ofPath t) _) from by
          rw [map_sum]; exact Finset.sum_congr rfl fun t _ ↦ (map_smul _ _ _).symm]
    congr 1
    exact TwistCol.ent_ext _ (funext fun () ↦ by
      rw [TwistCol.ent_sum, Finset.sum_apply]
      change ∑ t ∈ ((pathAlgebraBasis R (Fin n)).repr s).support,
        ((pathAlgebraBasis R (Fin n)).repr s t) • (vertexIdempotent R P.v₅ * ofPath t) = s
      exact hs_exp.symm)
  · -- Graded surjectivity: `spVarMu (pureA m 1) = m`
    intro d m hm
    refine ⟨pureA m (1 : D.algebra.A), ?_, ?_⟩
    · have h1m : (1 : D.algebra.A) ∈ (regular P.forget).rightModule.grading 0 :=
        SetLike.one_mem_graded D.algebra.grading
      have h := (tensorPure (regular P.forget) (restrictScalars P.forget M)).map_grading d 0
        ⟨m, hm⟩ ⟨(1 : D.algebra.A), h1m⟩
      rwa [add_zero] at h
    · rw [spVarMu_pure, MulOpposite.op_one]; exact M.rmodule.one_smul m
  · -- Graded exactness at middle: `spVarAlpha (ret z) = z - pureA (spVarMu z) 1`
    have hcomp : ∀ z, (spVarAlpha P M).toFun (ret z) = z - pureA ((spVarMu P M).toFun z) (1 : D.algebra.A) := fun z ↦
      bimTensor_induction (regular P.forget) (restrictScalars P.forget M)
        (P := fun z ↦ (spVarAlpha P M).toFun (ret z) = z - pureA ((spVarMu P M).toFun z) (1 : D.algebra.A))
        (by simp) (fun a b ha hb ↦ by rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, ha, hb]; abel)
        (fun r a ha ↦ by rw [map_smul, map_smul, map_smul, map_smul, LinearMap.smul_apply, ha, smul_sub])
        (fun m (s : D.algebra.A) ↦ by
          rw [spVarMu_pure]
          induction s using induction_linear with
          | zero =>
            rw [map_zero, map_zero, map_zero, MulOpposite.op_zero,
              show M.rmodule.smul (0 : D.algebra.Aᵐᵒᵖ) m = 0 from M.rmodule.zero_smul m,
              map_zero, LinearMap.zero_apply, sub_zero]
          | add a b ha hb =>
            rw [map_add, map_add, map_add, MulOpposite.op_add,
              show M.rmodule.smul (op a + op b) m = M.rmodule.smul (op a) m + M.rmodule.smul (op b) m from
                M.rmodule.add_smul _ _ _, map_add, LinearMap.add_apply, ha, hb]; abel
          | single t c =>
            rw [single_eq_smul_ofPath, map_smul, map_smul, map_smul, MulOpposite.op_smul,
              show M.rmodule.smul (c • op (ofPath t)) m = c • M.rmodule.smul (op (ofPath t)) m from
                M.isScalarTower.smul_assoc _ _ _,
              map_smul, LinearMap.smul_apply, hret_ofPath,
              spVarAlpha_comp_spRetPath, smul_sub]) z
    intro d z hzd hz
    exact ⟨ret z, hret_gr d z hzd, by rw [hcomp z, hz, map_zero, LinearMap.zero_apply, sub_zero]⟩

end VarSES

end SinglePinVar

/-! ## Section 3: Step 5 of Proposition 3.9 (`p1SuccBim_ff_of_forget`) -/

section Step5

variable (R : Type) [CommRing R]

private lemma succIdx_vert_eq_4 (i : SuccIdx) : i.vert = 4 ↔ i = .e := by
  cases i <;> simp [SuccIdx.vert]

private lemma succIdx_vert_eq_5 (i : SuccIdx) : i.vert = 5 ↔ i = .h := by
  cases i <;> simp [SuccIdx.vert]

private lemma p1SuccDataU_f_eq (withPin : Bool) (i : SuccIdx) :
    (p1SuccDataU R withPin).f i = (p1LocUHom R withPin).toAlgebraHom (eP1 R i.base) := rfl

private lemma p1SuccDataU_deg_e (withPin : Bool) : (p1SuccDataU R withPin).deg .e = 0 := rfl
private lemma p1SuccDataU_deg_h (withPin : Bool) : (p1SuccDataU R withPin).deg .h = 0 := rfl

private lemma p1SuccDataU_delta_e_right (withPin : Bool) (j : SuccIdx) :
    (p1SuccDataU R withPin).δ j .e = 0 := by
  cases j <;> simp [p1SuccDataU, p1SuccData, p1SuccDelta, twistColMap]

private lemma p1SuccDataU_delta_e_left (withPin : Bool) (i : SuccIdx) :
    (p1SuccDataU R withPin).δ .e i = 0 := by
  cases i <;> simp [p1SuccDataU, p1SuccData, p1SuccDelta, twistColMap]

private lemma p1SuccDataU_delta_h_right (withPin : Bool) (j : SuccIdx) :
    (p1SuccDataU R withPin).δ j .h = 0 := by
  cases j <;> simp [p1SuccDataU, p1SuccData, p1SuccDelta, twistColMap]

private lemma p1SuccDataU_delta_h_left (withPin : Bool) (i : SuccIdx) :
    (p1SuccDataU R withPin).δ .h i = 0 := by
  cases i <;> simp [p1SuccDataU, p1SuccData, p1SuccDelta, twistColMap]

private lemma p1LocUHom_eP1_eq (v : Fin 8) :
    (p1LocUHom R true).toAlgebraHom (eP1 R v) = @vertexIdempotent R (Fin 8) _ (QU' R) v :=
  @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) v

private lemma p1LocVHom_eP1_eq (v : Fin 8) :
    (p1LocVHom R true).toAlgebraHom (eP1 R v) = @vertexIdempotent R (Fin 8) _ (QV' R) v :=
  @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true) v

private lemma p1SuccHom_val_e4 (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R true)
      ((p1SuccHom R true).toAlgebraHom (@vertexIdempotent R (Fin 8) _ (QV' R) 4)) j i =
    if j = .e ∧ i = .e then @vertexIdempotent R (Fin 8) _ (QU' R) 4 else 0 := by
  rw [← p1LocVHom_eP1_eq R 4]
  have h := p1SuccHom_idem R true 4 j i
  change TwistEnd.val (p1SuccDataU R true)
    ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom (eP1 R 4))) j i =
    if j = i ∧ j.vert = 4 then (p1SuccDataU R true).f j else 0 at h
  rw [h]; split_ifs with h1 h2 h2
  · rw [(succIdx_vert_eq_4 j).mp h1.2]; exact p1LocUHom_eP1_eq R 4
  · exact (h2 ⟨(succIdx_vert_eq_4 j).mp h1.2, h1.1 ▸ (succIdx_vert_eq_4 j).mp h1.2⟩).elim
  · exact (h1 ⟨h2.1.trans h2.2.symm, h2.1 ▸ rfl⟩).elim
  · rfl

private lemma p1SuccHom_val_e5 (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R true)
      ((p1SuccHom R true).toAlgebraHom (@vertexIdempotent R (Fin 8) _ (QV' R) 5)) j i =
    if j = .h ∧ i = .h then @vertexIdempotent R (Fin 8) _ (QU' R) 5 else 0 := by
  rw [← p1LocVHom_eP1_eq R 5]
  have h := p1SuccHom_idem R true 5 j i
  change TwistEnd.val (p1SuccDataU R true)
    ((p1SuccHom R true).toAlgebraHom ((p1LocVHom R true).toAlgebraHom (eP1 R 5))) j i =
    if j = i ∧ j.vert = 5 then (p1SuccDataU R true).f j else 0 at h
  rw [h]; split_ifs with h1 h2 h2
  · rw [(succIdx_vert_eq_5 j).mp h1.2]; exact p1LocUHom_eP1_eq R 5
  · exact (h2 ⟨(succIdx_vert_eq_5 j).mp h1.2, h1.1 ▸ (succIdx_vert_eq_5 j).mp h1.2⟩).elim
  · exact (h1 ⟨h2.1.trans h2.2.symm, h2.1 ▸ rfl⟩).elim
  · rfl

private lemma p1LocU_eta_eq :
    (p1LocUHom R true).toAlgebraHom (aEta R) =
      @ofArrow R (Fin 8) _ (QU' R) 5 4 (.inl mkEta) :=
  @drinInclAlg_ofArrow R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) 5 4 mkEta

private lemma p1LocV_eta_eq :
    (p1LocVHom R true).toAlgebraHom (aEta R) =
      @ofArrow R (Fin 8) _ (QV' R) 5 4 (.inl mkEta) :=
  @drinInclAlg_ofArrow R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true) 5 4 mkEta

private lemma p1SuccHom_val_eta (j i : SuccIdx) :
    TwistEnd.val (p1SuccDataU R true)
      ((p1SuccHom R true).toAlgebraHom
        (@ofArrow R (Fin 8) _ (QV' R) 5 4 (.inl mkEta))) j i =
    if j = .e ∧ i = .h then
      @ofArrow R (Fin 8) _ (QU' R) 5 4 (.inl mkEta) else 0 := by
  rw [← p1LocV_eta_eq R, p1SuccHom_eta R]
  change (p1LocUHom R true).toAlgebraHom (sVal R (sSingle R .e .h (aEta R)) j i) = _
  rw [val_sSingle]
  split_ifs
  · rw [map_mul, map_mul, show (SuccIdx.e).base = 4 from rfl, show (SuccIdx.h).base = 5 from rfl,
      p1LocUHom_eP1_eq R 4, p1LocUHom_eP1_eq R 5, p1LocU_eta_eq R]
    have hlr : ∀ (b : (QU' R).Hom 5 4),
        (@vertexIdempotent R (Fin 8) _ (QU' R) 4 : @pathAlgebra R (Fin 8) _ (QU' R)) *
          @ofArrow R (Fin 8) _ (QU' R) 5 4 b *
          @vertexIdempotent R (Fin 8) _ (QU' R) 5 =
        @ofArrow R (Fin 8) _ (QU' R) 5 4 b := fun b ↦ by
      letI := QU' R
      rw [vertexIdempotent_mul_ofArrow_self b, ofArrow_mul_vertexIdempotent_self b]
    exact hlr (.inl mkEta)
  · exact map_zero _

/-- Generic strict morphism `W ⊗_{V₀} V₁ ⟶ twistRowMod T₁ (M ⊗_{U₀} U₁) ρ₁` from
`W = twistRowMod T₀ M₀ ρ₀`. -/
def spPsiAGen (M₀ : DifferentialGradedModule.{0, 0, 0} (p1LocU R false)) :
    tensorObj (regular (p1LocForgetV R))
        (twistRowMod (p1SuccDataU R false) M₀ (p1SuccHom R false)) ⟶
      twistRowMod (p1SuccDataU R true)
        (tensorObj (regular (p1LocForgetU R)) M₀) (p1SuccHom R true) :=
  let T₀ := p1SuccDataU R false
  let T₁ := p1SuccDataU R true
  let ρ₀ := p1SuccHom R false
  let ρ₁ := p1SuccHom R true
  let φU := p1LocForgetU R
  let φV := p1LocForgetV R
  let pureU := (tensorPure (regular φU) M₀).toLinearMap
  bimTensorLift (regular φV) (twistRowMod T₀ M₀ ρ₀)
    (twistRowMod T₁ (tensorObj (regular φU) M₀) ρ₁)
    { toLinearMap :=
        { toFun := fun y ↦
            { toFun := fun v ↦
                twistRowMk (fun i ↦ ∑ j : SuccIdx,
                    pureU (twistRowEnt y j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v) j i))
                  (fun i ↦ by
                    have hss : ∀ (a : (p1LocU R true).A) (g : SuccIdx → (tensorObj (regular φU) M₀).M),
                        (tensorObj (regular φU) M₀).rmodule.smul (op a) (∑ j : SuccIdx, g j) =
                          ∑ j : SuccIdx, (tensorObj (regular φU) M₀).rmodule.smul (op a) (g j) := fun a g ↦ by
                      letI := (tensorObj (regular φU) M₀).rmodule; exact Finset.smul_sum
                    rw [hss]
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    exact ((tensorPure (regular φU) M₀).map_right (twistRowEnt y j)
                      (TwistEnd.val T₁ (ρ₁.toAlgebraHom v) j i) (T₁.f i)).symm.trans
                      (congrArg (pureU (twistRowEnt y j)) ((ρ₁.toAlgebraHom v).cut j i).2))
              map_add' := fun v₁ v₂ ↦ twistRowExt fun i ↦ by
                change ∑ j, pureU _ (TwistEnd.val T₁ (ρ₁.toAlgebraHom (v₁ + v₂)) j i) =
                  (∑ j, pureU _ (TwistEnd.val T₁ (ρ₁.toAlgebraHom v₁) j i)) +
                  (∑ j, pureU _ (TwistEnd.val T₁ (ρ₁.toAlgebraHom v₂) j i))
                rw [map_add, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun j _ ↦ by
                  rw [show TwistEnd.val T₁ (ρ₁.toAlgebraHom v₁ + ρ₁.toAlgebraHom v₂) j i =
                    TwistEnd.val T₁ (ρ₁.toAlgebraHom v₁) j i + TwistEnd.val T₁ (ρ₁.toAlgebraHom v₂) j i from rfl,
                    map_add]
              map_smul' := fun r v ↦ twistRowExt fun i ↦ by
                change ∑ j, pureU _ (TwistEnd.val T₁ (ρ₁.toAlgebraHom (r • v)) j i) =
                  r • ∑ j, pureU _ (TwistEnd.val T₁ (ρ₁.toAlgebraHom v) j i)
                rw [map_smul, Finset.smul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by
                  rw [show TwistEnd.val T₁ (r • ρ₁.toAlgebraHom v) j i =
                    r • TwistEnd.val T₁ (ρ₁.toAlgebraHom v) j i from rfl, map_smul] }
          map_add' := fun y₁ y₂ ↦ LinearMap.ext fun v ↦ twistRowExt fun i ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
            change ∑ j, pureU (twistRowEnt y₁ j + twistRowEnt y₂ j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v) j i) =
              (∑ j, pureU (twistRowEnt y₁ j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v) j i)) +
              (∑ j, pureU (twistRowEnt y₂ j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v) j i))
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [map_add, LinearMap.add_apply]
          map_smul' := fun r y ↦ LinearMap.ext fun v ↦ twistRowExt fun i ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
            change ∑ j, pureU (r • twistRowEnt y j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v) j i) =
              r • ∑ j, pureU (twistRowEnt y j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v) j i)
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, LinearMap.smul_apply] }
      map_grading := fun p q y v i ↦ by
        change ∑ j, pureU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j i) ∈
          (tensorObj (regular φU) M₀).grading (p + q + T₁.deg i)
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        have hm := (tensorPure (regular φU) M₀).map_grading (p + T₀.deg j) (q + T₁.deg i - T₁.deg j)
          ⟨twistRowEnt y.1 j, y.2 j⟩
          ⟨TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j i, ρ₁.map_grading q v.1 v.2 j i⟩
        rw [show p + q + T₁.deg i = p + T₀.deg j + (q + T₁.deg i - T₁.deg j) by
          change p + q + T₁.deg i = p + T₁.deg j + (q + T₁.deg i - T₁.deg j); ring]
        exact hm
      map_right := fun y (v v' : (p1LocV R true).A) ↦ twistRowExt fun i ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        change ∑ j, pureU (twistRowEnt y j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom (v * v')) j i) =
          ∑ k, (tensorObj (regular φU) M₀).rmodule.smul (op (TwistEnd.val T₁ (ρ₁.toAlgebraHom v') k i))
            (∑ j, pureU (twistRowEnt y j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v) j k))
        have hss : ∀ (a : (p1LocU R true).A) (g : SuccIdx → (tensorObj (regular φU) M₀).M),
            (tensorObj (regular φU) M₀).rmodule.smul (op a) (∑ j : SuccIdx, g j) =
              ∑ j : SuccIdx, (tensorObj (regular φU) M₀).rmodule.smul (op a) (g j) := fun a g ↦ by
          letI := (tensorObj (regular φU) M₀).rmodule; exact Finset.smul_sum
        simp_rw [hss]
        have hmr : ∀ j k, (tensorObj (regular φU) M₀).rmodule.smul
              (op (TwistEnd.val T₁ (ρ₁.toAlgebraHom v') k i))
              (pureU (twistRowEnt y j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v) j k)) =
            pureU (twistRowEnt y j)
              (TwistEnd.val T₁ (ρ₁.toAlgebraHom v) j k * TwistEnd.val T₁ (ρ₁.toAlgebraHom v') k i) :=
          fun j k ↦ ((tensorPure (regular φU) M₀).map_right _ _ _).symm
        simp_rw [hmr]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [map_mul, show TwistEnd.val T₁ (ρ₁.toAlgebraHom v * ρ₁.toAlgebraHom v') j i =
            ∑ k, TwistEnd.val T₁ (ρ₁.toAlgebraHom v) j k * TwistEnd.val T₁ (ρ₁.toAlgebraHom v') k i from
            Matrix.mul_apply, map_sum]
      balance := fun p q m y v b ↦ twistRowExt fun i ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        let vv : (p1LocV R true).A := v.1
        have hact : (show (p1LocV R true).grading (q + m) from
            ((regular φV).leftAction.val.action m b).v q (q + m) rfl v).1 =
            φV.toAlgebraHom b.1 * vv :=
          regularBimoduleStructure_action φV m q b v
        change ∑ j, pureU (∑ k, M₀.rmodule.smul (op (TwistEnd.val T₀ (ρ₀.toAlgebraHom b.1) k j))
            (twistRowEnt y.1 k)) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j i) =
          ∑ k, pureU (twistRowEnt y.1 k)
            (TwistEnd.val T₁ (ρ₁.toAlgebraHom
              ((show (p1LocV R true).grading (q + m) from
                ((regular φV).leftAction.val.action m b).v q (q + m) rfl v).1)) k i)
        rw [hact]
        rw [show ∑ j, pureU (∑ k, M₀.rmodule.smul (op (TwistEnd.val T₀ (ρ₀.toAlgebraHom b.1) k j))
              (twistRowEnt y.1 k)) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j i) =
            ∑ j, ∑ k, pureU (twistRowEnt y.1 k)
              (φU.toAlgebraHom (TwistEnd.val T₀ (ρ₀.toAlgebraHom b.1) k j) *
                TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j i) from
          Finset.sum_congr rfl fun j _ ↦ by
            rw [map_sum, LinearMap.sum_apply]
            exact Finset.sum_congr rfl fun k _ ↦
              tensorPure_balance_regular φU M₀ (twistRowEnt y.1 k)
                (TwistEnd.val T₀ (ρ₀.toAlgebraHom b.1) k j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j i)]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [map_mul, show TwistEnd.val T₁ (ρ₁.toAlgebraHom (φV.toAlgebraHom b.1) * ρ₁.toAlgebraHom v.1) k i =
            ∑ j, TwistEnd.val T₁ (ρ₁.toAlgebraHom (φV.toAlgebraHom b.1)) k j *
              TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j i from Matrix.mul_apply, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 2
          have hf := congrArg (fun g : (p1LocV R false).Hom (TwistEnd.dga T₁) ↦
            TwistEnd.val T₁ (g.toAlgebraHom b.1) k j) (p1SuccHom_forget R)
          exact hf.symm
      map_d := fun p y v ↦ by
        induction v using DirectSum.Decomposition.inductionOn (p1LocV R true).grading with
        | zero =>
          refine twistRowExt fun i ↦ ?_
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          have h0_eq : ∀ l, ∑ j : SuccIdx, pureU (twistRowEnt y.1 j)
              (TwistEnd.val T₁ (ρ₁.toAlgebraHom 0) j l) = 0 := fun l ↦
            Finset.sum_eq_zero fun j _ ↦ by
              rw [map_zero ρ₁.toAlgebraHom, show TwistEnd.val T₁ 0 j l = 0 from rfl, map_zero]
          have h0m : (twistRowMk (fun l ↦ ∑ j : SuccIdx, pureU (twistRowEnt y.1 j)
              (TwistEnd.val T₁ (ρ₁.toAlgebraHom 0) j l)) (fun l ↦ by
                rw [h0_eq l]; exact (tensorObj (regular φU) M₀).rmodule.smul_zero _) :
                (twistRowMod T₁ (tensorObj (regular φU) M₀) ρ₁).M) = 0 :=
            twistRowExt h0_eq
          have h0d : (twistRowMod T₁ (tensorObj (regular φU) M₀) ρ₁).d 0 = 0 := map_zero _
          rw [show (twistRowMod T₁ (tensorObj (regular φU) M₀) ρ₁).d
              (twistRowMk (fun l ↦ ∑ j, pureU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom 0) j l)) _) = 0 by
            rw [h0m, h0d]]
          change (0 : (tensorObj (regular φU) M₀).M) =
            (∑ j, pureU (twistRowEnt ((twistRowMod T₀ M₀ ρ₀).d y.1) j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom 0) j i)) +
            (p.negOnePow : ℤ) • ∑ j, pureU (twistRowEnt y.1 j)
              (TwistEnd.val T₁ (ρ₁.toAlgebraHom ((p1LocV R true).d 0)) j i)
          rw [map_zero (p1LocV R true).d, map_zero ρ₁.toAlgebraHom]
          simp only [show ∀ j, TwistEnd.val T₁ 0 j i = 0 from fun _ ↦ rfl, map_zero,
            Finset.sum_const_zero, smul_zero, add_zero]
        | add v₁ v₂ h₁ h₂ =>
          have hcut : ∀ (z : (twistRowMod T₀ M₀ ρ₀).M) (a : (p1LocV R true).A) (i : SuccIdx),
              (tensorObj (regular φU) M₀).rmodule.smul (op (T₁.f i))
                (∑ j, pureU (twistRowEnt z j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom a) j i)) =
              ∑ j, pureU (twistRowEnt z j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom a) j i) := fun z a i ↦ by
            have hss : ∀ (c : (p1LocU R true).A) (g : SuccIdx → (tensorObj (regular φU) M₀).M),
                (tensorObj (regular φU) M₀).rmodule.smul (op c) (∑ j, g j) =
                  ∑ j, (tensorObj (regular φU) M₀).rmodule.smul (op c) (g j) := fun c g ↦ by
              letI := (tensorObj (regular φU) M₀).rmodule; exact Finset.smul_sum
            rw [hss]; exact Finset.sum_congr rfl fun j _ ↦
              ((tensorPure (regular φU) M₀).map_right _ _ _).symm.trans
                (congrArg (pureU _) ((ρ₁.toAlgebraHom a).cut j i).2)
          have hadd : ∀ (z : (twistRowMod T₀ M₀ ρ₀).M) (a b : (p1LocV R true).A),
              (twistRowMk (fun i ↦ ∑ j, pureU (twistRowEnt z j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom (a + b)) j i))
                  (hcut z (a + b)) : (twistRowMod T₁ (tensorObj (regular φU) M₀) ρ₁).M) =
              twistRowMk (fun i ↦ ∑ j, pureU (twistRowEnt z j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom a) j i)) (hcut z a) +
              twistRowMk (fun i ↦ ∑ j, pureU (twistRowEnt z j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom b) j i)) (hcut z b) :=
            fun z a b ↦ twistRowExt fun i ↦ by
              change ∑ j, pureU _ (TwistEnd.val T₁ (ρ₁.toAlgebraHom (a + b)) j i) =
                (∑ j, pureU _ (TwistEnd.val T₁ (ρ₁.toAlgebraHom a) j i)) +
                (∑ j, pureU _ (TwistEnd.val T₁ (ρ₁.toAlgebraHom b) j i))
              rw [map_add, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by
                rw [show TwistEnd.val T₁ (ρ₁.toAlgebraHom a + ρ₁.toAlgebraHom b) j i =
                  TwistEnd.val T₁ (ρ₁.toAlgebraHom a) j i + TwistEnd.val T₁ (ρ₁.toAlgebraHom b) j i from rfl, map_add]
          have hdv : (p1LocV R true).d (v₁ + v₂) = (p1LocV R true).d v₁ + (p1LocV R true).d v₂ := map_add _ _ _
          have hdv_mk : (twistRowMk (fun i ↦ ∑ j, pureU (twistRowEnt y.1 j)
              (TwistEnd.val T₁ (ρ₁.toAlgebraHom ((p1LocV R true).d (v₁ + v₂))) j i))
                (hcut y.1 ((p1LocV R true).d (v₁ + v₂))) :
                (twistRowMod T₁ (tensorObj (regular φU) M₀) ρ₁).M) =
              twistRowMk (fun i ↦ ∑ j, pureU (twistRowEnt y.1 j)
                (TwistEnd.val T₁ (ρ₁.toAlgebraHom ((p1LocV R true).d v₁ + (p1LocV R true).d v₂)) j i))
                (hcut y.1 ((p1LocV R true).d v₁ + (p1LocV R true).d v₂)) :=
            twistRowExt fun i ↦ by
              change ∑ j, pureU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom ((p1LocV R true).d (v₁ + v₂))) j i) = _
              rw [hdv]
          have h1' : (twistRowMod T₁ (tensorObj (regular φU) M₀) ρ₁).d
              (twistRowMk (fun i ↦ ∑ j, pureU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v₁) j i)) (hcut y.1 v₁)) =
              twistRowMk (fun i ↦ ∑ j, pureU (twistRowEnt ((twistRowMod T₀ M₀ ρ₀).d y.1) j)
                (TwistEnd.val T₁ (ρ₁.toAlgebraHom v₁) j i)) (hcut _ v₁) +
              (p.negOnePow : ℤ) • twistRowMk (fun i ↦ ∑ j, pureU (twistRowEnt y.1 j)
                (TwistEnd.val T₁ (ρ₁.toAlgebraHom ((p1LocV R true).d v₁)) j i)) (hcut y.1 _) := h₁
          have h2' : (twistRowMod T₁ (tensorObj (regular φU) M₀) ρ₁).d
              (twistRowMk (fun i ↦ ∑ j, pureU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v₂) j i)) (hcut y.1 v₂)) =
              twistRowMk (fun i ↦ ∑ j, pureU (twistRowEnt ((twistRowMod T₀ M₀ ρ₀).d y.1) j)
                (TwistEnd.val T₁ (ρ₁.toAlgebraHom v₂) j i)) (hcut _ v₂) +
              (p.negOnePow : ℤ) • twistRowMk (fun i ↦ ∑ j, pureU (twistRowEnt y.1 j)
                (TwistEnd.val T₁ (ρ₁.toAlgebraHom ((p1LocV R true).d v₂)) j i)) (hcut y.1 _) := h₂
          change (twistRowMod T₁ (tensorObj (regular φU) M₀) ρ₁).d
              (twistRowMk (fun i ↦ ∑ j, pureU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom (v₁ + v₂)) j i))
                (hcut y.1 (v₁ + v₂))) =
            twistRowMk (fun i ↦ ∑ j, pureU (twistRowEnt ((twistRowMod T₀ M₀ ρ₀).d y.1) j)
              (TwistEnd.val T₁ (ρ₁.toAlgebraHom (v₁ + v₂)) j i)) (hcut _ (v₁ + v₂)) +
            (p.negOnePow : ℤ) • twistRowMk (fun i ↦ ∑ j, pureU (twistRowEnt y.1 j)
              (TwistEnd.val T₁ (ρ₁.toAlgebraHom ((p1LocV R true).d (v₁ + v₂))) j i))
              (hcut y.1 ((p1LocV R true).d (v₁ + v₂)))
          rw [hadd y.1 v₁ v₂, map_add, h1', h2', hadd _ v₁ v₂, hdv_mk, hadd y.1 _ _, smul_add]; abel
        | @homogeneous q v =>
        refine twistRowExt fun i ↦ ?_
        have hmem : (twistRowMk (fun l ↦ ∑ j, pureU (twistRowEnt y.1 j)
            (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j l)) (fun l ↦ by
              have hss : ∀ (c : (p1LocU R true).A) (g : SuccIdx → (tensorObj (regular φU) M₀).M),
                  (tensorObj (regular φU) M₀).rmodule.smul (op c) (∑ j, g j) =
                    ∑ j, (tensorObj (regular φU) M₀).rmodule.smul (op c) (g j) := fun c g ↦ by
                letI := (tensorObj (regular φU) M₀).rmodule; exact Finset.smul_sum
              rw [hss]; exact Finset.sum_congr rfl fun j _ ↦
                ((tensorPure (regular φU) M₀).map_right _ _ _).symm.trans
                  (congrArg (pureU _) ((ρ₁.toAlgebraHom v.1).cut j l).2)) :
              (twistRowMod T₁ (tensorObj (regular φU) M₀) ρ₁).M) ∈
            TwistRow.gr T₁ (tensorObj (regular φU) M₀) (p + q) := fun l ↦ by
          change ∑ j, pureU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j l) ∈
            (tensorObj (regular φU) M₀).grading (p + q + T₁.deg l)
          refine Submodule.sum_mem _ fun j _ ↦ ?_
          have hm := (tensorPure (regular φU) M₀).map_grading (p + T₀.deg j) (q + T₁.deg l - T₁.deg j)
            ⟨twistRowEnt y.1 j, y.2 j⟩
            ⟨TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j l, ρ₁.map_grading q v.1 v.2 j l⟩
          rw [show p + q + T₁.deg l = p + T₀.deg j + (q + T₁.deg l - T₁.deg j) by
            change p + q + T₁.deg l = p + T₁.deg j + (q + T₁.deg l - T₁.deg j); ring]
          exact hm
        change (twistRowDLin T₁ (tensorObj (regular φU) M₀)
            (twistRowMk (fun l ↦ ∑ j, pureU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j l))
              (fun l ↦ by
                have hss : ∀ (c : (p1LocU R true).A) (g : SuccIdx → (tensorObj (regular φU) M₀).M),
                    (tensorObj (regular φU) M₀).rmodule.smul (op c) (∑ j, g j) =
                      ∑ j, (tensorObj (regular φU) M₀).rmodule.smul (op c) (g j) := fun c g ↦ by
                  letI := (tensorObj (regular φU) M₀).rmodule; exact Finset.smul_sum
                rw [hss]; exact Finset.sum_congr rfl fun j _ ↦
                  ((tensorPure (regular φU) M₀).map_right _ _ _).symm.trans
                    (congrArg (pureU _) ((ρ₁.toAlgebraHom v.1).cut j l).2)) :
              (twistRowMod T₁ (tensorObj (regular φU) M₀) ρ₁).M)).1 i = _
        rw [twistRowDLin_of_mem T₁ (tensorObj (regular φU) M₀) hmem i]
        change (tensorObj (regular φU) M₀).d (∑ j, pureU (twistRowEnt y.1 j)
              (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j i)) -
            ((p + q).negOnePow : ℤ) • ∑ l, (tensorObj (regular φU) M₀).rmodule.smul (op (T₁.δ l i))
              (∑ j, pureU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j l)) =
          (∑ k, pureU ((twistRowDLin T₀ M₀ y.1).1 k)
              (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) k i)) +
            (p.negOnePow : ℤ) • ∑ j, pureU (twistRowEnt y.1 j)
              (TwistEnd.val T₁ (ρ₁.toAlgebraHom ((p1LocV R true).d v.1)) j i)
        rw [map_sum]
        have hd_lhs : ∑ j, (tensorObj (regular φU) M₀).d (pureU (twistRowEnt y.1 j)
              (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j i)) =
            (∑ j, pureU (M₀.d (twistRowEnt y.1 j)) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j i)) +
            ∑ j, ((p + T₀.deg j).negOnePow : ℤ) • pureU (twistRowEnt y.1 j)
              ((p1LocU R true).d (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j i)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [(tensorPure (regular φU) M₀).map_d (p + T₀.deg j) ⟨twistRowEnt y.1 j, y.2 j⟩
            (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j i)]; rfl
        have hdy_rhs : ∑ k, pureU ((twistRowDLin T₀ M₀ y.1).1 k)
              (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) k i) =
            (∑ k, pureU (M₀.d (twistRowEnt y.1 k)) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) k i)) -
            (p.negOnePow : ℤ) • ∑ j, ∑ k, pureU (twistRowEnt y.1 j)
              (T₁.δ j k * TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) k i) := by
          rw [Finset.sum_comm, Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          change pureU ((twistRowDLin T₀ M₀ y.1 : TwistRow.sub T₀ M₀).1 k) _ = _
          rw [twistRowDLin_of_mem T₀ M₀ y.2 k, map_sub, LinearMap.sub_apply, map_zsmul,
            show ((p.negOnePow : ℤ) • pureU _) _ = (p.negOnePow : ℤ) • pureU _ _ from rfl,
            map_sum, LinearMap.sum_apply]
          congr 2
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [tensorPure_balance_regular φU M₀, p1LocForgetU_succDelta]
        have hdv_rhs : (p.negOnePow : ℤ) • ∑ j, pureU (twistRowEnt y.1 j)
              (TwistEnd.val T₁ (ρ₁.toAlgebraHom ((p1LocV R true).d v.1)) j i) =
            (p.negOnePow : ℤ) • ∑ j, ∑ k, pureU (twistRowEnt y.1 j)
              (T₁.δ j k * TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) k i) +
            (∑ j, ((p + T₀.deg j).negOnePow : ℤ) • pureU (twistRowEnt y.1 j)
              ((p1LocU R true).d (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j i))) -
            ((p + q).negOnePow : ℤ) • ∑ j, ∑ l, pureU (twistRowEnt y.1 j)
              (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j l * T₁.δ l i) := by
          rw [show ρ₁.toAlgebraHom ((p1LocV R true).d v.1) = (TwistEnd.dga T₁).d (ρ₁.toAlgebraHom v.1) from
            ρ₁.map_d v.1]
          have hterm : ∀ j, (p.negOnePow : ℤ) • pureU (twistRowEnt y.1 j)
                (TwistEnd.val T₁ ((TwistEnd.dga T₁).d (ρ₁.toAlgebraHom v.1)) j i) =
              (p.negOnePow : ℤ) • (∑ k, pureU (twistRowEnt y.1 j)
                (T₁.δ j k * TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) k i)) +
              ((p + T₀.deg j).negOnePow : ℤ) • pureU (twistRowEnt y.1 j)
                ((p1LocU R true).d (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j i)) -
              ((p + q).negOnePow : ℤ) • ∑ l, pureU (twistRowEnt y.1 j)
                (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j l * T₁.δ l i) := fun j ↦ by
            change (p.negOnePow : ℤ) • pureU (twistRowEnt y.1 j)
              (TwistEnd.val T₁ (TwistEnd.dLin T₁ (ρ₁.toAlgebraHom v.1)) j i) = _
            rw [TwistEnd.val_dLin_homog T₁ (ρ₁.map_grading q v.1 v.2),
              map_sub, map_add, map_sum, map_zsmul, map_zsmul, map_sum,
              smul_sub, smul_add, smul_smul, smul_smul, ← smc_sgn_add, ← smc_sgn_add]; rfl
          rw [Finset.smul_sum, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib,
            Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
        have htail : ∑ l, (tensorObj (regular φU) M₀).rmodule.smul (op (T₁.δ l i))
              (∑ j, pureU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j l)) =
            ∑ j, ∑ l, pureU (twistRowEnt y.1 j)
              (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j l * T₁.δ l i) := by
          have hss : ∀ (a : (p1LocU R true).A) (g : SuccIdx → (tensorObj (regular φU) M₀).M),
              (tensorObj (regular φU) M₀).rmodule.smul (op a) (∑ j : SuccIdx, g j) =
                ∑ j : SuccIdx, (tensorObj (regular φU) M₀).rmodule.smul (op a) (g j) := fun a g ↦ by
            letI := (tensorObj (regular φU) M₀).rmodule; exact Finset.smul_sum
          simp_rw [hss]
          have hmr : ∀ j l, (tensorObj (regular φU) M₀).rmodule.smul (op (T₁.δ l i))
                (pureU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j l)) =
              pureU (twistRowEnt y.1 j) (TwistEnd.val T₁ (ρ₁.toAlgebraHom v.1) j l * T₁.δ l i) :=
            fun j l ↦ ((tensorPure (regular φU) M₀).map_right _ _ _).symm
          simp_rw [hmr]; exact Finset.sum_comm
        rw [hd_lhs, hdy_rhs, hdv_rhs, htail]; abel }

lemma spPsiAGen_pure (M₀ : DifferentialGradedModule.{0, 0, 0} (p1LocU R false))
    (y : (twistRowMod (p1SuccDataU R false) M₀ (p1SuccHom R false)).M) (v : (p1LocV R true).A) (i : SuccIdx) :
    twistRowEnt ((spPsiAGen R M₀).toFun ((tensorPure (regular (p1LocForgetV R)) _).toLinearMap y v)) i =
      ∑ j : SuccIdx, (tensorPure (regular (p1LocForgetU R)) M₀).toLinearMap
        (twistRowEnt y j) (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom v) j i) :=
  congrArg (fun z ↦ twistRowEnt z i)
    (bimTensorLift_pure (regular (p1LocForgetV R)) (twistRowMod (p1SuccDataU R false) M₀ (p1SuccHom R false))
      (twistRowMod (p1SuccDataU R true) (tensorObj (regular (p1LocForgetU R)) M₀) (p1SuccHom R true)) _ y v)

/-- Strict isomorphism restricting `twistRowMod T₁ M ρ₁` along `p1LocForgetV R` to
`twistRowMod T₀ (restrictScalars (p1LocForgetU R) M) ρ₀`. -/
def spRowRestrictIso (M : DifferentialGradedModule.{0, 0, 0} (p1LocU R true)) :
    restrictScalars (p1LocForgetV R) (twistRowMod (p1SuccDataU R true) M (p1SuccHom R true)) ≅
      twistRowMod (p1SuccDataU R false) (restrictScalars (p1LocForgetU R) M) (p1SuccHom R false) :=
  (twistRowRestrictIso (p1SuccDataU R true) M (p1SuccHom R true) (p1LocForgetV R)) ≪≫
    { hom :=
        { toFun :=
            { toFun := fun (y : TwistRow.sub (p1SuccDataU R true) M) ↦
                twistRowMk (fun i ↦ y.1 i) (fun i ↦ by
                have h := (show TwistRow.sub (p1SuccDataU R true) M from y).2 i
                change M.rmodule.smul (op ((p1LocForgetU R).toAlgebraHom ((p1SuccDataU R false).f i))) _ = _
                rwa [p1LocForgetU_succF])
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          map_smul := fun y b ↦ twistRowExt fun i ↦ by
            change ∑ j, M.rmodule.smul (op (TwistEnd.val (p1SuccDataU R true)
                ((p1SuccHom R true).toAlgebraHom ((p1LocForgetV R).toAlgebraHom b)) j i)) (twistRowEnt y j) =
              ∑ j, M.rmodule.smul (op ((p1LocForgetU R).toAlgebraHom
                (TwistEnd.val (p1SuccDataU R false) ((p1SuccHom R false).toAlgebraHom b) j i))) (twistRowEnt y j)
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hf := congrArg (fun g : (p1LocV R false).Hom (TwistEnd.dga (p1SuccDataU R true)) ↦
              TwistEnd.val (p1SuccDataU R true) (g.toAlgebraHom b) j i) (p1SuccHom_forget R)
            change M.rmodule.smul (op (TwistEnd.val _ (((p1SuccHom R true).comp (p1LocForgetV R)).toAlgebraHom b) j i)) _ = _
            rw [hf]; rfl
          map_grading := fun p x hx i ↦ by
            change twistRowEnt x i ∈ M.grading (p + (p1SuccDataU R false).deg i)
            exact hx i
          map_d := LinearMap.ext fun y ↦ by
            induction y using DirectSum.Decomposition.inductionOn
                (twistRowMod (p1SuccDataU R true) M ((p1SuccHom R true).comp (p1LocForgetV R))).grading with
            | zero =>
              refine twistRowExt fun i ↦ ?_
              have hz : (⟨fun _ ↦ (0 : M.M), fun _ ↦ M.rmodule.smul_zero _⟩ :
                  TwistRow.sub (p1SuccDataU R false) (restrictScalars (p1LocForgetU R) M)) = 0 :=
                Subtype.ext (funext fun _ ↦ rfl)
              change (twistRowDLin (p1SuccDataU R true) M 0).1 i =
                (twistRowDLin (p1SuccDataU R false) (restrictScalars (p1LocForgetU R) M)
                  ⟨fun _ ↦ 0, fun _ ↦ M.rmodule.smul_zero _⟩).1 i
              rw [hz, map_zero, map_zero]; rfl
            | add a b ha hb => rw [map_add, map_add]; exact congrArg₂ (· + ·) ha hb
            | @homogeneous p x =>
              refine twistRowExt fun i ↦ ?_
              let x' : TwistRow.sub (p1SuccDataU R false) (restrictScalars (p1LocForgetU R) M) :=
                ⟨x.1.1, fun j ↦ by
                  have h := x.1.2 j
                  change M.rmodule.smul (op ((p1LocForgetU R).toAlgebraHom ((p1SuccDataU R false).f j))) _ = _
                  rwa [p1LocForgetU_succF]⟩
              change (twistRowDLin (p1SuccDataU R true) M x.1).1 i =
                (twistRowDLin (p1SuccDataU R false) (restrictScalars (p1LocForgetU R) M) x').1 i
              rw [twistRowDLin_of_mem _ _ x.2 i, twistRowDLin_of_mem _ _ (show x' ∈ _ from x.2) i]
              congr 2
              exact Finset.sum_congr rfl fun j _ ↦ by
                change M.rmodule.smul (op ((p1SuccDataU R true).δ j i)) _ =
                  M.rmodule.smul (op ((p1LocForgetU R).toAlgebraHom ((p1SuccDataU R false).δ j i))) _
                rw [p1LocForgetU_succDelta] }
      inv :=
        { toFun :=
            { toFun := fun (y : TwistRow.sub (p1SuccDataU R false) (restrictScalars (p1LocForgetU R) M)) ↦
                twistRowMk (fun i ↦ y.1 i) (fun i ↦ by
                have h := (show TwistRow.sub (p1SuccDataU R false) (restrictScalars (p1LocForgetU R) M) from y).2 i
                change M.rmodule.smul (op ((p1LocForgetU R).toAlgebraHom ((p1SuccDataU R false).f i))) _ = _ at h
                rwa [p1LocForgetU_succF] at h)
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          map_smul := fun y b ↦ twistRowExt fun i ↦ by
            change ∑ j, M.rmodule.smul (op ((p1LocForgetU R).toAlgebraHom
                (TwistEnd.val (p1SuccDataU R false) ((p1SuccHom R false).toAlgebraHom b) j i))) (y.1 j) =
              ∑ j, M.rmodule.smul (op (TwistEnd.val (p1SuccDataU R true)
                ((p1SuccHom R true).toAlgebraHom ((p1LocForgetV R).toAlgebraHom b)) j i)) (y.1 j)
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hf := congrArg (fun g : (p1LocV R false).Hom (TwistEnd.dga (p1SuccDataU R true)) ↦
              TwistEnd.val (p1SuccDataU R true) (g.toAlgebraHom b) j i) (p1SuccHom_forget R)
            change _ = M.rmodule.smul (op (TwistEnd.val _ (((p1SuccHom R true).comp (p1LocForgetV R)).toAlgebraHom b) j i)) _
            rw [hf]; rfl
          map_grading := fun p x hx i ↦ by
            change twistRowEnt x i ∈ M.grading (p + (p1SuccDataU R false).deg i)
            exact hx i
          map_d := LinearMap.ext fun y ↦ by
            induction y using DirectSum.Decomposition.inductionOn
                (twistRowMod (p1SuccDataU R false) (restrictScalars (p1LocForgetU R) M) (p1SuccHom R false)).grading with
            | zero =>
              refine twistRowExt fun i ↦ ?_
              have hz : (⟨fun _ ↦ (0 : M.M), fun _ ↦ M.rmodule.smul_zero _⟩ :
                  TwistRow.sub (p1SuccDataU R true) M) = 0 :=
                Subtype.ext (funext fun _ ↦ rfl)
              change (twistRowDLin (p1SuccDataU R false) (restrictScalars (p1LocForgetU R) M) 0).1 i =
                (twistRowDLin (p1SuccDataU R true) M ⟨fun _ ↦ 0, fun _ ↦ M.rmodule.smul_zero _⟩).1 i
              rw [hz, map_zero, map_zero]; rfl
            | add a b ha hb => rw [map_add, map_add]; exact congrArg₂ (· + ·) ha hb
            | @homogeneous p x =>
              refine twistRowExt fun i ↦ ?_
              let x' : TwistRow.sub (p1SuccDataU R true) M :=
                ⟨x.1.1, fun j ↦ by
                  have h := x.1.2 j
                  change M.rmodule.smul (op ((p1LocForgetU R).toAlgebraHom ((p1SuccDataU R false).f j))) _ = _ at h
                  rwa [p1LocForgetU_succF] at h⟩
              change (twistRowDLin (p1SuccDataU R false) (restrictScalars (p1LocForgetU R) M) x.1).1 i =
                (twistRowDLin (p1SuccDataU R true) M x').1 i
              rw [twistRowDLin_of_mem _ _ x.2 i, twistRowDLin_of_mem _ _ (show x' ∈ _ from x.2) i]
              congr 2
              exact Finset.sum_congr rfl fun j _ ↦ by
                change M.rmodule.smul (op ((p1LocForgetU R).toAlgebraHom ((p1SuccDataU R false).δ j i))) _ =
                  M.rmodule.smul (op ((p1SuccDataU R true).δ j i)) _
                rw [p1LocForgetU_succDelta] }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ twistRowExt fun _ ↦ rfl)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ twistRowExt fun _ ↦ rfl) }

/-- Strict morphism `spVarA (p1DrinV_singlePinExt R) (GM) ⟶ twistRowMod T₁ (spVarA (p1DrinU_singlePinExt R) M) ρ₁`. -/
def spPsiA (M : DifferentialGradedModule.{0, 0, 0} (p1LocU R true)) :
    letI := QV' R; letI := QU' R
    @spVarA R _ 8 (QV' R) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_singlePinExt R)
        (twistRowMod (p1SuccDataU R true) M (p1SuccHom R true)) ⟶
      twistRowMod (p1SuccDataU R true)
        (@spVarA R _ 8 (QU' R) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_singlePinExt R) M)
        (p1SuccHom R true) :=
  (tensorCompFunctor (regular (p1LocForgetV R))).map (spRowRestrictIso R M).hom ≫
    spPsiAGen R (restrictScalars (p1LocForgetU R) M)

private lemma spPsiA_comp_mu (M : DifferentialGradedModule.{0, 0, 0} (p1LocU R true)) :
    spPsiA R M ≫ twistRowMap (p1SuccDataU R true) (p1SuccHom R true)
        (@spVarMu R _ 8 (QU' R) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_singlePinExt R) M) =
      @spVarMu R _ 8 (QV' R) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_singlePinExt R)
        (twistRowMod (p1SuccDataU R true) M (p1SuccHom R true)) := by
  let PU := p1DrinU_singlePinExt R
  let PV := p1DrinV_singlePinExt R
  let GM := twistRowMod (p1SuccDataU R true) M (p1SuccHom R true)
  refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun (z : (tensorObj (regular (p1LocForgetV R))
      (restrictScalars (p1LocForgetV R) GM)).M) ↦ ?_)
  refine bimTensor_induction (regular (p1LocForgetV R)) (restrictScalars (p1LocForgetV R) GM)
      (P := fun z ↦ (spPsiA R M ≫ twistRowMap _ _ (@spVarMu R _ 8 (QU' R) _ _ _ PU M)).toFun z =
        (@spVarMu R _ 8 (QV' R) _ _ _ PV GM).toFun z)
      (by simp) (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
      (fun r a ha ↦ by rw [map_smul, map_smul, ha]) (fun y v ↦ twistRowExt fun i ↦ ?_) z
  change (@spVarMu R _ 8 (QU' R) _ _ _ PU M).toFun
      (twistRowEnt ((spPsiAGen R _).toFun
        (((tensorCompFunctor (regular (p1LocForgetV R))).map (spRowRestrictIso R M).hom).toFun
          ((tensorPure (regular (p1LocForgetV R)) _).toLinearMap y v))) i) = _
  have hpure1 : ((tensorCompFunctor (regular (p1LocForgetV R))).map (spRowRestrictIso R M).hom).toFun
      ((tensorPure (regular (p1LocForgetV R)) (restrictScalars (p1LocForgetV R) GM)).toLinearMap y v) =
      (tensorPure (regular (p1LocForgetV R)) (twistRowMod (p1SuccDataU R false)
        (restrictScalars (p1LocForgetU R) M) (p1SuccHom R false))).toLinearMap
        ((spRowRestrictIso R M).hom.toFun y) v :=
    tensorCompFunctor_map_pure' (regular (p1LocForgetV R)) (spRowRestrictIso R M).hom y v
  have hpure2 : twistRowEnt ((spPsiAGen R (restrictScalars (p1LocForgetU R) M)).toFun
      ((tensorPure (regular (p1LocForgetV R)) (twistRowMod (p1SuccDataU R false)
        (restrictScalars (p1LocForgetU R) M) (p1SuccHom R false))).toLinearMap
        ((spRowRestrictIso R M).hom.toFun y) v)) i =
      ∑ j : SuccIdx, (tensorPure (regular (p1LocForgetU R)) (restrictScalars (p1LocForgetU R) M)).toLinearMap
        (twistRowEnt ((spRowRestrictIso R M).hom.toFun y) j)
        (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom v) j i) :=
    spPsiAGen_pure R _ _ v i
  exact (congrArg (@spVarMu R _ 8 (QU' R) _ _ _ PU M).toFun
    ((congrArg (fun z ↦ twistRowEnt ((spPsiAGen R _).toFun z) i) hpure1).trans hpure2)).trans
    ((map_sum _ _ _).trans ((Finset.sum_congr rfl fun j _ ↦ @spVarMu_pure R _ 8 (QU' R) _ _ _ PU M _ _).trans
      (congrArg (fun z ↦ twistRowEnt z i) (@spVarMu_pure R _ 8 (QV' R) _ _ _ PV GM y v)).symm))

/-- Strict isomorphism of right DG `degreeZero R R`-modules
`(twistRowMod T₁ M ρ₁) · e_4 ≅ M · e_4` (extracting coordinate `.e`). -/
def spCorner4Iso (M : DifferentialGradedModule.{0, 0, 0} (p1LocU R true)) :
    @spCornerRightMod R _ 8 (QV' R) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R)
        (p1DrinV_singlePinExt R) 4 (twistRowMod (p1SuccDataU R true) M (p1SuccHom R true)) ≅
      @spCornerRightMod R _ 8 (QU' R) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R)
        (p1DrinU_singlePinExt R) 4 M where
  hom :=
    { toFun :=
        { toFun := fun x ↦ @spCRMk R _ 8 (QU' R) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_singlePinExt R) 4 M
            ((idemRightVal x : TwistRow.sub (p1SuccDataU R true) M).1 .e) (by
            have h := (show TwistRow.sub (p1SuccDataU R true) M from idemRightVal x).2 .e
            rwa [p1SuccDataU_f_eq, show (SuccIdx.e).base = 4 from rfl, p1LocUHom_eP1_eq] at h)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_smul := fun x r ↦ idemRightVal_ext (by
        let k0 := degreeZero R R
        let MV := twistRowMod (p1SuccDataU R true) M (p1SuccHom R true)
        have hrV : (p1LocV R true).baseHom.toAlgebraHom r = (r : R) • (1 : (p1LocV R true).A) :=
          Algebra.algebraMap_eq_smul_one r
        have hrU : (p1LocU R true).baseHom.toAlgebraHom r = (r : R) • (1 : (p1LocU R true).A) :=
          Algebra.algebraMap_eq_smul_one r
        change (MV.rmodule.smul (op ((p1LocV R true).baseHom.toAlgebraHom r)) (idemRightVal x)).1 .e =
          M.rmodule.smul (op ((p1LocU R true).baseHom.toAlgebraHom r)) ((idemRightVal x).1 .e)
        rw [hrV, hrU, MulOpposite.op_smul, MulOpposite.op_smul, MulOpposite.op_one, MulOpposite.op_one,
          show MV.rmodule.smul ((r : R) • (1 : (p1LocV R true).Aᵐᵒᵖ)) (idemRightVal x) =
            (r : R) • MV.rmodule.smul 1 (idemRightVal x) from MV.isScalarTower.smul_assoc _ _ _,
          show MV.rmodule.smul (1 : (p1LocV R true).Aᵐᵒᵖ) (idemRightVal x) = idemRightVal x from MV.rmodule.one_smul _,
          show M.rmodule.smul ((r : R) • (1 : (p1LocU R true).Aᵐᵒᵖ)) ((idemRightVal x).1 .e) =
            (r : R) • M.rmodule.smul 1 ((idemRightVal x).1 .e) from M.isScalarTower.smul_assoc _ _ _,
          show M.rmodule.smul (1 : (p1LocU R true).Aᵐᵒᵖ) ((idemRightVal x).1 .e) = (idemRightVal x).1 .e from M.rmodule.one_smul _]
        rfl)
      map_grading := fun p x hx ↦ by
        have hx' : idemRightVal x ∈ TwistRow.gr (p1SuccDataU R true) M p := hx
        have h := hx' .e
        rwa [p1SuccDataU_deg_e, add_zero] at h
      map_d := LinearMap.ext fun x ↦ idemRightVal_ext (by
        induction x using DirectSum.Decomposition.inductionOn
            (@spCornerRightMod R _ 8 (QV' R) _ _ _ (p1DrinV_singlePinExt R) 4
              (twistRowMod (p1SuccDataU R true) M (p1SuccHom R true))).grading with
        | zero =>
          change (twistRowDLin (p1SuccDataU R true) M 0).1 .e = M.d 0
          rw [map_zero, map_zero]; rfl
        | add a b ha hb =>
          change (twistRowDLin (p1SuccDataU R true) M (idemRightVal a + idemRightVal b)).1 .e =
            M.d (twistRowEnt (idemRightVal a) .e + twistRowEnt (idemRightVal b) .e)
          rw [map_add, map_add]
          exact congrArg₂ (· + ·) ha hb
        | @homogeneous p x =>
          have hx' : idemRightVal x.1 ∈ TwistRow.gr (p1SuccDataU R true) M p := x.2
          change (twistRowDLin (p1SuccDataU R true) M (idemRightVal x.1)).1 .e = _
          rw [twistRowDLin_of_mem (p1SuccDataU R true) M hx' .e,
            Finset.sum_eq_zero fun j _ ↦ by rw [p1SuccDataU_delta_e_right, MulOpposite.op_zero]; exact M.rmodule.zero_smul _,
            smul_zero, sub_zero]; rfl) }
  inv :=
    { toFun :=
        { toFun := fun x ↦ @spCRMk R _ 8 (QV' R) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_singlePinExt R) 4 (twistRowMod (p1SuccDataU R true) M (p1SuccHom R true))
            (⟨fun i ↦ if i = .e then idemRightVal x else 0, fun i ↦ by
              by_cases hi : i = .e
              · subst hi; simp only [ite_true]
                have h := (show idemRightSub M _ from x).2
                rwa [p1SuccDataU_f_eq, show (SuccIdx.e).base = 4 from rfl, p1LocUHom_eP1_eq]
              · simp only [hi, ite_false]; exact M.rmodule.smul_zero _⟩ : TwistRow.sub (p1SuccDataU R true) M)
            (twistRowExt fun i ↦ by
              let e4V : (p1LocV R true).A := @vertexIdempotent R (Fin 8) _ (QV' R) 4
              change ∑ j, M.rmodule.smul (op (TwistEnd.val (p1SuccDataU R true)
                  ((p1SuccHom R true).toAlgebraHom e4V) j i)) (if j = .e then idemRightVal x else 0) =
                if i = .e then idemRightVal x else 0
              rw [Finset.sum_eq_single .e (fun j _ hj ↦ by rw [if_neg hj]; exact M.rmodule.smul_zero _) (by simp),
                if_pos rfl, p1SuccHom_val_e4 R]
              by_cases hi : i = .e
              · subst hi; simp only [and_self, ite_true]
                exact (show idemRightSub M _ from x).2
              · simp only [hi, and_false, ite_false, MulOpposite.op_zero]
                exact M.rmodule.zero_smul _)
          map_add' := fun a b ↦ idemRightVal_ext (twistRowExt fun i ↦ by
            change (if i = .e then idemRightVal a + idemRightVal b else 0) =
              (if i = .e then idemRightVal a else 0) + (if i = .e then idemRightVal b else 0)
            split_ifs <;> simp)
          map_smul' := fun r a ↦ idemRightVal_ext (twistRowExt fun i ↦ by
            change (if i = .e then r • idemRightVal a else 0) = r • (if i = .e then idemRightVal a else 0)
            split_ifs <;> simp) }
      map_smul := fun x r ↦ idemRightVal_ext (twistRowExt fun i ↦ by
        change (if i = .e then M.rmodule.smul (op ((p1LocU R true).baseHom.toAlgebraHom r)) (idemRightVal x) else 0) =
          ∑ j, M.rmodule.smul (op (TwistEnd.val _ ((p1SuccHom R true).toAlgebraHom
            ((p1LocV R true).baseHom.toAlgebraHom r)) j i)) (if j = .e then idemRightVal x else 0)
        rw [Finset.sum_eq_single .e (fun j _ hj ↦ by rw [if_neg hj]; exact M.rmodule.smul_zero _) (by simp), if_pos rfl]
        have hr : (p1SuccHom R true).toAlgebraHom ((p1LocV R true).baseHom.toAlgebraHom r) =
            (r : R) • (1 : TwistEnd.Mat (p1SuccDataU R true)) := by
          rw [show (p1LocV R true).baseHom.toAlgebraHom r = (r : R) • (1 : (p1LocV R true).A) from
            Algebra.algebraMap_eq_smul_one r, map_smul, map_one]
        rw [hr, show (p1LocU R true).baseHom.toAlgebraHom r = (r : R) • (1 : (p1LocU R true).A) from
          Algebra.algebraMap_eq_smul_one r, MulOpposite.op_smul, MulOpposite.op_one,
          show M.rmodule.smul ((r : R) • (1 : (p1LocU R true).Aᵐᵒᵖ)) (idemRightVal x) =
            (r : R) • M.rmodule.smul 1 (idemRightVal x) from M.isScalarTower.smul_assoc _ _ _,
          show M.rmodule.smul (1 : (p1LocU R true).Aᵐᵒᵖ) (idemRightVal x) = idemRightVal x from M.rmodule.one_smul _]
        change (if i = .e then (r : R) • idemRightVal x else 0) =
          M.rmodule.smul (op ((r : R) • TwistEnd.val (p1SuccDataU R true) 1 .e i)) (idemRightVal x)
        rw [MulOpposite.op_smul, show M.rmodule.smul ((r : R) • op _) (idemRightVal x) =
          (r : R) • M.rmodule.smul (op _) (idemRightVal x) from M.isScalarTower.smul_assoc _ _ _]
        by_cases hi : i = .e
        · subst hi; rw [if_pos rfl]
          have h1 : TwistEnd.val (p1SuccDataU R true) 1 .e .e = (p1SuccDataU R true).f .e :=
            Matrix.diagonal_apply_eq _ _
          rw [h1, p1SuccDataU_f_eq, show (SuccIdx.e).base = 4 from rfl, p1LocUHom_eP1_eq]
          exact congrArg ((r : R) • ·) (show idemRightSub M _ from x).2.symm
        · rw [if_neg hi]
          have h0 : TwistEnd.val (p1SuccDataU R true) 1 .e i = 0 :=
            Matrix.diagonal_apply_ne _ (Ne.symm hi)
          rw [h0, MulOpposite.op_zero, show M.rmodule.smul (0 : (p1LocU R true).Aᵐᵒᵖ) (idemRightVal x) = 0 from
            M.rmodule.zero_smul _, smul_zero])
      map_grading := fun p x hx i ↦ by
        change (if i = .e then idemRightVal x else 0) ∈ M.grading (p + (p1SuccDataU R true).deg i)
        split_ifs with hi
        · subst hi; rwa [p1SuccDataU_deg_e, add_zero]
        · exact Submodule.zero_mem _
      map_d := LinearMap.ext fun x ↦ idemRightVal_ext (by
        induction x using DirectSum.Decomposition.inductionOn
            (@spCornerRightMod R _ 8 (QU' R) _ _ _ (p1DrinU_singlePinExt R) 4 M).grading with
        | zero =>
          refine twistRowExt fun i ↦ ?_
          let z0 : TwistRow.sub (p1SuccDataU R true) M :=
            ⟨fun j ↦ if j = .e then (0 : M.M) else 0, fun j ↦ by simp only [ite_self]; exact M.rmodule.smul_zero _⟩
          have hz0 : z0 = 0 := Subtype.ext (funext fun j ↦ by simp only [z0, ite_self]; rfl)
          change (if i = .e then M.d 0 else 0) = (twistRowDLin (p1SuccDataU R true) M z0).1 i
          rw [map_zero, ite_self, hz0, map_zero]; rfl
        | add a b ha hb =>
          refine twistRowExt fun i ↦ ?_
          have h1 : (if i = .e then M.d (idemRightVal a) else 0) = _ := congrArg (fun z ↦ twistRowEnt z i) ha
          have h2 : (if i = .e then M.d (idemRightVal b) else 0) = _ := congrArg (fun z ↦ twistRowEnt z i) hb
          let zab : TwistRow.sub (p1SuccDataU R true) M :=
            ⟨fun j ↦ if j = .e then idemRightVal a + idemRightVal b else 0, fun j ↦ by
              by_cases hj : j = .e
              · subst hj; simp only [ite_true]
                have ha4 := (show idemRightSub M _ from a).2
                have hb4 := (show idemRightSub M _ from b).2
                rw [p1SuccDataU_f_eq, show (SuccIdx.e).base = 4 from rfl, p1LocUHom_eP1_eq]
                exact (M.rmodule.smul_add _ _ _).trans (congrArg₂ (· + ·) ha4 hb4)
              · simp only [hj, ite_false]; exact M.rmodule.smul_zero _⟩
          change (if i = .e then M.d (idemRightVal a + idemRightVal b) else 0) =
            (twistRowDLin (p1SuccDataU R true) M zab).1 i
          rw [map_add]
          have hsplit : (if i = .e then M.d (idemRightVal a) + M.d (idemRightVal b) else 0) =
              (if i = .e then M.d (idemRightVal a) else 0) + (if i = .e then M.d (idemRightVal b) else 0) := by
            split_ifs <;> simp
          rw [hsplit]
          exact (congrArg₂ (· + ·) h1 h2).trans (by
            change (twistRowDLin (p1SuccDataU R true) M _ + twistRowDLin (p1SuccDataU R true) M _).1 i = _
            rw [← map_add]
            exact congrArg (fun z : TwistRow.sub (p1SuccDataU R true) M ↦ (twistRowDLin (p1SuccDataU R true) M z).1 i)
              (Subtype.ext (funext fun j ↦ by
                change (if j = .e then idemRightVal a else 0) + (if j = .e then idemRightVal b else 0) =
                  if j = .e then idemRightVal a + idemRightVal b else 0
                split_ifs <;> simp)))
        | @homogeneous p x =>
          refine Subtype.ext (funext fun i ↦ ?_)
          let zx : TwistRow.sub (p1SuccDataU R true) M :=
            ⟨fun j ↦ if j = .e then idemRightVal x.1 else 0, fun j ↦ by
              by_cases hj : j = .e
              · subst hj; simp only [ite_true]
                have h := (show idemRightSub M _ from x.1).2
                rwa [p1SuccDataU_f_eq, show (SuccIdx.e).base = 4 from rfl, p1LocUHom_eP1_eq]
              · simp only [hj, ite_false]; exact M.rmodule.smul_zero _⟩
          have hmem : (zx : TwistRow.sub (p1SuccDataU R true) M) ∈ TwistRow.gr (p1SuccDataU R true) M p := fun j ↦ by
            change (if j = .e then idemRightVal x.1 else 0) ∈ M.grading (p + (p1SuccDataU R true).deg j)
            split_ifs with hj
            · subst hj; rw [p1SuccDataU_deg_e, add_zero]; exact x.2
            · exact Submodule.zero_mem _
          change (if i = .e then M.d (idemRightVal x.1) else 0) =
            (twistRowDLin (p1SuccDataU R true) M zx).1 i
          rw [twistRowDLin_of_mem (p1SuccDataU R true) M hmem i]
          change (if i = .e then M.d (idemRightVal x.1) else 0) =
            M.d (if i = .e then idemRightVal x.1 else 0) -
              (p.negOnePow : ℤ) • ∑ j, M.rmodule.smul (op ((p1SuccDataU R true).δ j i))
                (if j = .e then idemRightVal x.1 else 0)
          rw [Finset.sum_eq_single .e (fun j _ hj ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]; exact M.rmodule.smul_zero _) (by simp),
            ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), p1SuccDataU_delta_e_left, MulOpposite.op_zero,
            show M.rmodule.smul (0 : (p1LocU R true).Aᵐᵒᵖ) (idemRightVal x.1) = 0 from M.rmodule.zero_smul _,
            smul_zero, sub_zero]
          split_ifs <;> simp) }
  hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦
    idemRightVal_ext (Subtype.ext (funext fun i ↦
      if hi : i = .e then
        show (if i = .e then (idemRightVal x).1 .e else 0) = (idemRightVal x).1 i from by
          subst hi; rfl
      else
        show (if i = .e then (idemRightVal x).1 .e else 0) = (idemRightVal x).1 i from by
          simp only [hi, ite_false]
          have h := congrArg (fun z : TwistRow.sub (p1SuccDataU R true) M ↦ z.1 i)
            (show idemRightVal x = _ from (show idemRightSub _ _ from x).2.symm)
          rw [h]
          let e4V : (p1LocV R true).A := @vertexIdempotent R (Fin 8) _ (QV' R) 4
          change 0 = ∑ j, M.rmodule.smul (op (TwistEnd.val (p1SuccDataU R true)
              ((p1SuccHom R true).toAlgebraHom e4V) j i)) ((idemRightVal x).1 j)
          exact (Finset.sum_eq_zero fun j _ ↦ by
            rw [p1SuccHom_val_e4 R, ite_eq_right (fun h ↦ hi h.2), MulOpposite.op_zero]
            exact M.rmodule.zero_smul _).symm)))
  inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ idemRightVal_ext rfl)

/-- Strict isomorphism of right DG `degreeZero R R`-modules
`(twistRowMod T₁ N ρ₁) · e_5 ≅ N · e_5` (extracting coordinate `.h`). -/
def spCorner5Iso (N : DifferentialGradedModule.{0, 0, 0} (p1LocU R true)) :
    @spCornerRightMod R _ 8 (QV' R) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R)
        (p1DrinV_singlePinExt R) 5 (twistRowMod (p1SuccDataU R true) N (p1SuccHom R true)) ≅
      @spCornerRightMod R _ 8 (QU' R) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R)
        (p1DrinU_singlePinExt R) 5 N where
  hom :=
    { toFun :=
        { toFun := fun x ↦ @spCRMk R _ 8 (QU' R) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_singlePinExt R) 5 N
            ((idemRightVal x : TwistRow.sub (p1SuccDataU R true) N).1 .h) (by
            have h := (show TwistRow.sub (p1SuccDataU R true) N from idemRightVal x).2 .h
            rwa [p1SuccDataU_f_eq, show (SuccIdx.h).base = 5 from rfl, p1LocUHom_eP1_eq] at h)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_smul := fun x r ↦ idemRightVal_ext (by
        let MV := twistRowMod (p1SuccDataU R true) N (p1SuccHom R true)
        have hrV : (p1LocV R true).baseHom.toAlgebraHom r = (r : R) • (1 : (p1LocV R true).A) :=
          Algebra.algebraMap_eq_smul_one r
        have hrU : (p1LocU R true).baseHom.toAlgebraHom r = (r : R) • (1 : (p1LocU R true).A) :=
          Algebra.algebraMap_eq_smul_one r
        change (MV.rmodule.smul (op ((p1LocV R true).baseHom.toAlgebraHom r)) (idemRightVal x)).1 .h =
          N.rmodule.smul (op ((p1LocU R true).baseHom.toAlgebraHom r)) ((idemRightVal x).1 .h)
        rw [hrV, hrU, MulOpposite.op_smul, MulOpposite.op_smul, MulOpposite.op_one, MulOpposite.op_one,
          show MV.rmodule.smul ((r : R) • (1 : (p1LocV R true).Aᵐᵒᵖ)) (idemRightVal x) =
            (r : R) • MV.rmodule.smul 1 (idemRightVal x) from MV.isScalarTower.smul_assoc _ _ _,
          show MV.rmodule.smul (1 : (p1LocV R true).Aᵐᵒᵖ) (idemRightVal x) = idemRightVal x from MV.rmodule.one_smul _,
          show N.rmodule.smul ((r : R) • (1 : (p1LocU R true).Aᵐᵒᵖ)) ((idemRightVal x).1 .h) =
            (r : R) • N.rmodule.smul 1 ((idemRightVal x).1 .h) from N.isScalarTower.smul_assoc _ _ _,
          show N.rmodule.smul (1 : (p1LocU R true).Aᵐᵒᵖ) ((idemRightVal x).1 .h) = (idemRightVal x).1 .h from N.rmodule.one_smul _]
        rfl)
      map_grading := fun p x hx ↦ by
        have hx' : idemRightVal x ∈ TwistRow.gr (p1SuccDataU R true) N p := hx
        have h := hx' .h
        rwa [p1SuccDataU_deg_h, add_zero] at h
      map_d := LinearMap.ext fun x ↦ idemRightVal_ext (by
        induction x using DirectSum.Decomposition.inductionOn
            (@spCornerRightMod R _ 8 (QV' R) _ _ _ (p1DrinV_singlePinExt R) 5
              (twistRowMod (p1SuccDataU R true) N (p1SuccHom R true))).grading with
        | zero =>
          change (twistRowDLin (p1SuccDataU R true) N 0).1 .h = N.d 0
          rw [map_zero, map_zero]; rfl
        | add a b ha hb =>
          change (twistRowDLin (p1SuccDataU R true) N (idemRightVal a + idemRightVal b)).1 .h =
            N.d (twistRowEnt (idemRightVal a) .h + twistRowEnt (idemRightVal b) .h)
          rw [map_add, map_add]
          exact congrArg₂ (· + ·) ha hb
        | @homogeneous p x =>
          have hx' : idemRightVal x.1 ∈ TwistRow.gr (p1SuccDataU R true) N p := x.2
          change (twistRowDLin (p1SuccDataU R true) N (idemRightVal x.1)).1 .h = _
          rw [twistRowDLin_of_mem (p1SuccDataU R true) N hx' .h,
            Finset.sum_eq_zero fun j _ ↦ by rw [p1SuccDataU_delta_h_right, MulOpposite.op_zero]; exact N.rmodule.zero_smul _,
            smul_zero, sub_zero]; rfl) }
  inv :=
    { toFun :=
        { toFun := fun x ↦ @spCRMk R _ 8 (QV' R) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_singlePinExt R) 5 (twistRowMod (p1SuccDataU R true) N (p1SuccHom R true))
            (⟨fun i ↦ if i = .h then idemRightVal x else 0, fun i ↦ by
              by_cases hi : i = .h
              · subst hi; simp only [ite_true]
                have h := (show idemRightSub N _ from x).2
                rwa [p1SuccDataU_f_eq, show (SuccIdx.h).base = 5 from rfl, p1LocUHom_eP1_eq]
              · simp only [hi, ite_false]; exact N.rmodule.smul_zero _⟩ : TwistRow.sub (p1SuccDataU R true) N)
            (twistRowExt fun i ↦ by
              let e5V : (p1LocV R true).A := @vertexIdempotent R (Fin 8) _ (QV' R) 5
              change ∑ j, N.rmodule.smul (op (TwistEnd.val (p1SuccDataU R true)
                  ((p1SuccHom R true).toAlgebraHom e5V) j i)) (if j = .h then idemRightVal x else 0) =
                if i = .h then idemRightVal x else 0
              rw [Finset.sum_eq_single .h (fun j _ hj ↦ by rw [if_neg hj]; exact N.rmodule.smul_zero _) (by simp),
                if_pos rfl, p1SuccHom_val_e5 R]
              by_cases hi : i = .h
              · subst hi; simp only [and_self, ite_true]
                exact (show idemRightSub N _ from x).2
              · simp only [hi, and_false, ite_false, MulOpposite.op_zero]
                exact N.rmodule.zero_smul _)
          map_add' := fun a b ↦ idemRightVal_ext (twistRowExt fun i ↦ by
            change (if i = .h then idemRightVal a + idemRightVal b else 0) =
              (if i = .h then idemRightVal a else 0) + (if i = .h then idemRightVal b else 0)
            split_ifs <;> simp)
          map_smul' := fun r a ↦ idemRightVal_ext (twistRowExt fun i ↦ by
            change (if i = .h then r • idemRightVal a else 0) = r • (if i = .h then idemRightVal a else 0)
            split_ifs <;> simp) }
      map_smul := fun x r ↦ idemRightVal_ext (twistRowExt fun i ↦ by
        change (if i = .h then N.rmodule.smul (op ((p1LocU R true).baseHom.toAlgebraHom r)) (idemRightVal x) else 0) =
          ∑ j, N.rmodule.smul (op (TwistEnd.val _ ((p1SuccHom R true).toAlgebraHom
            ((p1LocV R true).baseHom.toAlgebraHom r)) j i)) (if j = .h then idemRightVal x else 0)
        rw [Finset.sum_eq_single .h (fun j _ hj ↦ by rw [if_neg hj]; exact N.rmodule.smul_zero _) (by simp), if_pos rfl]
        have hr : (p1SuccHom R true).toAlgebraHom ((p1LocV R true).baseHom.toAlgebraHom r) =
            (r : R) • (1 : TwistEnd.Mat (p1SuccDataU R true)) := by
          rw [show (p1LocV R true).baseHom.toAlgebraHom r = (r : R) • (1 : (p1LocV R true).A) from
            Algebra.algebraMap_eq_smul_one r, map_smul, map_one]
        rw [hr, show (p1LocU R true).baseHom.toAlgebraHom r = (r : R) • (1 : (p1LocU R true).A) from
          Algebra.algebraMap_eq_smul_one r, MulOpposite.op_smul, MulOpposite.op_one,
          show N.rmodule.smul ((r : R) • (1 : (p1LocU R true).Aᵐᵒᵖ)) (idemRightVal x) =
            (r : R) • N.rmodule.smul 1 (idemRightVal x) from N.isScalarTower.smul_assoc _ _ _,
          show N.rmodule.smul (1 : (p1LocU R true).Aᵐᵒᵖ) (idemRightVal x) = idemRightVal x from N.rmodule.one_smul _]
        change (if i = .h then (r : R) • idemRightVal x else 0) =
          N.rmodule.smul (op ((r : R) • TwistEnd.val (p1SuccDataU R true) 1 .h i)) (idemRightVal x)
        rw [MulOpposite.op_smul, show N.rmodule.smul ((r : R) • op _) (idemRightVal x) =
          (r : R) • N.rmodule.smul (op _) (idemRightVal x) from N.isScalarTower.smul_assoc _ _ _]
        by_cases hi : i = .h
        · subst hi; rw [if_pos rfl]
          have h1 : TwistEnd.val (p1SuccDataU R true) 1 .h .h = (p1SuccDataU R true).f .h :=
            Matrix.diagonal_apply_eq _ _
          rw [h1, p1SuccDataU_f_eq, show (SuccIdx.h).base = 5 from rfl, p1LocUHom_eP1_eq]
          exact congrArg ((r : R) • ·) (show idemRightSub N _ from x).2.symm
        · rw [if_neg hi]
          have h0 : TwistEnd.val (p1SuccDataU R true) 1 .h i = 0 :=
            Matrix.diagonal_apply_ne _ (Ne.symm hi)
          rw [h0, MulOpposite.op_zero, show N.rmodule.smul (0 : (p1LocU R true).Aᵐᵒᵖ) (idemRightVal x) = 0 from
            N.rmodule.zero_smul _, smul_zero])
      map_grading := fun p x hx i ↦ by
        change (if i = .h then idemRightVal x else 0) ∈ N.grading (p + (p1SuccDataU R true).deg i)
        split_ifs with hi
        · subst hi; rwa [p1SuccDataU_deg_h, add_zero]
        · exact Submodule.zero_mem _
      map_d := LinearMap.ext fun x ↦ idemRightVal_ext (by
        induction x using DirectSum.Decomposition.inductionOn
            (@spCornerRightMod R _ 8 (QU' R) _ _ _ (p1DrinU_singlePinExt R) 5 N).grading with
        | zero =>
          refine twistRowExt fun i ↦ ?_
          let z0 : TwistRow.sub (p1SuccDataU R true) N :=
            ⟨fun j ↦ if j = .h then (0 : N.M) else 0, fun j ↦ by simp only [ite_self]; exact N.rmodule.smul_zero _⟩
          have hz0 : z0 = 0 := Subtype.ext (funext fun j ↦ by simp only [z0, ite_self]; rfl)
          change (if i = .h then N.d 0 else 0) = (twistRowDLin (p1SuccDataU R true) N z0).1 i
          rw [map_zero, ite_self, hz0, map_zero]; rfl
        | add a b ha hb =>
          refine twistRowExt fun i ↦ ?_
          have h1 : (if i = .h then N.d (idemRightVal a) else 0) = _ := congrArg (fun z ↦ twistRowEnt z i) ha
          have h2 : (if i = .h then N.d (idemRightVal b) else 0) = _ := congrArg (fun z ↦ twistRowEnt z i) hb
          let zab : TwistRow.sub (p1SuccDataU R true) N :=
            ⟨fun j ↦ if j = .h then idemRightVal a + idemRightVal b else 0, fun j ↦ by
              by_cases hj : j = .h
              · subst hj; simp only [ite_true]
                have ha5 := (show idemRightSub N _ from a).2
                have hb5 := (show idemRightSub N _ from b).2
                rw [p1SuccDataU_f_eq, show (SuccIdx.h).base = 5 from rfl, p1LocUHom_eP1_eq]
                exact (N.rmodule.smul_add _ _ _).trans (congrArg₂ (· + ·) ha5 hb5)
              · simp only [hj, ite_false]; exact N.rmodule.smul_zero _⟩
          change (if i = .h then N.d (idemRightVal a + idemRightVal b) else 0) =
            (twistRowDLin (p1SuccDataU R true) N zab).1 i
          rw [map_add]
          have hsplit : (if i = .h then N.d (idemRightVal a) + N.d (idemRightVal b) else 0) =
              (if i = .h then N.d (idemRightVal a) else 0) + (if i = .h then N.d (idemRightVal b) else 0) := by
            split_ifs <;> simp
          rw [hsplit]
          exact (congrArg₂ (· + ·) h1 h2).trans (by
            change (twistRowDLin (p1SuccDataU R true) N _ + twistRowDLin (p1SuccDataU R true) N _).1 i = _
            rw [← map_add]
            exact congrArg (fun z : TwistRow.sub (p1SuccDataU R true) N ↦ (twistRowDLin (p1SuccDataU R true) N z).1 i)
              (Subtype.ext (funext fun j ↦ by
                change (if j = .h then idemRightVal a else 0) + (if j = .h then idemRightVal b else 0) =
                  if j = .h then idemRightVal a + idemRightVal b else 0
                split_ifs <;> simp)))
        | @homogeneous p x =>
          refine Subtype.ext (funext fun i ↦ ?_)
          let zx : TwistRow.sub (p1SuccDataU R true) N :=
            ⟨fun j ↦ if j = .h then idemRightVal x.1 else 0, fun j ↦ by
              by_cases hj : j = .h
              · subst hj; simp only [ite_true]
                have h := (show idemRightSub N _ from x.1).2
                rwa [p1SuccDataU_f_eq, show (SuccIdx.h).base = 5 from rfl, p1LocUHom_eP1_eq]
              · simp only [hj, ite_false]; exact N.rmodule.smul_zero _⟩
          have hmem : (zx : TwistRow.sub (p1SuccDataU R true) N) ∈ TwistRow.gr (p1SuccDataU R true) N p := fun j ↦ by
            change (if j = .h then idemRightVal x.1 else 0) ∈ N.grading (p + (p1SuccDataU R true).deg j)
            split_ifs with hj
            · subst hj; rw [p1SuccDataU_deg_h, add_zero]; exact x.2
            · exact Submodule.zero_mem _
          change (if i = .h then N.d (idemRightVal x.1) else 0) =
            (twistRowDLin (p1SuccDataU R true) N zx).1 i
          rw [twistRowDLin_of_mem (p1SuccDataU R true) N hmem i]
          change (if i = .h then N.d (idemRightVal x.1) else 0) =
            N.d (if i = .h then idemRightVal x.1 else 0) -
              (p.negOnePow : ℤ) • ∑ j, N.rmodule.smul (op ((p1SuccDataU R true).δ j i))
                (if j = .h then idemRightVal x.1 else 0)
          rw [Finset.sum_eq_single .h (fun j _ hj ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]; exact N.rmodule.smul_zero _) (by simp),
            ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), p1SuccDataU_delta_h_left, MulOpposite.op_zero,
            show N.rmodule.smul (0 : (p1LocU R true).Aᵐᵒᵖ) (idemRightVal x.1) = 0 from N.rmodule.zero_smul _,
            smul_zero, sub_zero]
          split_ifs <;> simp) }
  hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦
    idemRightVal_ext (Subtype.ext (funext fun i ↦
      if hi : i = .h then
        show (if i = .h then (idemRightVal x).1 .h else 0) = (idemRightVal x).1 i from by
          subst hi; rfl
      else
        show (if i = .h then (idemRightVal x).1 .h else 0) = (idemRightVal x).1 i from by
          simp only [hi, ite_false]
          have h := congrArg (fun z : TwistRow.sub (p1SuccDataU R true) N ↦ z.1 i)
            (show idemRightVal x = _ from (show idemRightSub _ _ from x).2.symm)
          rw [h]
          let e5V : (p1LocV R true).A := @vertexIdempotent R (Fin 8) _ (QV' R) 5
          change 0 = ∑ j, N.rmodule.smul (op (TwistEnd.val (p1SuccDataU R true)
              ((p1SuccHom R true).toAlgebraHom e5V) j i)) ((idemRightVal x).1 j)
          exact (Finset.sum_eq_zero fun j _ ↦ by
            rw [p1SuccHom_val_e5 R, ite_eq_right (fun h ↦ hi h.2), MulOpposite.op_zero]
            exact N.rmodule.zero_smul _).symm)))
  inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ idemRightVal_ext rfl)

/-- Generic strict morphism `W ⊗_R e_5 V₁ ⟶ twistRowMod T₁ (W ⊗_R e_5 U₁) ρ₁` sending
`w ⊗ v` to the row `i ↦ w ⊗ ρ₁(v)_{.h, i}`. -/
def spPsiKGen (W : DifferentialGradedModule.{0, 0, 0} (degreeZero R R)) :
    tensorObj (@spCornerLeftBim R _ 8 (QV' R) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R)
        (p1DrinV_singlePinExt R)) W ⟶
      twistRowMod (p1SuccDataU R true)
        (tensorObj (@spCornerLeftBim R _ 8 (QU' R) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R)
          (p1DrinU_singlePinExt R)) W)
        (p1SuccHom R true) :=
  let PU := p1DrinU_singlePinExt R
  let PV := p1DrinV_singlePinExt R
  let T₁ := p1SuccDataU R true
  let ρ₁ := p1SuccHom R true
  let pureU := (tensorPure (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W).toLinearMap
  let e5U : (p1LocU R true).A := @vertexIdempotent R (Fin 8) _ (QU' R) 5
  let e5V : (p1LocV R true).A := @vertexIdempotent R (Fin 8) _ (QV' R) 5
  have h5_mul : ∀ (s : (p1LocV R true).A) (i : SuccIdx),
      e5U * TwistEnd.val T₁ (ρ₁.toAlgebraHom s) .h i = TwistEnd.val T₁ (ρ₁.toAlgebraHom s) .h i := fun s i ↦ by
    have h := ((ρ₁.toAlgebraHom s).cut .h i).1
    rwa [p1SuccDataU_f_eq, show (SuccIdx.h).base = 5 from rfl, p1LocUHom_eP1_eq] at h
  have h5_eq_zero : ∀ (y : (@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV).rightModule.M) (k i : SuccIdx),
      k ≠ .h → TwistEnd.val T₁ (ρ₁.toAlgebraHom (@spCLVal R _ 8 (QV' R) _ _ _ PV y)) k i = 0 := fun y k i hk ↦ by
    let yv : (p1LocV R true).A := @spCLVal R _ 8 (QV' R) _ _ _ PV y
    have hy : e5V * yv = yv := (show TwistCol.sub _ from y).2 ()
    change TwistEnd.val T₁ (ρ₁.toAlgebraHom yv) k i = 0
    rw [← hy, map_mul, show TwistEnd.val T₁ (ρ₁.toAlgebraHom e5V * ρ₁.toAlgebraHom yv) k i =
      ∑ l, TwistEnd.val T₁ (ρ₁.toAlgebraHom e5V) k l * TwistEnd.val T₁ (ρ₁.toAlgebraHom yv) l i from
        Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [p1SuccHom_val_e5 R, if_neg (fun h ↦ hk h.1), zero_mul]
  let mkU (s : (p1LocV R true).A) (i : SuccIdx) : (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU).rightModule.M :=
    @spCLMk R _ 8 (QU' R) _ _ _ PU (TwistEnd.val T₁ (ρ₁.toAlgebraHom s) .h i) (h5_mul s i)
  let hcutU (z : W.M) (s : (p1LocV R true).A) (i : SuccIdx) :
      (tensorObj (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W).rmodule.smul (op (T₁.f i)) (pureU z (mkU s i)) =
        pureU z (mkU s i) :=
    ((tensorPure (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W).map_right z (mkU s i) (T₁.f i)).symm.trans
      (congrArg (pureU z) (TwistCol.ent_ext _ (funext fun () ↦ ((ρ₁.toAlgebraHom s).cut .h i).2)))
  bimTensorLift (@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV) W
    (twistRowMod T₁ (tensorObj (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W) ρ₁)
    { toLinearMap :=
        { toFun := fun w ↦
            { toFun := fun y ↦ twistRowMk (fun i ↦ pureU w (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV y) i))
                (fun i ↦ by
                  exact ((tensorPure (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W).map_right w
                    (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV y) i) (T₁.f i)).symm.trans
                    (congrArg (pureU w) (TwistCol.ent_ext _ (funext fun () ↦ ((ρ₁.toAlgebraHom _).cut .h i).2))))
              map_add' := fun y₁ y₂ ↦ twistRowExt fun i ↦ by
                have h : mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV (y₁ + y₂)) i =
                    mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV y₁) i + mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV y₂) i :=
                  TwistCol.ent_ext _ (funext fun () ↦ by
                    change TwistEnd.val T₁ (ρ₁.toAlgebraHom (_ + _)) .h i = _; rw [map_add]; rfl)
                change pureU w (mkU _ i) = _; rw [h, map_add]; rfl
              map_smul' := fun r y ↦ twistRowExt fun i ↦ by
                have h : mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV (r • y)) i =
                    r • mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV y) i :=
                  TwistCol.ent_ext _ (funext fun () ↦ by
                    change TwistEnd.val T₁ (ρ₁.toAlgebraHom (r • _)) .h i = _; rw [map_smul]; rfl)
                change pureU w (mkU _ i) = _; rw [h, map_smul]; rfl }
          map_add' := fun w₁ w₂ ↦ LinearMap.ext fun y ↦ twistRowExt fun i ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
            change pureU (w₁ + w₂) (mkU _ i) = pureU w₁ (mkU _ i) + pureU w₂ (mkU _ i)
            rw [map_add, LinearMap.add_apply]
          map_smul' := fun r w ↦ LinearMap.ext fun y ↦ twistRowExt fun i ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
            change pureU (r • w) (mkU _ i) = r • pureU w (mkU _ i)
            rw [map_smul, LinearMap.smul_apply] }
      map_grading := fun p q w y i ↦ by
        let yv : (p1LocV R true).A := @spCLVal R _ 8 (QV' R) _ _ _ PV y.1
        have hyv : yv ∈ (p1LocV R true).grading q := by
          have h : yv ∈ (p1LocV R true).grading (q - 0) := y.2 ()
          rwa [sub_zero] at h
        have hm := (tensorPure (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W).map_grading p (q + T₁.deg i) w
          ⟨mkU yv i, fun () ↦ by
            have h := ρ₁.map_grading q yv hyv .h i
            rw [p1SuccDataU_deg_h, sub_zero] at h
            change TwistEnd.val T₁ (ρ₁.toAlgebraHom yv) .h i ∈ (p1LocU R true).grading (q + T₁.deg i - 0)
            rwa [sub_zero]⟩
        change pureU w.1 (mkU yv i) ∈ (tensorObj (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W).grading (p + q + T₁.deg i)
        rwa [add_assoc]
      map_right := fun w y (v' : (p1LocV R true).A) ↦ twistRowExt fun i ↦ by
        let yv : (p1LocV R true).A := @spCLVal R _ 8 (QV' R) _ _ _ PV y
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        change pureU w (mkU (yv * v') i) =
          ∑ k, (tensorObj (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W).rmodule.smul
            (op (TwistEnd.val T₁ (ρ₁.toAlgebraHom v') k i)) (pureU w (mkU yv k))
        simp_rw [show ∀ k, (tensorObj (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W).rmodule.smul
            (op (TwistEnd.val T₁ (ρ₁.toAlgebraHom v') k i)) (pureU w (mkU yv k)) =
            pureU w ((@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU).rightModule.rmodule.smul
              (op (TwistEnd.val T₁ (ρ₁.toAlgebraHom v') k i)) (mkU yv k)) from
          fun k ↦ ((tensorPure (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W).map_right _ _ _).symm]
        rw [← map_sum]
        congr 1
        refine TwistCol.ent_ext _ (funext fun () ↦ ?_)
        rw [TwistCol.ent_sum, Finset.sum_apply]
        change TwistEnd.val T₁ (ρ₁.toAlgebraHom (yv * v')) .h i = _
        rw [map_mul, show TwistEnd.val T₁ (ρ₁.toAlgebraHom yv * ρ₁.toAlgebraHom v') .h i =
          ∑ k, TwistEnd.val T₁ (ρ₁.toAlgebraHom yv) .h k * TwistEnd.val T₁ (ρ₁.toAlgebraHom v') k i from
            Matrix.mul_apply]; rfl
      balance := fun p q m w y r ↦ twistRowExt fun i ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hw : W.rmodule.smul (op r.1) w.1 = (r.1 : R) • w.1 := by
          rw [show op r.1 = (r.1 : R) • (1 : (degreeZero R R).Aᵐᵒᵖ) from by
            rw [← MulOpposite.op_one, ← MulOpposite.op_smul, smul_eq_mul, mul_one],
            show W.rmodule.smul ((r.1 : R) • (1 : (degreeZero R R).Aᵐᵒᵖ)) w.1 =
              (r.1 : R) • W.rmodule.smul 1 w.1 from W.isScalarTower.smul_assoc _ _ _,
            show W.rmodule.smul (1 : (degreeZero R R).Aᵐᵒᵖ) w.1 = w.1 from W.rmodule.one_smul _]
        have hy : @spCLVal R _ 8 (QV' R) _ _ _ PV
            (((@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV).leftAction.val.action m r).v q (q + m) rfl y).1 =
            (r.1 : R) • @spCLVal R _ 8 (QV' R) _ _ _ PV y.1 := by
          letI := QV' R
          have hla := @idemLeftBim_leftAct R _ (p1DrinVData R).algebra (degreeZero R R)
            (p1DrinVData R).algebra.baseHom
            (vertexIdempotent R PV.v₅) (vertexIdempotent_mem_gradeBy_zero _ PV.v₅)
            (vertexIdempotent_mul_self PV.v₅) (liftDerivation_vertexIdempotent R _ _ PV.v₅)
            (baseHom_comm (p1DrinVData R).algebra · _) m q r y
          change TwistCol.ent _ _ () = _
          exact hla.trans (by
            let yv : (p1LocV R true).A := @spCLVal R _ 8 (QV' R) _ _ _ PV y.1
            change (p1LocV R true).baseHom.toAlgebraHom r.1 * yv = (r.1 : R) • yv
            rw [show (p1LocV R true).baseHom.toAlgebraHom r.1 = (r.1 : R) • (1 : (p1LocV R true).A) from
              Algebra.algebraMap_eq_smul_one r.1, smul_mul_assoc, one_mul])
        change pureU (W.rmodule.smul (op r.1) w.1) _ = pureU w.1 (mkU _ i)
        rw [hw, hy, map_smul, LinearMap.smul_apply]
        have hmk : mkU ((r.1 : R) • @spCLVal R _ 8 (QV' R) _ _ _ PV y.1) i =
            (r.1 : R) • mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV y.1) i :=
          TwistCol.ent_ext _ (funext fun () ↦ by
            change TwistEnd.val T₁ (ρ₁.toAlgebraHom ((r.1 : R) • _)) .h i = _; rw [map_smul]; rfl)
        rw [hmk, map_smul]
      map_d := fun p w y ↦ by
        induction y using DirectSum.Decomposition.inductionOn
            (@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV).rightModule.grading with
        | zero =>
          refine twistRowExt fun i ↦ ?_
          have h0 : mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV 0) i = 0 :=
            TwistCol.ent_ext _ (funext fun () ↦ by
              change TwistEnd.val T₁ (ρ₁.toAlgebraHom 0) .h i = 0; rw [map_zero]; rfl)
          have h0m : (twistRowMk (fun l ↦ pureU w.1 (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV 0) l))
              (hcutU w.1 (@spCLVal R _ 8 (QV' R) _ _ _ PV 0)) :
              (twistRowMod T₁ (tensorObj (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W) ρ₁).M) = 0 :=
            twistRowExt fun l ↦ by
              have hl : mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV 0) l = 0 :=
                TwistCol.ent_ext _ (funext fun () ↦ by
                  change TwistEnd.val T₁ (ρ₁.toAlgebraHom 0) .h l = 0; rw [map_zero]; rfl)
              change pureU w.1 _ = 0; rw [hl, map_zero]
          have h0d : (@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV).rightModule.d 0 = 0 := map_zero _
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          change twistRowEnt ((twistRowMod T₁ _ ρ₁).d (twistRowMk _ (hcutU w.1 _))) i = _
          rw [h0m, map_zero (twistRowMod T₁ _ ρ₁).d, h0d]
          change 0 = pureU (W.d w.1) (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV 0) i) +
            (p.negOnePow : ℤ) • pureU w.1 (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV 0) i)
          rw [h0, map_zero, map_zero, smul_zero, add_zero]
        | add y₁ y₂ h₁ h₂ =>
          have hadd : ∀ (z : W.M) (a b : (@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV).rightModule.M),
              (twistRowMk (fun i ↦ pureU z (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV (a + b)) i))
                  (hcutU z (@spCLVal R _ 8 (QV' R) _ _ _ PV (a + b))) :
                (twistRowMod T₁ (tensorObj (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W) ρ₁).M) =
              twistRowMk (fun i ↦ pureU z (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV a) i))
                (hcutU z (@spCLVal R _ 8 (QV' R) _ _ _ PV a)) +
              twistRowMk (fun i ↦ pureU z (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV b) i))
                (hcutU z (@spCLVal R _ 8 (QV' R) _ _ _ PV b)) :=
            fun z a b ↦ twistRowExt fun i ↦ by
              have h : mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV (a + b)) i =
                  mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV a) i + mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV b) i :=
                TwistCol.ent_ext _ (funext fun () ↦ by
                  change TwistEnd.val T₁ (ρ₁.toAlgebraHom (_ + _)) .h i = _; rw [map_add]; rfl)
              change pureU z _ = _; rw [h, map_add]; rfl
          have h1' : (twistRowMod T₁ (tensorObj (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W) ρ₁).d
              (twistRowMk (fun i ↦ pureU w.1 (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV y₁) i)) (hcutU w.1 _)) =
              twistRowMk (fun i ↦ pureU (W.d w.1) (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV y₁) i)) (hcutU _ _) +
              (p.negOnePow : ℤ) • twistRowMk (fun i ↦ pureU w.1 (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV
                ((@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV).rightModule.d y₁)) i)) (hcutU w.1 _) := h₁
          have h2' : (twistRowMod T₁ (tensorObj (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W) ρ₁).d
              (twistRowMk (fun i ↦ pureU w.1 (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV y₂) i)) (hcutU w.1 _)) =
              twistRowMk (fun i ↦ pureU (W.d w.1) (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV y₂) i)) (hcutU _ _) +
              (p.negOnePow : ℤ) • twistRowMk (fun i ↦ pureU w.1 (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV
                ((@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV).rightModule.d y₂)) i)) (hcutU w.1 _) := h₂
          have hdy_add : (@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV).rightModule.d (y₁ + y₂) =
              (@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV).rightModule.d y₁ +
              (@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV).rightModule.d y₂ := map_add _ _ _
          have hdy_mk : (twistRowMk (fun i ↦ pureU w.1 (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV
                ((@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV).rightModule.d (y₁ + y₂))) i)) (hcutU w.1 _) :
                (twistRowMod T₁ (tensorObj (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W) ρ₁).M) =
              twistRowMk (fun i ↦ pureU w.1 (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV
                ((@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV).rightModule.d y₁ +
                  (@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV).rightModule.d y₂)) i)) (hcutU w.1 _) :=
            twistRowExt fun i ↦ by
              change pureU w.1 (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV
                ((@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV).rightModule.d (y₁ + y₂))) i) = _
              rw [hdy_add]
          change (twistRowMod T₁ _ ρ₁).d (twistRowMk (fun i ↦ pureU w.1 (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV (y₁ + y₂)) i))
              (hcutU w.1 _)) =
            twistRowMk (fun i ↦ pureU (W.d w.1) (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV (y₁ + y₂)) i)) (hcutU _ _) +
            (p.negOnePow : ℤ) • twistRowMk (fun i ↦ pureU w.1 (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV
              ((@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV).rightModule.d (y₁ + y₂))) i)) (hcutU w.1 _)
          rw [hadd w.1 y₁ y₂, map_add, h1', h2', hadd _ y₁ y₂, hdy_mk, hadd w.1 _ _, smul_add]; abel
        | @homogeneous q y =>
        refine twistRowExt fun i ↦ ?_
        let yv : (p1LocV R true).A := @spCLVal R _ 8 (QV' R) _ _ _ PV y.1
        have hy_mem : yv ∈ (p1LocV R true).grading q := by
          have h : yv ∈ (p1LocV R true).grading (q - 0) := y.2 ()
          rwa [sub_zero] at h
        have hmem : (twistRowMk (fun l ↦ pureU w.1 (mkU yv l)) (hcutU w.1 yv) :
            (twistRowMod T₁ (tensorObj (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W) ρ₁).M) ∈
            TwistRow.gr T₁ _ (p + q) := fun l ↦ by
          have hm := (tensorPure (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W).map_grading p (q + T₁.deg l) w
            ⟨mkU yv l, fun () ↦ by
              have h := ρ₁.map_grading q yv hy_mem .h l
              rw [p1SuccDataU_deg_h, sub_zero] at h
              change TwistEnd.val T₁ (ρ₁.toAlgebraHom yv) .h l ∈ (p1LocU R true).grading (q + T₁.deg l - 0)
              rwa [sub_zero]⟩
          change pureU w.1 (mkU yv l) ∈ (tensorObj (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W).grading (p + q + T₁.deg l)
          rwa [add_assoc]
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        change (twistRowDLin T₁ _ (twistRowMk (fun l ↦ pureU w.1 (mkU yv l)) (hcutU w.1 yv) :
            (twistRowMod T₁ (tensorObj (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W) ρ₁).M)).1 i = _
        rw [twistRowDLin_of_mem T₁ _ hmem i]
        change (tensorObj _ W).d (pureU w.1 (mkU _ i)) -
            ((p + q).negOnePow : ℤ) • ∑ l, (tensorObj _ W).rmodule.smul (op (T₁.δ l i)) (pureU w.1 (mkU _ l)) =
          pureU (W.d w.1) (mkU _ i) +
            (p.negOnePow : ℤ) • pureU w.1 (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV
              ((@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV).rightModule.d y.1)) i)
        rw [(tensorPure _ W).map_d p w (mkU (@spCLVal R _ 8 (QV' R) _ _ _ PV y.1) i)]
        have hmr : ∀ l, (tensorObj (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W).rmodule.smul (op (T₁.δ l i))
              (pureU w.1 (mkU yv l)) =
            pureU w.1 ((@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU).rightModule.rmodule.smul (op (T₁.δ l i)) (mkU yv l)) :=
          fun l ↦ ((tensorPure (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) W).map_right _ _ _).symm
        simp_rw [hmr]
        rw [add_sub_assoc]
        congr 1
        rw [← map_sum (pureU w.1), ← map_zsmul (pureU w.1) ((p + q).negOnePow : ℤ),
          ← map_zsmul (pureU w.1) (p.negOnePow : ℤ), ← map_sub (pureU w.1),
          ← map_zsmul (pureU w.1) (p.negOnePow : ℤ)]
        congr 1
        refine TwistCol.ent_ext _ (funext fun () ↦ ?_)
        have hdyV : @spCLVal R _ 8 (QV' R) _ _ _ PV
            ((@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV).rightModule.d y.1) =
            (p1LocV R true).d yv := by
          change TwistCol.ent (@spCLData R _ 8 (QV' R) _ _ _ PV)
            ((TwistCol.module (@spCLData R _ 8 (QV' R) _ _ _ PV)).d y.1) () = _
          rw [TwistCol.ent_d]
          change ∑ _ : PUnit, (0 : (p1LocV R true).A) * _ + ((0 : ℤ).negOnePow : ℤ) • _ = _
          simp; rfl
        have hdyU : TwistCol.ent (@spCLData R _ 8 (QU' R) _ _ _ PU)
            ((@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU).rightModule.d (mkU yv i)) () =
            (p1LocU R true).d (TwistEnd.val T₁ (ρ₁.toAlgebraHom yv) .h i) := by
          change TwistCol.ent (@spCLData R _ 8 (QU' R) _ _ _ PU)
            ((TwistCol.module (@spCLData R _ 8 (QU' R) _ _ _ PU)).d (mkU yv i)) () = _
          rw [TwistCol.ent_d]
          change ∑ _ : PUnit, (0 : (p1LocU R true).A) * _ + ((0 : ℤ).negOnePow : ℤ) • _ = _
          simp; rfl
        change (p.negOnePow : ℤ) • TwistCol.ent (@spCLData R _ 8 (QU' R) _ _ _ PU) _ () -
            ((p + q).negOnePow : ℤ) • TwistCol.ent (@spCLData R _ 8 (QU' R) _ _ _ PU) (∑ l, _) () =
          (p.negOnePow : ℤ) • TwistEnd.val T₁ (ρ₁.toAlgebraHom _) .h i
        rw [hdyU, hdyV, ρ₁.map_d yv,
          show TwistEnd.val T₁ ((TwistEnd.dga T₁).d (ρ₁.toAlgebraHom _)) .h i =
            TwistEnd.val T₁ (TwistEnd.dLin T₁ (ρ₁.toAlgebraHom _)) .h i from rfl,
          TwistEnd.val_dLin_homog T₁ (ρ₁.map_grading q _ hy_mem), TwistCol.ent_sum, Finset.sum_apply]
        rw [show ∑ l, T₁.δ .h l * TwistEnd.val T₁ (ρ₁.toAlgebraHom yv) l i = 0 from
            Finset.sum_eq_zero fun l _ ↦ by
              rw [show T₁.δ .h l = 0 from p1SuccDataU_delta_h_left R true l, zero_mul],
          zero_add, show TwistCol.sgn T₁ .h = 1 from by simp [TwistCol.sgn, T₁, p1SuccDataU_deg_h],
          one_zsmul, smul_sub, smul_smul, ← smc_sgn_add]
        exact congrArg (fun z ↦ (p.negOnePow : ℤ) • (p1LocU R true).d (TwistEnd.val T₁ (ρ₁.toAlgebraHom yv) .h i) -
          ((p + q).negOnePow : ℤ) • z) (Finset.sum_congr rfl fun _ _ ↦ rfl) }

lemma spPsiKGen_pure (W : DifferentialGradedModule.{0, 0, 0} (degreeZero R R))
    (w : W.M) (y : (@spCornerLeftBim R _ 8 (QV' R) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R)
      (p1DrinV_singlePinExt R)).rightModule.M) (i : SuccIdx) :
    twistRowEnt ((spPsiKGen R W).toFun ((tensorPure _ W).toLinearMap w y)) i =
      (tensorPure _ W).toLinearMap w (@spCLMk R _ 8 (QU' R) (p1LocU R false) (p1DrinUData R)
        (p1DrinUIsPin R) (p1DrinU_singlePinExt R)
        (TwistEnd.val (p1SuccDataU R true) ((p1SuccHom R true).toAlgebraHom
          (@spCLVal R _ 8 (QV' R) _ _ _ (p1DrinV_singlePinExt R) y)) .h i) (by
            have h := (((p1SuccHom R true).toAlgebraHom
              (@spCLVal R _ 8 (QV' R) _ _ _ (p1DrinV_singlePinExt R) y)).cut .h i).1
            rwa [p1SuccDataU_f_eq, show (SuccIdx.h).base = 5 from rfl, p1LocUHom_eP1_eq] at h)) :=
  congrArg (fun z ↦ twistRowEnt z i)
    (bimTensorLift_pure (@spCornerLeftBim R _ 8 (QV' R) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R)
      (p1DrinV_singlePinExt R)) W
      (twistRowMod (p1SuccDataU R true)
        (tensorObj (@spCornerLeftBim R _ 8 (QU' R) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R)
          (p1DrinU_singlePinExt R)) W) (p1SuccHom R true)) _ w y)

/-- Strict morphism `spVarK PV (GM) ⟶ twistRowMod T₁ (spVarK PU M) ρ₁`. -/
def spPsiK (M : DifferentialGradedModule.{0, 0, 0} (p1LocU R true)) :
    @spVarK R _ 8 (QV' R) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_singlePinExt R)
        (twistRowMod (p1SuccDataU R true) M (p1SuccHom R true)) ⟶
      twistRowMod (p1SuccDataU R true)
        (@spVarK R _ 8 (QU' R) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_singlePinExt R) M)
        (p1SuccHom R true) :=
  shiftMap ((tensorCompFunctor (@spCornerLeftBim R _ 8 (QV' R) _ _ _ (p1DrinV_singlePinExt R))).map
      (spCorner4Iso R M).hom ≫
    spPsiKGen R (@spCornerRightMod R _ 8 (QU' R) _ _ _ (p1DrinU_singlePinExt R) 4 M)) 1 ≫
  (twistRowShiftIso (p1SuccDataU R true) _ (p1SuccHom R true) 1).inv

private lemma spPsiK_comp_alpha (M : DifferentialGradedModule.{0, 0, 0} (p1LocU R true)) :
    @spVarAlpha R _ 8 (QV' R) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_singlePinExt R)
        (twistRowMod (p1SuccDataU R true) M (p1SuccHom R true)) ≫ spPsiA R M =
      spPsiK R M ≫ twistRowMap (p1SuccDataU R true) (p1SuccHom R true)
        (@spVarAlpha R _ 8 (QU' R) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_singlePinExt R) M) := by
  let PU := p1DrinU_singlePinExt R
  let PV := p1DrinV_singlePinExt R
  let T₁ := p1SuccDataU R true
  let ρ₁ := p1SuccHom R true
  let GM := twistRowMod T₁ M ρ₁
  refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun (z : (tensorObj
      (@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV)
      (@spCornerRightMod R _ 8 (QV' R) _ _ _ PV 4 GM)).M) ↦ ?_)
  refine bimTensor_induction (@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV)
      (@spCornerRightMod R _ 8 (QV' R) _ _ _ PV 4 GM)
      (P := fun z ↦ (@spVarAlpha R _ 8 (QV' R) _ _ _ PV GM ≫ spPsiA R M).toFun z =
        (spPsiK R M ≫ twistRowMap T₁ ρ₁ (@spVarAlpha R _ 8 (QU' R) _ _ _ PU M)).toFun z)
      (by simp) (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
      (fun r a ha ↦ by rw [map_smul, map_smul, ha]) (fun x y ↦ twistRowExt fun i ↦ ?_) z
  have hpar_comm : ∀ x', (spCorner4Iso R M).hom.toFun (koszulParity _ x') =
      koszulParity _ ((spCorner4Iso R M).hom.toFun x') := fun x' ↦ by
    induction x' using DirectSum.Decomposition.inductionOn
        (@spCornerRightMod R _ 8 (QV' R) _ _ _ PV 4 GM).grading with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | @homogeneous p a =>
      rw [koszulParity_of_mem _ a.2, map_zsmul,
        koszulParity_of_mem _ ((spCorner4Iso R M).hom.map_grading p a.1 a.2)]
  have hpsiA_pure : ∀ (m : GM.M) (v : (p1LocV R true).A),
      twistRowEnt ((spPsiA R M).toFun ((tensorPure (regular (p1LocForgetV R)) (restrictScalars (p1LocForgetV R) GM)).toLinearMap m v)) i =
        ∑ j, (tensorPure (regular (p1LocForgetU R)) (restrictScalars (p1LocForgetU R) M)).toLinearMap
          (twistRowEnt ((spRowRestrictIso R M).hom.toFun m) j)
          (TwistEnd.val T₁ (ρ₁.toAlgebraHom v) j i) := fun m v ↦
    (congrArg (fun z ↦ twistRowEnt ((spPsiAGen R (restrictScalars (p1LocForgetU R) M)).toFun z) i)
      (tensorCompFunctor_map_pure' (regular (p1LocForgetV R)) (spRowRestrictIso R M).hom m v)).trans
      (spPsiAGen_pure R (restrictScalars (p1LocForgetU R) M) ((spRowRestrictIso R M).hom.toFun m) v i)
  have hpsiK_pure : twistRowEnt ((spPsiK R M).toFun ((tensorPure _ _).toLinearMap x y)) i =
      (tensorPure _ _).toLinearMap ((spCorner4Iso R M).hom.toFun x)
        (@spCLMk R _ 8 (QU' R) _ _ _ PU (TwistEnd.val T₁ (ρ₁.toAlgebraHom (@spCLVal R _ 8 (QV' R) _ _ _ PV y)) .h i) (by
          have h := ((ρ₁.toAlgebraHom (@spCLVal R _ 8 (QV' R) _ _ _ PV y)).cut .h i).1
          rwa [p1SuccDataU_f_eq, show (SuccIdx.h).base = 5 from rfl, p1LocUHom_eP1_eq] at h)) := by
    change twistRowEnt ((spPsiKGen R _).toFun (((tensorCompFunctor _).map (spCorner4Iso R M).hom).toFun _)) i = _
    exact (congrArg (fun z ↦ twistRowEnt ((spPsiKGen R (@spCornerRightMod R _ 8 (QU' R) _ _ _ PU 4 M)).toFun z) i)
      (tensorCompFunctor_map_pure' (@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV) (spCorner4Iso R M).hom x y)).trans
      (spPsiKGen_pure R (@spCornerRightMod R _ 8 (QU' R) _ _ _ PU 4 M) ((spCorner4Iso R M).hom.toFun x) y i)
  change twistRowEnt ((spPsiA R M).toFun ((@spVarAlpha R _ 8 (QV' R) _ _ _ PV GM).toFun _)) i =
    (@spVarAlpha R _ 8 (QU' R) _ _ _ PU M).toFun (twistRowEnt ((spPsiK R M).toFun _) i)
  rw [show (@spVarAlpha R _ 8 (QV' R) _ _ _ PV GM).toFun
        ((tensorPure (@spCornerLeftBim R _ 8 (QV' R) _ _ _ PV) (@spCornerRightMod R _ 8 (QV' R) _ _ _ PV 4 GM)).toLinearMap x y) = _ from
      @spVarAlpha_pure R _ 8 (QV' R) _ _ _ PV GM x y,
    map_sub, show twistRowEnt (_ - _) i = twistRowEnt _ i - twistRowEnt _ i from rfl]
  set yv : (p1LocV R true).A := @spCLVal R _ 8 (QV' R) _ _ _ PV y
  set ηV : (p1LocV R true).A := @ofArrow R (Fin 8) _ (QV' R) 5 4 (.inl mkEta)
  set pxV : GM.M := @spCRVal R _ 8 (QV' R) _ _ _ PV 4 GM
    (koszulParity (@spCornerRightMod R _ 8 (QV' R) _ _ _ PV 4 GM) x)
  change twistRowEnt ((spPsiA R M).toFun
      ((tensorPure (regular (p1LocForgetV R)) (restrictScalars (p1LocForgetV R) GM)).toLinearMap
        (GM.rmodule.smul (op ηV) pxV) yv)) i -
    twistRowEnt ((spPsiA R M).toFun
      ((tensorPure (regular (p1LocForgetV R)) (restrictScalars (p1LocForgetV R) GM)).toLinearMap
        pxV (ηV * yv))) i = _
  have hpc : @spCRVal R _ 8 (QU' R) _ _ _ PU 4 M
        (koszulParity (@spCornerRightMod R _ 8 (QU' R) _ _ _ PU 4 M) ((spCorner4Iso R M).hom.toFun x)) =
      @spCRVal R _ 8 (QU' R) _ _ _ PU 4 M
        ((spCorner4Iso R M).hom.toFun (koszulParity (@spCornerRightMod R _ 8 (QV' R) _ _ _ PV 4 GM) x)) :=
    congrArg (@spCRVal R _ 8 (QU' R) _ _ _ PU 4 M) (hpar_comm x).symm
  rw [hpsiA_pure, hpsiA_pure, hpsiK_pure,
    show (@spVarAlpha R _ 8 (QU' R) _ _ _ PU M).toFun
        ((tensorPure (@spCornerLeftBim R _ 8 (QU' R) _ _ _ PU) (@spCornerRightMod R _ 8 (QU' R) _ _ _ PU 4 M)).toLinearMap _ _) = _ from
      @spVarAlpha_pure R _ 8 (QU' R) _ _ _ PU M _ _]
  erw [hpc]
  set px := koszulParity _ x
  have hpx_zero : ∀ j, j ≠ .e → twistRowEnt (idemRightVal px) j = 0 := fun j hj ↦ by
    have h4 := congrArg (fun z ↦ twistRowEnt z j) (show idemRightVal px = _ from (show idemRightSub GM _ from px).2.symm)
    rw [h4]
    change ∑ k, M.rmodule.smul (op (TwistEnd.val _ _ k j)) _ = 0
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [MulOpposite.unop_op, p1SuccHom_val_e4 R, ite_eq_right (fun h ↦ hj h.2), MulOpposite.op_zero]
      exact M.rmodule.zero_smul _
  have hpx_eta : ∀ j, twistRowEnt (GM.rmodule.smul (op ηV) (idemRightVal px)) j =
      if j = .h then M.rmodule.smul (op (@ofArrow R (Fin 8) _ (QU' R) 5 4 (.inl mkEta)))
        (twistRowEnt (idemRightVal px) .e) else 0 := fun j ↦ by
    change ∑ k, M.rmodule.smul (op (TwistEnd.val T₁ (ρ₁.toAlgebraHom ηV) k j)) (twistRowEnt (idemRightVal px) k) = _
    rw [Finset.sum_eq_single .e (fun k _ hk ↦ by
      rw [show TwistEnd.val T₁ (ρ₁.toAlgebraHom ηV) k j = _ from p1SuccHom_val_eta R k j,
        ite_eq_right (fun h ↦ hk h.1), MulOpposite.op_zero]; exact M.rmodule.zero_smul _) (by simp)]
    rw [show TwistEnd.val T₁ (ρ₁.toAlgebraHom ηV) .e j = _ from p1SuccHom_val_eta R .e j]
    by_cases hj : j = .h
    · subst hj; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]
    · rw [ite_eq_right (fun h ↦ hj h.2), ite_eq_right hj, MulOpposite.op_zero]; exact M.rmodule.zero_smul _
  congr 1
  · rw [Finset.sum_eq_single .h (fun j _ hj ↦ by
      rw [show twistRowEnt ((spRowRestrictIso R M).hom.toFun (GM.rmodule.smul (op ηV) pxV)) j =
        twistRowEnt (GM.rmodule.smul (op ηV) (idemRightVal px)) j from rfl,
        hpx_eta j, ite_eq_right hj, map_zero, LinearMap.zero_apply]) (by simp)]
    rw [show twistRowEnt ((spRowRestrictIso R M).hom.toFun (GM.rmodule.smul (op ηV) pxV)) .h =
        twistRowEnt (GM.rmodule.smul (op ηV) (idemRightVal px)) .h from rfl,
      hpx_eta .h, ite_eq_left rfl]
    rfl
  · rw [Finset.sum_eq_single .e (fun j _ hj ↦ by
      rw [show twistRowEnt ((spRowRestrictIso R M).hom.toFun pxV) j =
        twistRowEnt (idemRightVal px) j from rfl,
        hpx_zero j hj, map_zero, LinearMap.zero_apply]) (by simp)]
    refine congrArg _ ?_
    rw [map_mul]
    change ∑ k, TwistEnd.val T₁ (ρ₁.toAlgebraHom ηV) .e k * TwistEnd.val T₁ (ρ₁.toAlgebraHom yv) k i = _
    rw [Finset.sum_eq_single .h (fun k _ hk ↦ by
      rw [show TwistEnd.val T₁ (ρ₁.toAlgebraHom ηV) .e k = _ from p1SuccHom_val_eta R .e k,
        ite_eq_right (fun h ↦ hk h.2), zero_mul]) (by simp),
      show TwistEnd.val T₁ (ρ₁.toAlgebraHom ηV) .e .h = _ from p1SuccHom_val_eta R .e .h,
      ite_eq_left ⟨rfl, rfl⟩]
    rfl

/-- Bijectivity on `Hom(spVarK M, N)` induced by `spPsiK R M`. -/
private theorem spHomK_bijective
    (M N : DifferentialGradedModule.{0, 0, 0} (p1LocU R true)) :
    let T₁ := p1SuccDataU R true
    let ρ₁ := p1SuccHom R true
    let P₁ := p1SuccBim R true
    let PU := p1DrinU_singlePinExt R
    let PV := p1DrinV_singlePinExt R
    Function.Bijective (fun f : (toD' (p1LocU R true)).obj (@spVarK R _ 8 (QU' R) _ _ _ PU M) ⟶
        (toD' (p1LocU R true)).obj N ↦
      (toD' (p1LocV R true)).map (spPsiK R M) ≫
        (twistRowDerivedIso T₁ _ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
        (rHomD P₁).map f ≫
        (twistRowDerivedIso T₁ N SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv) := by
  let PU := p1DrinU_singlePinExt R
  let PV := p1DrinV_singlePinExt R
  let T₁ := p1SuccDataU R true
  let ρ₁ := p1SuccHom R true
  let P₁ := p1SuccBim R true
  let CLU := @spCornerLeftBim R _ 8 (QU' R) _ _ _ PU
  let CLV := @spCornerLeftBim R _ 8 (QV' R) _ _ _ PV
  let W := @spCornerRightMod R _ 8 (QU' R) _ _ _ PU 4 M
  obtain ⟨_, hwU⟩ := p1Drin_isWeighted R true (p1TestsU R true)
  obtain ⟨_, hwV⟩ := p1Drin_isWeighted R true (p1TestsV R true)
  have htpU : TensorPreservesQuasiIso CLU :=
    @tensorPreservesQuasiIso_idemLeft_base R _ 8 (QU' R) (p1DrinUData R) _ hwU _ _ _ _ _
  have htpV : TensorPreservesQuasiIso CLV :=
    @tensorPreservesQuasiIso_idemLeft_base R _ 8 (QV' R) (p1DrinVData R) _ hwV _ _ _ _ _
  have hkrU : kProj (p1LocU R true) CLU.rightModule :=
    TwistCol.leftOrthogonal _ (fun _ ↦ 0) (fun _ _ h ↦ (h rfl).elim)
  have hkrV : kProj (p1LocV R true) CLV.rightModule :=
    TwistCol.leftOrthogonal _ (fun _ ↦ 0) (fun _ _ h ↦ (h rfl).elim)
  -- Strip the outer `shift _ 1` via `toDShiftIso` and work with `spPsiKGen R W`.
  -- `W ⊗_R e_5 U₁` is replaced by a `kProj` resolution `Wp → W` over `degreeZero R R`.
  obtain ⟨Wp, p, hp_qi, hWp⟩ := exists_quasiIso_leftOrthogonal_acyclic (degreeZero R R) W
  have hWp_U : kProj (p1LocU R true) (tensorObj CLU Wp) := kProj_tensor CLU hkrU hWp
  haveI : IsIso ((toD' (p1LocU R true)).map ((tensorCompFunctor CLU).map p)) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).2 (htpU p hp_qi)
  haveI : IsIso ((toD' (p1LocV R true)).map ((tensorCompFunctor CLV).map p)) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).2 (htpV p hp_qi)
  let N' := DifferentialGradedModule.shift N (-1)
  have hcore : ∀ (Z : DifferentialGradedModule.{0, 0, 0} (p1LocU R true)),
      Function.Bijective (fun f : (toD' (p1LocU R true)).obj (tensorObj CLU Wp) ⟶
          (toD' (p1LocU R true)).obj Z ↦
        (toD' (p1LocV R true)).map (spPsiKGen R Wp) ≫
          (twistRowDerivedIso T₁ _ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
          (rHomD P₁).map f ≫
          (twistRowDerivedIso T₁ Z SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv) := fun Z ↦ by
    -- Conjugate with `homDataAdjEquiv` for `CLU` and `CLV`!
    let TeU : TwistCol.Data (p1LocU R true) Unit := @spCLData R _ 8 (QU' R) _ _ _ PU
    let ρeU : (degreeZero R R).Hom (TwistEnd.dga TeU) :=
      twistEndDiagHom TeU (p1LocU R true).baseHom (fun b _ ↦ baseHom_comm _ b _)
        (fun _ _ _ _ _ ↦ by change _ * 0 = _ • (0 * _); rw [mul_zero, zero_mul, smul_zero])
    let TeV : TwistCol.Data (p1LocV R true) Unit := @spCLData R _ 8 (QV' R) _ _ _ PV
    let ρeV : (degreeZero R R).Hom (TwistEnd.dga TeV) :=
      twistEndDiagHom TeV (p1LocV R true).baseHom (fun b _ ↦ baseHom_comm _ b _)
        (fun _ _ _ _ _ ↦ by change _ * 0 = _ • (0 * _); rw [mul_zero, zero_mul, smul_zero])
    let eqU : ((toD' (p1LocU R true)).obj (tensorObj CLU Wp) ⟶ (toD' (p1LocU R true)).obj Z) ≃
        ((toD' (degreeZero R R)).obj Wp ⟶
          (toD' (degreeZero R R)).obj (twistRowMod TeU Z ρeU)) :=
      (homDataAdjEquiv CLU htpU hkrU Wp (twistRowHomData TeU _ ρeU)
        (twistRowStrictUnit TeU ρeU Wp) (twistRowStrictUnit_spec TeU ρeU Wp) _).trans
      { toFun := fun g ↦ g ≫ (twistRowDerivedIso TeU Z (fun _ ↦ 0) (fun _ _ h ↦ (h rfl).elim) ρeU).inv
        invFun := fun g ↦ g ≫ (twistRowDerivedIso TeU Z (fun _ ↦ 0) (fun _ _ h ↦ (h rfl).elim) ρeU).hom
        left_inv := fun g ↦ by simp
        right_inv := fun g ↦ by simp }
    let eqV : ((toD' (p1LocV R true)).obj (tensorObj CLV Wp) ⟶
          (toD' (p1LocV R true)).obj (twistRowMod T₁ Z ρ₁)) ≃
        ((toD' (degreeZero R R)).obj Wp ⟶
          (toD' (degreeZero R R)).obj (twistRowMod TeV (twistRowMod T₁ Z ρ₁) ρeV)) :=
      (homDataAdjEquiv CLV htpV hkrV Wp (twistRowHomData TeV _ ρeV)
        (twistRowStrictUnit TeV ρeV Wp) (twistRowStrictUnit_spec TeV ρeV Wp) _).trans
      { toFun := fun g ↦ g ≫ (twistRowDerivedIso TeV _ (fun _ ↦ 0) (fun _ _ h ↦ (h rfl).elim) ρeV).inv
        invFun := fun g ↦ g ≫ (twistRowDerivedIso TeV _ (fun _ ↦ 0) (fun _ _ h ↦ (h rfl).elim) ρeV).hom
        left_inv := fun g ↦ by simp
        right_inv := fun g ↦ by simp }
    let e5 : twistRowMod TeU Z ρeU ≅ twistRowMod TeV (twistRowMod T₁ Z ρ₁) ρeV :=
      (twistRowIdemIso (N := Z) (p1LocU R true).baseHom (TeU.f ()) (TeU.f_mem ()) (TeU.f_idem ()) (TeU.f_d ())
          (fun b ↦ baseHom_comm _ b _)) ≪≫
        (spCorner5Iso R Z).symm ≪≫
        (twistRowIdemIso (N := twistRowMod T₁ Z ρ₁) (p1LocV R true).baseHom (TeV.f ()) (TeV.f_mem ())
          (TeV.f_idem ()) (TeV.f_d ()) (fun b ↦ baseHom_comm _ b _)).symm
    have hcomm : ∀ f : (toD' (p1LocU R true)).obj (tensorObj CLU Wp) ⟶ (toD' (p1LocU R true)).obj Z,
        eqV ((toD' (p1LocV R true)).map (spPsiKGen R Wp) ≫
          (twistRowDerivedIso T₁ _ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
          (rHomD P₁).map f ≫
          (twistRowDerivedIso T₁ Z SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv) =
        eqU f ≫ (toD' (degreeZero R R)).map e5.hom := by
      intro f
      obtain ⟨fh, rfl⟩ := (bijective_q_map_of_leftOrthogonal hWp_U _).2 f
      obtain ⟨fs, rfl⟩ := (toHomotopyCategory (p1LocU R true)).map_surjective fh
      change _ = _
      have hU : eqU ((toD' (p1LocU R true)).map fs) =
          (toD' (degreeZero R R)).map (twistRowStrictUnit TeU ρeU Wp ≫ twistRowMap TeU ρeU fs) := by
        change ((toD' (degreeZero R R)).map (twistRowStrictUnit TeU ρeU Wp) ≫
            (homDataDerivedIso CLU hkrU (tensorObj CLU Wp) (twistRowHomData TeU _ ρeU)).hom ≫
            (rHomD CLU).map ((toD' (p1LocU R true)).map fs)) ≫
            (twistRowDerivedIso TeU Z (fun _ ↦ 0) (fun _ _ h ↦ (h rfl).elim) ρeU).inv = _
        have hn : (toD' (degreeZero R R)).map (twistRowMap TeU ρeU fs) ≫
              (twistRowDerivedIso TeU Z (fun _ ↦ 0) (fun _ _ h ↦ (h rfl).elim) ρeU).hom =
            (homDataDerivedIso CLU hkrU (tensorObj CLU Wp) (twistRowHomData TeU _ ρeU)).hom ≫
              (rHomD CLU).map ((toD' (p1LocU R true)).map fs) :=
          twistRowDerivedIso_natural TeU (fun _ ↦ 0) (fun _ _ h ↦ (h rfl).elim) ρeU fs
        rw [Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Functor.map_comp]
      have hnatP₁ : (twistRowDerivedIso T₁ _ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
            (rHomD P₁).map ((toD' (p1LocU R true)).map fs) ≫
            (twistRowDerivedIso T₁ Z SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv =
          (toD' (p1LocV R true)).map (twistRowMap T₁ ρ₁ fs) := by
        have hn : (toD' (p1LocV R true)).map (twistRowMap T₁ ρ₁ fs) ≫
              (twistRowDerivedIso T₁ Z SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom =
            (twistRowDerivedIso T₁ (tensorObj CLU Wp) SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
              (rHomD P₁).map ((toD' (p1LocU R true)).map fs) :=
          twistRowDerivedIso_natural T₁ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁ fs
        rw [← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have hfs : ((quasiIsomorphisms' (p1LocU R true)).Q.map ((toHomotopyCategory (p1LocU R true)).map fs)) =
          (toD' (p1LocU R true)).map fs := rfl
      rw [hfs, hU, hnatP₁, ← Functor.map_comp]
      have hV : eqV ((toD' (p1LocV R true)).map (spPsiKGen R Wp ≫ twistRowMap T₁ ρ₁ fs)) =
          (toD' (degreeZero R R)).map (twistRowStrictUnit TeV ρeV Wp ≫
            twistRowMap TeV ρeV (spPsiKGen R Wp ≫ twistRowMap T₁ ρ₁ fs)) := by
        change ((toD' (degreeZero R R)).map (twistRowStrictUnit TeV ρeV Wp) ≫
            (homDataDerivedIso CLV hkrV (tensorObj CLV Wp) (twistRowHomData TeV _ ρeV)).hom ≫
            (rHomD CLV).map ((toD' (p1LocV R true)).map (spPsiKGen R Wp ≫ twistRowMap T₁ ρ₁ fs))) ≫
            (twistRowDerivedIso TeV _ (fun _ ↦ 0) (fun _ _ h ↦ (h rfl).elim) ρeV).inv = _
        have hn : (toD' (degreeZero R R)).map (twistRowMap TeV ρeV (spPsiKGen R Wp ≫ twistRowMap T₁ ρ₁ fs)) ≫
              (twistRowDerivedIso TeV _ (fun _ ↦ 0) (fun _ _ h ↦ (h rfl).elim) ρeV).hom =
            (homDataDerivedIso CLV hkrV (tensorObj CLV Wp) (twistRowHomData TeV _ ρeV)).hom ≫
              (rHomD CLV).map ((toD' (p1LocV R true)).map (spPsiKGen R Wp ≫ twistRowMap T₁ ρ₁ fs)) :=
          twistRowDerivedIso_natural TeV (fun _ ↦ 0) (fun _ _ h ↦ (h rfl).elim) ρeV
            (spPsiKGen R Wp ≫ twistRowMap T₁ ρ₁ fs)
        rw [Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Functor.map_comp]
      rw [hV, ← Functor.map_comp]
      congr 1
      refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun w ↦ twistRowExt fun () ↦ twistRowExt fun i ↦ ?_)
      dsimp only [CategoryStruct.comp, LinearMap.comp_apply, e5, Iso.trans_hom, Iso.symm_hom,
        spCorner5Iso, twistRowIdemIso, twistRowStrictUnit, twistRowMap]
      change fs.toFun (twistRowEnt ((spPsiKGen R Wp).toFun
          ((tensorPure CLV Wp).toLinearMap w (TwistCol.gen TeV ()))) i) =
        if i = .h then fs.toFun ((tensorPure CLU Wp).toLinearMap w (TwistCol.gen TeU ())) else 0
      rw [spPsiKGen_pure]
      have hval : TwistEnd.val T₁ (ρ₁.toAlgebraHom
          (@spCLVal R _ 8 (QV' R) _ _ _ PV (TwistCol.gen TeV ()))) .h i =
          if i = .h then @vertexIdempotent R (Fin 8) _ (QU' R) 5 else 0 := by
        rw [show @spCLVal R _ 8 (QV' R) _ _ _ PV (TwistCol.gen TeV ()) =
              @vertexIdempotent R (Fin 8) _ (QV' R) 5 from
            (congrFun (TwistCol.ent_gen TeV ()) ()).trans (Pi.single_eq_same () _),
          p1SuccHom_val_e5 R]
        simp
      split_ifs with hi
      · subst hi; congr 2
        refine TwistCol.ent_ext _ (funext fun () ↦ ?_)
        change TwistEnd.val T₁ (ρ₁.toAlgebraHom (@spCLVal R _ 8 (QV' R) _ _ _ PV (TwistCol.gen TeV ()))) .h .h =
          TwistCol.ent TeU (TwistCol.gen TeU ()) ()
        rw [TwistCol.ent_gen, Pi.single_eq_same]
        exact (by simpa only [ite_true] using hval : TwistEnd.val T₁ (ρ₁.toAlgebraHom (@spCLVal R _ 8 (QV' R) _ _ _ PV (TwistCol.gen TeV ()))) .h .h = @vertexIdempotent R (Fin 8) _ (QU' R) 5)
      · have h0 : ∀ hs, @spCLMk R _ 8 (QU' R) _ _ _ PU (TwistEnd.val T₁ (ρ₁.toAlgebraHom
            (@spCLVal R _ 8 (QV' R) _ _ _ PV (TwistCol.gen TeV ()))) .h i) hs = 0 := fun hs ↦
          TwistCol.ent_ext _ (funext fun () ↦ by
            change TwistEnd.val T₁ (ρ₁.toAlgebraHom (@spCLVal R _ 8 (QV' R) _ _ _ PV (TwistCol.gen TeV ()))) .h i = 0
            simpa [hi] using hval)
        rw [h0, map_zero, map_zero]
    have hrhs : Function.Bijective (fun f ↦ eqU f ≫ (toD' (degreeZero R R)).map e5.hom) :=
      ⟨fun a b h ↦ eqU.injective ((cancel_mono _).1 h),
        fun g ↦ ⟨eqU.symm (g ≫ (toD' (degreeZero R R)).map e5.inv), by
          dsimp only
          rw [Equiv.apply_symm_apply, Category.assoc, ← Functor.map_comp, e5.inv_hom_id,
            CategoryTheory.Functor.map_id, Category.comp_id]⟩⟩
    exact (Function.Bijective.of_comp_iff' eqV.bijective _).1 (by
      convert hrhs using 1; exact funext hcomm)
  -- Transfer `hcore N'` back to `spPsiK R M` via `toDShiftIso`, `p`, and `spCorner4Iso`.
  haveI : IsIso ((toD' (p1LocU R true)).map (shiftMap ((tensorCompFunctor CLU).map p) 1)) := by
    have hnat : (toD' (p1LocU R true)).map (shiftMap ((tensorCompFunctor CLU).map p) 1) ≫
          (toDShiftIso (p1LocU R true) (tensorObj CLU W)).hom =
        (toDShiftIso (p1LocU R true) (tensorObj CLU Wp)).hom ≫
          ((toD' (p1LocU R true)).map ((tensorCompFunctor CLU).map p))⟦(1 : ℤ)⟧' :=
      toDShiftIso_natural ((tensorCompFunctor CLU).map p)
    have : IsIso ((toD' (p1LocU R true)).map (shiftMap ((tensorCompFunctor CLU).map p) 1) ≫
        (toDShiftIso (p1LocU R true) (tensorObj CLU W)).hom) := by
      rw [hnat]; infer_instance
    exact IsIso.of_isIso_comp_right _ (toDShiftIso (p1LocU R true) (tensorObj CLU W)).hom
  have hshN : DifferentialGradedModule.shift N' 1 ≅ N :=
    { hom := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl
               map_grading := fun m _ hx ↦ by
                 change _ ∈ N.grading (m + 1 + -1) at hx; rwa [show m + 1 + -1 = m by omega] at hx
               map_d := LinearMap.ext fun x ↦ by
                 change ((1 : ℤ).negOnePow : ℤ) • (((-1 : ℤ).negOnePow : ℤ) • N.d x) = N.d x
                 rw [smul_smul, Int.negOnePow_one, Int.negOnePow_neg, Int.negOnePow_one]; simp }
      inv := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl
               map_grading := fun m _ hx ↦ by
                 change _ ∈ N.grading (m + 1 + -1); rwa [show m + 1 + -1 = m by omega]
               map_d := LinearMap.ext fun x ↦ by
                 change N.d x = ((1 : ℤ).negOnePow : ℤ) • (((-1 : ℤ).negOnePow : ℤ) • N.d x)
                 rw [smul_smul, Int.negOnePow_one, Int.negOnePow_neg, Int.negOnePow_one]; simp }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl) }
  -- Use `Function.Bijective` transfer along `toDShiftIso` and `p` and `spCorner4Iso`
  let sWp_U := toDShiftIso (p1LocU R true) (tensorObj CLU Wp)
  let sWp_V := toDShiftIso (p1LocV R true) (tensorObj CLV Wp)
  let sN'_U := (toDShiftIso (p1LocU R true) N').symm ≪≫ (toD' (p1LocU R true)).mapIso hshN
  let sN'_V := (toDShiftIso (p1LocV R true) (twistRowMod T₁ N' ρ₁)).symm ≪≫
    (toD' (p1LocV R true)).mapIso
      ((twistRowShiftIso T₁ N' ρ₁ 1).symm ≪≫
        { hom := twistRowMap T₁ ρ₁ hshN.hom
          inv := twistRowMap T₁ ρ₁ hshN.inv
          hom_inv_id := by rw [← twistRowMap_comp, hshN.hom_inv_id, twistRowMap_id]
          inv_hom_id := by rw [← twistRowMap_comp, hshN.inv_hom_id, twistRowMap_id] })
  have hsh_bij : Function.Bijective (fun f : (toD' (p1LocU R true)).obj
        (DifferentialGradedModule.shift (tensorObj CLU Wp) 1) ⟶ (toD' (p1LocU R true)).obj N ↦
      (toD' (p1LocV R true)).map (shiftMap (spPsiKGen R Wp) 1 ≫ (twistRowShiftIso T₁ _ ρ₁ 1).inv) ≫
        (twistRowDerivedIso T₁ _ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
        (rHomD P₁).map f ≫
        (twistRowDerivedIso T₁ N SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv) := by
    let eShU : ((toD' (p1LocU R true)).obj (tensorObj CLU Wp) ⟶ (toD' (p1LocU R true)).obj N') ≃
        ((toD' (p1LocU R true)).obj (DifferentialGradedModule.shift (tensorObj CLU Wp) 1) ⟶
          (toD' (p1LocU R true)).obj N) :=
      { toFun := fun g ↦ sWp_U.hom ≫ g⟦(1 : ℤ)⟧' ≫ sN'_U.hom
        invFun := fun f ↦ (shiftEquiv (derivedCategory' (p1LocU R true)) 1).functor.preimage
          (sWp_U.inv ≫ f ≫ sN'_U.inv)
        left_inv := fun g ↦ (shiftEquiv _ 1).functor.map_injective (by simp)
        right_inv := fun f ↦ by simp }
    let eShV : ((toD' (p1LocV R true)).obj (tensorObj CLV Wp) ⟶
          (toD' (p1LocV R true)).obj (twistRowMod T₁ N' ρ₁)) ≃
        ((toD' (p1LocV R true)).obj (DifferentialGradedModule.shift (tensorObj CLV Wp) 1) ⟶
          (toD' (p1LocV R true)).obj (twistRowMod T₁ N ρ₁)) :=
      { toFun := fun g ↦ sWp_V.hom ≫ g⟦(1 : ℤ)⟧' ≫ sN'_V.hom
        invFun := fun f ↦ (shiftEquiv (derivedCategory' (p1LocV R true)) 1).functor.preimage
          (sWp_V.inv ≫ f ≫ sN'_V.inv)
        left_inv := fun g ↦ (shiftEquiv _ 1).functor.map_injective (by simp)
        right_inv := fun f ↦ by simp }
    have hsq : ∀ g : (toD' (p1LocU R true)).obj (tensorObj CLU Wp) ⟶ (toD' (p1LocU R true)).obj N',
        (toD' (p1LocV R true)).map (shiftMap (spPsiKGen R Wp) 1 ≫ (twistRowShiftIso T₁ _ ρ₁ 1).inv) ≫
          (twistRowDerivedIso T₁ _ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
          (rHomD P₁).map (eShU g) ≫
          (twistRowDerivedIso T₁ N SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv =
        eShV ((toD' (p1LocV R true)).map (spPsiKGen R Wp) ≫
          (twistRowDerivedIso T₁ _ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
          (rHomD P₁).map g ≫
          (twistRowDerivedIso T₁ N' SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv) := by
      intro g
      obtain ⟨gh, rfl⟩ := (bijective_q_map_of_leftOrthogonal hWp_U _).2 g
      obtain ⟨gs, rfl⟩ := (toHomotopyCategory (p1LocU R true)).map_surjective gh
      have hU : eShU ((toD' (p1LocU R true)).map gs) =
          (toD' (p1LocU R true)).map (shiftMap gs 1 ≫ hshN.hom) := by
        dsimp only [eShU, sWp_U, sN'_U, Equiv.coe_fn_mk, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
        rw [← Category.assoc, ← toDShiftIso_natural gs, Category.assoc,
          Iso.hom_inv_id_assoc, Functor.map_comp]
      have hV : eShV ((toD' (p1LocV R true)).map (spPsiKGen R Wp ≫ twistRowMap T₁ ρ₁ gs)) =
          (toD' (p1LocV R true)).map (shiftMap (spPsiKGen R Wp ≫ twistRowMap T₁ ρ₁ gs) 1 ≫
            (twistRowShiftIso T₁ N' ρ₁ 1).inv ≫ twistRowMap T₁ ρ₁ hshN.hom) := by
        dsimp only [eShV, sWp_V, sN'_V, Equiv.coe_fn_mk, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
        rw [← Category.assoc, ← show (toD' (p1LocV R true)).map (shiftMap (spPsiKGen R Wp ≫ twistRowMap T₁ ρ₁ gs) 1) ≫
              (toDShiftIso (p1LocV R true) (twistRowMod T₁ N' ρ₁)).hom =
            (toDShiftIso (p1LocV R true) (tensorObj CLV Wp)).hom ≫
              ((toD' (p1LocV R true)).map (spPsiKGen R Wp ≫ twistRowMap T₁ ρ₁ gs))⟦(1 : ℤ)⟧' from
          toDShiftIso_natural (spPsiKGen R Wp ≫ twistRowMap T₁ ρ₁ gs),
          Category.assoc, Iso.hom_inv_id_assoc]
        simp only [← CategoryTheory.Functor.map_comp, Category.assoc]
      have hn1 : (toD' (p1LocV R true)).map (twistRowMap T₁ ρ₁ gs) ≫
            (twistRowDerivedIso T₁ N' SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom =
          (twistRowDerivedIso T₁ (tensorObj CLU Wp) SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
            (rHomD P₁).map ((toD' (p1LocU R true)).map gs) :=
        twistRowDerivedIso_natural T₁ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁ gs
      have hn2 : (toD' (p1LocV R true)).map (twistRowMap T₁ ρ₁ (shiftMap gs 1 ≫ hshN.hom)) ≫
            (twistRowDerivedIso T₁ N SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom =
          (twistRowDerivedIso T₁ (DifferentialGradedModule.shift (tensorObj CLU Wp) 1) SuccIdx.wt
              (p1SuccDataU_wt R true) ρ₁).hom ≫
            (rHomD P₁).map ((toD' (p1LocU R true)).map (shiftMap gs 1 ≫ hshN.hom)) :=
        twistRowDerivedIso_natural T₁ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁ (shiftMap gs 1 ≫ hshN.hom)
      rw [show (quasiIsomorphisms' (p1LocU R true)).Q.map ((toHomotopyCategory (p1LocU R true)).map gs) =
          (toD' (p1LocU R true)).map gs from rfl, hU]
      have hL : (twistRowDerivedIso T₁ (DifferentialGradedModule.shift (tensorObj CLU Wp) 1) SuccIdx.wt
            (p1SuccDataU_wt R true) ρ₁).hom ≫
          (rHomD P₁).map ((toD' (p1LocU R true)).map (shiftMap gs 1 ≫ hshN.hom)) ≫
          (twistRowDerivedIso T₁ N SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv =
          (toD' (p1LocV R true)).map (twistRowMap T₁ ρ₁ (shiftMap gs 1 ≫ hshN.hom)) := by
        rw [← Category.assoc, ← hn2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have hR : (twistRowDerivedIso T₁ (tensorObj CLU Wp) SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
          (rHomD P₁).map ((toD' (p1LocU R true)).map gs) ≫
          (twistRowDerivedIso T₁ N' SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv =
          (toD' (p1LocV R true)).map (twistRowMap T₁ ρ₁ gs) := by
        rw [← Category.assoc, ← hn1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [hL, hR, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hV]
      congr 1
    exact (Function.Bijective.of_comp_iff _ eShU.bijective).1 (by
      convert eShV.bijective.comp (hcore N') using 1; exact funext hsq)
  -- Finally transport along `p : Wp → W` and `spCorner4Iso R M`.
  let qU : DifferentialGradedModule.shift (tensorObj CLU Wp) 1 ⟶
      @spVarK R _ 8 (QU' R) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) PU M :=
    shiftMap ((tensorCompFunctor CLU).map p) 1
  let qV : DifferentialGradedModule.shift (tensorObj CLV Wp) 1 ⟶
      @spVarK R _ 8 (QV' R) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) PV
        (twistRowMod T₁ M ρ₁) :=
    shiftMap ((tensorCompFunctor CLV).map (p ≫ (spCorner4Iso R M).inv)) 1
  haveI : IsIso ((toD' (p1LocV R true)).map qV) := by
    have hnat : (toD' (p1LocV R true)).map qV ≫
          (toDShiftIso (p1LocV R true) (tensorObj CLV (@spCornerRightMod R _ 8 (QV' R) _ _ _ PV 4
            (twistRowMod T₁ M ρ₁)))).hom =
        (toDShiftIso (p1LocV R true) (tensorObj CLV Wp)).hom ≫
          ((toD' (p1LocV R true)).map ((tensorCompFunctor CLV).map (p ≫ (spCorner4Iso R M).inv)))⟦(1 : ℤ)⟧' :=
      toDShiftIso_natural ((tensorCompFunctor CLV).map (p ≫ (spCorner4Iso R M).inv))
    haveI : IsIso ((toD' (p1LocV R true)).map ((tensorCompFunctor CLV).map (p ≫ (spCorner4Iso R M).inv))) := by
      rw [Functor.map_comp, Functor.map_comp]; infer_instance
    have : IsIso ((toD' (p1LocV R true)).map qV ≫
        (toDShiftIso (p1LocV R true) (tensorObj CLV (@spCornerRightMod R _ 8 (QV' R) _ _ _ PV 4
          (twistRowMod T₁ M ρ₁)))).hom) := by
      rw [hnat]; infer_instance
    exact IsIso.of_isIso_comp_right ((toD' (p1LocV R true)).map qV)
      (toDShiftIso (p1LocV R true) (tensorObj CLV (@spCornerRightMod R _ 8 (QV' R) _ _ _ PV 4
        (twistRowMod T₁ M ρ₁)))).hom
  have hnat_p : qV ≫ spPsiK R M =
      shiftMap (spPsiKGen R Wp) 1 ≫ (twistRowShiftIso T₁ (tensorObj CLU Wp) ρ₁ 1).inv ≫ twistRowMap T₁ ρ₁ qU := by
    let rhsM : DifferentialGradedModule.shift (tensorObj CLV Wp) 1 ⟶
        twistRowMod T₁ (@spVarK R _ 8 (QU' R) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) PU M) ρ₁ :=
      shiftMap (spPsiKGen R Wp) 1 ≫ (twistRowShiftIso T₁ (tensorObj CLU Wp) ρ₁ 1).inv ≫ twistRowMap T₁ ρ₁ qU
    refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun (z : (tensorObj CLV Wp).M) ↦ ?_)
    refine bimTensor_induction CLV Wp (P := fun z ↦ (qV ≫ spPsiK R M).toFun z = rhsM.toFun z)
        (by simp) (fun a b ha hb ↦ by
          rw [show (qV ≫ spPsiK R M).toFun (a + b) = (qV ≫ spPsiK R M).toFun a + (qV ≫ spPsiK R M).toFun b from map_add _ _ _,
            show rhsM.toFun (a + b) = rhsM.toFun a + rhsM.toFun b from map_add _ _ _, ha, hb])
        (fun r a ha ↦ by
          rw [show (qV ≫ spPsiK R M).toFun (r • a) = r • (qV ≫ spPsiK R M).toFun a from map_smul _ _ _,
            show rhsM.toFun (r • a) = r • rhsM.toFun a from map_smul _ _ _, ha])
        (fun w y ↦ twistRowExt fun i ↦ ?_) z
    change twistRowEnt ((spPsiKGen R W).toFun (((tensorCompFunctor CLV).map (spCorner4Iso R M).hom).toFun
        (((tensorCompFunctor CLV).map (p ≫ (spCorner4Iso R M).inv)).toFun ((tensorPure CLV Wp).toLinearMap w y)))) i =
      qU.toFun (twistRowEnt ((spPsiKGen R Wp).toFun ((tensorPure CLV Wp).toLinearMap w y)) i)
    rw [tensorCompFunctor_map_pure', tensorCompFunctor_map_pure', spPsiKGen_pure, spPsiKGen_pure]
    change (tensorPure CLU W).toLinearMap ((spCorner4Iso R M).hom.toFun ((spCorner4Iso R M).inv.toFun (p.toFun w))) _ =
      ((tensorCompFunctor CLU).map p).toFun ((tensorPure CLU Wp).toLinearMap w _)
    rw [tensorCompFunctor_map_pure', show (spCorner4Iso R M).hom.toFun ((spCorner4Iso R M).inv.toFun (p.toFun w)) =
      p.toFun w from LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (spCorner4Iso R M).inv_hom_id) _]
  have hnqU : (toD' (p1LocV R true)).map (twistRowMap T₁ ρ₁ qU) ≫
        (twistRowDerivedIso T₁ (@spVarK R _ 8 (QU' R) _ _ _ PU M) SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom =
      (twistRowDerivedIso T₁ (DifferentialGradedModule.shift (tensorObj CLU Wp) 1) SuccIdx.wt
          (p1SuccDataU_wt R true) ρ₁).hom ≫
        (rHomD P₁).map ((toD' (p1LocU R true)).map qU) :=
    twistRowDerivedIso_natural T₁ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁ qU
  refine ⟨fun f₁ f₂ h ↦ ?_, fun g ↦ ?_⟩
  · have h1 := hsh_bij.1 (a₁ := (toD' (p1LocU R true)).map qU ≫ f₁)
      (a₂ := (toD' (p1LocU R true)).map qU ≫ f₂) (by
        dsimp only at h ⊢
        simp only [Functor.map_comp, ← Category.assoc]
        have hstep : ∀ f : (toD' (p1LocU R true)).obj (@spVarK R _ 8 (QU' R) _ _ _ PU M) ⟶
              (toD' (p1LocU R true)).obj N,
            (toD' (p1LocV R true)).map (shiftMap (spPsiKGen R Wp) 1 ≫ (twistRowShiftIso T₁ _ ρ₁ 1).inv) ≫
              (twistRowDerivedIso T₁ _ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
              (rHomD P₁).map ((toD' (p1LocU R true)).map qU) ≫ (rHomD P₁).map f ≫
              (twistRowDerivedIso T₁ N SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv =
            (toD' (p1LocV R true)).map qV ≫ (toD' (p1LocV R true)).map (spPsiK R M) ≫
              (twistRowDerivedIso T₁ _ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
              (rHomD P₁).map f ≫ (twistRowDerivedIso T₁ N SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv := fun f ↦ by
          have hm1 : (toD' (p1LocV R true)).map (shiftMap (spPsiKGen R Wp) 1 ≫ (twistRowShiftIso T₁ _ ρ₁ 1).inv) ≫
                (toD' (p1LocV R true)).map (twistRowMap T₁ ρ₁ qU) =
              (toD' (p1LocV R true)).map qV ≫ (toD' (p1LocV R true)).map (spPsiK R M) := by
            rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, Category.assoc, ← hnat_p]
          rw [← Category.assoc (twistRowDerivedIso T₁ _ _ _ _).hom, ← hnqU]
          simp only [Category.assoc]
          rw [← Category.assoc ((toD' (p1LocV R true)).map (shiftMap (spPsiKGen R Wp) 1 ≫ _)), hm1, Category.assoc]
        simpa only [CategoryTheory.Functor.map_comp, Category.assoc] using
          (hstep f₁).trans ((congrArg ((toD' (p1LocV R true)).map qV ≫ ·) h).trans (hstep f₂).symm))
    exact (cancel_epi ((toD' (p1LocU R true)).map qU)).1 h1
  · obtain ⟨f', hf'⟩ := hsh_bij.2 ((toD' (p1LocV R true)).map qV ≫ g)
    refine ⟨inv ((toD' (p1LocU R true)).map qU) ≫ f', (cancel_epi ((toD' (p1LocV R true)).map qV)).1 ?_⟩
    dsimp only at hf' ⊢
    rw [← hf', CategoryTheory.Functor.map_comp, ← Category.assoc ((toD' (p1LocV R true)).map qV),
      ← CategoryTheory.Functor.map_comp, hnat_p, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    simp only [Category.assoc]
    rw [← Category.assoc ((toD' (p1LocV R true)).map (twistRowMap T₁ ρ₁ qU)), hnqU, Category.assoc,
      ← Category.assoc ((rHomD P₁).map ((toD' (p1LocU R true)).map qU)),
      show (rHomD P₁).map ((toD' (p1LocU R true)).map qU) ≫
          (rHomD (p1SuccBim R true)).map (inv ((toD' (p1LocU R true)).map qU)) = 𝟙 _ by
        rw [← CategoryTheory.Functor.map_comp (rHomD P₁), IsIso.hom_inv_id, CategoryTheory.Functor.map_id],
      Category.id_comp, ← Category.assoc ((toD' (p1LocV R true)).map (shiftMap (spPsiKGen R Wp) 1)),
      ← CategoryTheory.Functor.map_comp]

/-- Identify the `spPsiA`-induced map on `Hom(spVarA M, N)` with `(rHomD (p1SuccBim R false)).map`
on `Hom(M|_{U₀}, N|_{U₀})`. -/
private theorem spHomA_bijective_iff
    (M N : DifferentialGradedModule.{0, 0, 0} (p1LocU R true)) :
    let T₁ := p1SuccDataU R true
    let ρ₁ := p1SuccHom R true
    let P₁ := p1SuccBim R true
    let PU := p1DrinU_singlePinExt R
    Function.Bijective (fun f : (toD' (p1LocU R true)).obj (@spVarA R _ 8 (QU' R) _ _ _ PU M) ⟶
        (toD' (p1LocU R true)).obj N ↦
      (toD' (p1LocV R true)).map (spPsiA R M) ≫
        (twistRowDerivedIso T₁ _ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
        (rHomD P₁).map f ≫
        (twistRowDerivedIso T₁ N SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv) →
    Function.Bijective (fun f : (derivedRestriction (p1LocForgetU R)).obj ((toD' (p1LocU R true)).obj M) ⟶
        (derivedRestriction (p1LocForgetU R)).obj ((toD' (p1LocU R true)).obj N) ↦
      (rHomD (p1SuccBim R false)).map f) := by
  intro T₁ ρ₁ P₁ PU hbijA
  let T₀ := p1SuccDataU R false
  let ρ₀ := p1SuccHom R false
  let P₀ := p1SuccBim R false
  let φU := p1LocForgetU R
  let φV := p1LocForgetV R
  let M₀ := restrictScalars φU M
  let N₀ := restrictScalars φU N
  obtain ⟨_, hwU⟩ := p1Drin_isWeighted R true (p1TestsU R true)
  obtain ⟨_, hwV⟩ := p1Drin_isWeighted R true (p1TestsV R true)
  have htpU : TensorPreservesQuasiIso (regular φU) :=
    @tensorPreservesQuasiIso_singlePin R _ 8 (QU' R) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) PU _ hwU
  have htpV : TensorPreservesQuasiIso (regular φV) :=
    @tensorPreservesQuasiIso_singlePin R _ 8 (QV' R) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R)
      (p1DrinV_singlePinExt R) _ hwV
  have hkrU : kProj (p1LocU R true) (regular φU).rightModule :=
    leftOrthogonal_acyclic_toHomotopyCategory_regularModule _
  have hkrV : kProj (p1LocV R true) (regular φV).rightModule :=
    leftOrthogonal_acyclic_toHomotopyCategory_regularModule _
  obtain ⟨Wp, p, hp_qi, hWp⟩ := exists_quasiIso_leftOrthogonal_acyclic (p1LocU R false) M₀
  have hWp_U : kProj (p1LocU R true) (tensorObj (regular φU) Wp) := kProj_tensor (regular φU) hkrU hWp
  haveI : IsIso ((toD' (p1LocU R false)).map p) := (isIso_q_map_toHomotopyCategory_map_iff _ _).2 hp_qi
  haveI : IsIso ((toD' (p1LocU R true)).map ((tensorCompFunctor (regular φU)).map p)) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).2 (htpU p hp_qi)
  have hpV_qi : QuasiIso ((forgetToCochainComplex (p1LocV R false)).map (twistRowMap T₀ ρ₀ p)) := by
    have hn := twistRowDerivedIso_natural T₀ SuccIdx.wt (p1SuccDataU_wt R false) ρ₀ p
    haveI : IsIso ((toD' (p1LocV R false)).map (twistRowMap T₀ ρ₀ p) ≫
        (twistRowDerivedIso T₀ M₀ SuccIdx.wt (p1SuccDataU_wt R false) ρ₀).hom) := by
      rw [hn]; infer_instance
    have h1 : IsIso ((toD' (p1LocV R false)).map (twistRowMap T₀ ρ₀ p)) :=
      IsIso.of_isIso_comp_right _ (twistRowDerivedIso T₀ M₀ SuccIdx.wt (p1SuccDataU_wt R false) ρ₀).hom
    exact (isIso_q_map_toHomotopyCategory_map_iff _ _).1 h1
  haveI : IsIso ((toD' (p1LocV R true)).map ((tensorCompFunctor (regular φV)).map (twistRowMap T₀ ρ₀ p))) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).2 (htpV _ hpV_qi)
  let eqU : ((toD' (p1LocU R true)).obj (tensorObj (regular φU) Wp) ⟶ (toD' (p1LocU R true)).obj N) ≃
      ((toD' (p1LocU R false)).obj Wp ⟶ (toD' (p1LocU R false)).obj N₀) :=
    (homDataAdjEquiv (regular φU) htpU hkrU Wp (regularHomData φU _)
      (regularStrictUnit φU Wp) (regularStrictUnit_spec φU Wp) _).trans
    { toFun := fun g ↦ g ≫ (homDataDerivedIso (regular φU) hkrU N (regularHomData φU N)).inv
      invFun := fun g ↦ g ≫ (homDataDerivedIso (regular φU) hkrU N (regularHomData φU N)).hom
      left_inv := fun g ↦ by simp
      right_inv := fun g ↦ by simp }
  let eqV : ((toD' (p1LocV R true)).obj (tensorObj (regular φV) (twistRowMod T₀ Wp ρ₀)) ⟶
        (toD' (p1LocV R true)).obj (twistRowMod T₁ N ρ₁)) ≃
      ((toD' (p1LocV R false)).obj (twistRowMod T₀ Wp ρ₀) ⟶
        (toD' (p1LocV R false)).obj (restrictScalars φV (twistRowMod T₁ N ρ₁))) :=
    (homDataAdjEquiv (regular φV) htpV hkrV (twistRowMod T₀ Wp ρ₀) (regularHomData φV _)
      (regularStrictUnit φV _) (regularStrictUnit_spec φV _) _).trans
    { toFun := fun g ↦ g ≫ (homDataDerivedIso (regular φV) hkrV _ (regularHomData φV _)).inv
      invFun := fun g ↦ g ≫ (homDataDerivedIso (regular φV) hkrV _ (regularHomData φV _)).hom
      left_inv := fun g ↦ by simp
      right_inv := fun g ↦ by simp }
  have hbijWp : Function.Bijective (fun f : (toD' (p1LocU R true)).obj (tensorObj (regular φU) Wp) ⟶
        (toD' (p1LocU R true)).obj N ↦
      (toD' (p1LocV R true)).map (spPsiAGen R Wp) ≫
        (twistRowDerivedIso T₁ _ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
        (rHomD P₁).map f ≫
        (twistRowDerivedIso T₁ N SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv) := by
    let qU : (tensorObj (regular φU) Wp) ⟶ (@spVarA R _ 8 (QU' R) _ _ _ PU M) :=
      (tensorCompFunctor (regular φU)).map p
    let qV : (tensorObj (regular φV) (twistRowMod T₀ Wp ρ₀)) ⟶ _ :=
      (tensorCompFunctor (regular φV)).map (twistRowMap T₀ ρ₀ p ≫ (spRowRestrictIso R M).inv)
    haveI : IsIso ((toD' (p1LocV R true)).map qV) := by
      dsimp only [qV]; rw [Functor.map_comp, Functor.map_comp]; infer_instance
    have hnat : qV ≫ spPsiA R M = spPsiAGen R Wp ≫ twistRowMap T₁ ρ₁ qU := by
      refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun (z : (tensorObj (regular φV) (twistRowMod T₀ Wp ρ₀)).M) ↦ ?_)
      refine bimTensor_induction (regular φV) (twistRowMod T₀ Wp ρ₀)
          (P := fun z ↦ (qV ≫ spPsiA R M).toFun z = (spPsiAGen R Wp ≫ twistRowMap T₁ ρ₁ qU).toFun z)
          (by simp) (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
          (fun r a ha ↦ by rw [map_smul, map_smul, ha]) (fun y v ↦ twistRowExt fun i ↦ ?_) z
      change twistRowEnt ((spPsiAGen R M₀).toFun (((tensorCompFunctor (regular φV)).map _).toFun
          (((tensorCompFunctor (regular φV)).map _).toFun ((tensorPure _ _).toLinearMap y v)))) i =
        qU.toFun (twistRowEnt ((spPsiAGen R Wp).toFun ((tensorPure _ _).toLinearMap y v)) i)
      have hlhs_eq : ((spPsiAGen R M₀).toFun (((tensorCompFunctor (regular φV)).map (spRowRestrictIso R M).hom).toFun
          (((tensorCompFunctor (regular φV)).map (twistRowMap T₀ ρ₀ p ≫ (spRowRestrictIso R M).inv)).toFun
            ((tensorPure (regular φV) (twistRowMod T₀ Wp ρ₀)).toLinearMap y v)))) =
          (spPsiAGen R M₀).toFun ((tensorPure (regular φV) (twistRowMod T₀ M₀ ρ₀)).toLinearMap
            ((spRowRestrictIso R M).hom.toFun ((twistRowMap T₀ ρ₀ p ≫ (spRowRestrictIso R M).inv).toFun y)) v) := by
        rw [tensorCompFunctor_map_pure' (regular φV) (twistRowMap T₀ ρ₀ p ≫ (spRowRestrictIso R M).inv) y v,
          tensorCompFunctor_map_pure' (regular φV) (spRowRestrictIso R M).hom _ v]
      refine ((congrArg (fun z ↦ twistRowEnt z i) hlhs_eq).trans (spPsiAGen_pure R M₀ _ v i)).trans ?_
      rw [spPsiAGen_pure R Wp y v i, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (tensorPure (regular φU) M₀).toLinearMap (p.toFun (twistRowEnt y j)) _ = _
      exact (tensorCompFunctor_map_pure' (regular φU) p (twistRowEnt y j) _).symm
    haveI : IsIso ((toD' (p1LocU R true)).map qU) :=
      (isIso_q_map_toHomotopyCategory_map_iff _ _).2 (htpU p hp_qi)
    let preU : ((toD' (p1LocU R true)).obj (@spVarA R _ 8 (QU' R) _ _ _ PU M) ⟶ (toD' (p1LocU R true)).obj N) ≃
        ((toD' (p1LocU R true)).obj (tensorObj (regular φU) Wp) ⟶ (toD' (p1LocU R true)).obj N) :=
      { toFun := fun f ↦ (toD' (p1LocU R true)).map qU ≫ f
        invFun := fun g ↦ inv ((toD' (p1LocU R true)).map qU) ≫ g
        left_inv := fun f ↦ by simp
        right_inv := fun g ↦ by simp }
    have hcomp : ∀ f, (toD' (p1LocV R true)).map (spPsiAGen R Wp) ≫
          (twistRowDerivedIso T₁ _ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
          (rHomD P₁).map (preU f) ≫
          (twistRowDerivedIso T₁ N SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv =
        (toD' (p1LocV R true)).map qV ≫ (toD' (p1LocV R true)).map (spPsiA R M) ≫
          (twistRowDerivedIso T₁ _ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
          (rHomD P₁).map f ≫ (twistRowDerivedIso T₁ N SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv := fun f ↦ by
      have hnqU : (toD' (p1LocV R true)).map (twistRowMap T₁ ρ₁ qU) ≫
            (twistRowDerivedIso T₁ (@spVarA R _ 8 (QU' R) _ _ _ PU M) SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom =
          (twistRowDerivedIso T₁ (tensorObj (regular φU) Wp) SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
            (rHomD P₁).map ((toD' (p1LocU R true)).map qU) :=
        twistRowDerivedIso_natural T₁ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁ qU
      dsimp only [preU, Equiv.coe_fn_mk]
      rw [CategoryTheory.Functor.map_comp, ← Category.assoc (twistRowDerivedIso T₁ _ _ _ _).hom,
        ← Category.assoc (twistRowDerivedIso T₁ _ _ _ _).hom, ← hnqU]
      simp only [Category.assoc]
      rw [← Category.assoc ((toD' (p1LocV R true)).map (spPsiAGen R Wp)),
        ← CategoryTheory.Functor.map_comp, ← hnat, CategoryTheory.Functor.map_comp, Category.assoc]
    have hpreV : Function.Bijective (fun g : (toD' (p1LocV R true)).obj _ ⟶
        (toD' (p1LocV R true)).obj (twistRowMod T₁ N ρ₁) ↦ (toD' (p1LocV R true)).map qV ≫ g) :=
      ⟨fun a b h ↦ (cancel_epi ((toD' (p1LocV R true)).map qV)).1 h,
        fun g ↦ ⟨inv ((toD' (p1LocV R true)).map qV) ≫ g, IsIso.hom_inv_id_assoc _ _⟩⟩
    exact (Function.Bijective.of_comp_iff _ preU.bijective).1 (by
      convert hpreV.comp hbijA using 1; exact funext hcomp)
  have hsq : ∀ f : (toD' (p1LocU R true)).obj (tensorObj (regular φU) Wp) ⟶ (toD' (p1LocU R true)).obj N,
      eqV ((toD' (p1LocV R true)).map (spPsiAGen R Wp) ≫
        (twistRowDerivedIso T₁ _ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
        (rHomD P₁).map f ≫
        (twistRowDerivedIso T₁ N SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv) =
      (twistRowDerivedIso T₀ Wp SuccIdx.wt (p1SuccDataU_wt R false) ρ₀).hom ≫
        (rHomD P₀).map (eqU f) ≫
        (twistRowDerivedIso T₀ N₀ SuccIdx.wt (p1SuccDataU_wt R false) ρ₀).inv ≫
        (toD' (p1LocV R false)).map (spRowRestrictIso R N).inv := by
    intro f
    obtain ⟨fh, rfl⟩ := (bijective_q_map_of_leftOrthogonal hWp_U _).2 f
    obtain ⟨fs, rfl⟩ := (toHomotopyCategory (p1LocU R true)).map_surjective fh
    have hU : eqU ((toD' (p1LocU R true)).map fs) =
        (toD' (p1LocU R false)).map (regularStrictUnit φU Wp ≫ (restrictScalarsFunctor φU).map fs) := by
      dsimp only [eqU, Equiv.trans_apply, Equiv.coe_fn_mk]
      have hn := homDataDerivedIso_natural (regular φU) hkrU (regularHomData φU _) (regularHomData φU N)
        fs ((restrictScalarsFunctor φU).map fs) (fun _ _ _ x ↦ by
          change N.rmodule.smul (op x.1) (fs.toFun _) = fs.toFun ((tensorObj (regular φU) Wp).rmodule.smul (op x.1) _)
          exact (fs.map_smul _ x.1).symm)
      rw [homDataAdjEquiv_apply, Category.assoc, ← hn,
        Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Functor.map_comp]
    have hnatP₁ : (twistRowDerivedIso T₁ (tensorObj (regular (p1LocForgetU R)) Wp) SuccIdx.wt
            (p1SuccDataU_wt R true) ρ₁).hom ≫
          (rHomD P₁).map ((toD' (p1LocU R true)).map fs) ≫
          (twistRowDerivedIso T₁ N SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv =
        (toD' (p1LocV R true)).map (twistRowMap T₁ ρ₁ fs) := by
      have hn : (toD' (p1LocV R true)).map (twistRowMap T₁ ρ₁ fs) ≫
            (twistRowDerivedIso T₁ N SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom =
          (twistRowDerivedIso T₁ (tensorObj (regular φU) Wp) SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
            (rHomD P₁).map ((toD' (p1LocU R true)).map fs) :=
        twistRowDerivedIso_natural T₁ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁ fs
      rw [← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hV : eqV ((toD' (p1LocV R true)).map (spPsiAGen R Wp ≫ twistRowMap T₁ ρ₁ fs)) =
        (toD' (p1LocV R false)).map (regularStrictUnit φV (twistRowMod T₀ Wp ρ₀) ≫
          (restrictScalarsFunctor φV).map (spPsiAGen R Wp ≫ twistRowMap T₁ ρ₁ fs)) := by
      dsimp only [eqV, Equiv.trans_apply, Equiv.coe_fn_mk]
      let gV := spPsiAGen R Wp ≫ twistRowMap T₁ ρ₁ fs
      have hn := homDataDerivedIso_natural (regular φV) hkrV (regularHomData φV _) (regularHomData φV _)
        gV ((restrictScalarsFunctor φV).map gV) (fun _ _ _ x ↦ by
          change (twistRowMod T₁ N ρ₁).rmodule.smul (op x.1) (gV.toFun _) =
            gV.toFun ((tensorObj (regular φV) _).rmodule.smul (op x.1) _)
          exact (gV.map_smul _ x.1).symm)
      rw [homDataAdjEquiv_apply, Category.assoc, ← hn,
        Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Functor.map_comp]
    have hn0 : (toD' (p1LocV R false)).map (twistRowMap T₀ ρ₀ (regularStrictUnit φU Wp ≫ (restrictScalarsFunctor φU).map fs)) ≫
          (twistRowDerivedIso T₀ N₀ SuccIdx.wt (p1SuccDataU_wt R false) ρ₀).hom =
        (twistRowDerivedIso T₀ Wp SuccIdx.wt (p1SuccDataU_wt R false) ρ₀).hom ≫
          (rHomD P₀).map ((toD' (p1LocU R false)).map (regularStrictUnit φU Wp ≫ (restrictScalarsFunctor φU).map fs)) :=
      twistRowDerivedIso_natural T₀ SuccIdx.wt (p1SuccDataU_wt R false) ρ₀ _
    change eqV ((toD' (p1LocV R true)).map (spPsiAGen R Wp) ≫
        (twistRowDerivedIso T₁ (tensorObj (regular (p1LocForgetU R)) Wp) SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
        (rHomD P₁).map ((toD' (p1LocU R true)).map fs) ≫
        (twistRowDerivedIso T₁ N SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv) =
      (twistRowDerivedIso T₀ Wp SuccIdx.wt (p1SuccDataU_wt R false) ρ₀).hom ≫
        (rHomD P₀).map (eqU ((toD' (p1LocU R true)).map fs)) ≫
        (twistRowDerivedIso T₀ N₀ SuccIdx.wt (p1SuccDataU_wt R false) ρ₀).inv ≫
        (toD' (p1LocV R false)).map (spRowRestrictIso R N).inv
    rw [hnatP₁, ← CategoryTheory.Functor.map_comp, hV, hU]
    have hR0 : (twistRowDerivedIso T₀ Wp SuccIdx.wt (p1SuccDataU_wt R false) ρ₀).hom ≫
          (rHomD P₀).map ((toD' (p1LocU R false)).map (regularStrictUnit φU Wp ≫ (restrictScalarsFunctor φU).map fs)) ≫
          (twistRowDerivedIso T₀ N₀ SuccIdx.wt (p1SuccDataU_wt R false) ρ₀).inv ≫
          (toD' (p1LocV R false)).map (spRowRestrictIso R N).inv =
        (toD' (p1LocV R false)).map (twistRowMap T₀ ρ₀ (regularStrictUnit φU Wp ≫ (restrictScalarsFunctor φU).map fs) ≫
          (spRowRestrictIso R N).inv) := by
      rw [← Category.assoc, ← Category.assoc, ← hn0, Category.assoc, Category.assoc,
        Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp]
    rw [hR0]
    congr 1
    refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun y ↦ Subtype.ext (funext fun i ↦ ?_))
    have hsuV : (regularStrictUnit φV (twistRowMod T₀ Wp ρ₀)).toFun y =
        (tensorPure (regular φV) (twistRowMod T₀ Wp ρ₀)).toLinearMap y (1 : (p1LocV R true).A) := rfl
    have hsuU : (regularStrictUnit φU Wp).toFun (twistRowEnt y i) =
        (tensorPure (regular φU) Wp).toLinearMap (twistRowEnt y i) (1 : (p1LocU R true).A) := rfl
    refine (congrArg (fun z ↦ fs.toFun (twistRowEnt ((spPsiAGen R Wp).toFun z) i)) hsuV).trans ?_
    refine (congrArg fs.toFun (spPsiAGen_pure R Wp y (1 : (p1LocV R true).A) i)).trans ?_
    rw [map_one]
    exact (congrArg fs.toFun (by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by
        have h0 : TwistEnd.val T₁ 1 j i = 0 := Matrix.diagonal_apply_ne _ hj
        rw [h0, map_zero]) (by simp)]
      have h1 : TwistEnd.val T₁ 1 i i = φU.toAlgebraHom (T₀.f i) * 1 := by
        rw [mul_one, p1LocForgetU_succF]; exact Matrix.diagonal_apply_eq _ _
      rw [h1, ← tensorPure_balance_regular φU Wp]
      exact congrArg (fun x ↦ (tensorPure (regular φU) Wp).toLinearMap x (1 : (p1LocU R true).A))
        ((show TwistRow.sub T₀ Wp from y).2 i))).trans (congrArg fs.toFun hsuU.symm)
  have hbij_Wp_N₀ : Function.Bijective (fun g : (toD' (p1LocU R false)).obj Wp ⟶
      (toD' (p1LocU R false)).obj N₀ ↦ (rHomD P₀).map g) := by
    have h1 : Function.Bijective (fun g ↦
        (twistRowDerivedIso T₀ Wp SuccIdx.wt (p1SuccDataU_wt R false) ρ₀).hom ≫
          (rHomD P₀).map g ≫
          (twistRowDerivedIso T₀ N₀ SuccIdx.wt (p1SuccDataU_wt R false) ρ₀).inv ≫
          (toD' (p1LocV R false)).map (spRowRestrictIso R N).inv) :=
      (Function.Bijective.of_comp_iff _ eqU.bijective).1 (by
        have hc := eqV.bijective.comp hbijWp; convert hc using 1; exact (funext hsq).symm)
    refine ⟨fun a b h ↦ h1.1 (by simp only [h]), fun h ↦ ?_⟩
    let eW0 := twistRowDerivedIso T₀ Wp SuccIdx.wt (p1SuccDataU_wt R false) ρ₀
    let eN0 := twistRowDerivedIso T₀ N₀ SuccIdx.wt (p1SuccDataU_wt R false) ρ₀
    obtain ⟨g, hg⟩ := h1.2 (eW0.hom ≫ h ≫ eN0.inv ≫ (toD' (p1LocV R false)).map (spRowRestrictIso R N).inv)
    refine ⟨g, (cancel_epi eW0.hom).1
      ((cancel_mono (eN0.inv ≫ (toD' (p1LocV R false)).map (spRowRestrictIso R N).inv)).1 ?_)⟩
    simpa only [Category.assoc] using hg
  have hbij_M₀_N₀ : Function.Bijective (fun g : (toD' (p1LocU R false)).obj M₀ ⟶
      (toD' (p1LocU R false)).obj N₀ ↦ (rHomD P₀).map g) := by
    haveI : IsIso ((rHomD P₀).map ((toD' (p1LocU R false)).map p)) := Functor.map_isIso _ _
    refine ⟨fun a b h ↦ (cancel_epi ((toD' (p1LocU R false)).map p)).1 (hbij_Wp_N₀.1 (by
        dsimp only at h ⊢; rw [Functor.map_comp, Functor.map_comp, h])), fun h ↦ ?_⟩
    obtain ⟨g, hg⟩ := hbij_Wp_N₀.2 ((rHomD P₀).map ((toD' (p1LocU R false)).map p) ≫ h)
    refine ⟨inv ((toD' (p1LocU R false)).map p) ≫ g, (cancel_epi ((rHomD P₀).map ((toD' (p1LocU R false)).map p))).1 ?_⟩
    dsimp only at hg ⊢
    rw [Functor.map_comp, ← Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp, hg]
  let eM := derivedRestrictionObjIso φU M
  let eN := derivedRestrictionObjIso φU N
  refine ⟨fun a b h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := hbij_M₀_N₀.1 (a₁ := eM.inv ≫ a ≫ eN.hom) (a₂ := eM.inv ≫ b ≫ eN.hom) (by
      dsimp only at h ⊢; simp only [CategoryTheory.Functor.map_comp, show (rHomD P₀).map a = (rHomD P₀).map b from h])
    exact (cancel_mono eN.hom).1 ((cancel_epi eM.inv).1 h1)
  · obtain ⟨g, hg⟩ := hbij_M₀_N₀.2 ((rHomD P₀).map eM.inv ≫ h ≫ (rHomD P₀).map eN.hom)
    dsimp only at hg
    refine ⟨eM.hom ≫ g ≫ eN.inv, ?_⟩
    dsimp only
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hg]
    simp only [Category.assoc]
    rw [← Category.assoc ((rHomD P₀).map eM.hom), ← CategoryTheory.Functor.map_comp, eM.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp,
      show (rHomD P₀).map eN.hom ≫ (rHomD (p1SuccBim R false)).map eN.inv = 𝟙 _ by
        rw [← CategoryTheory.Functor.map_comp (rHomD P₀), eN.hom_inv_id, CategoryTheory.Functor.map_id],
      Category.comp_id]

/-- Helper: `rHomD (TwistEnd.bimodule T ρ)` commutes with `shift _ 1` under `twistRowDerivedIso`
and `toDShiftIso`. -/
private lemma twistRowDerivedIso_shift {R : Type} [CommRing R]
    {U V : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data U ι)
    (w : ι → ℕ) (hw : ∀ j i, T.δ j i ≠ 0 → w j < w i)
    (ρ : V.Hom (TwistEnd.dga T))
    {A B : DifferentialGradedModule.{0, 0, 0} U}
    (f : (toD' U).obj A ⟶ (toD' U).obj B) :
    (toD' V).map (twistRowShiftIso T A ρ 1).inv ≫
      (twistRowDerivedIso T (DifferentialGradedModule.shift A 1) w hw ρ).hom ≫
      (rHomD (TwistEnd.bimodule T ρ)).map ((toDShiftIso U A).hom ≫ f⟦(1 : ℤ)⟧' ≫ (toDShiftIso U B).inv) ≫
      (twistRowDerivedIso T (DifferentialGradedModule.shift B 1) w hw ρ).inv =
    (toDShiftIso V (twistRowMod T A ρ)).hom ≫
      ((twistRowDerivedIso T A w hw ρ).hom ≫ (rHomD (TwistEnd.bimodule T ρ)).map f ≫
        (twistRowDerivedIso T B w hw ρ).inv)⟦(1 : ℤ)⟧' ≫
      (toDShiftIso V (twistRowMod T B ρ)).inv ≫
      (toD' V).map (twistRowShiftIso T B ρ 1).inv := by
  let P := TwistEnd.bimodule T ρ
  let lhs {C D : DifferentialGradedModule.{0, 0, 0} U} (g : (toD' U).obj C ⟶ (toD' U).obj D) :
      (toD' V).obj (DifferentialGradedModule.shift (twistRowMod T C ρ) 1) ⟶
        (toD' V).obj (twistRowMod T (DifferentialGradedModule.shift D 1) ρ) :=
    (toD' V).map (twistRowShiftIso T C ρ 1).inv ≫
      (twistRowDerivedIso T (DifferentialGradedModule.shift C 1) w hw ρ).hom ≫
      (rHomD P).map ((toDShiftIso U C).hom ≫ g⟦(1 : ℤ)⟧' ≫ (toDShiftIso U D).inv) ≫
      (twistRowDerivedIso T (DifferentialGradedModule.shift D 1) w hw ρ).inv
  let rhs {C D : DifferentialGradedModule.{0, 0, 0} U} (g : (toD' U).obj C ⟶ (toD' U).obj D) :
      (toD' V).obj (DifferentialGradedModule.shift (twistRowMod T C ρ) 1) ⟶
        (toD' V).obj (twistRowMod T (DifferentialGradedModule.shift D 1) ρ) :=
    (toDShiftIso V (twistRowMod T C ρ)).hom ≫
      ((twistRowDerivedIso T C w hw ρ).hom ≫ (rHomD P).map g ≫
        (twistRowDerivedIso T D w hw ρ).inv)⟦(1 : ℤ)⟧' ≫
      (toDShiftIso V (twistRowMod T D ρ)).inv ≫
      (toD' V).map (twistRowShiftIso T D ρ 1).inv
  have hstrict : ∀ {C D : DifferentialGradedModule.{0, 0, 0} U} (h : C ⟶ D),
      lhs ((toD' U).map h) = (toD' V).map (shiftMap (twistRowMap T ρ h) 1 ≫ (twistRowShiftIso T D ρ 1).inv) ∧
      rhs ((toD' U).map h) = (toD' V).map (shiftMap (twistRowMap T ρ h) 1 ≫ (twistRowShiftIso T D ρ 1).inv) := by
    intro C D h
    constructor
    · dsimp only [lhs]
      rw [← Category.assoc (toDShiftIso U C).hom, ← toDShiftIso_natural h, Category.assoc,
        Iso.hom_inv_id, Category.comp_id,
        ← Category.assoc (twistRowDerivedIso T (DifferentialGradedModule.shift C 1) w hw ρ).hom,
        ← twistRowDerivedIso_natural T w hw ρ (shiftMap h 1), Category.assoc,
        Iso.hom_inv_id, Category.comp_id, ← Functor.map_comp]
      congr 1
    · dsimp only [rhs]
      rw [← Category.assoc (twistRowDerivedIso T C w hw ρ).hom,
        ← twistRowDerivedIso_natural T w hw ρ h, Category.assoc, Iso.hom_inv_id, Category.comp_id,
        ← Category.assoc (toDShiftIso V _).hom,
        ← toDShiftIso_natural (twistRowMap T ρ h), Category.assoc, Iso.hom_inv_id_assoc,
        ← CategoryTheory.Functor.map_comp]
  obtain ⟨Ap, q, hq_qi, hAp⟩ := exists_quasiIso_leftOrthogonal_acyclic U A
  haveI : IsIso ((toD' U).map q) := (isIso_q_map_toHomotopyCategory_map_iff U q).2 hq_qi
  obtain ⟨gh, hgh⟩ := (bijective_q_map_of_leftOrthogonal hAp ((toHomotopyCategory U).obj B)).2 ((toD' U).map q ≫ f)
  obtain ⟨gs, rfl⟩ := (toHomotopyCategory U).map_surjective gh
  have hgs : (toD' U).map gs = (toD' U).map q ≫ f := hgh
  haveI : IsIso ((toD' V).map (twistRowMap T ρ q)) := by
    have := twistRowDerivedIso_natural T w hw ρ q
    haveI : IsIso ((toD' V).map (twistRowMap T ρ q) ≫ (twistRowDerivedIso T A w hw ρ).hom) := by
      rw [this]; infer_instance
    exact IsIso.of_isIso_comp_right _ (twistRowDerivedIso T A w hw ρ).hom
  haveI : IsIso ((toD' V).map (shiftMap (twistRowMap T ρ q) 1)) := by
    have hnat := toDShiftIso_natural (twistRowMap T ρ q)
    have : IsIso ((toD' V).map (shiftMap (twistRowMap T ρ q) 1) ≫ (toDShiftIso V _).hom) := by
      rw [hnat]; infer_instance
    exact IsIso.of_isIso_comp_right _ (toDShiftIso V _).hom
  change lhs f = rhs f
  apply (cancel_epi ((toD' V).map (shiftMap (twistRowMap T ρ q) 1))).1
  have hlq : (toD' V).map (shiftMap (twistRowMap T ρ q) 1) ≫ lhs f = lhs ((toD' U).map q ≫ f) := by
    have h1 := (hstrict q).1
    dsimp only [lhs] at h1 ⊢
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← h1]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc ((rHomD P).map _), ← CategoryTheory.Functor.map_comp,
      Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc (((toD' U).map q)⟦(1 : ℤ)⟧'),
      ← CategoryTheory.Functor.map_comp (CategoryTheory.shiftFunctor _ 1)]
  have hrq : (toD' V).map (shiftMap (twistRowMap T ρ q) 1) ≫ rhs f = rhs ((toD' U).map q ≫ f) := by
    dsimp only [rhs]
    rw [← Category.assoc, ← Category.assoc, toDShiftIso_natural (twistRowMap T ρ q),
      Category.assoc, Category.assoc,
      ← Category.assoc (((toD' V).map (twistRowMap T ρ q))⟦(1 : ℤ)⟧'),
      ← Functor.map_comp (CategoryTheory.shiftFunctor _ 1),
      ← Category.assoc ((toD' V).map (twistRowMap T ρ q)),
      twistRowDerivedIso_natural T w hw ρ q, Category.assoc,
      ← Category.assoc ((rHomD P).map ((toD' U).map q)), ← Functor.map_comp]
  rw [hlq, hrq, ← hgs, (hstrict gs).1, (hstrict gs).2]

/-- Five lemma centered on the middle term `A` of a distinguished triangle `K → A → M → K⟦1⟧`. -/
private lemma five_lemma_triangle_mid
    {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D]
    {K A M Z : C} (f : K ⟶ A) (g : A ⟶ M) (δ : M ⟶ K⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g δ ∈ distTriang C)
    {K' A' M' Z' : D} (f' : K' ⟶ A') (g' : A' ⟶ M') (δ' : M' ⟶ K'⟦(1 : ℤ)⟧)
    (hT' : Triangle.mk f' g' δ' ∈ distTriang D)
    (v₁ : (K⟦(1 : ℤ)⟧ ⟶ Z) →+ (K'⟦(1 : ℤ)⟧ ⟶ Z'))
    (v₂ : (M ⟶ Z) →+ (M' ⟶ Z'))
    (v₃ : (A ⟶ Z) →+ (A' ⟶ Z'))
    (v₄ : (K ⟶ Z) →+ (K' ⟶ Z'))
    (v₅ : (M ⟶ Z⟦(1 : ℤ)⟧) →+ (M' ⟶ Z'⟦(1 : ℤ)⟧))
    (hc₁ : ∀ x, v₂ (δ ≫ x) = δ' ≫ v₁ x)
    (hc₂ : ∀ x, v₃ (g ≫ x) = g' ≫ v₂ x)
    (hc₃ : ∀ x, v₄ (f ≫ x) = f' ≫ v₃ x)
    (hc₄ : ∀ x, v₅ (δ ≫ x⟦(1 : ℤ)⟧') = δ' ≫ (v₄ x)⟦(1 : ℤ)⟧')
    (hv₁ : Function.Bijective v₁) (hv₂ : Function.Bijective v₂)
    (hv₄ : Function.Bijective v₄) (hv₅ : Function.Injective v₅) :
    Function.Bijective v₃ := by
  let a₁ : (K⟦(1 : ℤ)⟧ ⟶ Z) →+ (M ⟶ Z) := AddMonoidHom.mk' (fun x ↦ δ ≫ x) (fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _)
  let a₂ : (M ⟶ Z) →+ (A ⟶ Z) := AddMonoidHom.mk' (fun x ↦ g ≫ x) (fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _)
  let a₃ : (A ⟶ Z) →+ (K ⟶ Z) := AddMonoidHom.mk' (fun x ↦ f ≫ x) (fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _)
  let a₄ : (K ⟶ Z) →+ (M ⟶ Z⟦(1 : ℤ)⟧) := AddMonoidHom.mk' (fun x ↦ δ ≫ x⟦(1 : ℤ)⟧') (fun _ _ ↦ by
    rw [Functor.map_add, Preadditive.comp_add])
  let b₁ : (K'⟦(1 : ℤ)⟧ ⟶ Z') →+ (M' ⟶ Z') := AddMonoidHom.mk' (fun x ↦ δ' ≫ x) (fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _)
  let b₂ : (M' ⟶ Z') →+ (A' ⟶ Z') := AddMonoidHom.mk' (fun x ↦ g' ≫ x) (fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _)
  let b₃ : (A' ⟶ Z') →+ (K' ⟶ Z') := AddMonoidHom.mk' (fun x ↦ f' ≫ x) (fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _)
  let b₄ : (K' ⟶ Z') →+ (M' ⟶ Z'⟦(1 : ℤ)⟧) := AddMonoidHom.mk' (fun x ↦ δ' ≫ x⟦(1 : ℤ)⟧') (fun _ _ ↦ by
    rw [Functor.map_add, Preadditive.comp_add])
  have hT_r := rot_of_distTriang _ hT
  have hT'_r := rot_of_distTriang _ hT'
  have hT_rr := rot_of_distTriang _ hT_r
  have hT'_rr := rot_of_distTriang _ hT'_r
  refine five_lemma_add a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ v₁ v₂ v₃ v₄ v₅ ?_ ?_ ?_ ?_ ?_ ?_
    hc₁ hc₂ hc₃ hc₄ hv₁.2 hv₂ hv₄ hv₅
  · intro x; change g ≫ δ ≫ x = 0
    have h0 : g ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hT
    rw [← Category.assoc, h0, Limits.zero_comp]
  · intro x hx; obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ _ hT x hx; exact ⟨y, hy.symm⟩
  · intro x hx
    obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ _ hT_rr (x⟦(1 : ℤ)⟧') hx
    refine ⟨-((shiftEquiv C 1).functor.preimage y), ?_⟩
    apply (CategoryTheory.shiftFunctor C 1).map_injective
    change (CategoryTheory.shiftFunctor C 1).map (f ≫ (-((shiftEquiv C 1).functor.preimage y))) =
      (CategoryTheory.shiftFunctor C 1).map x
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_neg, Preadditive.comp_neg,
      show (CategoryTheory.shiftFunctor C 1).map ((shiftEquiv C 1).functor.preimage y) = y from
        (shiftEquiv C 1).functor.map_preimage y, ← Preadditive.neg_comp]
    exact hy.symm
  · intro x hx; obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ _ hT'_r x hx; exact ⟨y, hy.symm⟩
  · intro x hx; obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ _ hT' x hx; exact ⟨y, hy.symm⟩
  · intro x; change δ' ≫ (f' ≫ x)⟦(1 : ℤ)⟧' = 0
    rw [Functor.map_comp, ← Category.assoc]
    have h0 : δ' ≫ (-(f'⟦(1 : ℤ)⟧')) = 0 := comp_distTriang_mor_zero₁₂ _ hT'_rr
    rw [Preadditive.comp_neg, neg_eq_zero] at h0
    rw [h0, Limits.zero_comp]

/-- **Step 5 of Proposition 3.9:** `rHomD (p1SuccBim R false)` is fully faithful on objects
restricted from `derivedCategory' (p1LocU R true)` whenever `p1SuccBim R true` is a derived
equivalence. Matches the exact `hFF0` parameter of `psSuccBim_isIso_counit_and_unit`. -/
theorem p1SuccBim_ff_of_forget
    (hEquiv1 : IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit)
    (X Z : derivedCategory' (p1LocU R true)) :
    Function.Bijective (fun f : (derivedRestriction (p1LocForgetU R)).obj X ⟶
        (derivedRestriction (p1LocForgetU R)).obj Z ↦
      (rHomD (p1SuccBim R false)).map f) := by
  let U₁ := p1LocU R true
  let V₁ := p1LocV R true
  let M : DifferentialGradedModule.{0, 0, 0} U₁ := (((quasiIsomorphisms' U₁).Q).objPreimage X).as
  let N : DifferentialGradedModule.{0, 0, 0} U₁ := (((quasiIsomorphisms' U₁).Q).objPreimage Z).as
  have eX : (toD' U₁).obj M ≅ X := ((quasiIsomorphisms' U₁).Q).objObjPreimageIso X
  have eZ : (toD' U₁).obj N ≅ Z := ((quasiIsomorphisms' U₁).Q).objObjPreimageIso Z
  suffices hMN : Function.Bijective (fun f : (derivedRestriction (p1LocForgetU R)).obj ((toD' U₁).obj M) ⟶
      (derivedRestriction (p1LocForgetU R)).obj ((toD' U₁).obj N) ↦
    (rHomD (p1SuccBim R false)).map f) by
    let eX' := (derivedRestriction (p1LocForgetU R)).mapIso eX
    let eZ' := (derivedRestriction (p1LocForgetU R)).mapIso eZ
    refine ⟨fun a b h ↦ ?_, fun h ↦ ?_⟩
    · have := hMN.1 (a₁ := eX'.hom ≫ a ≫ eZ'.inv) (a₂ := eX'.hom ≫ b ≫ eZ'.inv) (by
        simp only [Functor.map_comp, h])
      exact (cancel_mono eZ'.inv).1 ((cancel_epi eX'.hom).1 this)
    · obtain ⟨g, hg⟩ := hMN.2 ((rHomD (p1SuccBim R false)).map eX'.hom ≫ h ≫
        (rHomD (p1SuccBim R false)).map eZ'.inv)
      dsimp only at hg
      refine ⟨eX'.inv ≫ g ≫ eZ'.hom, ?_⟩
      change (rHomD (p1SuccBim R false)).map (eX'.inv ≫ g ≫ eZ'.hom) = h
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hg]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp,
        eX'.inv_hom_id, eZ'.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, eX'.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
  refine spHomA_bijective_iff R M N ?_
  let T₁ := p1SuccDataU R true
  let ρ₁ := p1SuccHom R true
  let P₁ := p1SuccBim R true
  let PU := p1DrinU_singlePinExt R
  let PV := p1DrinV_singlePinExt R
  let GM := twistRowMod T₁ M ρ₁
  let GN := twistRowMod T₁ N ρ₁
  let KU := @spVarK R _ 8 (QU' R) _ _ _ PU M
  let AU := @spVarA R _ 8 (QU' R) _ _ _ PU M
  let αU := @spVarAlpha R _ 8 (QU' R) _ _ _ PU M
  let μU := @spVarMu R _ 8 (QU' R) _ _ _ PU M
  let KV := @spVarK R _ 8 (QV' R) _ _ _ PV GM
  let AV := @spVarA R _ 8 (QV' R) _ _ _ PV GM
  let αV := @spVarAlpha R _ 8 (QV' R) _ _ _ PV GM
  let μV := @spVarMu R _ 8 (QV' R) _ _ _ PV GM
  have hexU := @spVarSES_exact R _ 8 (QU' R) _ _ _ PU M
  have hexV := @spVarSES_exact R _ 8 (QV' R) _ _ _ PV GM
  have hαμU := @spVarAlpha_comp_mu R _ 8 (QU' R) _ _ _ PU M
  have hαμV := @spVarAlpha_comp_mu R _ 8 (QV' R) _ _ _ PV GM
  let δU := shortExactDelta αU μU hαμU hexU.1 hexU.2.1 hexU.2.2
  let δV := shortExactDelta αV μV hαμV hexV.1 hexV.2.1 hexV.2.2
  have hαμG : twistRowMap T₁ ρ₁ αU ≫ twistRowMap T₁ ρ₁ μU = 0 := by
    rw [← twistRowMap_comp, hαμU]
    exact DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ twistRowExt fun _ ↦ rfl)
  have hexG := twistRowMap_exact T₁ ρ₁ hexU.1 hexU.2.1 hexU.2.2
  let δG := shortExactDelta (twistRowMap T₁ ρ₁ αU) (twistRowMap T₁ ρ₁ μU) hαμG hexG.1 hexG.2.1 hexG.2.2
  let pK := spPsiK R M
  let pA := spPsiA R M
  have hsqK : αV ≫ pA = pK ≫ twistRowMap T₁ ρ₁ αU := spPsiK_comp_alpha R M
  have hsqA : μV ≫ 𝟙 GM = pA ≫ twistRowMap T₁ ρ₁ μU := by
    rw [Category.comp_id]; exact (spPsiA_comp_mu R M).symm
  let eK := twistRowDerivedIso T₁ KU SuccIdx.wt (p1SuccDataU_wt R true) ρ₁
  let eA := twistRowDerivedIso T₁ AU SuccIdx.wt (p1SuccDataU_wt R true) ρ₁
  let eM := twistRowDerivedIso T₁ M SuccIdx.wt (p1SuccDataU_wt R true) ρ₁
  let eN := twistRowDerivedIso T₁ N SuccIdx.wt (p1SuccDataU_wt R true) ρ₁
  let esK := twistRowDerivedIso T₁ (DifferentialGradedModule.shift KU 1) SuccIdx.wt (p1SuccDataU_wt R true) ρ₁
  let esN := twistRowDerivedIso T₁ (DifferentialGradedModule.shift N 1) SuccIdx.wt (p1SuccDataU_wt R true) ρ₁
  let shK_U := (toDShiftIso U₁ KU).symm
  let shK_V := (toDShiftIso V₁ KV).symm
  let shN_U := (toDShiftIso U₁ N).symm
  let shN_V := (toDShiftIso V₁ GN).symm
  haveI : (rHomD P₁).Additive := (adjD P₁).right_adjoint_additive
  have hFF1 : ∀ {A B : derivedCategory' U₁},
      Function.Bijective ((rHomD P₁).map : (A ⟶ B) → _) := fun {A B} ↦ by
    haveI := hEquiv1.1; haveI := hEquiv1.2
    exact (adjD P₁).fullyFaithfulROfIsIsoCounit.map_bijective A B
  -- Key compatibility of `δU` and `δV` via `shortExactDelta_natural` + `shortExactDelta_twistRow`
  have hδ_compat : δV ≫ shK_V.hom ≫ (toD' V₁).map (shiftMap pK 1 ≫ (twistRowShiftIso T₁ KU ρ₁ 1).inv) ≫
        esK.hom =
      eM.hom ≫ (rHomD P₁).map (δU ≫ shK_U.hom) := by
    have hnat : δG = δV ≫ ((toD' V₁).map pK)⟦(1 : ℤ)⟧' := by
      have h0 := shortExactDelta_natural hαμV hexV.1 hexV.2.1 hexV.2.2
        hαμG hexG.1 hexG.2.1 hexG.2.2 pK pA (𝟙 GM) hsqK hsqA
      rw [CategoryTheory.Functor.map_id, Category.id_comp] at h0
      exact h0
    have htr := shortExactDelta_twistRow T₁ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁
      αU μU hαμU hexU.1 hexU.2.1 hexU.2.2 hαμG hexG.1 hexG.2.1 hexG.2.2
    have hsh : ((toD' V₁).map pK)⟦(1 : ℤ)⟧' =
        shK_V.hom ≫ (toD' V₁).map (shiftMap pK 1) ≫ (toDShiftIso V₁ (twistRowMod T₁ KU ρ₁)).hom := by
      dsimp only [shK_V]; rw [Iso.symm_hom,
        show (toD' V₁).map (shiftMap pK 1) ≫ (toDShiftIso V₁ (twistRowMod T₁ KU ρ₁)).hom =
          (toDShiftIso V₁ KV).hom ≫ ((toD' V₁).map pK)⟦(1 : ℤ)⟧' from toDShiftIso_natural pK,
        Iso.inv_hom_id_assoc]
    have hnat2 : δG = δV ≫ shK_V.hom ≫ (toD' V₁).map (shiftMap pK 1) ≫
        (toDShiftIso V₁ (twistRowMod T₁ KU ρ₁)).hom :=
      hnat.trans (congrArg (δV ≫ ·) hsh)
    have hstep : δV ≫ shK_V.hom ≫ (toD' V₁).map (shiftMap pK 1) =
        δG ≫ (toDShiftIso V₁ (twistRowMod T₁ KU ρ₁)).inv := by
      rw [hnat2]; simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [Functor.map_comp]
    calc δV ≫ shK_V.hom ≫ ((toD' V₁).map (shiftMap pK 1) ≫ (toD' V₁).map (twistRowShiftIso T₁ KU ρ₁ 1).inv) ≫ esK.hom
        = (δV ≫ shK_V.hom ≫ (toD' V₁).map (shiftMap pK 1)) ≫
            (toD' V₁).map (twistRowShiftIso T₁ KU ρ₁ 1).inv ≫ esK.hom := by simp only [Category.assoc]
      _ = δG ≫ (toDShiftIso V₁ (twistRowMod T₁ KU ρ₁)).inv ≫
            (toD' V₁).map (twistRowShiftIso T₁ KU ρ₁ 1).inv ≫ esK.hom := by rw [hstep]; simp only [Category.assoc]
      _ = eM.hom ≫ (rHomD P₁).map (δU ≫ shK_U.hom) := htr.symm
  let mkK1 (x : (toD' U₁).obj KU⟦(1 : ℤ)⟧ ⟶ (toD' U₁).obj N) :
      (toD' V₁).obj KV⟦(1 : ℤ)⟧ ⟶ (toD' V₁).obj GN :=
    shK_V.hom ≫ (toD' V₁).map (shiftMap pK 1 ≫ (twistRowShiftIso T₁ KU ρ₁ 1).inv) ≫
      esK.hom ≫ (rHomD P₁).map (shK_U.inv ≫ x) ≫ eN.inv
  let v₁ : ((toD' U₁).obj KU⟦(1 : ℤ)⟧ ⟶ (toD' U₁).obj N) →+
      ((toD' V₁).obj KV⟦(1 : ℤ)⟧ ⟶ (toD' V₁).obj GN) :=
    AddMonoidHom.mk' mkK1 (fun x y ↦ by simp only [mkK1, Preadditive.comp_add, Functor.map_add, Preadditive.add_comp])
  let v₂ : ((toD' U₁).obj M ⟶ (toD' U₁).obj N) →+ ((toD' V₁).obj GM ⟶ (toD' V₁).obj GN) :=
    AddMonoidHom.mk' (fun x ↦ eM.hom ≫ (rHomD P₁).map x ≫ eN.inv)
      (fun x y ↦ by simp only [Functor.map_add, Preadditive.comp_add, Preadditive.add_comp])
  let v₃ : ((toD' U₁).obj AU ⟶ (toD' U₁).obj N) →+ ((toD' V₁).obj AV ⟶ (toD' V₁).obj GN) :=
    AddMonoidHom.mk' (fun x ↦ (toD' V₁).map pA ≫ eA.hom ≫ (rHomD P₁).map x ≫ eN.inv)
      (fun x y ↦ by simp only [Functor.map_add, Preadditive.comp_add, Preadditive.add_comp])
  let v₄ : ((toD' U₁).obj KU ⟶ (toD' U₁).obj N) →+ ((toD' V₁).obj KV ⟶ (toD' V₁).obj GN) :=
    AddMonoidHom.mk' (fun x ↦ (toD' V₁).map pK ≫ eK.hom ≫ (rHomD P₁).map x ≫ eN.inv)
      (fun x y ↦ by simp only [Functor.map_add, Preadditive.comp_add, Preadditive.add_comp])
  let v₅ : ((toD' U₁).obj M ⟶ (toD' U₁).obj N⟦(1 : ℤ)⟧) →+
      ((toD' V₁).obj GM ⟶ (toD' V₁).obj GN⟦(1 : ℤ)⟧) :=
    AddMonoidHom.mk' (fun x ↦ eM.hom ≫ (rHomD P₁).map (x ≫ shN_U.hom) ≫ esN.inv ≫
        (toD' V₁).map (twistRowShiftIso T₁ N ρ₁ 1).hom ≫ shN_V.inv)
      (fun x y ↦ by simp only [Preadditive.add_comp, Functor.map_add, Preadditive.comp_add])
  have hv₁ : Function.Bijective v₁ := by
    let N' := DifferentialGradedModule.shift N (-1)
    have hshN : DifferentialGradedModule.shift N' 1 ≅ N :=
      { hom := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl
                 map_grading := fun m _ hx ↦ by
                   change _ ∈ N.grading (m + 1 + -1) at hx; rwa [show m + 1 + -1 = m by omega] at hx
                 map_d := LinearMap.ext fun x ↦ by
                   change ((1 : ℤ).negOnePow : ℤ) • (((-1 : ℤ).negOnePow : ℤ) • N.d x) = N.d x
                   rw [smul_smul, Int.negOnePow_one, Int.negOnePow_neg, Int.negOnePow_one]; simp }
        inv := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl
                 map_grading := fun m _ hx ↦ by
                   change _ ∈ N.grading (m + 1 + -1); rwa [show m + 1 + -1 = m by omega]
                 map_d := LinearMap.ext fun x ↦ by
                   change N.d x = ((1 : ℤ).negOnePow : ℤ) • (((-1 : ℤ).negOnePow : ℤ) • N.d x)
                   rw [smul_smul, Int.negOnePow_one, Int.negOnePow_neg, Int.negOnePow_one]; simp }
        hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)
        inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl) }
    have hbase := spHomK_bijective R M N'
    let eU1 : ((toD' U₁).obj KU ⟶ (toD' U₁).obj N') ≃
        ((toD' U₁).obj KU⟦(1 : ℤ)⟧ ⟶ (toD' U₁).obj N) :=
      { toFun := fun g ↦ g⟦(1 : ℤ)⟧' ≫ (toDShiftIso U₁ N').inv ≫ (toD' U₁).map hshN.hom
        invFun := fun f ↦ (shiftEquiv (derivedCategory' U₁) 1).functor.preimage
          (f ≫ (toD' U₁).map hshN.inv ≫ (toDShiftIso U₁ N').hom)
        left_inv := fun g ↦ (shiftEquiv (derivedCategory' U₁) 1).functor.map_injective (by
          change (shiftEquiv (derivedCategory' U₁) 1).functor.map
            ((shiftEquiv (derivedCategory' U₁) 1).functor.preimage _) = g⟦(1 : ℤ)⟧'
          rw [CategoryTheory.Functor.map_preimage, Category.assoc, Category.assoc,
            ← Category.assoc ((toD' U₁).map hshN.hom), ← CategoryTheory.Functor.map_comp,
            hshN.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
            Iso.inv_hom_id, Category.comp_id])
        right_inv := fun f ↦ by
          change (shiftEquiv (derivedCategory' U₁) 1).functor.map
            ((shiftEquiv (derivedCategory' U₁) 1).functor.preimage _) ≫ _ = f
          rw [CategoryTheory.Functor.map_preimage]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp,
            hshN.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id] }
    let eV1 : ((toD' V₁).obj KV ⟶ (toD' V₁).obj (twistRowMod T₁ N' ρ₁)) ≃
        ((toD' V₁).obj KV⟦(1 : ℤ)⟧ ⟶ (toD' V₁).obj GN) :=
      { toFun := fun g ↦ g⟦(1 : ℤ)⟧' ≫ (toDShiftIso V₁ (twistRowMod T₁ N' ρ₁)).inv ≫
          (toD' V₁).map ((twistRowShiftIso T₁ N' ρ₁ 1).inv ≫ twistRowMap T₁ ρ₁ hshN.hom)
        invFun := fun f ↦ (shiftEquiv (derivedCategory' V₁) 1).functor.preimage
          (f ≫ (toD' V₁).map (twistRowMap T₁ ρ₁ hshN.inv ≫ (twistRowShiftIso T₁ N' ρ₁ 1).hom) ≫
            (toDShiftIso V₁ (twistRowMod T₁ N' ρ₁)).hom)
        left_inv := fun g ↦ (shiftEquiv (derivedCategory' V₁) 1).functor.map_injective (by
          change (shiftEquiv (derivedCategory' V₁) 1).functor.map
            ((shiftEquiv (derivedCategory' V₁) 1).functor.preimage _) = g⟦(1 : ℤ)⟧'
          rw [CategoryTheory.Functor.map_preimage]
          simp only [Category.assoc, ← CategoryTheory.Functor.map_comp]
          rw [← Category.assoc ((toD' V₁).map _), ← CategoryTheory.Functor.map_comp,
            Category.assoc, ← Category.assoc (twistRowMap T₁ ρ₁ hshN.hom), ← twistRowMap_comp,
            hshN.hom_inv_id, twistRowMap_id, Category.id_comp, Iso.inv_hom_id,
            CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id])
        right_inv := fun f ↦ by
          change (shiftEquiv (derivedCategory' V₁) 1).functor.map
            ((shiftEquiv (derivedCategory' V₁) 1).functor.preimage _) ≫ _ = f
          rw [CategoryTheory.Functor.map_preimage, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
            ← CategoryTheory.Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc,
            ← twistRowMap_comp, hshN.inv_hom_id, twistRowMap_id, CategoryTheory.Functor.map_id,
            Category.comp_id] }
    have hcomp_v₁ : ∀ g, v₁ (eU1 g) = eV1 ((toD' V₁).map pK ≫ eK.hom ≫ (rHomD P₁).map g ≫
        (twistRowDerivedIso T₁ N' SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv) := by
      intro g
      dsimp only [v₁, mkK1, eU1, eV1, AddMonoidHom.mk'_apply, Equiv.coe_fn_mk, shK_U, shK_V,
        Iso.symm_hom, Iso.symm_inv]
      have hsh : (toD' V₁).map (twistRowShiftIso T₁ KU ρ₁ 1).inv ≫ esK.hom ≫
            (rHomD P₁).map ((toDShiftIso U₁ KU).hom ≫ g⟦(1 : ℤ)⟧' ≫ (toDShiftIso U₁ N').inv) ≫
            (twistRowDerivedIso T₁ (DifferentialGradedModule.shift N' 1) SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv =
          (toDShiftIso V₁ (twistRowMod T₁ KU ρ₁)).hom ≫
            (eK.hom ≫ (rHomD P₁).map g ≫
              (twistRowDerivedIso T₁ N' SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv)⟦(1 : ℤ)⟧' ≫
            (toDShiftIso V₁ (twistRowMod T₁ N' ρ₁)).inv ≫
            (toD' V₁).map (twistRowShiftIso T₁ N' ρ₁ 1).inv :=
        twistRowDerivedIso_shift T₁ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁ g
      have hn : (toD' V₁).map (twistRowMap T₁ ρ₁ hshN.hom) ≫ eN.hom =
          (twistRowDerivedIso T₁ (DifferentialGradedModule.shift N' 1) SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom ≫
            (rHomD P₁).map ((toD' U₁).map hshN.hom) :=
        twistRowDerivedIso_natural T₁ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁ hshN.hom
      have hp' : (toDShiftIso V₁ KV).inv ≫ (toD' V₁).map (shiftMap pK 1) ≫
            (toDShiftIso V₁ (twistRowMod T₁ KU ρ₁)).hom = ((toD' V₁).map pK)⟦(1 : ℤ)⟧' := by
        rw [show (toD' V₁).map (shiftMap pK 1) ≫ (toDShiftIso V₁ (twistRowMod T₁ KU ρ₁)).hom =
          (toDShiftIso V₁ KV).hom ≫ ((toD' V₁).map pK)⟦(1 : ℤ)⟧' from toDShiftIso_natural pK,
          Iso.inv_hom_id_assoc]
      have hn' : (rHomD P₁).map ((toD' U₁).map hshN.hom) ≫ eN.inv =
          (twistRowDerivedIso T₁ (DifferentialGradedModule.shift N' 1) SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv ≫
          (toD' V₁).map (twistRowMap T₁ ρ₁ hshN.hom) := by
        rw [← cancel_epi (twistRowDerivedIso T₁ _ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).hom,
          ← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id,
          Iso.hom_inv_id_assoc]
      change (toDShiftIso V₁ KV).inv ≫ (toD' V₁).map (shiftMap pK 1 ≫ (twistRowShiftIso T₁ KU ρ₁ 1).inv) ≫
            esK.hom ≫ (rHomD P₁).map ((toDShiftIso U₁ KU).hom ≫ g⟦(1 : ℤ)⟧' ≫
              (toDShiftIso U₁ N').inv ≫ (toD' U₁).map hshN.hom) ≫ eN.inv =
          ((toD' V₁).map pK ≫ eK.hom ≫ (rHomD P₁).map g ≫
            (twistRowDerivedIso T₁ N' SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv)⟦(1 : ℤ)⟧' ≫
            (toDShiftIso V₁ (twistRowMod T₁ N' ρ₁)).inv ≫
            (toD' V₁).map ((twistRowShiftIso T₁ N' ρ₁ 1).inv ≫ twistRowMap T₁ ρ₁ hshN.hom)
      have hlhs : (toDShiftIso V₁ KV).inv ≫ (toD' V₁).map (shiftMap pK 1) ≫
            (toD' V₁).map (twistRowShiftIso T₁ KU ρ₁ 1).inv ≫ esK.hom ≫
            (rHomD P₁).map (toDShiftIso U₁ KU).hom ≫ (rHomD P₁).map (g⟦(1 : ℤ)⟧') ≫
            (rHomD P₁).map (toDShiftIso U₁ N').inv ≫ (rHomD P₁).map ((toD' U₁).map hshN.hom) ≫ eN.inv =
          (toDShiftIso V₁ KV).inv ≫ (toD' V₁).map (shiftMap pK 1) ≫
            ((toD' V₁).map (twistRowShiftIso T₁ KU ρ₁ 1).inv ≫ esK.hom ≫
              (rHomD P₁).map ((toDShiftIso U₁ KU).hom ≫ g⟦(1 : ℤ)⟧' ≫ (toDShiftIso U₁ N').inv) ≫
              (twistRowDerivedIso T₁ (DifferentialGradedModule.shift N' 1) SuccIdx.wt (p1SuccDataU_wt R true) ρ₁).inv) ≫
            (toD' V₁).map (twistRowMap T₁ ρ₁ hshN.hom) := by
        rw [hn']; simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      rw [hlhs, hsh]
      simp only [CategoryTheory.Functor.map_comp, ← Category.assoc, hp']
    exact (Function.Bijective.of_comp_iff _ eU1.bijective).1 (by
      convert eV1.bijective.comp hbase using 1; exact funext hcomp_v₁)
  have hv₂ : Function.Bijective v₂ := by
    refine ⟨fun a b h ↦ ?_, fun g ↦ ?_⟩
    · change eM.hom ≫ (rHomD P₁).map a ≫ eN.inv = eM.hom ≫ (rHomD P₁).map b ≫ eN.inv at h
      exact hFF1.1 ((cancel_mono eN.inv).1 ((cancel_epi eM.hom).1 h))
    · obtain ⟨f, hf⟩ := hFF1.2 (eM.inv ≫ g ≫ eN.hom)
      refine ⟨f, ?_⟩
      change eM.hom ≫ (rHomD P₁).map f ≫ eN.inv = g
      rw [hf]; simp only [Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hv₄ : Function.Bijective v₄ := spHomK_bijective R M N
  have hv₅ : Function.Injective v₅ := fun a b h ↦ by
    change eM.hom ≫ (rHomD P₁).map (a ≫ shN_U.hom) ≫ esN.inv ≫
        (toD' V₁).map (twistRowShiftIso T₁ N ρ₁ 1).hom ≫ shN_V.inv =
      eM.hom ≫ (rHomD P₁).map (b ≫ shN_U.hom) ≫ esN.inv ≫
        (toD' V₁).map (twistRowShiftIso T₁ N ρ₁ 1).hom ≫ shN_V.inv at h
    have h1 := hFF1.1 ((cancel_mono (esN.inv ≫
      (toD' V₁).map (twistRowShiftIso T₁ N ρ₁ 1).hom ≫ shN_V.inv)).1 ((cancel_epi eM.hom).1 h))
    exact (cancel_mono shN_U.hom).1 h1
  refine five_lemma_triangle_mid ((toD' U₁).map αU) ((toD' U₁).map μU) δU
    (shortExactDelta_mem_distTriang αU μU hαμU hexU.1 hexU.2.1 hexU.2.2)
    ((toD' V₁).map αV) ((toD' V₁).map μV) δV
    (shortExactDelta_mem_distTriang αV μV hαμV hexV.1 hexV.2.1 hexV.2.2)
    v₁ v₂ v₃ v₄ v₅ ?_ ?_ ?_ ?_ hv₁ hv₂ hv₄ hv₅
  · intro x
    change eM.hom ≫ (rHomD P₁).map (δU ≫ x) ≫ eN.inv =
      δV ≫ shK_V.hom ≫ (toD' V₁).map (shiftMap pK 1 ≫ (twistRowShiftIso T₁ KU ρ₁ 1).inv) ≫
        esK.hom ≫ (rHomD P₁).map (shK_U.inv ≫ x) ≫ eN.inv
    have h1 : eM.hom ≫ (rHomD P₁).map (δU ≫ shK_U.hom) ≫
          (rHomD P₁).map (shK_U.inv ≫ x) ≫ eN.inv =
        eM.hom ≫ (rHomD P₁).map (δU ≫ x) ≫ eN.inv := by
      rw [← Category.assoc ((rHomD P₁).map (δU ≫ shK_U.hom)), ← CategoryTheory.Functor.map_comp,
        Category.assoc δU, shK_U.hom_inv_id_assoc]
    rw [← h1, ← Category.assoc eM.hom, ← hδ_compat]; simp only [Category.assoc]
  · intro x
    change (toD' V₁).map pA ≫ eA.hom ≫ (rHomD P₁).map ((toD' U₁).map μU ≫ x) ≫ eN.inv =
      (toD' V₁).map μV ≫ eM.hom ≫ (rHomD P₁).map x ≫ eN.inv
    have hn : (toD' V₁).map (twistRowMap T₁ ρ₁ μU) ≫ eM.hom = eA.hom ≫ (rHomD P₁).map ((toD' U₁).map μU) :=
      twistRowDerivedIso_natural T₁ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁ μU
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc eA.hom, ← Category.assoc eA.hom, ← hn]
    simp only [Category.assoc]
    rw [← Category.assoc ((toD' V₁).map pA), ← CategoryTheory.Functor.map_comp, ← hsqA, Category.comp_id]
  · intro x
    change (toD' V₁).map pK ≫ eK.hom ≫ (rHomD P₁).map ((toD' U₁).map αU ≫ x) ≫ eN.inv =
      (toD' V₁).map αV ≫ (toD' V₁).map pA ≫ eA.hom ≫ (rHomD P₁).map x ≫ eN.inv
    have hn : (toD' V₁).map (twistRowMap T₁ ρ₁ αU) ≫ eA.hom = eK.hom ≫ (rHomD P₁).map ((toD' U₁).map αU) :=
      twistRowDerivedIso_natural T₁ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁ αU
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc eK.hom, ← Category.assoc eK.hom, ← hn]
    simp only [Category.assoc]
    rw [← Category.assoc ((toD' V₁).map pK), ← CategoryTheory.Functor.map_comp, ← hsqK,
      CategoryTheory.Functor.map_comp, Category.assoc]
  · intro x
    change eM.hom ≫ (rHomD P₁).map ((δU ≫ x⟦(1 : ℤ)⟧') ≫ shN_U.hom) ≫ esN.inv ≫
        (toD' V₁).map (twistRowShiftIso T₁ N ρ₁ 1).hom ≫ shN_V.inv =
      δV ≫ ((toD' V₁).map pK ≫ eK.hom ≫ (rHomD P₁).map x ≫ eN.inv)⟦(1 : ℤ)⟧'
    have hsh : (toD' V₁).map (twistRowShiftIso T₁ KU ρ₁ 1).inv ≫ esK.hom ≫
          (rHomD P₁).map ((toDShiftIso U₁ KU).hom ≫ x⟦(1 : ℤ)⟧' ≫ (toDShiftIso U₁ N).inv) ≫ esN.inv =
        (toDShiftIso V₁ (twistRowMod T₁ KU ρ₁)).hom ≫
          (eK.hom ≫ (rHomD P₁).map x ≫ eN.inv)⟦(1 : ℤ)⟧' ≫
          (toDShiftIso V₁ GN).inv ≫ (toD' V₁).map (twistRowShiftIso T₁ N ρ₁ 1).inv :=
      twistRowDerivedIso_shift T₁ SuccIdx.wt (p1SuccDataU_wt R true) ρ₁ x
    have hp' : (toDShiftIso V₁ KV).inv ≫ (toD' V₁).map (shiftMap pK 1) ≫
          (toDShiftIso V₁ (twistRowMod T₁ KU ρ₁)).hom = ((toD' V₁).map pK)⟦(1 : ℤ)⟧' := by
      rw [show (toD' V₁).map (shiftMap pK 1) ≫ (toDShiftIso V₁ (twistRowMod T₁ KU ρ₁)).hom =
        (toDShiftIso V₁ KV).hom ≫ ((toD' V₁).map pK)⟦(1 : ℤ)⟧' from toDShiftIso_natural pK,
        Iso.inv_hom_id_assoc]
    have hδ' : eM.hom ≫ (rHomD P₁).map (δU ≫ shK_U.hom) =
        δV ≫ shK_V.hom ≫ (toD' V₁).map (shiftMap pK 1) ≫
          (toD' V₁).map (twistRowShiftIso T₁ KU ρ₁ 1).inv ≫ esK.hom := by
      simpa only [Functor.map_comp, Category.assoc] using hδ_compat.symm
    have hsplit : δU ≫ x⟦(1 : ℤ)⟧' ≫ shN_U.hom =
        (δU ≫ shK_U.hom) ≫ ((toDShiftIso U₁ KU).hom ≫ x⟦(1 : ℤ)⟧' ≫ (toDShiftIso U₁ N).inv) := by
      simp only [shK_U, shN_U, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
    rw [show (rHomD P₁).map ((δU ≫ x⟦(1 : ℤ)⟧') ≫ shN_U.hom) =
        (rHomD P₁).map (δU ≫ shK_U.hom) ≫ (rHomD P₁).map ((toDShiftIso U₁ KU).hom ≫ x⟦(1 : ℤ)⟧' ≫ (toDShiftIso U₁ N).inv) from
          (congrArg (rHomD P₁).map ((Category.assoc δU _ _).trans hsplit)).trans
            (CategoryTheory.Functor.map_comp _ _ _),
      ← Category.assoc eM.hom, ← Category.assoc eM.hom, hδ']
    simp only [Category.assoc, shK_V, shN_V, Iso.symm_hom, Iso.symm_inv]
    have hlhs : δV ≫ (toDShiftIso V₁ KV).inv ≫ (toD' V₁).map (shiftMap pK 1) ≫
          (toD' V₁).map (twistRowShiftIso T₁ KU ρ₁ 1).inv ≫ esK.hom ≫
          (rHomD P₁).map ((toDShiftIso U₁ KU).hom ≫ x⟦(1 : ℤ)⟧' ≫ (toDShiftIso U₁ N).inv) ≫
          esN.inv ≫ (toD' V₁).map (twistRowShiftIso T₁ N ρ₁ 1).hom ≫ (toDShiftIso V₁ GN).hom =
        δV ≫ (toDShiftIso V₁ KV).inv ≫ (toD' V₁).map (shiftMap pK 1) ≫
          ((toD' V₁).map (twistRowShiftIso T₁ KU ρ₁ 1).inv ≫ esK.hom ≫
            (rHomD P₁).map ((toDShiftIso U₁ KU).hom ≫ x⟦(1 : ℤ)⟧' ≫ (toDShiftIso U₁ N).inv) ≫ esN.inv) ≫
          (toD' V₁).map (twistRowShiftIso T₁ N ρ₁ 1).hom ≫ (toDShiftIso V₁ GN).hom := by
      simp only [Category.assoc]
    rw [hlhs, hsh]
    simp only [Category.assoc]
    rw [← Category.assoc ((toD' V₁).map (twistRowShiftIso T₁ N ρ₁ 1).inv),
      ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.inv_hom_id, Category.comp_id]
    simp only [CategoryTheory.Functor.map_comp, ← Category.assoc, hp']
    rfl

end Step5

/-! ## Section 4: `leftIdemCut` duality for `p1SuccBim` -/

section LeftIdemCutDuality

variable {R : Type} [CommRing R]

private lemma negOnePow_eq_of_even_sub_ds5 {a b : ℤ} (h : Even (a - b)) :
    a.negOnePow = b.negOnePow := by
  obtain ⟨k, hk⟩ := h
  have : a = b + (k + k) := by linarith
  rw [this, Int.negOnePow_add, Int.negOnePow_even _ ⟨k, rfl⟩, mul_one]

private def dgIsoOfInv_ds5 {A : DifferentialGradedAlgebra.{0, 0} R}
    {X Y : DifferentialGradedModule.{0, 0, 0} A} (f : X ⟶ Y) (g : Y.M →ₗ[R] X.M)
    (hfg : ∀ x, g (f.toFun x) = x) (hgf : ∀ y, f.toFun (g y) = y)
    (hgr : ∀ n y, y ∈ Y.grading n → g y ∈ X.grading n) : X ≅ Y :=
  let gHom : Y ⟶ X :=
    { toFun := g
      map_smul := fun y a ↦ by
        apply (Function.LeftInverse.injective hfg)
        rw [hgf, f.map_smul, hgf]
      map_grading := hgr
      map_d := LinearMap.ext fun y ↦ by
        change g (Y.d y) = X.d (g y)
        apply (Function.LeftInverse.injective hfg)
        rw [hgf]
        have hd := LinearMap.congr_fun f.map_d (g y)
        change f.toFun (X.d (g y)) = Y.d (f.toFun (g y)) at hd
        rw [hgf] at hd
        exact hd.symm }
  { hom := f
    inv := gHom
    hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hfg)
    inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hgf) }

private def derivedTensor_iso_rHom_of_inv
    {V U : DifferentialGradedAlgebra.{0, 0} R}
    (M : Bimodule V U) (N : Bimodule U V)
    (hEquiv : IsIso (adjD M).counit ∧ IsIso (adjD M).unit)
    (hinv : rHomD M ⋙ rHomD N ≅ 𝟭 (derivedCategory' U)) :
    derivedTensorFunctor N ≅ rHomD M := by
  haveI : IsIso (adjD M).counit := hEquiv.1
  haveI : IsIso (adjD M).unit := hEquiv.2
  let eM : derivedCategory' V ≌ derivedCategory' U :=
    CategoryTheory.Equivalence.mk (derivedTensorFunctor M) (rHomD M)
      (asIso (adjD M).unit) (asIso (adjD M).counit)
  let eNR : rHomD N ≅ derivedTensorFunctor M :=
    (Functor.leftUnitor (rHomD N)).symm ≪≫
    Functor.isoWhiskerRight eM.unitIso (rHomD N) ≪≫
    Functor.associator (derivedTensorFunctor M) (rHomD M) (rHomD N) ≪≫
    Functor.isoWhiskerLeft (derivedTensorFunctor M) hinv ≪≫
    Functor.rightUnitor (derivedTensorFunctor M)
  exact ((adjD N).ofNatIsoRight eNR).leftAdjointUniq eM.symm.toAdjunction

private def derivedTensor_iso_rHom_of_lTensor_inv
    {V U : DifferentialGradedAlgebra.{0, 0} R}
    (M : Bimodule V U) (N : Bimodule U V)
    (hEquiv : IsIso (adjD M).counit ∧ IsIso (adjD M).unit)
    (hinv : derivedTensorFunctor M ⋙ derivedTensorFunctor N ≅ 𝟭 (derivedCategory' V)) :
    derivedTensorFunctor N ≅ rHomD M := by
  haveI : IsIso (adjD M).counit := hEquiv.1
  let eC : rHomD M ⋙ derivedTensorFunctor M ≅ 𝟭 (derivedCategory' U) :=
    asIso (adjD M).counit
  exact (Functor.leftUnitor (derivedTensorFunctor N)).symm ≪≫
    Functor.isoWhiskerRight eC.symm (derivedTensorFunctor N) ≪≫
    Functor.associator (rHomD M) (derivedTensorFunctor M) (derivedTensorFunctor N) ≪≫
    Functor.isoWhiskerLeft (rHomD M) hinv ≪≫
    Functor.rightUnitor (rHomD M)

private lemma twistEnd_delta_eq_zero_of_ne_v_ds5
    {S : DifferentialGradedAlgebra.{0, 0} R}
    {β : Type} [Fintype β] [DecidableEq β] (data : TwistCol.Data S β)
    (η : (p1Alg R true).Hom (TwistEnd.dga data)) (v : β → Fin 8)
    (hv : ∀ k j i, TwistEnd.val data (η.toAlgebraHom (eP1 R k)) j i =
      if j = i ∧ v j = k then data.f j else 0)
    {j i : β} (hne : v j ≠ v i) : data.δ j i = 0 := by
  have hd := congrArg (fun M : TwistEnd.Mat data ↦ TwistEnd.val data M j i)
    (show TwistEnd.dLin data (η.toAlgebraHom (eP1 R (v i))) =
      η.toAlgebraHom ((p1Alg R true).d (eP1 R (v i))) from (η.map_d _).symm)
  rw [TwistEnd.val_dLin_homog data (η.map_grading 0 _ (eP1_mem R (v i))),
    Int.negOnePow_zero, Units.val_one, one_smul, hv (v i) j i,
    ite_eq_right (by rintro ⟨rfl, _⟩; exact hne rfl), map_zero, smul_zero, add_zero] at hd
  have h1 : ∑ l, data.δ j l * TwistEnd.val data (η.toAlgebraHom (eP1 R (v i))) l i = data.δ j i := by
    rw [Finset.sum_eq_single i (fun l _ hl ↦ by
          rw [hv, ite_eq_right (by rintro ⟨h, _⟩; exact hl h), mul_zero]) (by simp),
      hv, ite_eq_left ⟨rfl, rfl⟩, data.δ_right]
  have h2 : ∑ l, TwistEnd.val data (η.toAlgebraHom (eP1 R (v i))) j l * data.δ l i = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by
      rw [hv, ite_eq_right (by rintro ⟨_, h⟩; exact hne h), zero_mul]
  rw [h1, h2, sub_zero, show (p1Alg R true).d (eP1 R (v i)) = dP1 R (eP1 R (v i)) from rfl,
    eP1_d, map_zero] at hd
  exact hd

/-- Strict right DG `V`-module isomorphism `(e_k U) ⊗_U TwistEnd.bimodule predData σ ≅
TwistCol.module (subData predData {b | v b = k})`. -/
private def tensorObj_twistEnd_idemLeft_iso_subData
    {U V : DifferentialGradedAlgebra.{0, 0} R}
    {β : Type} [Fintype β] [DecidableEq β]
    (predData : TwistCol.Data V β)
    (σ : U.Hom (TwistEnd.dga predData))
    (v : β → Fin 8)
    (hδ_ne : ∀ j i, v j ≠ v i → predData.δ j i = 0)
    (k : Fin 8)
    (ek : U.A)
    (hval_ek : ∀ j i, TwistEnd.val predData (σ.toAlgebraHom ek) j i =
      if j = i ∧ v j = k then predData.f j else 0)
    (hek0 : ek ∈ U.grading 0) (heki : ek * ek = ek) (hekd : U.d ek = 0) :
    let Te := idemLeftData ek hek0 heki hekd
    let Pk := TwistCol.module Te
    let N := TwistEnd.bimodule predData σ
    let Qdata := TwistCol.subData predData (fun b ↦ v b = k)
      (fun j i hj hi ↦ hδ_ne j i (fun h ↦ hi (h ▸ hj)))
    tensorObj N Pk ≅ TwistCol.module Qdata := by
  intro Te Pk N Qdata
  have hσ_ent : ∀ (u : U.A) (j i : β), v j ≠ k →
      TwistEnd.val predData (σ.toAlgebraHom (ek * u)) j i = 0 := fun u j i hj ↦ by
    rw [map_mul]
    change ∑ l, TwistEnd.val predData (σ.toAlgebraHom ek) j l *
      TwistEnd.val predData (σ.toAlgebraHom u) l i = 0
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [hval_ek, ite_eq_right (fun h ↦ hj h.2), zero_mul]
  let t : BalancedBilinearMap Pk N (TwistCol.module Qdata) :=
    { toLinearMap :=
        { toFun := fun x ↦
            { toFun := fun y ↦
                (⟨fun b ↦ TwistCol.ent predData
                    (TwistEnd.mulVec predData (σ.toAlgebraHom (TwistCol.ent Te x ())) y) b.1,
                  fun b ↦ TwistCol.f_ent predData _ b.1⟩ : TwistCol.sub Qdata)
              map_add' := fun y₁ y₂ ↦ TwistCol.ent_ext Qdata (funext fun b ↦ by
                change ∑ a, TwistEnd.val predData _ b.1 a * TwistCol.ent predData (y₁ + y₂) a =
                  (∑ a, TwistEnd.val predData _ b.1 a * TwistCol.ent predData y₁ a) +
                    ∑ a, TwistEnd.val predData _ b.1 a * TwistCol.ent predData y₂ a
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun a _ ↦ by rw [TwistCol.ent_add, Pi.add_apply, mul_add])
              map_smul' := fun r y ↦ TwistCol.ent_ext Qdata (funext fun b ↦ by
                change ∑ a, TwistEnd.val predData _ b.1 a * TwistCol.ent predData (r • y) a =
                  r • ∑ a, TwistEnd.val predData _ b.1 a * TwistCol.ent predData y a
                rw [Finset.smul_sum]
                exact Finset.sum_congr rfl fun a _ ↦ mul_smul_comm r _ _) }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ TwistCol.ent_ext Qdata (funext fun b ↦ by
            change ∑ a, TwistEnd.val predData (σ.toAlgebraHom (TwistCol.ent Te (x₁ + x₂) ())) b.1 a * TwistCol.ent predData y a =
              (∑ a, TwistEnd.val predData (σ.toAlgebraHom (TwistCol.ent Te x₁ ())) b.1 a * TwistCol.ent predData y a) +
                ∑ a, TwistEnd.val predData (σ.toAlgebraHom (TwistCol.ent Te x₂ ())) b.1 a * TwistCol.ent predData y a
            rw [TwistCol.ent_add, Pi.add_apply, map_add, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ ↦ add_mul _ _ _)
          map_smul' := fun r x ↦ LinearMap.ext fun y ↦ TwistCol.ent_ext Qdata (funext fun b ↦ by
            change ∑ a, TwistEnd.val predData (σ.toAlgebraHom (r • TwistCol.ent Te x ())) b.1 a * TwistCol.ent predData y a =
              r • ∑ a, TwistEnd.val predData (σ.toAlgebraHom (TwistCol.ent Te x ())) b.1 a * TwistCol.ent predData y a
            rw [map_smul, Finset.smul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ smul_mul_assoc r _ _) }
      map_grading := fun p q x y b ↦ Submodule.sum_mem _ fun a _ ↦ by
        have hx0 : TwistCol.ent Te x.1 () ∈ U.grading p := by
          have h := x.2 (); rwa [show Te.deg () = 0 from rfl, sub_zero] at h
        have hM := σ.map_grading p _ hx0 b.1 a
        have hy := y.2 a
        have hm := SetLike.mul_mem_graded hM hy
        change TwistEnd.val predData _ b.1 a * TwistCol.ent predData y.1 a ∈
          V.grading (p + q - predData.deg b.1)
        have hdeg : p + predData.deg a - predData.deg b.1 + (q - predData.deg a) =
            p + q - predData.deg b.1 := by ring
        exact hdeg ▸ hm
      map_d := fun p x y ↦ TwistCol.ent_ext Qdata (funext fun b ↦ by
        have hx0 : TwistCol.ent Te x.1 () ∈ U.grading p := by
          have h := x.2 (); rwa [show Te.deg () = 0 from rfl, sub_zero] at h
        have hdx : TwistCol.ent Te (Pk.d x.1) () = U.d (TwistCol.ent Te x.1 ()) := by
          change ∑ i : PUnit, (0 : U.A) * TwistCol.ent Te x.1 i +
            ((0 : ℤ).negOnePow : ℤ) • U.d (TwistCol.ent Te x.1 ()) = _
          rw [Finset.sum_eq_zero (fun _ _ ↦ zero_mul _), zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul]
        have hM := σ.map_grading p _ hx0
        have hdM : TwistEnd.dLin predData (σ.toAlgebraHom (TwistCol.ent Te x.1 ())) =
            σ.toAlgebraHom (U.d (TwistCol.ent Te x.1 ())) := (σ.map_d _).symm
        have hmv := congrArg (fun z ↦ TwistCol.ent predData z b.1)
          (TwistEnd.mulVec_d predData hM y)
        rw [hdM] at hmv
        let w : (TwistCol.module predData).M :=
          TwistEnd.mulVec predData (σ.toAlgebraHom (TwistCol.ent Te x.1 ())) y
        let wsub : TwistCol.sub Qdata :=
          ⟨fun c ↦ TwistCol.ent predData w c.1, fun c ↦ TwistCol.f_ent predData w c.1⟩
        have hdsub : TwistCol.ent Qdata ((TwistCol.module Qdata).d wsub) b =
            TwistCol.ent predData ((TwistCol.module predData).d w) b.1 := by
          rw [TwistCol.ent_d, TwistCol.ent_d]
          congr 1
          refine (Finset.sum_subtype (Finset.univ.filter fun c : β ↦ v c = k)
            (p := fun c ↦ v c = k) (fun _ ↦ by simp)
            (fun c ↦ predData.δ b.1 c * TwistCol.ent predData w c)).symm.trans ?_
          refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          rw [hδ_ne b.1 c (by rw [b.2]; exact Ne.symm hc), zero_mul]
        change TwistCol.ent Qdata ((TwistCol.module Qdata).d wsub) b =
          TwistCol.ent predData (TwistEnd.mulVec predData (σ.toAlgebraHom (TwistCol.ent Te (Pk.d x.1) ())) y) b.1 +
          (p.negOnePow : ℤ) • TwistCol.ent predData (TwistEnd.mulVec predData (σ.toAlgebraHom (TwistCol.ent Te x.1 ())) (N.rightModule.d y)) b.1
        rw [hdsub, hdx]
        change TwistCol.ent predData ((TwistCol.module predData).d w) b.1 =
          TwistCol.ent predData (TwistEnd.mulVec predData (σ.toAlgebraHom (U.d (TwistCol.ent Te x.1 ()))) y) b.1 +
          (p.negOnePow : ℤ) • TwistCol.ent predData (TwistEnd.mulVec predData (σ.toAlgebraHom (TwistCol.ent Te x.1 ())) ((TwistCol.module predData).d y)) b.1
        rw [hmv]
        exact (sub_add_cancel (TwistCol.ent predData ((TwistCol.module predData).d w) b.1)
          ((p.negOnePow : ℤ) • TwistCol.ent predData (TwistEnd.mulVec predData (σ.toAlgebraHom (TwistCol.ent Te x.1 ())) ((TwistCol.module predData).d y)) b.1)).symm)
      balance := fun _ _ m x y a ↦ TwistCol.ent_ext Qdata (funext fun b ↦ by
        have hact : ((N.leftAction.val.action m a).v _ _ rfl y).1 =
            TwistEnd.mulVec predData (σ.toAlgebraHom a.1) y.1 := by
          dsimp only [N, TwistEnd.bimodule]; erw [bimoduleOfAction_action]; rfl
        have hxa : TwistCol.ent Te (Pk.rmodule.smul (op a.1) x.1) () =
            TwistCol.ent Te x.1 () * a.1 := TwistCol.ent_smul Te a.1 x.1 ()
        change TwistCol.ent predData (TwistEnd.mulVec predData
            (σ.toAlgebraHom (TwistCol.ent Te (Pk.rmodule.smul (op a.1) x.1) ())) y.1) b.1 =
          TwistCol.ent predData (TwistEnd.mulVec predData
            (σ.toAlgebraHom (TwistCol.ent Te x.1 ())) (((N.leftAction.val.action m a).v _ _ rfl y).1)) b.1
        rw [hxa, hact, map_mul, TwistEnd.mulVec_mul])
      map_right := fun x y s ↦ TwistCol.ent_ext Qdata (funext fun b ↦ by
        change ∑ a, TwistEnd.val predData _ b.1 a * (TwistCol.ent predData y a * s) =
          (∑ a, TwistEnd.val predData _ b.1 a * TwistCol.ent predData y a) * s
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ (mul_assoc _ _ _).symm) }
  let fwd : tensorObj N Pk ⟶ TwistCol.module Qdata := bimTensorLift N Pk (TwistCol.module Qdata) t
  let bwdLin : (TwistCol.module Qdata).M →ₗ[R] (tensorObj N Pk).M :=
    { toFun := fun z ↦ ∑ b : { b : β // v b = k },
        (tensorObj N Pk).rmodule.smul (op (TwistCol.ent Qdata z b))
          ((tensorPure N Pk).toLinearMap (TwistCol.gen Te ()) (TwistCol.gen predData b.1))
      map_add' := fun z₁ z₂ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by
          change (tensorObj N Pk).rmodule.smul (op (TwistCol.ent Qdata z₁ b + TwistCol.ent Qdata z₂ b)) _ = _
          rw [MulOpposite.op_add]; exact (tensorObj N Pk).rmodule.add_smul _ _ _
      map_smul' := fun r z ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by
          change (tensorObj N Pk).rmodule.smul (op (r • TwistCol.ent Qdata z b)) _ = _
          rw [MulOpposite.op_smul]; exact (tensorObj N Pk).isScalarTower.smul_assoc _ _ _ }
  refine dgIsoOfInv_ds5 fwd bwdLin ?_ ?_ ?_
  · refine fun z ↦ bimTensor_induction N Pk (P := fun z ↦ bwdLin (fwd.toFun z) = z)
      (by simp) (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
      (fun r a ha ↦ by rw [map_smul, map_smul, ha]) (fun x y ↦ ?_) z
    induction x using DirectSum.Decomposition.inductionOn Pk.grading with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | @homogeneous p x =>
      induction y using DirectSum.Decomposition.inductionOn N.rightModule.grading with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | @homogeneous q y =>
        rw [bimTensorLift_pure]
        set a := TwistCol.ent Te x.1 ()
        have ha_mem : a ∈ U.grading p := by
          have h := x.2 (); rwa [show Te.deg () = 0 from rfl, sub_zero] at h
        have hx_eq : x.1 = Pk.rmodule.smul (op a) (TwistCol.gen Te ()) := by
          refine TwistCol.ent_ext Te (funext fun () ↦ ?_)
          letI := Pk.rmodule
          change TwistCol.ent Te x.1 () = TwistCol.ent Te (op a • TwistCol.gen Te ()) ()
          rw [TwistCol.ent_smul, TwistCol.ent_gen, Pi.single_eq_same]
          exact (TwistCol.f_ent Te x.1 ()).symm
        let w : N.rightModule.M := TwistEnd.mulVec predData (σ.toAlgebraHom a) y.1
        have hbal : (tensorPure N Pk).toLinearMap x.1 y.1 =
            (tensorPure N Pk).toLinearMap (TwistCol.gen Te ()) w := by
          rw [hx_eq]
          have hb := (tensorPure N Pk).balance 0 q p
            ⟨TwistCol.gen Te (), (TwistCol.basis Te).gen_mem ()⟩ y ⟨a, ha_mem⟩
          refine hb.trans (congrArg _ ?_)
          dsimp only [N, TwistEnd.bimodule, w]; erw [bimoduleOfAction_action]; rfl
        rw [hbal]
        have hw_zero : ∀ c : β, v c ≠ k → TwistCol.ent predData w c = 0 := fun c hc ↦ by
          have ha_cut : ek * a = a := TwistCol.f_ent Te x.1 ()
          change ∑ l, TwistEnd.val predData (σ.toAlgebraHom a) c l * TwistCol.ent predData y.1 l = 0
          rw [← ha_cut]
          exact Finset.sum_eq_zero fun l _ ↦ by rw [hσ_ent a c l hc, zero_mul]
        have hw_exp : w = ∑ b : { b : β // v b = k },
            N.rightModule.rmodule.smul (op (TwistCol.ent predData w b.1)) (TwistCol.gen predData b.1) := by
          conv_lhs => rw [← (TwistCol.basis predData).expand w]
          refine (Finset.sum_subset (Finset.filter_subset (fun c ↦ v c = k) Finset.univ) fun c _ hc ↦ ?_).symm.trans ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
            letI := N.rightModule.rmodule
            change op (TwistCol.ent predData w c) • TwistCol.gen predData c = 0
            rw [hw_zero c hc, MulOpposite.op_zero, zero_smul]
          · exact Finset.sum_subtype _ (fun _ ↦ by simp) _
        conv_rhs => rw [hw_exp]
        rw [map_sum]
        exact Finset.sum_congr rfl fun b _ ↦ ((tensorPure N Pk).map_right _ _ _).symm
  · intro z
    dsimp only [bwdLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum]
    refine TwistCol.ent_ext Qdata (funext fun c ↦ ?_)
    rw [TwistCol.ent_sum, Finset.sum_apply]
    refine (Finset.sum_eq_single c (fun b _ hbc ↦ ?_) (by simp)).trans ?_
    · letI := (tensorObj N Pk).rmodule
      letI := (TwistCol.module Qdata).rmodule
      have hfs := fwd.map_smul ((tensorPure N Pk).toLinearMap (TwistCol.gen Te ()) (TwistCol.gen predData b.1)) (TwistCol.ent Qdata z b)
      change TwistCol.ent Qdata (fwd.toFun (op (TwistCol.ent Qdata z b) • _)) c = 0
      rw [hfs, bimTensorLift_pure, TwistCol.ent_smul]
      change (∑ a, TwistEnd.val predData (σ.toAlgebraHom (TwistCol.ent Te (TwistCol.gen Te ()) ())) c.1 a *
        TwistCol.ent predData (TwistCol.gen predData b.1) a) * _ = 0
      rw [TwistCol.ent_gen, Pi.single_eq_same, show Te.f () = ek from rfl,
        Finset.sum_eq_single b.1 (fun a _ hab ↦ by rw [TwistCol.ent_gen, Pi.single_eq_of_ne hab, mul_zero]) (by simp),
        TwistCol.ent_gen, Pi.single_eq_same, hval_ek, ite_eq_right (fun h ↦ hbc (Subtype.ext h.1.symm)),
        zero_mul, zero_mul]
    · letI := (tensorObj N Pk).rmodule
      letI := (TwistCol.module Qdata).rmodule
      have hfs := fwd.map_smul ((tensorPure N Pk).toLinearMap (TwistCol.gen Te ()) (TwistCol.gen predData c.1)) (TwistCol.ent Qdata z c)
      change TwistCol.ent Qdata (fwd.toFun (op (TwistCol.ent Qdata z c) • _)) c = TwistCol.ent Qdata z c
      rw [hfs, bimTensorLift_pure, TwistCol.ent_smul]
      change (∑ a, TwistEnd.val predData (σ.toAlgebraHom (TwistCol.ent Te (TwistCol.gen Te ()) ())) c.1 a *
        TwistCol.ent predData (TwistCol.gen predData c.1) a) * TwistCol.ent Qdata z c = TwistCol.ent Qdata z c
      rw [TwistCol.ent_gen, Pi.single_eq_same, show Te.f () = ek from rfl,
        Finset.sum_eq_single c.1 (fun a _ hac ↦ by rw [TwistCol.ent_gen, Pi.single_eq_of_ne hac, mul_zero]) (by simp),
        TwistCol.ent_gen, Pi.single_eq_same, hval_ek, ite_eq_left ⟨rfl, c.2⟩,
        predData.f_idem]
      exact TwistCol.f_ent Qdata z c
  · intro n z hz
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    have hgen := (tensorPure N Pk).map_grading 0 (predData.deg b.1)
      ⟨TwistCol.gen Te (), (TwistCol.basis Te).gen_mem ()⟩
      ⟨TwistCol.gen predData b.1, (TwistCol.basis predData).gen_mem b.1⟩
    have hm := (tensorObj N Pk).smul_mem (0 + predData.deg b.1) (n - predData.deg b.1) _ _ hgen (hz b)
    have hdeg : 0 + predData.deg b.1 + (n - predData.deg b.1) = n := by ring
    exact hdeg ▸ hm

/-- Right DG `oppAlgebra V`-module structure on `TwistRow.sub Qdata (restrictScalars χ (regularModule E))`
induced by left multiplication through `χ : V.Hom E`. -/
private def twistRowOpp {V E : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α]
    (Qdata : TwistCol.Data V α) (χ : V.Hom E) :
    DifferentialGradedModule.{0, 0, 0} (oppAlgebra V) :=
  let EV := restrictScalars χ (regularModule E)
  let toE : EV.M → E.A := id
  let base := twistRowMod Qdata EV (TwistEnd.dga Qdata).baseHom
  let actGr (m : ℤ) (s : V.grading m) (p : ℤ) (r : base.grading p) : base.M :=
    (⟨fun b ↦ ((m * p).negOnePow : ℤ) • (χ.toAlgebraHom s.1 * toE (r.1.1 b)), fun b ↦ by
      change (((m * p).negOnePow : ℤ) • (χ.toAlgebraHom s.1 * toE (r.1.1 b))) * χ.toAlgebraHom (Qdata.f b) = _
      rw [smul_mul_assoc, mul_assoc]
      have hrb : toE (r.1.1 b) * χ.toAlgebraHom (Qdata.f b) = toE (r.1.1 b) := r.1.2 b
      rw [hrb]⟩ : TwistRow.sub Qdata EV)
  let actGr_mem (m : ℤ) (s : V.grading m) (p : ℤ) (r : base.grading p) :
      actGr m s p r ∈ base.grading (p + m) := fun b ↦ by
    refine zsmul_mem ?_ _
    have hm := SetLike.mul_mem_graded (χ.map_grading m s.1 s.2) (r.2 b)
    change χ.toAlgebraHom s.1 * toE (r.1.1 b) ∈ E.grading (p + m + Qdata.deg b)
    have hd : m + (p + Qdata.deg b) = p + m + Qdata.deg b := by ring
    exact hd ▸ hm
  let actGrLin (m : ℤ) (s : V.grading m) : base.M →ₗ[R] base.M :=
    (DirectSum.toModule R ℤ base.M fun p ↦
      { toFun := fun r ↦ actGr m s p r
        map_add' := fun r₁ r₂ ↦ Subtype.ext (funext fun b ↦ by
          change ((m * p).negOnePow : ℤ) • (χ.toAlgebraHom s.1 * (toE (r₁.1.1 b) + toE (r₂.1.1 b))) = _
          rw [mul_add, smul_add]; rfl)
        map_smul' := fun c r ↦ Subtype.ext (funext fun b ↦ by
          change ((m * p).negOnePow : ℤ) • (χ.toAlgebraHom s.1 * (c • toE (r.1.1 b))) = _
          rw [mul_smul_comm, smul_comm]; rfl) }).comp
      (DirectSum.decomposeLinearEquiv base.grading).toLinearMap
  have hactGrLin_h : ∀ (m : ℤ) (s : V.grading m) (p : ℤ) (r : base.grading p),
      actGrLin m s r.1 = actGr m s p r := fun m s p r ↦ by
    change DirectSum.toModule R ℤ base.M _ (DirectSum.decompose base.grading r.1) = _
    rw [DirectSum.decompose_coe, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]; rfl
  let actLin : V.A →ₗ[R] (base.M →ₗ[R] base.M) :=
    (DirectSum.toModule R ℤ (base.M →ₗ[R] base.M) fun m ↦
      { toFun := fun s ↦ actGrLin m s
        map_add' := fun s₁ s₂ ↦ LinearMap.ext fun r ↦ by
          induction r using DirectSum.Decomposition.inductionOn base.grading with
          | zero => simp
          | add r₁ r₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
          | @homogeneous p r =>
            simp only [LinearMap.add_apply, hactGrLin_h]
            exact Subtype.ext (funext fun b ↦ by
              change ((m * p).negOnePow : ℤ) • (χ.toAlgebraHom (s₁.1 + s₂.1) * toE (r.1.1 b)) = _
              rw [map_add, add_mul, smul_add]; rfl)
        map_smul' := fun c s ↦ LinearMap.ext fun r ↦ by
          induction r using DirectSum.Decomposition.inductionOn base.grading with
          | zero => simp
          | add r₁ r₂ h₁ h₂ => simp only [map_add, LinearMap.smul_apply, h₁, h₂]
          | @homogeneous p r =>
            simp only [LinearMap.smul_apply, RingHom.id_apply, hactGrLin_h]
            exact Subtype.ext (funext fun b ↦ by
              change ((m * p).negOnePow : ℤ) • (χ.toAlgebraHom (c • s.1) * toE (r.1.1 b)) = _
              rw [map_smul, smul_mul_assoc, smul_comm]; rfl) }).comp
      (DirectSum.decomposeLinearEquiv V.grading).toLinearMap
  have hactLin_h : ∀ (m : ℤ) (s : V.grading m) (p : ℤ) (r : base.grading p),
      actLin s.1 r.1 = actGr m s p r := fun m s p r ↦ by
    have hs : actLin s.1 = actGrLin m s := by
      change DirectSum.toModule R ℤ (base.M →ₗ[R] base.M) _ (DirectSum.decompose V.grading s.1) = _
      rw [DirectSum.decompose_coe, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]; rfl
    rw [hs, hactGrLin_h]
  let rmod : Module (oppAlgebra V).Aᵐᵒᵖ base.M :=
    { smul := fun a r ↦ actLin ((rev V).symm a.unop) r
      one_smul := fun r ↦ by
        have h1 : (rev V).symm (1 : (oppAlgebra V).A) = 1 := by
          have := rev_mul_right V (SetLike.one_mem_graded V.grading) ((rev V).symm 1)
          rw [LinearEquiv.apply_symm_apply, mul_one, mul_one] at this
          exact (rev V).injective this.symm
        change actLin ((rev V).symm 1) r = r
        rw [h1]
        induction r using DirectSum.Decomposition.inductionOn base.grading with
        | zero => exact map_zero _
        | add r₁ r₂ h₁ h₂ => rw [map_add, h₁, h₂]
        | @homogeneous p r =>
          rw [hactLin_h 0 ⟨1, SetLike.one_mem_graded V.grading⟩ p r]
          exact Subtype.ext (funext fun b ↦ by
            change ((0 * p).negOnePow : ℤ) • (χ.toAlgebraHom 1 * toE (r.1.1 b)) = toE (r.1.1 b)
            rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, map_one, one_mul])
      mul_smul := fun a₁ a₂ r ↦ by
        obtain ⟨u₁, rfl⟩ := MulOpposite.op_surjective a₁
        obtain ⟨u₂, rfl⟩ := MulOpposite.op_surjective a₂
        obtain ⟨s₁, rfl⟩ := (rev V).surjective u₁
        obtain ⟨s₂, rfl⟩ := (rev V).surjective u₂
        induction s₁ using DirectSum.Decomposition.inductionOn V.grading with
        | zero =>
          change actLin ((rev V).symm (rev V s₂ * rev V 0)) r = actLin ((rev V).symm (rev V 0)) (actLin ((rev V).symm (rev V s₂)) r)
          simp only [map_zero, mul_zero, LinearMap.zero_apply]
        | add x₁ x₂ h₁ h₂ =>
          change actLin ((rev V).symm (rev V s₂ * rev V (x₁ + x₂))) r =
            actLin ((rev V).symm (rev V (x₁ + x₂))) (actLin ((rev V).symm (rev V s₂)) r)
          simp only [map_add, mul_add, LinearMap.add_apply]
          exact congrArg₂ (· + ·) h₁ h₂
        | @homogeneous m₁ s₁ =>
          induction s₂ using DirectSum.Decomposition.inductionOn V.grading with
          | zero =>
            change actLin ((rev V).symm (rev V 0 * rev V s₁.1)) r = actLin ((rev V).symm (rev V s₁.1)) (actLin ((rev V).symm (rev V 0)) r)
            simp only [map_zero, zero_mul, LinearMap.zero_apply]
          | add y₁ y₂ h₁ h₂ =>
            change actLin ((rev V).symm (rev V (y₁ + y₂) * rev V s₁.1)) r =
              actLin ((rev V).symm (rev V s₁.1)) (actLin ((rev V).symm (rev V (y₁ + y₂))) r)
            simp only [map_add, add_mul, LinearMap.add_apply]
            exact congrArg₂ (· + ·) h₁ h₂
          | @homogeneous m₂ s₂ =>
            induction r using DirectSum.Decomposition.inductionOn base.grading with
            | zero =>
              change actLin ((rev V).symm (rev V s₂.1 * rev V s₁.1)) 0 =
                actLin ((rev V).symm (rev V s₁.1)) (actLin ((rev V).symm (rev V s₂.1)) 0)
              simp only [map_zero]
            | add r₁ r₂ h₁ h₂ =>
              change actLin ((rev V).symm (rev V s₂.1 * rev V s₁.1)) (r₁ + r₂) =
                actLin ((rev V).symm (rev V s₁.1)) (actLin ((rev V).symm (rev V s₂.1)) (r₁ + r₂))
              simp only [map_add]
              exact congrArg₂ (· + ·) h₁ h₂
            | @homogeneous p r =>
              change actLin ((rev V).symm (rev V s₂.1 * rev V s₁.1)) r.1 =
                actLin ((rev V).symm (rev V s₁.1)) (actLin ((rev V).symm (rev V s₂.1)) r.1)
              rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
                rev_mul V s₁.2 s₂.2, Units.smul_def, map_zsmul, LinearEquiv.symm_apply_apply,
                map_zsmul, LinearMap.smul_apply,
                hactLin_h (m₁ + m₂) ⟨s₁.1 * s₂.1, SetLike.mul_mem_graded s₁.2 s₂.2⟩ p r,
                hactLin_h m₂ s₂ p r,
                hactLin_h m₁ s₁ (p + m₂) ⟨actGr m₂ s₂ p r, actGr_mem m₂ s₂ p r⟩]
              exact Subtype.ext (funext fun b ↦ by
                change ((m₁ * m₂).negOnePow : ℤ) • (((m₁ + m₂) * p).negOnePow : ℤ) •
                    (χ.toAlgebraHom (s₁.1 * s₂.1) * toE (r.1.1 b)) =
                  ((m₁ * (p + m₂)).negOnePow : ℤ) • (χ.toAlgebraHom s₁.1 *
                    (((m₂ * p).negOnePow : ℤ) • (χ.toAlgebraHom s₂.1 * toE (r.1.1 b))))
                rw [map_mul, mul_assoc, mul_smul_comm, smul_smul, smul_smul]
                congr 1; simp only [← Units.val_mul, ← Int.negOnePow_add]; congr 2; ring)
      smul_zero := fun a ↦ map_zero _
      smul_add := fun a r₁ r₂ ↦ map_add _ _ _
      add_smul := fun a₁ a₂ r ↦ by
        change actLin ((rev V).symm (a₁.unop + a₂.unop)) r = _
        rw [map_add, map_add, LinearMap.add_apply]; rfl
      zero_smul := fun r ↦ by
        change actLin ((rev V).symm 0) r = 0
        rw [map_zero, map_zero, LinearMap.zero_apply] }
  { M := base.M
    addCommGroup := base.addCommGroup
    module := base.module
    rmodule := rmod
    isScalarTower := ⟨fun c a r ↦ by
      change actLin ((rev V).symm (c • a.unop)) r = c • actLin ((rev V).symm a.unop) r
      rw [map_smul, map_smul, LinearMap.smul_apply]⟩
    grading := base.grading
    decomposition := base.decomposition
    smul_mem := fun p m r a hr ha ↦ by
      obtain ⟨s, rfl⟩ := (rev V).surjective a
      have hs : s ∈ V.grading m := (rev_mem V m s).mp ha
      change actLin ((rev V).symm (rev V s)) r ∈ base.grading (p + m)
      rw [LinearEquiv.symm_apply_apply, hactLin_h m ⟨s, hs⟩ p ⟨r, hr⟩]
      exact actGr_mem m ⟨s, hs⟩ p ⟨r, hr⟩
    d := base.d
    d_comp_d := base.d_comp_d
    d_mem := base.d_mem
    leibniz := fun p m r a hr ha ↦ by
      obtain ⟨s, rfl⟩ := (rev V).surjective a
      have hs : s ∈ V.grading m := (rev_mem V m s).mp ha
      have hds : (oppAlgebra V).d (rev V s) = rev V (V.d s) := (rev_d V s).symm
      change base.d (actLin ((rev V).symm (rev V s)) r) =
        actLin ((rev V).symm (rev V s)) (base.d r) +
          (p.negOnePow : ℤ) • actLin ((rev V).symm ((oppAlgebra V).d (rev V s))) r
      rw [hds, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
        hactLin_h m ⟨s, hs⟩ p ⟨r, hr⟩,
        hactLin_h m ⟨s, hs⟩ (p + 1) ⟨base.d r, base.d_mem p r hr⟩,
        hactLin_h (m + 1) ⟨V.d s, V.d_mem m s hs⟩ p ⟨r, hr⟩]
      refine Subtype.ext (funext fun b ↦ ?_)
      change (twistRowDLin Qdata EV _).1 b = _
      rw [twistRowDLin_of_mem Qdata EV (actGr_mem m ⟨s, hs⟩ p ⟨r, hr⟩) b]
      have hdb : toE ((base.d r).1 b) = E.d (toE (r.1 b)) -
          (p.negOnePow : ℤ) • ∑ j, toE (r.1 j) * χ.toAlgebraHom (Qdata.δ j b) :=
        twistRowDLin_of_mem Qdata EV hr b
      change E.d (((m * p).negOnePow : ℤ) • (χ.toAlgebraHom s * toE (r.1 b))) -
          ((p + m).negOnePow : ℤ) • ∑ j, (((m * p).negOnePow : ℤ) • (χ.toAlgebraHom s * toE (r.1 j))) * χ.toAlgebraHom (Qdata.δ j b) =
        ((m * (p + 1)).negOnePow : ℤ) • (χ.toAlgebraHom s * toE ((base.d r).1 b)) +
          (p.negOnePow : ℤ) • ((((m + 1) * p).negOnePow : ℤ) • (χ.toAlgebraHom (V.d s) * toE (r.1 b)))
      rw [map_zsmul, DGA.leibniz_left E (χ.map_grading m s hs), ← χ.map_d, hdb,
        mul_sub, mul_smul_comm, Finset.mul_sum, smul_add, smul_sub, smul_smul, smul_smul, smul_smul]
      simp only [smul_mul_assoc, ← Finset.smul_sum, smul_smul, mul_assoc]
      have hs1 : ((m * p).negOnePow : ℤ) = (p.negOnePow : ℤ) * ((m + 1) * p).negOnePow := by
        rw [← Units.val_mul, ← Int.negOnePow_add]
        exact congrArg Units.val (negOnePow_eq_of_even_sub_ds5 ⟨-p, by ring⟩)
      have hs2 : ((m * p).negOnePow : ℤ) * m.negOnePow = (m * (p + 1)).negOnePow := by
        rw [← Units.val_mul, ← Int.negOnePow_add]; congr 2; ring
      have hs3 : ((p + m).negOnePow : ℤ) * (m * p).negOnePow =
          (m * (p + 1)).negOnePow * p.negOnePow := by
        simp only [← Units.val_mul, ← Int.negOnePow_add]; congr 2; ring
      rw [← hs1, hs2, hs3]; abel }

private lemma twistRowOpp_smul_homog {V E : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α]
    (Qdata : TwistCol.Data V α) (χ : V.Hom E)
    {m p : ℤ} {s : V.A} (hs : s ∈ V.grading m)
    {r : (twistRowOpp Qdata χ).M} (hr : r ∈ (twistRowOpp Qdata χ).grading p) (b : α) :
    ((twistRowOpp Qdata χ).rmodule.smul (op (rev V s)) r).1 b =
      (((m * p).negOnePow : ℤ) • (χ.toAlgebraHom s * (id (α := E.A) (r.1 b))) : E.A) := by
  let EV := restrictScalars χ (regularModule E)
  let base := twistRowMod Qdata EV (TwistEnd.dga Qdata).baseHom
  dsimp only [twistRowOpp]
  change ((DirectSum.toModule R ℤ (base.M →ₗ[R] base.M) _ ∘ₗ
    (DirectSum.decomposeLinearEquiv V.grading).toLinearMap) ((rev V).symm (rev V s)) r).1 b = _
  rw [LinearEquiv.symm_apply_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem V.grading hs,
    ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  have hdec : ∀ (r' : base.M) (hr' : r' ∈ base.grading p),
      DirectSum.decompose base.grading r' = DirectSum.of (fun q ↦ base.grading q) p ⟨r', hr'⟩ :=
    fun r' hr' ↦ DirectSum.decompose_of_mem base.grading hr'
  change (DirectSum.toModule R ℤ base.M _ (DirectSum.decompose base.grading r)).1 b = _
  rw [hdec r hr, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]; rfl

/-- Strict isomorphism `twistRowOpp Qdata V.idHom ≅ TwistCol.module (TwistCol.dualData Qdata)`. -/
private def twistRowOppIdIsoDual {V : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (Qdata : TwistCol.Data V α) :
    twistRowOpp Qdata V.idHom ≅ TwistCol.module (TwistCol.dualData Qdata) := by
  let L := twistRowOpp Qdata V.idHom
  let D := TwistCol.dualData Qdata
  let toV : (restrictScalars V.idHom (regularModule V)).M → V.A := id
  let toGr (p : ℤ) : L.grading p →ₗ[R] (TwistCol.module D).M :=
    { toFun := fun r ↦
        (⟨fun i ↦ ((p * Qdata.deg i).negOnePow : ℤ) • rev V (toV (r.1.1 i)), fun i ↦ by
          change rev V (Qdata.f i) * (((p * Qdata.deg i).negOnePow : ℤ) • rev V (toV (r.1.1 i))) = _
          rw [mul_smul_comm, rev_mul_right V (Qdata.f_mem i)]
          have hi : toV (r.1.1 i) * Qdata.f i = toV (r.1.1 i) := r.1.2 i
          rw [hi]⟩ : TwistCol.sub D)
      map_add' := fun r₁ r₂ ↦ TwistCol.ent_ext D (funext fun i ↦ by
        change ((p * Qdata.deg i).negOnePow : ℤ) • rev V (toV (r₁.1.1 i) + toV (r₂.1.1 i)) = _
        rw [map_add, smul_add]; rfl)
      map_smul' := fun c r ↦ TwistCol.ent_ext D (funext fun i ↦ by
        change ((p * Qdata.deg i).negOnePow : ℤ) • rev V (c • toV (r.1.1 i)) = _
        rw [map_smul, smul_comm]; rfl) }
  let fromGr (p : ℤ) : (TwistCol.module D).grading p →ₗ[R] L.M :=
    { toFun := fun y ↦
        (⟨fun i ↦ ((p * Qdata.deg i).negOnePow : ℤ) • (rev V).symm (TwistCol.ent D y.1 i), fun i ↦ by
          change (((p * Qdata.deg i).negOnePow : ℤ) • (rev V).symm (TwistCol.ent D y.1 i)) * Qdata.f i = _
          rw [smul_mul_assoc]; congr 1
          apply (rev V).injective
          rw [← rev_mul_right V (Qdata.f_mem i), LinearEquiv.apply_symm_apply]
          exact TwistCol.f_ent D y.1 i⟩ : TwistRow.sub Qdata (restrictScalars V.idHom (regularModule V)))
      map_add' := fun y₁ y₂ ↦ Subtype.ext (funext fun i ↦ by
        change ((p * Qdata.deg i).negOnePow : ℤ) • (rev V).symm (TwistCol.ent D y₁.1 i + TwistCol.ent D y₂.1 i) = _
        rw [map_add, smul_add]; rfl)
      map_smul' := fun c y ↦ Subtype.ext (funext fun i ↦ by
        change ((p * Qdata.deg i).negOnePow : ℤ) • (rev V).symm (c • TwistCol.ent D y.1 i) = _
        rw [map_smul, smul_comm]; rfl) }
  let fwdLin : L.M →ₗ[R] (TwistCol.module D).M :=
    (DirectSum.toModule R ℤ (TwistCol.module D).M toGr).comp
      (DirectSum.decomposeLinearEquiv L.grading).toLinearMap
  let bwdLin : (TwistCol.module D).M →ₗ[R] L.M :=
    (DirectSum.toModule R ℤ L.M fromGr).comp
      (DirectSum.decomposeLinearEquiv (TwistCol.module D).grading).toLinearMap
  have hfwd_h : ∀ (p : ℤ) (r : L.grading p), fwdLin r.1 = toGr p r := fun p r ↦ by
    change DirectSum.toModule R ℤ _ toGr (DirectSum.decompose L.grading r.1) = _
    rw [DirectSum.decompose_coe, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  have hbwd_h : ∀ (p : ℤ) (y : (TwistCol.module D).grading p), bwdLin y.1 = fromGr p y := fun p y ↦ by
    change DirectSum.toModule R ℤ _ fromGr (DirectSum.decompose (TwistCol.module D).grading y.1) = _
    rw [DirectSum.decompose_coe, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  have hfwd_gr : ∀ (p : ℤ) (r : L.M), r ∈ L.grading p → fwdLin r ∈ (TwistCol.module D).grading p := by
    intro p r hr
    rw [show r = (⟨r, hr⟩ : L.grading p).1 from rfl, hfwd_h]
    intro i
    refine zsmul_mem ((rev_mem V _ _).mpr ?_) _
    have hri : r.1 i ∈ V.grading (p + Qdata.deg i) := hr i
    change r.1 i ∈ V.grading (p - -Qdata.deg i); rwa [sub_neg_eq_add]
  have hbwd_gr : ∀ (p : ℤ) (y : (TwistCol.module D).M), y ∈ (TwistCol.module D).grading p → bwdLin y ∈ L.grading p := by
    intro p y hy
    rw [show y = (⟨y, hy⟩ : (TwistCol.module D).grading p).1 from rfl, hbwd_h]
    intro i
    refine zsmul_mem ((rev_mem V _ _).mp ?_) _
    rw [LinearEquiv.apply_symm_apply]
    have hyi : TwistCol.ent D y i ∈ (oppAlgebra V).grading (p - -Qdata.deg i) := hy i
    rwa [sub_neg_eq_add] at hyi
  refine dgIsoOfInv_ds5 { toFun := fwdLin, map_smul := ?_, map_grading := hfwd_gr, map_d := ?_ } bwdLin ?_ ?_ hbwd_gr
  · intro r a
    induction r using DirectSum.Decomposition.inductionOn L.grading with
    | zero => simp
    | add r₁ r₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
    | @homogeneous p r =>
      obtain ⟨s, rfl⟩ := (rev V).surjective a
      induction s using DirectSum.Decomposition.inductionOn V.grading with
      | zero => simp
      | add s₁ s₂ h₁ h₂ => simp only [map_add, MulOpposite.op_add, add_smul, map_add, h₁, h₂]
      | @homogeneous m s =>
        have hmem := L.smul_mem p m r.1 (rev V s.1) r.2 ((rev_mem V m s.1).mpr s.2)
        change fwdLin (L.rmodule.smul (op (rev V s.1)) r.1) = (TwistCol.module D).rmodule.smul (op (rev V s.1)) (fwdLin r.1)
        rw [show L.rmodule.smul (op (rev V s.1)) r.1 = (⟨_, hmem⟩ : L.grading (p + m)).1 from rfl,
          hfwd_h (p + m), hfwd_h p r]
        refine TwistCol.ent_ext D (funext fun i ↦ ?_)
        have hes := TwistCol.ent_smul D (rev V s.1) (toGr p r) i
        have hsm := twistRowOpp_smul_homog Qdata V.idHom s.2 r.2 i
        change (((p + m) * Qdata.deg i).negOnePow : ℤ) • rev V (toV ((L.rmodule.smul (op (rev V s.1)) r.1).1 i)) =
          (((p * Qdata.deg i).negOnePow : ℤ) • rev V (toV (r.1.1 i))) * rev V s.1
        rw [hsm]
        change (((p + m) * Qdata.deg i).negOnePow : ℤ) • rev V (((m * p).negOnePow : ℤ) • (s.1 * toV (r.1.1 i))) =
          (((p * Qdata.deg i).negOnePow : ℤ) • rev V (toV (r.1.1 i))) * rev V s.1
        rw [map_zsmul, smul_mul_assoc, rev_mul V s.2 (show toV (r.1.1 i) ∈ V.grading (p + Qdata.deg i) from r.2 i),
          Units.smul_def, smul_smul, smul_smul]
        congr 1; simp only [← Units.val_mul, ← Int.negOnePow_add]; congr 2; ring
  · refine LinearMap.ext fun r ↦ ?_
    induction r using DirectSum.Decomposition.inductionOn L.grading with
    | zero => simp
    | add r₁ r₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | @homogeneous p r =>
      change fwdLin (L.d r.1) = (TwistCol.module D).d (fwdLin r.1)
      rw [show L.d r.1 = (⟨L.d r.1, L.d_mem p r.1 r.2⟩ : L.grading (p + 1)).1 from rfl,
        hfwd_h (p + 1), hfwd_h p r]
      refine TwistCol.ent_ext D (funext fun i ↦ ?_)
      rw [TwistCol.ent_d]
      change (((p + 1) * Qdata.deg i).negOnePow : ℤ) • rev V ((twistRowDLin Qdata _ r.1).1 i) =
        ∑ j, D.δ i j * (((p * Qdata.deg j).negOnePow : ℤ) • rev V (r.1.1 j)) +
          TwistCol.sgn D i • (oppAlgebra V).d (((p * Qdata.deg i).negOnePow : ℤ) • rev V (r.1.1 i))
      rw [twistRowDLin_of_mem Qdata (restrictScalars V.idHom (regularModule V)) r.2 i]
      change (((p + 1) * Qdata.deg i).negOnePow : ℤ) • rev V (V.d (toV (r.1.1 i)) -
          (p.negOnePow : ℤ) • ∑ j, toV (r.1.1 j) * Qdata.δ j i) = _
      rw [map_sub, map_zsmul, map_sum, smul_sub, smul_smul, Finset.smul_sum, rev_d,
        sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← neg_smul]
        change _ = (-(((Qdata.deg i * (1 + Qdata.deg j)).negOnePow : ℤ) • rev V (Qdata.δ j i))) *
          (((p * Qdata.deg j).negOnePow : ℤ) • rev V (r.1.1 j))
        rw [neg_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
          rev_mul V (r.2 j) (Qdata.δ_mem j i), Units.smul_def, smul_smul, ← neg_smul]
        congr 2; simp only [← Units.val_mul, ← Int.negOnePow_add]
        obtain ⟨k, hk⟩ := Int.even_mul_succ_self (Qdata.deg j)
        exact congrArg Units.val (negOnePow_eq_of_even_sub_ds5
          ⟨k - Qdata.deg i * Qdata.deg j - Qdata.deg j, by linarith⟩)
      · rw [map_zsmul, smul_smul]; congr 1
        simp only [TwistCol.sgn, D, TwistCol.dualData, Int.negOnePow_neg, ← Units.val_mul,
          ← Int.negOnePow_add]; congr 2; ring
  · intro r
    induction r using DirectSum.Decomposition.inductionOn L.grading with
    | zero => simp
    | add r₁ r₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | @homogeneous p r =>
      rw [hfwd_h p r, show toGr p r = (⟨toGr p r, by rw [← hfwd_h p r]; exact hfwd_gr p r.1 r.2⟩ : (TwistCol.module D).grading p).1 from rfl,
        hbwd_h p]
      refine Subtype.ext (funext fun i ↦ ?_)
      change ((p * Qdata.deg i).negOnePow : ℤ) • (rev V).symm (((p * Qdata.deg i).negOnePow : ℤ) • rev V (r.1.1 i)) = r.1.1 i
      rw [map_zsmul, LinearEquiv.symm_apply_apply, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
        Int.negOnePow_even _ ⟨p * Qdata.deg i, rfl⟩, Units.val_one, one_zsmul]
  · intro y
    induction y using DirectSum.Decomposition.inductionOn (TwistCol.module D).grading with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | @homogeneous p y =>
      rw [hbwd_h p y, show fromGr p y = (⟨fromGr p y, by rw [← hbwd_h p y]; exact hbwd_gr p y.1 y.2⟩ : L.grading p).1 from rfl,
        hfwd_h p]
      refine TwistCol.ent_ext D (funext fun i ↦ ?_)
      change ((p * Qdata.deg i).negOnePow : ℤ) • rev V (((p * Qdata.deg i).negOnePow : ℤ) • (rev V).symm (TwistCol.ent D y.1 i)) = TwistCol.ent D y.1 i
      rw [map_zsmul, LinearEquiv.apply_symm_apply, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
        Int.negOnePow_even _ ⟨p * Qdata.deg i, rfl⟩, Units.val_one, one_zsmul]

/-- Functorial map `twistRowOpp Qdata V.idHom ⟶ twistRowOpp Qdata χ` induced by `χ : V.Hom E`. -/
private def twistRowOppMap {V E : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α]
    (Qdata : TwistCol.Data V α) (χ : V.Hom E) :
    twistRowOpp Qdata V.idHom ⟶ twistRowOpp Qdata χ :=
  let g := twistRowMap Qdata (TwistEnd.dga Qdata).baseHom (dgaHomToModHom χ)
  { toFun := g.toFun
    map_smul := fun r a ↦ by
      induction r using DirectSum.Decomposition.inductionOn (twistRowOpp Qdata V.idHom).grading with
      | zero => simp
      | add r₁ r₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
      | @homogeneous p r =>
        obtain ⟨s, rfl⟩ := (rev V).surjective a
        induction s using DirectSum.Decomposition.inductionOn V.grading with
        | zero => simp
        | add s₁ s₂ h₁ h₂ => simp only [map_add, MulOpposite.op_add, add_smul, map_add, h₁, h₂]
        | @homogeneous m s =>
          refine Subtype.ext (funext fun b ↦ ?_)
          let toV : (restrictScalars V.idHom (regularModule V)).M → V.A := id
          change χ.toAlgebraHom (toV (((twistRowOpp Qdata V.idHom).rmodule.smul (op (rev V s.1)) r.1).1 b)) =
            ((twistRowOpp Qdata χ).rmodule.smul (op (rev V s.1)) (g.toFun r.1)).1 b
          rw [twistRowOpp_smul_homog Qdata V.idHom s.2 r.2 b,
            twistRowOpp_smul_homog Qdata χ s.2 (g.map_grading p r.1 r.2) b]
          change χ.toAlgebraHom (((m * p).negOnePow : ℤ) • (s.1 * toV (r.1.1 b))) =
            ((m * p).negOnePow : ℤ) • (χ.toAlgebraHom s.1 * χ.toAlgebraHom (toV (r.1.1 b)))
          rw [map_zsmul, map_mul]
    map_grading := g.map_grading
    map_d := g.map_d }

private lemma twistRowOppMap_isIso {V E : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α]
    (Qdata : TwistCol.Data V α) (wQ : α → ℕ) (hwQ : ∀ j i, Qdata.δ j i ≠ 0 → wQ j < wQ i)
    (χ : V.Hom E) (hχ : IsIso ((toD' V).map (dgaHomToModHom χ))) :
    IsIso ((toD' (oppAlgebra V)).map (twistRowOppMap Qdata χ)) := by
  let k0 := degreeZero R R
  let g := twistRowMap Qdata (TwistEnd.dga Qdata).baseHom (dgaHomToModHom χ)
  have hg_iso : IsIso ((toD' k0).map g) := by
    have hnat := twistRowDerivedIso_natural Qdata wQ hwQ (TwistEnd.dga Qdata).baseHom (dgaHomToModHom χ)
    have hg' : (toD' k0).map g =
        (twistRowDerivedIso Qdata (regularModule V) wQ hwQ (TwistEnd.dga Qdata).baseHom).hom ≫
          (rHomD (TwistEnd.bimodule Qdata (TwistEnd.dga Qdata).baseHom)).map ((toD' V).map (dgaHomToModHom χ)) ≫
          (twistRowDerivedIso Qdata (restrictScalars χ (regularModule E)) wQ hwQ (TwistEnd.dga Qdata).baseHom).inv := by
      rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hg']
    haveI : IsIso ((rHomD (TwistEnd.bimodule Qdata (TwistEnd.dga Qdata).baseHom)).map
        ((toD' V).map (dgaHomToModHom χ))) := inferInstance
    infer_instance
  change IsIso ((quasiIsomorphisms' k0).Q.map ((toHomotopyCategory k0).map g)) at hg_iso
  change IsIso ((quasiIsomorphisms' (oppAlgebra V)).Q.map ((toHomotopyCategory (oppAlgebra V)).map (twistRowOppMap Qdata χ)))
  rw [isIso_Q_map_iff_isZero_cone, isZero_dQ_iff] at hg_iso ⊢
  exact hg_iso

/-- Canonical morphism `regularModule A ⟶ Z` sending `1 ↦ x` for a closed degree-0 element `x`. -/
private def homFromRegular {A : DifferentialGradedAlgebra.{0, 0} R}
    {Z : DifferentialGradedModule.{0, 0, 0} A}
    (x : Z.M) (hx : x ∈ Z.grading 0) (hdx : Z.d x = 0) : regularModule A ⟶ Z where
  toFun :=
    { toFun := fun a ↦ Z.rmodule.smul (op a) x
      map_add' := fun a₁ a₂ ↦ by rw [MulOpposite.op_add]; exact Z.rmodule.add_smul _ _ _
      map_smul' := fun c a ↦ by rw [MulOpposite.op_smul]; exact Z.isScalarTower.smul_assoc _ _ _ }
  map_smul a b := by
    change Z.rmodule.smul (op (a * b)) x = Z.rmodule.smul (op b) (Z.rmodule.smul (op a) x)
    rw [MulOpposite.op_mul]; exact Z.rmodule.mul_smul _ _ _
  map_grading n a ha := by
    have hm := Z.smul_mem 0 n x a hx ha; rwa [zero_add] at hm
  map_d := LinearMap.ext fun a ↦ by
    induction a using DirectSum.Decomposition.inductionOn A.grading with
    | zero =>
      change Z.rmodule.smul (op (A.d 0)) x = Z.d (Z.rmodule.smul (op (0 : A.A)) x)
      rw [map_zero, MulOpposite.op_zero,
        show Z.rmodule.smul (0 : A.Aᵐᵒᵖ) x = 0 from Z.rmodule.zero_smul _, map_zero]
    | add a₁ a₂ h₁ h₂ =>
      change Z.rmodule.smul (op (A.d (a₁ + a₂))) x = Z.d (Z.rmodule.smul (op (a₁ + a₂)) x)
      have h1' : Z.rmodule.smul (op (A.d a₁)) x = Z.d (Z.rmodule.smul (op a₁) x) := h₁
      have h2' : Z.rmodule.smul (op (A.d a₂)) x = Z.d (Z.rmodule.smul (op a₂) x) := h₂
      rw [map_add, MulOpposite.op_add, MulOpposite.op_add,
        show Z.rmodule.smul (op a₁ + op a₂) x = Z.rmodule.smul (op a₁) x + Z.rmodule.smul (op a₂) x from Z.rmodule.add_smul _ _ _,
        show Z.rmodule.smul (op (A.d a₁) + op (A.d a₂)) x = Z.rmodule.smul (op (A.d a₁)) x + Z.rmodule.smul (op (A.d a₂)) x from Z.rmodule.add_smul _ _ _,
        map_add, h1', h2']
    | @homogeneous n a =>
      letI := Z.rmodule
      change op (A.d a.1) • x = Z.d (op a.1 • x)
      have hl := Z.leibniz 0 n x a.1 hx a.2
      rw [hdx, smul_zero, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul] at hl
      exact hl.symm

private def regHomEquivTwistCol_toStrict {S : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data S α) (Z : DifferentialGradedModule.{0, 0, 0} S)
    (f : TwistCol.module T ⟶ Z) :
    regularModule (degreeZero R R) ⟶ twistRowMod T Z (TwistEnd.dga T).baseHom :=
  let Row := twistRowMod T Z (TwistEnd.dga T).baseHom
  let toRow : Row.M :=
    (⟨fun i ↦ f.toFun (TwistCol.gen T i), fun i ↦ by
      rw [← f.map_smul]; exact congrArg f.toFun ((TwistCol.basis T).gen_f i)⟩ : TwistRow.sub T Z)
  have htoRow_mem : toRow ∈ Row.grading 0 := fun i ↦ by
    have h := f.map_grading (T.deg i) _ ((TwistCol.basis T).gen_mem i)
    change f.toFun (TwistCol.gen T i) ∈ Z.grading (0 + T.deg i); rwa [zero_add]
  have htoRow_d : Row.d toRow = 0 := Subtype.ext (funext fun i ↦ by
    change (twistRowDLin T Z toRow).1 i = 0
    rw [twistRowDLin_of_mem T Z htoRow_mem i, Int.negOnePow_zero, Units.val_one, one_zsmul]
    have hd := LinearMap.congr_fun f.map_d (TwistCol.gen T i)
    change f.toFun ((TwistCol.module T).d (TwistCol.gen T i)) = Z.d (f.toFun (TwistCol.gen T i)) at hd
    rw [TwistCol.d_gen, map_sum] at hd
    rw [← hd, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ ↦ f.map_smul _ _)
  homFromRegular toRow htoRow_mem htoRow_d

private def regHomEquivTwistCol_ofStrict {S : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data S α) (Z : DifferentialGradedModule.{0, 0, 0} S)
    (g : regularModule (degreeZero R R) ⟶ twistRowMod T Z (TwistEnd.dga T).baseHom) :
    TwistCol.module T ⟶ Z :=
  let k0 := degreeZero R R
  let Row := twistRowMod T Z (TwistEnd.dga T).baseHom
  let x := g.toFun 1
  { toFun :=
      { toFun := fun y ↦ ∑ i, Z.rmodule.smul (op (TwistCol.ent T y i)) (x.1 i)
        map_add' := fun y₁ y₂ ↦ by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by
            change Z.rmodule.smul (op (TwistCol.ent T y₁ i + TwistCol.ent T y₂ i)) _ = _
            rw [MulOpposite.op_add]; exact Z.rmodule.add_smul _ _ _
        map_smul' := fun c y ↦ by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            change Z.rmodule.smul (op (c • TwistCol.ent T y i)) _ = _
            rw [MulOpposite.op_smul]; exact Z.isScalarTower.smul_assoc _ _ _ }
    map_smul := fun y s ↦ by
      letI := Z.rmodule
      change ∑ i, op (TwistCol.ent T y i * s) • x.1 i = op s • ∑ i, op (TwistCol.ent T y i) • x.1 i
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [MulOpposite.op_mul, mul_smul]
    map_grading := fun p y hy ↦ Submodule.sum_mem _ fun i _ ↦ by
      have hx0 : x.1 i ∈ Z.grading (T.deg i) := by
        have h := g.map_grading 0 1 (SetLike.one_mem_graded k0.grading) i
        rwa [zero_add] at h
      have hm := Z.smul_mem (T.deg i) (p - T.deg i) (x.1 i) (TwistCol.ent T y i) hx0 (hy i)
      have hd : T.deg i + (p - T.deg i) = p := by ring
      exact hd ▸ hm
    map_d := LinearMap.ext fun y ↦ by
      induction y using DirectSum.Decomposition.inductionOn (TwistCol.module T).grading with
      | zero =>
        change ∑ i, Z.rmodule.smul (op (TwistCol.ent T ((TwistCol.module T).d 0) i)) (x.1 i) =
          Z.d (∑ i, Z.rmodule.smul (op (TwistCol.ent T 0 i)) (x.1 i))
        simp only [map_zero]
        have hz : ∀ i, Z.rmodule.smul (op (TwistCol.ent T 0 i)) (x.1 i) = 0 := fun i ↦ by
          change Z.rmodule.smul (op (0 : S.A)) (x.1 i) = 0; rw [MulOpposite.op_zero]; exact Z.rmodule.zero_smul _
        simp only [hz, Finset.sum_const_zero, map_zero]
      | add y₁ y₂ h₁ h₂ =>
        change ∑ i, Z.rmodule.smul (op (TwistCol.ent T ((TwistCol.module T).d (y₁ + y₂)) i)) (x.1 i) =
          Z.d (∑ i, Z.rmodule.smul (op (TwistCol.ent T (y₁ + y₂) i)) (x.1 i))
        have h1' : ∑ i, Z.rmodule.smul (op (TwistCol.ent T ((TwistCol.module T).d y₁) i)) (x.1 i) =
          Z.d (∑ i, Z.rmodule.smul (op (TwistCol.ent T y₁ i)) (x.1 i)) := h₁
        have h2' : ∑ i, Z.rmodule.smul (op (TwistCol.ent T ((TwistCol.module T).d y₂) i)) (x.1 i) =
          Z.d (∑ i, Z.rmodule.smul (op (TwistCol.ent T y₂ i)) (x.1 i)) := h₂
        rw [map_add]
        have hl : ∑ i, Z.rmodule.smul (op (TwistCol.ent T ((TwistCol.module T).d y₁ + (TwistCol.module T).d y₂) i)) (x.1 i) =
            (∑ i, Z.rmodule.smul (op (TwistCol.ent T ((TwistCol.module T).d y₁) i)) (x.1 i)) +
              ∑ i, Z.rmodule.smul (op (TwistCol.ent T ((TwistCol.module T).d y₂) i)) (x.1 i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [TwistCol.ent_add, Pi.add_apply, MulOpposite.op_add]; exact Z.rmodule.add_smul _ _ _
        have hr : ∑ i, Z.rmodule.smul (op (TwistCol.ent T (y₁ + y₂) i)) (x.1 i) =
            (∑ i, Z.rmodule.smul (op (TwistCol.ent T y₁ i)) (x.1 i)) +
              ∑ i, Z.rmodule.smul (op (TwistCol.ent T y₂ i)) (x.1 i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [TwistCol.ent_add, Pi.add_apply, MulOpposite.op_add]; exact Z.rmodule.add_smul _ _ _
        rw [hl, hr, map_add, h1', h2']
      | @homogeneous p y =>
        have hx0 : x ∈ Row.grading 0 := g.map_grading 0 1 (SetLike.one_mem_graded k0.grading)
        have hdx : Row.d x = 0 := by
          have hg := LinearMap.congr_fun g.map_d (1 : k0.A)
          change g.toFun (k0.d 1) = Row.d x at hg
          rw [k0.d_one, map_zero] at hg; exact hg.symm
        have hdxi : ∀ i, Z.d (x.1 i) = ∑ j, Z.rmodule.smul (op (T.δ j i)) (x.1 j) := fun i ↦ by
          have h := congrArg (fun r : TwistRow.sub T Z ↦ r.1 i) hdx
          change (twistRowDLin T Z x).1 i = 0 at h
          rw [twistRowDLin_of_mem T Z hx0 i, Int.negOnePow_zero, Units.val_one, one_zsmul, sub_eq_zero] at h
          exact h
        change ∑ j, Z.rmodule.smul (op (TwistCol.ent T ((TwistCol.module T).d y.1) j)) (x.1 j) =
          Z.d (∑ i, Z.rmodule.smul (op (TwistCol.ent T y.1 i)) (x.1 i))
        rw [map_sum]
        simp_rw [TwistCol.ent_d]
        have hrhs : ∑ i, Z.d (Z.rmodule.smul (op (TwistCol.ent T y.1 i)) (x.1 i)) =
            ∑ i, (∑ j, Z.rmodule.smul (op (T.δ j i * TwistCol.ent T y.1 i)) (x.1 j)) +
              ∑ i, Z.rmodule.smul (op (TwistCol.sgn T i • S.d (TwistCol.ent T y.1 i))) (x.1 i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by
            letI := Z.rmodule
            have hxi : x.1 i ∈ Z.grading (T.deg i) := by have h := hx0 i; rwa [zero_add] at h
            have hleib := Z.leibniz (T.deg i) (p - T.deg i) (x.1 i) (TwistCol.ent T y.1 i) hxi (y.2 i)
            change Z.d (op (TwistCol.ent T y.1 i) • x.1 i) = _
            rw [hleib, hdxi i, Finset.smul_sum]
            congr 1
            · exact Finset.sum_congr rfl fun j _ ↦ by
                rw [MulOpposite.op_mul]; exact (Z.rmodule.mul_smul _ _ _).symm
            · rw [MulOpposite.op_smul]
              exact (smul_assoc ((T.deg i).negOnePow : ℤ) (op (S.d (TwistCol.ent T y.1 i))) (x.1 i)).symm
        rw [hrhs, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          letI := Z.rmodule
          rw [MulOpposite.op_add, Finset.op_sum]
          change (∑ i, op (T.δ j i * TwistCol.ent T y.1 i) + op (TwistCol.sgn T j • S.d (TwistCol.ent T y.1 j))) • x.1 j =
            (∑ i, op (T.δ j i * TwistCol.ent T y.1 i) • x.1 j) + op (TwistCol.sgn T j • S.d (TwistCol.ent T y.1 j)) • x.1 j
          rw [add_smul, Finset.sum_smul] }

/-- Strict bijection between `Hom_{K(S)}(TwistCol.module T, Z)` and
`Hom_{K(k0)}(regK k0, twistRowMod T Z baseHom)` sending `f` to `1 ↦ (i ↦ f (gen i))`. -/
private def regHomEquivTwistCol {S : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α]
    (T : TwistCol.Data S α) (Z : DifferentialGradedModule.{0, 0, 0} S) :
    ((toHomotopyCategory S).obj (TwistCol.module T) ⟶ (toHomotopyCategory S).obj Z) ≃
      (regK (degreeZero R R) ⟶
        (toHomotopyCategory (degreeZero R R)).obj (twistRowMod T Z (TwistEnd.dga T).baseHom)) := by
  let k0 := degreeZero R R
  let Row := twistRowMod T Z (TwistEnd.dga T).baseHom
  let toRow (f : TwistCol.module T ⟶ Z) : Row.M :=
    (⟨fun i ↦ f.toFun (TwistCol.gen T i), fun i ↦ by
      rw [← f.map_smul]; exact congrArg f.toFun ((TwistCol.basis T).gen_f i)⟩ : TwistRow.sub T Z)
  let toStrict := regHomEquivTwistCol_toStrict T Z
  let ofStrict := regHomEquivTwistCol_ofStrict T Z
  have hto_hom : ∀ {f₁ f₂ : TwistCol.module T ⟶ Z}, Homotopic f₁ f₂ → Homotopic (toStrict f₁) (toStrict f₂) := by
    rintro f₁ f₂ ⟨s⟩
    let hRow : Row.M :=
      (⟨fun i ↦ s.toLinearMap (TwistCol.gen T i), fun i ↦ by
        letI := (TwistCol.module T).rmodule
        have hsm := s.toLinearMap.map_smul (op (T.f i)) (TwistCol.gen T i)
        have hgf : op (T.f i) • TwistCol.gen T i = TwistCol.gen T i := (TwistCol.basis T).gen_f i
        rw [hgf] at hsm; exact hsm.symm⟩ : TwistRow.sub T Z)
    have hh_mem : hRow ∈ Row.grading (-1) := fun i ↦ by
      have h := s.map_grading (T.deg i) _ ((TwistCol.basis T).gen_mem i)
      change s.toLinearMap (TwistCol.gen T i) ∈ Z.grading (-1 + T.deg i)
      rwa [show -1 + T.deg i = T.deg i - 1 by ring]
    refine ⟨{
      toLinearMap :=
        letI := Row.rmodule
        { toFun := fun a ↦ op a • hRow
          map_add' := fun a₁ a₂ ↦ by rw [MulOpposite.op_add, add_smul]
          map_smul' := fun b a ↦ by
            change op (a * b.unop) • hRow = b • (op a • hRow)
            rw [MulOpposite.op_mul, MulOpposite.op_unop, mul_smul] }
      map_grading := fun n a ha ↦ by
        have hm := Row.smul_mem (-1) n hRow a hh_mem ha
        rwa [show -1 + n = n - 1 by ring] at hm
      homotopy_eq := fun a ↦ by
        letI := Row.rmodule
        induction a using DirectSum.Decomposition.inductionOn k0.grading with
        | zero =>
          change op (0 : k0.A) • toRow f₁ - op (0 : k0.A) • toRow f₂ =
            Row.d (op (0 : k0.A) • hRow) + op (k0.d 0) • hRow
          simp only [MulOpposite.op_zero, zero_smul, sub_self, map_zero, add_zero]
        | add a₁ a₂ h₁ h₂ =>
          have h1' : op a₁ • toRow f₁ - op a₁ • toRow f₂ = Row.d (op a₁ • hRow) + op (k0.d a₁) • hRow := h₁
          have h2' : op a₂ • toRow f₁ - op a₂ • toRow f₂ = Row.d (op a₂ • hRow) + op (k0.d a₂) • hRow := h₂
          change op (a₁ + a₂) • toRow f₁ - op (a₁ + a₂) • toRow f₂ =
            Row.d (op (a₁ + a₂) • hRow) + op (k0.d (a₁ + a₂)) • hRow
          simp only [MulOpposite.op_add, add_smul, map_add]
          rw [add_sub_add_comm, h1', h2']; abel
        | @homogeneous n a =>
          have hl := Row.leibniz (-1) n hRow a.1 hh_mem a.2
          rw [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul] at hl
          change op a.1 • toRow f₁ - op a.1 • toRow f₂ =
            Row.d (op a.1 • hRow) + op (k0.d a.1) • hRow
          rw [hl, neg_add_cancel_right, ← smul_sub]
          congr 1
          refine Subtype.ext (funext fun i ↦ ?_)
          change f₁.toFun (TwistCol.gen T i) - f₂.toFun (TwistCol.gen T i) = (twistRowDLin T Z hRow).1 i
          rw [twistRowDLin_of_mem T Z hh_mem i, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg,
            Units.val_one, neg_one_zsmul, sub_neg_eq_add, s.homotopy_eq (TwistCol.gen T i),
            TwistCol.d_gen, map_sum]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ s.toLinearMap.map_smul _ _ }⟩
  have hof_hom : ∀ {g₁ g₂ : regularModule k0 ⟶ Row}, Homotopic g₁ g₂ → Homotopic (ofStrict g₁) (ofStrict g₂) := by
    rintro g₁ g₂ ⟨s⟩
    let h := s.toLinearMap 1
    have hh_mem : h ∈ Row.grading (-1) := by
      have hm := s.map_grading 0 1 (SetLike.one_mem_graded k0.grading)
      rwa [show (0 : ℤ) - 1 = -1 by ring] at hm
    have hdh : ∀ i, (g₁.toFun 1).1 i - (g₂.toFun 1).1 i =
        Z.d (h.1 i) + ∑ j, Z.rmodule.smul (op (T.δ j i)) (h.1 j) := fun i ↦ by
      have he := congrArg (fun r : TwistRow.sub T Z ↦ r.1 i) (s.homotopy_eq 1)
      rw [show (regularModule k0).d 1 = k0.d 1 from rfl, k0.d_one, map_zero, add_zero] at he
      refine he.trans ?_
      change (twistRowDLin T Z h).1 i = _
      rw [twistRowDLin_of_mem T Z hh_mem i, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg,
        Units.val_one, neg_one_zsmul, sub_neg_eq_add]
    refine ⟨{
      toLinearMap :=
        letI := Z.rmodule
        { toFun := fun y ↦ ∑ i, op (TwistCol.ent T y i) • h.1 i
          map_add' := fun y₁ y₂ ↦ by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by
              change op (TwistCol.ent T y₁ i + TwistCol.ent T y₂ i) • _ = _
              rw [MulOpposite.op_add, add_smul]
          map_smul' := fun b y ↦ by
            change ∑ i, op (TwistCol.ent T y i * b.unop) • h.1 i = b • ∑ i, op (TwistCol.ent T y i) • h.1 i
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [MulOpposite.op_mul, MulOpposite.op_unop, mul_smul] }
      map_grading := fun p y hy ↦ Submodule.sum_mem _ fun i _ ↦ by
        have hm := Z.smul_mem (-1 + T.deg i) (p - T.deg i) (h.1 i) (TwistCol.ent T y i) (hh_mem i) (hy i)
        have hd : -1 + T.deg i + (p - T.deg i) = p - 1 := by ring
        exact hd ▸ hm
      homotopy_eq := fun y ↦ by
        induction y using DirectSum.Decomposition.inductionOn (TwistCol.module T).grading with
        | zero =>
          letI := Z.rmodule
          have hz : ∀ (r : Row.M) i, op (TwistCol.ent T 0 i) • r.1 i = 0 := fun r i ↦ by
            change op (0 : S.A) • r.1 i = 0; rw [MulOpposite.op_zero, zero_smul]
          change (∑ i, op (TwistCol.ent T 0 i) • (g₁.toFun 1).1 i) - (∑ i, op (TwistCol.ent T 0 i) • (g₂.toFun 1).1 i) =
            Z.d (∑ i, op (TwistCol.ent T 0 i) • h.1 i) + ∑ i, op (TwistCol.ent T ((TwistCol.module T).d 0) i) • h.1 i
          simp only [map_zero, hz, Finset.sum_const_zero, sub_self, add_zero]
        | add y₁ y₂ h₁ h₂ =>
          letI := Z.rmodule
          have h1' : (∑ i, op (TwistCol.ent T y₁ i) • (g₁.toFun 1).1 i) - (∑ i, op (TwistCol.ent T y₁ i) • (g₂.toFun 1).1 i) =
            Z.d (∑ i, op (TwistCol.ent T y₁ i) • h.1 i) + ∑ i, op (TwistCol.ent T ((TwistCol.module T).d y₁) i) • h.1 i := h₁
          have h2' : (∑ i, op (TwistCol.ent T y₂ i) • (g₁.toFun 1).1 i) - (∑ i, op (TwistCol.ent T y₂ i) • (g₂.toFun 1).1 i) =
            Z.d (∑ i, op (TwistCol.ent T y₂ i) • h.1 i) + ∑ i, op (TwistCol.ent T ((TwistCol.module T).d y₂) i) • h.1 i := h₂
          have hadd : ∀ (r : Row.M) (u v : (TwistCol.module T).M),
              ∑ i, op (TwistCol.ent T (u + v) i) • r.1 i =
                (∑ i, op (TwistCol.ent T u i) • r.1 i) + ∑ i, op (TwistCol.ent T v i) • r.1 i := fun r u v ↦ by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [TwistCol.ent_add, Pi.add_apply, MulOpposite.op_add, add_smul]
          change (∑ i, op (TwistCol.ent T (y₁ + y₂) i) • (g₁.toFun 1).1 i) - (∑ i, op (TwistCol.ent T (y₁ + y₂) i) • (g₂.toFun 1).1 i) =
            Z.d (∑ i, op (TwistCol.ent T (y₁ + y₂) i) • h.1 i) + ∑ i, op (TwistCol.ent T ((TwistCol.module T).d (y₁ + y₂)) i) • h.1 i
          rw [map_add, hadd, hadd, hadd, hadd, map_add, add_sub_add_comm, h1', h2']; abel
        | @homogeneous p y =>
          change (∑ i, Z.rmodule.smul (op (TwistCol.ent T y.1 i)) ((g₁.toFun 1).1 i)) -
              (∑ i, Z.rmodule.smul (op (TwistCol.ent T y.1 i)) ((g₂.toFun 1).1 i)) =
            Z.d (∑ i, Z.rmodule.smul (op (TwistCol.ent T y.1 i)) (h.1 i)) +
              ∑ j, Z.rmodule.smul (op (TwistCol.ent T ((TwistCol.module T).d y.1) j)) (h.1 j)
          rw [← Finset.sum_sub_distrib, map_sum]
          have hlhs : ∑ i, (Z.rmodule.smul (op (TwistCol.ent T y.1 i)) ((g₁.toFun 1).1 i) -
                Z.rmodule.smul (op (TwistCol.ent T y.1 i)) ((g₂.toFun 1).1 i)) =
              ∑ i, Z.rmodule.smul (op (TwistCol.ent T y.1 i)) (Z.d (h.1 i)) +
                ∑ i, ∑ j, Z.rmodule.smul (op (T.δ j i * TwistCol.ent T y.1 i)) (h.1 j) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by
              letI := Z.rmodule
              change op (TwistCol.ent T y.1 i) • (g₁.toFun 1).1 i - op (TwistCol.ent T y.1 i) • (g₂.toFun 1).1 i = _
              rw [← smul_sub, hdh i, smul_add, Finset.smul_sum]
              congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
                rw [MulOpposite.op_mul]; exact (mul_smul _ _ _).symm
          rw [hlhs, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          have hd_sum : ∑ i, Z.d (Z.rmodule.smul (op (TwistCol.ent T y.1 i)) (h.1 i)) =
              ∑ i, Z.rmodule.smul (op (TwistCol.ent T y.1 i)) (Z.d (h.1 i)) -
                ∑ i, Z.rmodule.smul (op (TwistCol.sgn T i • S.d (TwistCol.ent T y.1 i))) (h.1 i) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by
              letI := Z.rmodule
              have hleib := Z.leibniz (-1 + T.deg i) (p - T.deg i) (h.1 i) (TwistCol.ent T y.1 i) (hh_mem i) (y.2 i)
              change Z.d (op (TwistCol.ent T y.1 i) • h.1 i) =
                op (TwistCol.ent T y.1 i) • Z.d (h.1 i) - op (TwistCol.sgn T i • S.d (TwistCol.ent T y.1 i)) • h.1 i
              rw [hleib, Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one, Units.val_mul,
                Units.val_neg, Units.val_one, neg_one_mul, neg_zsmul, ← sub_eq_add_neg,
                MulOpposite.op_smul, (smul_assoc ((T.deg i).negOnePow : ℤ) (op (S.d (TwistCol.ent T y.1 i))) (h.1 i)).symm]
          rw [hd_sum]
          have hdy_sum : ∑ j, Z.rmodule.smul (op (TwistCol.ent T ((TwistCol.module T).d y.1) j)) (h.1 j) =
              ∑ j, (∑ i, Z.rmodule.smul (op (T.δ j i * TwistCol.ent T y.1 i)) (h.1 j)) +
                ∑ j, Z.rmodule.smul (op (TwistCol.sgn T j • S.d (TwistCol.ent T y.1 j))) (h.1 j) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by
              letI := Z.rmodule
              rw [TwistCol.ent_d, MulOpposite.op_add, Finset.op_sum]
              change (∑ i, op (T.δ j i * TwistCol.ent T y.1 i) + op (TwistCol.sgn T j • S.d (TwistCol.ent T y.1 j))) • h.1 j =
                (∑ i, op (T.δ j i * TwistCol.ent T y.1 i) • h.1 j) + op (TwistCol.sgn T j • S.d (TwistCol.ent T y.1 j)) • h.1 j
              rw [add_smul, Finset.sum_smul]
          rw [hdy_sum]; abel }⟩
  have hto_eq : ∀ {f₁ f₂ : TwistCol.module T ⟶ Z}, HomRel.CompClosure (homotopyRel S) f₁ f₂ →
      (toHomotopyCategory k0).map (toStrict f₁) = (toHomotopyCategory k0).map (toStrict f₂) := by
    intro f₁ f₂ h
    have hq : (toHomotopyCategory S).map f₁ = (toHomotopyCategory S).map f₂ := Quot.sound h
    obtain ⟨s⟩ := (toHomotopyCategory_map_eq_zero_iff (f₁ - f₂)).1 (by rw [Functor.map_sub, hq, sub_self])
    have hh : Homotopic f₁ f₂ := ⟨{
      toLinearMap := s.toLinearMap
      map_grading := s.map_grading
      homotopy_eq := fun y ↦ by
        have hsub : f₁.toFun y - f₂.toFun y = (f₁ - f₂).toFun y - (0 : TwistCol.module T ⟶ Z).toFun y := by
          rw [sub_eq_add_neg f₁ f₂, sub_eq_add_neg (f₁.toFun y) (f₂.toFun y),
            show (0 : TwistCol.module T ⟶ Z).toFun y = 0 from rfl, sub_zero]; rfl
        exact hsub.trans (s.homotopy_eq y) }⟩
    exact CategoryTheory.Quotient.sound (homotopyRel k0) (hto_hom hh)
  have hof_eq : ∀ {g₁ g₂ : regularModule k0 ⟶ Row}, HomRel.CompClosure (homotopyRel k0) g₁ g₂ →
      (toHomotopyCategory S).map (ofStrict g₁) = (toHomotopyCategory S).map (ofStrict g₂) := by
    intro g₁ g₂ h
    have hq : (toHomotopyCategory k0).map g₁ = (toHomotopyCategory k0).map g₂ := Quot.sound h
    obtain ⟨s⟩ := (toHomotopyCategory_map_eq_zero_iff (g₁ - g₂)).1 (by rw [Functor.map_sub, hq, sub_self])
    have hh : Homotopic g₁ g₂ := ⟨{
      toLinearMap := s.toLinearMap
      map_grading := s.map_grading
      homotopy_eq := fun a ↦ by
        have hsub : g₁.toFun a - g₂.toFun a = (g₁ - g₂).toFun a - (0 : regularModule k0 ⟶ Row).toFun a := by
          rw [sub_eq_add_neg g₁ g₂, sub_eq_add_neg (g₁.toFun a) (g₂.toFun a),
            show (0 : regularModule k0 ⟶ Row).toFun a = 0 from rfl, sub_zero]; rfl
        exact hsub.trans (s.homotopy_eq a) }⟩
    exact CategoryTheory.Quotient.sound (homotopyRel S) (hof_hom hh)
  exact
    { toFun := Quot.lift (fun f ↦ (toHomotopyCategory k0).map (toStrict f)) (fun _ _ h ↦ hto_eq h)
      invFun := Quot.lift (fun g ↦ (toHomotopyCategory S).map (ofStrict g)) (fun _ _ h ↦ hof_eq h)
      left_inv := Quot.ind fun (f : TwistCol.module T ⟶ Z) ↦ congrArg (toHomotopyCategory S).map
        (DifferentialGradedModule.Hom.ext (LinearMap.ext fun y ↦ by
          change ∑ i, Z.rmodule.smul (op (TwistCol.ent T y i)) ((Row.rmodule.smul (1 : k0.Aᵐᵒᵖ) (toRow f)).1 i) = f.toFun y
          rw [show Row.rmodule.smul (1 : k0.Aᵐᵒᵖ) (toRow f) = toRow f from Row.rmodule.one_smul _]
          conv_rhs => rw [← (TwistCol.basis T).expand y, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (f.map_smul _ _).symm))
      right_inv := Quot.ind fun (g : regularModule k0 ⟶ Row) ↦ congrArg (toHomotopyCategory k0).map
        (DifferentialGradedModule.Hom.ext (LinearMap.ext fun a ↦ by
          letI := Row.rmodule
          change op a • toRow (ofStrict g) = g.toFun a
          have h1 : toRow (ofStrict g) = g.toFun 1 := Subtype.ext (funext fun i ↦ by
            change ∑ j, Z.rmodule.smul (op (TwistCol.ent T (TwistCol.gen T i) j)) ((g.toFun 1).1 j) = (g.toFun 1).1 i
            rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [TwistCol.ent_gen, Pi.single_eq_of_ne hj, MulOpposite.op_zero]; exact Z.rmodule.zero_smul _) (by simp),
              TwistCol.ent_gen, Pi.single_eq_same]
            exact (g.toFun 1).2 i)
          rw [h1, ← g.map_smul]; exact congrArg g.toFun (one_mul a))) }

/-- If `Φ : X ⟶ Y` induces a bijection on `Hom_{K(k0)}(regK k0, shift - p)` for all `p : ℤ`
(after restricting to `degreeZero R R`), then `(toD' A).map Φ` is an isomorphism. -/
private lemma isIso_toD_of_bijective_hom_regK {A : DifferentialGradedAlgebra.{0, 0} R}
    {X Y : DifferentialGradedModule.{0, 0, 0} A} (Φ : X ⟶ Y)
    (hbij : ∀ p : ℤ, Function.Bijective
      (fun g : regK (degreeZero R R) ⟶
          (toHomotopyCategory (degreeZero R R)).obj (shift (restrictScalars A.baseHom X) p) ↦
        g ≫ (toHomotopyCategory (degreeZero R R)).map
          (shiftMap ((restrictScalarsFunctor A.baseHom).map Φ) p))) :
    IsIso ((toD' A).map Φ) := by
  let k0 := degreeZero R R
  let X₀ := restrictScalars A.baseHom X
  let Y₀ := restrictScalars A.baseHom Y
  let Φ₀ : X₀ ⟶ Y₀ := (restrictScalarsFunctor A.baseHom).map Φ
  have hbij' : ∀ p : ℤ, Function.Bijective
      (fun g : regK k0 ⟶ ((toHomotopyCategory k0).obj X₀)⟦p⟧ ↦
        g ≫ ((toHomotopyCategory k0).map Φ₀)⟦p⟧') := by
    intro p
    let eX : (toHomotopyCategory k0).obj (shift X₀ p) ≅ ((toHomotopyCategory k0).obj X₀)⟦p⟧ :=
      ((toHomotopyCategory k0).commShiftIso p).app X₀
    let eY : (toHomotopyCategory k0).obj (shift Y₀ p) ≅ ((toHomotopyCategory k0).obj Y₀)⟦p⟧ :=
      ((toHomotopyCategory k0).commShiftIso p).app Y₀
    have hnat : (toHomotopyCategory k0).map (shiftMap Φ₀ p) ≫ eY.hom =
        eX.hom ≫ ((toHomotopyCategory k0).map Φ₀)⟦p⟧' :=
      ((toHomotopyCategory k0).commShiftIso p).hom.naturality Φ₀
    have hmap : ((toHomotopyCategory k0).map Φ₀)⟦p⟧' =
        eX.inv ≫ (toHomotopyCategory k0).map (shiftMap Φ₀ p) ≫ eY.hom := by
      rw [hnat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have h1 := ((Iso.refl (regK k0)).homCongr eX.symm).bijective
    have h2 := hbij p
    have h3 := ((Iso.refl (regK k0)).homCongr eY).bijective
    have hc := h3.comp (h2.comp h1)
    have hfeq : (fun g : regK k0 ⟶ ((toHomotopyCategory k0).obj X₀)⟦p⟧ ↦
        g ≫ ((toHomotopyCategory k0).map Φ₀)⟦p⟧') =
        ((Iso.refl (regK k0)).homCongr eY) ∘
          (fun g ↦ g ≫ (toHomotopyCategory k0).map (shiftMap Φ₀ p)) ∘
          ((Iso.refl (regK k0)).homCongr eX.symm) := by
      funext g
      simp only [Function.comp_apply, Iso.homCongr_apply, Iso.refl_inv, Iso.symm_hom,
        Category.id_comp, hmap, Category.assoc]
    rwa [hfeq]
  have hcone_zero : ∀ (p : ℤ) (h : regK k0 ⟶ (toHomotopyCategory k0).obj (shift (coneModule Φ₀) p)),
      h = 0 := by
    intro p h
    let Tr := mappingConeTriangle Φ₀
    have hTr : Tr ∈ distTriang (HomotopyCategory k0) := mappingConeTriangle_mem_distTriang Φ₀
    let eC := ((toHomotopyCategory k0).commShiftIso p).app (coneModule Φ₀)
    let h' : regK k0 ⟶ Tr.obj₃⟦p⟧ := h ≫ eC.hom
    have hm3 : h' ≫ Tr.mor₃⟦p⟧' = 0 := by
      have h31 : Tr.mor₃ ≫ Tr.mor₁⟦(1 : ℤ)⟧' = 0 := Pretriangulated.comp_distTriang_mor_zero₃₁ Tr hTr
      have h0 : (h' ≫ Tr.mor₃⟦p⟧') ≫ (Tr.mor₁⟦(1 : ℤ)⟧')⟦p⟧' = 0 := by
        rw [Category.assoc, ← CategoryTheory.Functor.map_comp, h31, CategoryTheory.Functor.map_zero, Limits.comp_zero]
      let eX := (CategoryTheory.shiftFunctorAdd (HomotopyCategory k0) 1 p).app Tr.obj₁
      let eY := (CategoryTheory.shiftFunctorAdd (HomotopyCategory k0) 1 p).app Tr.obj₂
      have hnat : (Tr.mor₁⟦(1 : ℤ)⟧')⟦p⟧' ≫ eY.inv = eX.inv ≫ Tr.mor₁⟦1 + p⟧' :=
        (CategoryTheory.shiftFunctorAdd (HomotopyCategory k0) 1 p).inv.naturality Tr.mor₁
      have h0' : (h' ≫ Tr.mor₃⟦p⟧' ≫ eX.inv) ≫ Tr.mor₁⟦1 + p⟧' = 0 := by
        rw [Category.assoc, Category.assoc, Category.assoc, ← hnat]
        have : h' ≫ Tr.mor₃⟦p⟧' ≫ (Tr.mor₁⟦(1 : ℤ)⟧')⟦p⟧' ≫ eY.inv = 0 := by
          rw [← Category.assoc, ← Category.assoc, h0, Limits.zero_comp]
        simpa only [Category.assoc, h'] using this
      have hinj := (hbij' (1 + p)).1 (h0'.trans (Limits.zero_comp).symm)
      exact (cancel_mono eX.inv).1 (by simpa [Category.assoc] using hinj)
    have hTrp : (CategoryTheory.shiftFunctor (Pretriangulated.Triangle (HomotopyCategory k0)) p).obj Tr ∈
        distTriang (HomotopyCategory k0) :=
      Pretriangulated.Triangle.shift_distinguished Tr hTr p
    obtain ⟨g, hg⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _ (Pretriangulated.rot_of_distTriang _ hTrp) h' (by
      have hm3' : Tr⟦p⟧.rotate.mor₂ = (p.negOnePow : ℤ) • Tr.mor₃⟦p⟧' ≫
          (CategoryTheory.shiftFunctorComm (HomotopyCategory k0) 1 p).hom.app Tr.obj₁ := rfl
      rw [hm3', Preadditive.comp_zsmul, ← Category.assoc, hm3, Limits.zero_comp, smul_zero])
    have hg' : g ≫ ((p.negOnePow : ℤ) • Tr.mor₂⟦p⟧') = h' := hg.symm
    obtain ⟨g₀, hg₀⟩ := (hbij' p).2 g
    have hh' : h' = 0 := by
      have h12 : Tr.mor₁ ≫ Tr.mor₂ = 0 := Pretriangulated.comp_distTriang_mor_zero₁₂ Tr hTr
      rw [← hg', ← hg₀, Preadditive.comp_zsmul, Category.assoc,
        ← CategoryTheory.Functor.map_comp]
      rw [show g₀ ≫ ((toHomotopyCategory k0).map Φ₀ ≫ Tr.mor₂)⟦p⟧' = 0 from
        (congrArg (fun u ↦ g₀ ≫ u⟦p⟧') h12).trans (by rw [CategoryTheory.Functor.map_zero, Limits.comp_zero]),
        smul_zero]
    exact (cancel_mono eC.hom).1 (hh'.trans (Limits.zero_comp).symm)
  have hacyc : (coneModule Φ₀).toCochainComplex.Acyclic := by
    rw [IntegralARC.Lift.FiniteDirectedDGA.acyclic_iff_exists_d_eq]
    intro m x hx hdx
    have hx0 : x ∈ (shift (coneModule Φ₀) (m + 1)).grading 0 := by
      change x ∈ (coneModule Φ₀).grading (0 + (m + 1)); rwa [zero_add]
    have hdx0 : (shift (coneModule Φ₀) (m + 1)).d x = 0 := by
      change ((m + 1).negOnePow : ℤ) • (coneModule Φ₀).d x = 0; rw [hdx, smul_zero]
    let u := homFromRegular (A := k0) (Z := shift (coneModule Φ₀) (m + 1)) x hx0 hdx0
    obtain ⟨s0⟩ := (toHomotopyCategory_map_eq_zero_iff u).1 (hcone_zero (m + 1) _)
    let s1 : (coneModule Φ₀).M := s0.toLinearMap 1
    let sd1 : (coneModule Φ₀).M := s0.toLinearMap ((regularModule k0).d 1)
    refine ⟨((m + 1).negOnePow : ℤ) • s1,
      zsmul_mem (by
        have hm := s0.map_grading 0 1 (SetLike.one_mem_graded k0.grading)
        change s1 ∈ (coneModule Φ₀).grading (0 - 1 + (m + 1)) at hm
        rwa [show (0 : ℤ) - 1 + (m + 1) = m by ring] at hm) _, ?_⟩
    have hs := s0.homotopy_eq 1
    change u.toFun 1 - 0 = ((m + 1).negOnePow : ℤ) • (coneModule Φ₀).d s1 + sd1 at hs
    have hsd1 : sd1 = 0 := by
      dsimp only [sd1]; rw [show (regularModule k0).d 1 = k0.d 1 from rfl, k0.d_one, map_zero]
    rw [sub_zero, hsd1, add_zero] at hs
    rw [map_zsmul, ← hs]
    change (coneModule Φ₀).rmodule.smul (1 : k0.Aᵐᵒᵖ) x = x
    exact (coneModule Φ₀).rmodule.one_smul x
  change IsIso ((quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map Φ))
  rw [isIso_Q_map_iff_isZero_cone, isZero_dQ_iff]
  exact hacyc

/-- Strict isomorphism `twistRowMod T (TwistCol.module T) φ ≅
restrictScalars φ (regularModule (TwistEnd.dga T))`. -/
private def twistRowSelfIsoTwistEnd {S B : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data S ι) (φ : B.Hom (TwistEnd.dga T)) :
    twistRowMod T (TwistCol.module T) φ ≅ restrictScalars φ (regularModule (TwistEnd.dga T)) :=
  HomModuleData.compare (twistRowHomData T (TwistCol.module T) φ) (twistEndHomData T φ)

private lemma twistRowSelfIsoTwistEnd_val {S B : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data S ι) (φ : B.Hom (TwistEnd.dga T))
    (x : (twistRowMod T (TwistCol.module T) φ).M) (j i : ι) :
    TwistEnd.val T ((twistRowSelfIsoTwistEnd T φ).hom.toFun x) j i =
      TwistCol.ent T (x.1 i) j := by
  induction x using DirectSum.Decomposition.inductionOn (twistRowMod T (TwistCol.module T) φ).grading with
  | zero =>
    change TwistEnd.val T ((twistRowSelfIsoTwistEnd T φ).hom.toFun 0) j i = TwistCol.ent T ((0 : TwistRow.sub T _).1 i) j
    rw [map_zero]; rfl
  | add x₁ x₂ h₁ h₂ =>
    change TwistEnd.val T ((twistRowSelfIsoTwistEnd T φ).hom.toFun (x₁ + x₂)) j i =
      TwistCol.ent T (x₁.1 i + x₂.1 i) j
    rw [map_add, TwistCol.ent_add, Pi.add_apply]
    exact congrArg₂ (· + ·) h₁ h₂
  | @homogeneous p x =>
    have hc := congrArg (fun f ↦ TwistCol.ent T (f.val (TwistCol.gen T i)) j)
      (HomModuleData.compare_homogeneousEquiv (twistRowHomData T (TwistCol.module T) φ)
        (twistEndHomData T φ) p x)
    change TwistCol.ent T (TwistEnd.mulVec T ((twistRowSelfIsoTwistEnd T φ).hom.toFun x.1)
        (TwistCol.gen T i)) j =
      TwistCol.ent T (∑ l, (TwistCol.module T).rmodule.smul
        (op (TwistCol.ent T (TwistCol.gen T i) l)) (x.1.1 l)) j at hc
    rw [TwistEnd.mulVec_gen] at hc
    refine hc.trans ?_
    rw [Finset.sum_eq_single i (fun l _ hl ↦ by
          rw [TwistCol.ent_gen, Pi.single_eq_of_ne hl, MulOpposite.op_zero]
          exact (TwistCol.module T).rmodule.zero_smul _) (by simp),
      TwistCol.ent_gen, Pi.single_eq_same]
    exact congrArg (fun z ↦ TwistCol.ent T z j) (x.1.2 i)

/-- Shared implementation of `leftIdemCut` duality given `derivedTensorFunctor N ≅ rHomD M`. -/
private theorem p1Succ_leftIdemCut_twistCol_of_derivedTensor_iso
    (R : Type) [CommRing R]
    {β : Type} [Fintype β] [DecidableEq β]
    (predData : TwistCol.Data (p1LocV R true) β)
    (w : β → ℕ) (hw : ∀ j i, predData.δ j i ≠ 0 → w j < w i)
    (u : β → Fin 8)
    (hu : ∀ b, predData.f b = (p1LocVHom R true).toAlgebraHom (eP1 R (u b)))
    (σ : (p1LocU R true).Hom (TwistEnd.dga predData))
    (v : β → Fin 8)
    (hv : ∀ k j i, TwistEnd.val predData ((σ.comp (p1LocUHom R true)).toAlgebraHom (eP1 R k)) j i =
      if j = i ∧ v j = k then predData.f j else 0)
    (hEquiv1 : IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit)
    (hTN : derivedTensorFunctor (TwistEnd.bimodule predData σ) ≅ rHomD (p1SuccBim R true))
    (k : Fin 8) :
    let ek := (p1LocUHom R true).toAlgebraHom (eP1 R k)
    let hek0 : ek ∈ (p1LocU R true).grading 0 :=
      (p1LocUHom R true).map_grading 0 _ (eP1_mem R k)
    let heki : ek * ek = ek := by dsimp only [ek]; rw [← map_mul, eP1_idem]
    let hekd : (p1LocU R true).d ek = 0 :=
      ((p1LocUHom R true).map_d _).symm.trans
        (by rw [show (p1Alg R true).d _ = dP1 R _ from rfl, eP1_d, map_zero])
    ∃ (D : TwistCol.Data (oppAlgebra (p1LocV R true)) { b : β // v b = k })
      (wD : { b : β // v b = k } → ℕ),
      (∀ j i, D.δ j i ≠ 0 → wD j < wD i) ∧
      (∀ b, D.f b = (DifferentialGradedAlgebra.oppHom (p1LocVHom R true)).toAlgebraHom
        (rev (p1Alg R true) (eP1 R (u b.1)))) ∧
      Nonempty ((toDerivedCategory' (oppAlgebra (p1LocV R true))).obj (TwistCol.module D) ≅
        (toDerivedCategory' (oppAlgebra (p1LocV R true))).obj
          (leftIdemCut (p1SuccBim R true) ek hek0 heki hekd)) := by
  intro ek hek0 heki hekd
  let V := p1LocV R true
  let U := p1LocU R true
  let k0 := degreeZero R R
  let T := p1SuccDataU R true
  let ρ := p1SuccHom R true
  let M := p1SuccBim R true
  let N := TwistEnd.bimodule predData σ
  let E := TwistEnd.dga T
  have hδ_ne : ∀ j i, v j ≠ v i → predData.δ j i = 0 := fun j i hne ↦
    twistEnd_delta_eq_zero_of_ne_v_ds5 predData (σ.comp (p1LocUHom R true)) v hv hne
  let Qdata : TwistCol.Data V { b : β // v b = k } :=
    TwistCol.subData predData (fun b ↦ v b = k) (fun j i hj hi ↦ hδ_ne j i (fun h ↦ hi (h ▸ hj)))
  let wQ : { b : β // v b = k } → ℕ := fun b ↦ w b.1
  have hwQ : ∀ j i, Qdata.δ j i ≠ 0 → wQ j < wQ i := fun j i h ↦ hw j.1 i.1 h
  let Qmod := TwistCol.module Qdata
  have hQkP : kProj V Qmod := TwistCol.leftOrthogonal Qdata wQ hwQ
  let Te := idemLeftData ek hek0 heki hekd
  let Pk := TwistCol.module Te
  have hPkkP : kProj U Pk := TwistCol.leftOrthogonal Te (fun _ ↦ 0) (fun _ _ h ↦ (h rfl).elim)
  let eTen : tensorObj N Pk ≅ Qmod :=
    tensorObj_twistEnd_idemLeft_iso_subData predData σ v hδ_ne k ek (hv k) hek0 heki hekd
  let eD : (toD' V).obj Qmod ≅ (toD' V).obj (twistRowMod T Pk ρ) :=
    (toD' V).mapIso eTen.symm ≪≫
    (tensorDerivedIso N hPkkP).symm ≪≫
    hTN.app ((toD' U).obj Pk) ≪≫
    (twistRowDerivedIso T Pk SuccIdx.wt (p1SuccDataU_wt R true) ρ).symm
  obtain ⟨qh, hqh⟩ := (bijective_q_map_of_leftOrthogonal hQkP
    ((toHomotopyCategory V).obj (twistRowMod T Pk ρ))).2 eD.hom
  obtain ⟨q, rfl⟩ := (toHomotopyCategory V).map_surjective qh
  have hq_iso : IsIso ((toD' V).map q) := by
    have : (toD' V).map q = eD.hom := hqh
    rw [this]; exact eD.isIso_hom
  let qent (b : { b : β // v b = k }) (i : SuccIdx) : U.A :=
    TwistCol.ent Te ((q.toFun (TwistCol.gen Qdata b)).1 i) ()
  have hqent_cut : ∀ b i, qent b i * T.f i = qent b i := fun b i ↦ by
    have h := (q.toFun (TwistCol.gen Qdata b)).2 i
    exact (TwistCol.ent_smul Te (T.f i) ((q.toFun (TwistCol.gen Qdata b)).1 i) ()).symm.trans
      (congrArg (fun z ↦ TwistCol.ent Te z ()) h)
  have hqent_left : ∀ b i, ek * qent b i = qent b i := fun b i ↦
    TwistCol.f_ent Te _ ()
  have hqent_mem : ∀ b i, qent b i ∈ U.grading (Qdata.deg b + T.deg i) := fun b i ↦ by
    have h := q.map_grading (Qdata.deg b) _ ((TwistCol.basis Qdata).gen_mem b) i ()
    rwa [show Te.deg () = 0 from rfl, sub_zero] at h
  let L := leftIdemCut M ek hek0 heki hekd
  let RMod := twistRowOpp Qdata ρ
  let mkMat (m : L.M) (b : { b : β // v b = k }) : E.A :=
    ⟨fun j i ↦ TwistCol.ent T m.1 j * qent b i, fun j i ↦
      ⟨by rw [← mul_assoc, TwistCol.f_ent T m.1 j],
       by rw [mul_assoc, hqent_cut b i]⟩⟩
  let Φ : L ⟶ RMod :=
    { toFun :=
        { toFun := fun m ↦
            (⟨fun b ↦ mkMat m b, fun b ↦ TwistEnd.ext T fun j i ↦ by
              change ∑ l, (TwistCol.ent T m.1 j * qent b l) *
                TwistEnd.val T (ρ.toAlgebraHom (Qdata.f b)) l i = TwistCol.ent T m.1 j * qent b i
              simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
              have hqfb := congrArg (fun r : TwistRow.sub T Pk ↦ TwistCol.ent Te (r.1 i) ())
                ((q.map_smul (TwistCol.gen Qdata b) (Qdata.f b)).symm.trans
                  (congrArg q.toFun ((TwistCol.basis Qdata).gen_f b)))
              change TwistCol.ent Te (∑ l, Pk.rmodule.smul
                (op (TwistEnd.val T (ρ.toAlgebraHom (Qdata.f b)) l i))
                ((q.toFun (TwistCol.gen Qdata b)).1 l)) () = qent b i at hqfb
              rwa [TwistCol.ent_sum, Finset.sum_apply] at hqfb⟩ : TwistRow.sub Qdata (restrictScalars ρ (regularModule E)))
          map_add' := fun m₁ m₂ ↦ Subtype.ext (funext fun b ↦ TwistEnd.ext T fun j i ↦ by
            change (TwistCol.ent T m₁.1 j + TwistCol.ent T m₂.1 j) * qent b i = _
            exact add_mul _ _ _)
          map_smul' := fun c m ↦ Subtype.ext (funext fun b ↦ TwistEnd.ext T fun j i ↦ by
            change (c • TwistCol.ent T m.1 j) * qent b i = _
            exact smul_mul_assoc _ _ _) }
      map_grading := fun p m hm b j i ↦ by
        have hm' := SetLike.mul_mem_graded (hm j) (hqent_mem b i)
        change TwistCol.ent T m.1 j * qent b i ∈ U.grading (p + Qdata.deg b + T.deg i - T.deg j)
        have hd : p - T.deg j + (Qdata.deg b + T.deg i) = p + Qdata.deg b + T.deg i - T.deg j := by ring
        exact hd ▸ hm'
      map_smul := fun m a ↦ by
        induction m using DirectSum.Decomposition.inductionOn L.grading with
        | zero =>
          let zR : TwistRow.sub Qdata (restrictScalars ρ (regularModule E)) :=
            ⟨fun b' ↦ mkMat 0 b', fun b' ↦ TwistEnd.ext T fun j' i' ↦ by
              change ∑ l, (TwistCol.ent T (0 : L.M).1 j' * qent b' l) * _ = TwistCol.ent T (0 : L.M).1 j' * qent b' i'
              simp only [Submodule.coe_zero, show TwistCol.ent T 0 j' = 0 from rfl, zero_mul, Finset.sum_const_zero]⟩
          have hzR : zR = 0 := Subtype.ext (funext fun b' ↦ TwistEnd.ext T fun j' i' ↦ by
            change TwistCol.ent T (0 : L.M).1 j' * qent b' i' = 0
            simp only [Submodule.coe_zero, show TwistCol.ent T 0 j' = 0 from rfl, zero_mul])
          refine Subtype.ext (funext fun b ↦ TwistEnd.ext T fun j i ↦ ?_)
          change TwistCol.ent T (L.rmodule.smul (op a) 0).1 j * qent b i =
            TwistEnd.val T ((RMod.rmodule.smul (op a) zR).1 b) j i
          rw [show L.rmodule.smul (op a) 0 = 0 from L.rmodule.smul_zero _, hzR,
            show RMod.rmodule.smul (op a) (0 : RMod.M) = 0 from RMod.rmodule.smul_zero _]
          exact zero_mul _
        | add m₁ m₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
        | @homogeneous p m =>
          obtain ⟨s, rfl⟩ := (rev V).surjective a
          induction s using DirectSum.Decomposition.inductionOn V.grading with
          | zero =>
            refine Subtype.ext (funext fun b ↦ TwistEnd.ext T fun j i ↦ ?_)
            change TwistCol.ent T (L.rmodule.smul (op (rev V 0)) m.1).1 j * qent b i =
              TwistEnd.val T ((RMod.rmodule.smul (op (rev V 0)) _).1 b) j i
            rw [map_zero, MulOpposite.op_zero,
              show L.rmodule.smul (0 : (oppAlgebra V).Aᵐᵒᵖ) m.1 = 0 from L.rmodule.zero_smul _,
              show RMod.rmodule.smul (0 : (oppAlgebra V).Aᵐᵒᵖ) _ = 0 from RMod.rmodule.zero_smul _]
            exact zero_mul _
          | add s₁ s₂ h₁ h₂ => simp only [map_add, MulOpposite.op_add, add_smul, map_add, h₁, h₂]
          | @homogeneous n s =>
            have hlact : (L.rmodule.smul (op (rev V s.1)) m.1).1 =
                ((n * p).negOnePow : ℤ) • TwistEnd.mulVec T (ρ.toAlgebraHom s.1) m.1.1 := by
              change tensorActionApply V U M
                (GradedTensorProduct.includeLeft (oppAlgebra V).grading U.grading (rev V s.1)) m.1.1 = _
              rw [tensorActionApply_includeLeft V U M ⟨rev V s.1, (rev_mem V n s.1).mpr s.2⟩
                ⟨m.1.1, m.2⟩]
              simp only [rev, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, Units.smul_def]
              congr 1
              rw [leftActionTotal_apply V U M.rightModule M.leftAction.val n s,
                totalizeCochain_apply_of_eq U M.rightModule n p (p + n) rfl _ ⟨m.1.1, m.2⟩]
              dsimp only [M, p1SuccBim, TwistEnd.bimodule, Submodule.coe_subtype]
              erw [bimoduleOfAction_action]; rfl
            refine Subtype.ext (funext fun b ↦ TwistEnd.ext T fun j i ↦ ?_)
            let EV := restrictScalars ρ (regularModule E)
            let toE : EV.M → E.A := id
            have hrhs : ∀ (r : RMod.M), (∀ b', toE (r.1 b') = mkMat m.1 b') →
                TwistEnd.val T (toE ((RMod.rmodule.smul (op (rev V s.1)) r).1 b)) j i =
                ((n * p).negOnePow : ℤ) • ∑ l, TwistEnd.val T (ρ.toAlgebraHom s.1) j l *
                  (TwistCol.ent T m.1.1 l * qent b i) := fun r hr ↦ by
              have hmem : r ∈ RMod.grading p := fun b' j' i' ↦ by
                change TwistEnd.val T (toE (r.1 b')) j' i' ∈ U.grading (p + Qdata.deg b' + T.deg i' - T.deg j')
                rw [hr b']
                have hm' := SetLike.mul_mem_graded (m.2 j') (hqent_mem b' i')
                have hd : p - T.deg j' + (Qdata.deg b' + T.deg i') = p + Qdata.deg b' + T.deg i' - T.deg j' := by ring
                exact hd ▸ hm'
              have hsm := congrArg (fun M' : E.A ↦ TwistEnd.val T M' j i) (twistRowOpp_smul_homog Qdata ρ s.2 hmem b)
              refine hsm.trans ?_
              change ((n * p).negOnePow : ℤ) • TwistEnd.val T (ρ.toAlgebraHom s.1 * toE (r.1 b)) j i = _
              rw [hr b]; rfl
            change TwistCol.ent T (L.rmodule.smul (op (rev V s.1)) m.1).1 j * qent b i =
              TwistEnd.val T (toE ((RMod.rmodule.smul (op (rev V s.1)) _).1 b)) j i
            rw [hlact, hrhs _ (fun _ ↦ rfl), Finset.smul_sum]
            change (((n * p).negOnePow : ℤ) • ∑ l, TwistEnd.val T (ρ.toAlgebraHom s.1) j l * TwistCol.ent T m.1.1 l) * qent b i = _
            rw [smul_mul_assoc, Finset.sum_mul, Finset.smul_sum]
            exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_assoc]
      map_d := LinearMap.ext fun m ↦ by
        induction m using DirectSum.Decomposition.inductionOn L.grading with
        | zero =>
          let EV := restrictScalars ρ (regularModule E)
          let toE : EV.M → E.A := id
          let zR : TwistRow.sub Qdata EV :=
            ⟨fun b' ↦ mkMat 0 b', fun b' ↦ TwistEnd.ext T fun j' i' ↦ by
              change ∑ l, (TwistCol.ent T (0 : L.M).1 j' * qent b' l) * _ = TwistCol.ent T (0 : L.M).1 j' * qent b' i'
              simp only [Submodule.coe_zero, show TwistCol.ent T 0 j' = 0 from rfl, zero_mul, Finset.sum_const_zero]⟩
          have hzR : zR = 0 := Subtype.ext (funext fun b' ↦ TwistEnd.ext T fun j' i' ↦ by
            change TwistCol.ent T (0 : L.M).1 j' * qent b' i' = 0
            simp only [Submodule.coe_zero, show TwistCol.ent T 0 j' = 0 from rfl, zero_mul])
          refine Subtype.ext (funext fun b ↦ TwistEnd.ext T fun j i ↦ ?_)
          change TwistCol.ent T ((TwistCol.module T).d 0) j * qent b i =
            TwistEnd.val T (toE ((twistRowDLin Qdata EV zR).1 b)) j i
          rw [map_zero, hzR, map_zero]
          exact zero_mul _
        | add m₁ m₂ h₁ h₂ => simp only [map_add, LinearMap.comp_apply, h₁, h₂]
        | @homogeneous p m =>
          let EV := restrictScalars ρ (regularModule E)
          let toE : EV.M → E.A := id
          refine Subtype.ext (funext fun b ↦ TwistEnd.ext T fun j i ↦ ?_)
          suffices ∀ (r : TwistRow.sub Qdata EV), (∀ b', toE (r.1 b') = mkMat m.1 b') →
              TwistCol.ent T ((TwistCol.module T).d m.1.1) j * qent b i =
                TwistEnd.val T (toE ((twistRowDLin Qdata EV r).1 b)) j i from
            this _ (fun _ ↦ rfl)
          intro r hr
          have hmem : r ∈ TwistRow.gr Qdata EV p := fun b' j' i' ↦ by
            change TwistEnd.val T (toE (r.1 b')) j' i' ∈ U.grading (p + Qdata.deg b' + T.deg i' - T.deg j')
            rw [hr b']
            have hm' := SetLike.mul_mem_graded (m.2 j') (hqent_mem b' i')
            have hd : p - T.deg j' + (Qdata.deg b' + T.deg i') = p + Qdata.deg b' + T.deg i' - T.deg j' := by ring
            exact hd ▸ hm'
          rw [show toE ((twistRowDLin Qdata EV r).1 b) =
              E.d (toE (r.1 b)) - (p.negOnePow : ℤ) • ∑ a, toE (r.1 a) * ρ.toAlgebraHom (Qdata.δ a b) from
            twistRowDLin_of_mem Qdata EV hmem b]
          simp_rw [hr]
          have hvs : TwistEnd.val T (E.d (mkMat m.1 b) -
                (p.negOnePow : ℤ) • ∑ a, mkMat m.1 a * ρ.toAlgebraHom (Qdata.δ a b)) j i =
              TwistEnd.val T (TwistEnd.dLin T (mkMat m.1 b)) j i -
                (p.negOnePow : ℤ) • ∑ a, TwistEnd.val T (mkMat m.1 a * ρ.toAlgebraHom (Qdata.δ a b)) j i := by
            have hsum : ∀ s : Finset { b : β // v b = k },
                TwistEnd.val T (∑ a ∈ s, mkMat m.1 a * ρ.toAlgebraHom (Qdata.δ a b)) j i =
                  ∑ a ∈ s, TwistEnd.val T (mkMat m.1 a * ρ.toAlgebraHom (Qdata.δ a b)) j i :=
              fun s ↦ Finset.induction_on s rfl fun a s' ha ih ↦ by
                rw [Finset.sum_insert ha, Finset.sum_insert ha]
                exact congrArg (_ + ·) ih
            exact (show TwistEnd.val T (E.d (mkMat m.1 b) -
                (p.negOnePow : ℤ) • ∑ a, mkMat m.1 a * ρ.toAlgebraHom (Qdata.δ a b)) j i =
              TwistEnd.val T (TwistEnd.dLin T (mkMat m.1 b)) j i -
                (p.negOnePow : ℤ) • TwistEnd.val T (∑ a, mkMat m.1 a * ρ.toAlgebraHom (Qdata.δ a b)) j i from rfl).trans
              (congrArg (fun u ↦ _ - (p.negOnePow : ℤ) • u) (hsum Finset.univ))
          rw [hvs, TwistEnd.val_dLin_homog T (show mkMat m.1 b ∈ E.grading (p + Qdata.deg b) from by rw [← hr b]; exact hmem b),
            show TwistEnd.val T (mkMat m.1 b) j i = TwistCol.ent T m.1.1 j * qent b i from rfl,
            show (p1LocU R true).d (TwistCol.ent T m.1.1 j * qent b i) =
              U.d (TwistCol.ent T m.1.1 j) * qent b i +
                ((p - T.deg j).negOnePow : ℤ) • (TwistCol.ent T m.1.1 j * U.d (qent b i)) from
              DGA.leibniz_left U (show TwistCol.ent T m.1.1 j ∈ U.grading (p - T.deg j) from m.2 j) (qent b i),
            TwistCol.ent_d]
          have hdq : U.d (qent b i) - ((Qdata.deg b).negOnePow : ℤ) • ∑ l, qent b l * T.δ l i =
              ∑ a, ∑ l, qent a l * TwistEnd.val T (ρ.toAlgebraHom (Qdata.δ a b)) l i := by
            have h := congrArg (fun r : TwistRow.sub T Pk ↦ TwistCol.ent Te (r.1 i) ())
              (LinearMap.congr_fun q.map_d (TwistCol.gen Qdata b))
            have hrhs : TwistCol.ent Te ((twistRowDLin T Pk (q.toFun (TwistCol.gen Qdata b))).1 i) () =
                U.d (qent b i) - ((Qdata.deg b).negOnePow : ℤ) • ∑ l, qent b l * T.δ l i := by
              have hqm : q.toFun (TwistCol.gen Qdata b) ∈ TwistRow.gr T Pk (Qdata.deg b) :=
                q.map_grading (Qdata.deg b) (TwistCol.gen Qdata b) ((TwistCol.basis Qdata).gen_mem b)
              rw [twistRowDLin_of_mem T Pk hqm i]
              change TwistCol.ent Te (Pk.d _ - ((Qdata.deg b).negOnePow : ℤ) • ∑ l, Pk.rmodule.smul (op (T.δ l i)) _) () = _
              rw [show TwistCol.ent Te (Pk.d _ - ((Qdata.deg b).negOnePow : ℤ) • ∑ l, Pk.rmodule.smul (op (T.δ l i)) _) () =
                  TwistCol.ent Te (Pk.d ((q.toFun (TwistCol.gen Qdata b)).1 i)) () -
                    ((Qdata.deg b).negOnePow : ℤ) • TwistCol.ent Te (∑ l, Pk.rmodule.smul (op (T.δ l i)) ((q.toFun (TwistCol.gen Qdata b)).1 l)) () from rfl,
                TwistCol.ent_sum, Finset.sum_apply,
                show TwistCol.ent Te (Pk.d ((q.toFun (TwistCol.gen Qdata b)).1 i)) () = U.d (qent b i) from by
                  change ∑ _ : PUnit, (0 : U.A) * _ + ((0 : ℤ).negOnePow : ℤ) • U.d (qent b i) = _
                  rw [Finset.sum_eq_zero (fun _ _ ↦ zero_mul _), zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul]]
              rfl
            have hlhs : TwistCol.ent Te ((q.toFun (Qmod.d (TwistCol.gen Qdata b))).1 i) () =
                ∑ a, ∑ l, qent a l * TwistEnd.val T (ρ.toAlgebraHom (Qdata.δ a b)) l i := by
              rw [TwistCol.d_gen, map_sum]
              letI := Qmod.rmodule
              have hqsum : ∑ a, q.toFun (op (Qdata.δ a b) • TwistCol.gen Qdata a) =
                  ∑ a, (twistRowMod T Pk ρ).rmodule.smul (op (Qdata.δ a b)) (q.toFun (TwistCol.gen Qdata a)) :=
                Finset.sum_congr rfl fun a _ ↦ q.map_smul (TwistCol.gen Qdata a) (Qdata.δ a b)
              change TwistCol.ent Te ((∑ a, q.toFun (op (Qdata.δ a b) • TwistCol.gen Qdata a) : TwistRow.sub T Pk).1 i) () = _
              rw [hqsum]
              have hsum_val : ∀ s : Finset { b : β // v b = k },
                  TwistCol.ent Te ((∑ a ∈ s, (twistRowMod T Pk ρ).rmodule.smul (op (Qdata.δ a b))
                    (q.toFun (TwistCol.gen Qdata a)) : TwistRow.sub T Pk).1 i) () =
                  ∑ a ∈ s, ∑ l, qent a l * TwistEnd.val T (ρ.toAlgebraHom (Qdata.δ a b)) l i :=
                fun s ↦ Finset.induction_on s rfl fun a s' ha ih ↦ by
                  rw [Finset.sum_insert ha, Finset.sum_insert ha]
                  exact congrArg₂ (· + ·) (by
                    change TwistCol.ent Te (∑ l, Pk.rmodule.smul
                      (op (TwistEnd.val T (ρ.toAlgebraHom (Qdata.δ a b)) l i))
                      ((q.toFun (TwistCol.gen Qdata a)).1 l)) () =
                      ∑ l, qent a l * TwistEnd.val T (ρ.toAlgebraHom (Qdata.δ a b)) l i
                    rw [TwistCol.ent_sum, Finset.sum_apply]; rfl) ih
              exact hsum_val Finset.univ
            exact hrhs.symm.trans (h.symm.trans hlhs)
          have hsgn1 : TwistCol.sgn T j * ((p - T.deg j).negOnePow : ℤ) = (p.negOnePow : ℤ) := by
            simp only [TwistCol.sgn, ← Units.val_mul, ← Int.negOnePow_add]; congr 2; ring
          have hsgn2 : ((p + Qdata.deg b).negOnePow : ℤ) = (p.negOnePow : ℤ) * ((Qdata.deg b).negOnePow : ℤ) := by
            rw [Int.negOnePow_add, Units.val_mul]
          have hsub : (p.negOnePow : ℤ) • (TwistCol.ent T m.1.1 j * U.d (qent b i)) -
                ((p + Qdata.deg b).negOnePow : ℤ) • ∑ l, (TwistCol.ent T m.1.1 j * qent b l) * T.δ l i =
              (p.negOnePow : ℤ) • ∑ a, ∑ l, (TwistCol.ent T m.1.1 j * qent a l) *
                TwistEnd.val T (ρ.toAlgebraHom (Qdata.δ a b)) l i := by
            simp_rw [mul_assoc, ← Finset.mul_sum]
            rw [hsgn2, mul_zsmul, ← smul_sub, ← mul_smul_comm, ← mul_sub, hdq, Finset.mul_sum]
          rw [add_mul]
          change (∑ c, T.δ j c * TwistCol.ent T m.1.1 c) * qent b i +
              (TwistCol.sgn T j • U.d (TwistCol.ent T m.1.1 j)) * qent b i =
            (∑ c, T.δ j c * (TwistCol.ent T m.1.1 c * qent b i)) +
              TwistCol.sgn T j • (U.d (TwistCol.ent T m.1.1 j) * qent b i +
                ((p - T.deg j).negOnePow : ℤ) • (TwistCol.ent T m.1.1 j * U.d (qent b i))) -
              ((p + Qdata.deg b).negOnePow : ℤ) • ∑ l, (TwistCol.ent T m.1.1 j * qent b l) * T.δ l i -
              (p.negOnePow : ℤ) • ∑ a, ∑ l, (TwistCol.ent T m.1.1 j * qent a l) *
                TwistEnd.val T (ρ.toAlgebraHom (Qdata.δ a b)) l i
          rw [smul_add, smul_smul, hsgn1, Finset.sum_mul, smul_mul_assoc]
          have hrearr : ∀ (A B C D : U.A), A + (B + C) - D = A + B + (C - D) := fun _ _ _ _ ↦ by abel
          rw [hrearr, hsub, add_sub_cancel_right]
          simp_rw [mul_assoc] }
  -- Prove `Φ` is a quasi-isomorphism via `isIso_toD_of_bijective_hom_regK`
  have hΦ_iso : IsIso ((toD' (oppAlgebra V)).map Φ) := by
    refine isIso_toD_of_bijective_hom_regK Φ fun p ↦ ?_
    let X₀ := restrictScalars (oppAlgebra V).baseHom L
    let Y₀ := restrictScalars (oppAlgebra V).baseHom RMod
    let toM : (shift M.rightModule p).M → M.rightModule.M := id
    have hL_base_smul : ∀ (m : M.rightModule.M) (hm : M.rightModule.rmodule.smul (op ek) m = m) (r : k0.A),
        (L.rmodule.smul (op ((oppAlgebra V).baseHom.toAlgebraHom r)) ⟨m, hm⟩).1 =
          ∑ j : PUnit, M.rightModule.rmodule.smul (op (TwistEnd.val Te ((TwistEnd.dga Te).baseHom.toAlgebraHom r) j ())) m := by
      intro m hm r
      rw [Fintype.sum_unique, show (default : PUnit) = () from rfl]
      have hrV : (oppAlgebra V).baseHom.toAlgebraHom r = (r : R) • (1 : (oppAlgebra V).A) :=
        Algebra.algebraMap_eq_smul_one r
      have hrT : (TwistEnd.dga Te).baseHom.toAlgebraHom r = (r : R) • (1 : TwistEnd.Mat Te) :=
        Algebra.algebraMap_eq_smul_one r
      rw [hrV, hrT, MulOpposite.op_smul, MulOpposite.op_one,
        show L.rmodule.smul ((r : R) • (1 : (oppAlgebra V).Aᵐᵒᵖ)) ⟨m, hm⟩ = (r : R) • L.rmodule.smul 1 ⟨m, hm⟩ from L.isScalarTower.smul_assoc _ _ _,
        show L.rmodule.smul (1 : (oppAlgebra V).Aᵐᵒᵖ) ⟨m, hm⟩ = ⟨m, hm⟩ from L.rmodule.one_smul _]
      change (r : R) • m = M.rightModule.rmodule.smul (op ((r : R) • ek)) m
      rw [MulOpposite.op_smul,
        show M.rightModule.rmodule.smul ((r : R) • op ek) m = (r : R) • M.rightModule.rmodule.smul (op ek) m from M.rightModule.isScalarTower.smul_assoc _ _ _,
        hm]
    let eL_row : shift X₀ p ≅ twistRowMod Te (shift M.rightModule p) (TwistEnd.dga Te).baseHom :=
      { hom :=
          { toFun :=
              { toFun := fun m ↦ ⟨fun _ ↦ m.1, fun _ ↦ m.2⟩
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
            map_smul := fun m r ↦ Subtype.ext (funext fun () ↦ hL_base_smul m.1 m.2 r)
            map_grading := fun q m hm () ↦ by
              change m.1 ∈ M.rightModule.grading (q + 0 + p); rwa [add_zero]
            map_d := LinearMap.ext fun m ↦ by
              induction m using DirectSum.Decomposition.inductionOn (shift X₀ p).grading with
              | zero =>
                refine Subtype.ext (funext fun () ↦ ?_)
                change (p.negOnePow : ℤ) • M.rightModule.d 0 =
                  toM ((twistRowDLin Te (shift M.rightModule p) ⟨fun _ ↦ 0, fun _ ↦ M.rightModule.rmodule.smul_zero _⟩).1 ())
                rw [show (⟨fun _ ↦ (0 : (shift M.rightModule p).M), fun _ ↦ M.rightModule.rmodule.smul_zero _⟩ : TwistRow.sub Te _) = 0 from rfl,
                  map_zero, map_zero, smul_zero]; rfl
              | add a b ha hb =>
                refine Subtype.ext (funext fun () ↦ ?_)
                have ha' := congrArg (fun z : TwistRow.sub Te _ ↦ toM (z.1 ())) ha
                have hb' := congrArg (fun z : TwistRow.sub Te _ ↦ toM (z.1 ())) hb
                change (p.negOnePow : ℤ) • M.rightModule.d (a.1 + b.1) = _
                rw [map_add, smul_add]
                exact (congrArg₂ (· + ·) ha' hb').trans (by
                  change toM ((twistRowDLin Te (shift M.rightModule p) _ + twistRowDLin Te (shift M.rightModule p) _).1 ()) = _
                  rw [← map_add]; rfl)
              | @homogeneous q m =>
                refine Subtype.ext (funext fun () ↦ ?_)
                change (p.negOnePow : ℤ) • M.rightModule.d m.1.1 =
                  toM ((twistRowDLin Te (shift M.rightModule p) ⟨fun _ ↦ m.1.1, fun _ ↦ m.1.2⟩).1 ())
                have hm' : (⟨fun _ ↦ m.1.1, fun _ ↦ m.1.2⟩ : TwistRow.sub Te (shift M.rightModule p)) ∈
                    TwistRow.gr Te (shift M.rightModule p) q := fun () ↦ by
                  have h := m.2; change m.1.1 ∈ M.rightModule.grading (q + 0 + p); rwa [add_zero]
                rw [twistRowDLin_of_mem Te (shift M.rightModule p) hm' ()]
                change (p.negOnePow : ℤ) • M.rightModule.d m.1.1 =
                  (p.negOnePow : ℤ) • M.rightModule.d m.1.1 - ((q.negOnePow : ℤ) •
                    ∑ _ : Unit, M.rightModule.rmodule.smul (op (0 : U.A)) m.1.1)
                rw [Finset.sum_eq_zero (fun _ _ ↦ by rw [MulOpposite.op_zero]; exact M.rightModule.rmodule.zero_smul _),
                  smul_zero, sub_zero] }
        inv :=
          { toFun :=
              { toFun := fun r ↦ ⟨toM (r.1 ()), r.2 ()⟩
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
            map_smul := fun r c ↦ Subtype.ext (hL_base_smul (toM (r.1 ())) (r.2 ()) c).symm
            map_grading := fun q r hr ↦ by have h := hr (); rwa [show Te.deg () = 0 from rfl, add_zero] at h
            map_d := LinearMap.ext fun r ↦ by
              induction r using DirectSum.Decomposition.inductionOn (twistRowMod Te (shift M.rightModule p) (TwistEnd.dga Te).baseHom).grading with
              | zero =>
                refine Subtype.ext ?_
                change toM ((twistRowDLin Te (shift M.rightModule p) 0).1 ()) = (p.negOnePow : ℤ) • M.rightModule.d 0
                rw [map_zero, map_zero, smul_zero]; rfl
              | add a b ha hb =>
                refine Subtype.ext ?_
                have ha' := congrArg (fun z : L.M ↦ z.1) ha
                have hb' := congrArg (fun z : L.M ↦ z.1) hb
                change toM ((twistRowDLin Te (shift M.rightModule p) (a + b)).1 ()) = (p.negOnePow : ℤ) • M.rightModule.d (toM (a.1 ()) + toM (b.1 ()))
                rw [map_add, map_add, smul_add]
                exact congrArg₂ (· + ·) ha' hb'
              | @homogeneous q r =>
                refine Subtype.ext ?_
                change toM ((twistRowDLin Te (shift M.rightModule p) r.1).1 ()) = (p.negOnePow : ℤ) • M.rightModule.d (toM (r.1.1 ()))
                rw [twistRowDLin_of_mem Te (shift M.rightModule p) r.2 ()]
                change (p.negOnePow : ℤ) • M.rightModule.d (toM (r.1.1 ())) - ((q.negOnePow : ℤ) •
                    ∑ _ : Unit, M.rightModule.rmodule.smul (op (0 : U.A)) (toM (r.1.1 ()))) = _
                rw [Finset.sum_eq_zero (fun _ _ ↦ by rw [MulOpposite.op_zero]; exact M.rightModule.rmodule.zero_smul _),
                  smul_zero, sub_zero] }
        hom_inv_id := rfl
        inv_hom_id := rfl }
    have hRMod_base_smul : ∀ (r : (twistRowMod Qdata (restrictScalars ρ (regularModule E)) (TwistEnd.dga Qdata).baseHom).M) (c : k0.A),
        (twistRowMod Qdata (restrictScalars ρ (regularModule E)) (TwistEnd.dga Qdata).baseHom).rmodule.smul (op c) r =
          RMod.rmodule.smul (op ((oppAlgebra V).baseHom.toAlgebraHom c)) r := by
      intro r c
      let B0 := twistRowMod Qdata (restrictScalars ρ (regularModule E)) (TwistEnd.dga Qdata).baseHom
      have hcV : (oppAlgebra V).baseHom.toAlgebraHom c = (c : R) • (1 : (oppAlgebra V).A) :=
        Algebra.algebraMap_eq_smul_one c
      have hcQ : c = (c : R) • (1 : k0.A) := Algebra.algebraMap_eq_smul_one c
      rw [hcV, MulOpposite.op_smul, MulOpposite.op_one,
        show RMod.rmodule.smul ((c : R) • (1 : (oppAlgebra V).Aᵐᵒᵖ)) r = (c : R) • RMod.rmodule.smul 1 r from RMod.isScalarTower.smul_assoc _ _ _,
        show RMod.rmodule.smul (1 : (oppAlgebra V).Aᵐᵒᵖ) r = r from RMod.rmodule.one_smul _]
      conv_lhs => rw [hcQ, MulOpposite.op_smul, MulOpposite.op_one]
      rw [show B0.rmodule.smul ((c : R) • (1 : k0.Aᵐᵒᵖ)) r = (c : R) • B0.rmodule.smul 1 r from B0.isScalarTower.smul_assoc _ _ _,
        show B0.rmodule.smul (1 : k0.Aᵐᵒᵖ) r = r from B0.rmodule.one_smul _]
    let eR_row : twistRowMod Qdata (shift (restrictScalars ρ (regularModule E)) p) (TwistEnd.dga Qdata).baseHom ≅
        shift Y₀ p :=
      twistRowShiftIso Qdata (restrictScalars ρ (regularModule E)) (TwistEnd.dga Qdata).baseHom p ≪≫
        { hom :=
            { toFun := LinearMap.id
              map_smul := fun r c ↦ hRMod_base_smul r c
              map_grading := fun _ _ h ↦ h
              map_d := rfl }
          inv :=
            { toFun := LinearMap.id
              map_smul := fun r c ↦ (hRMod_base_smul r c).symm
              map_grading := fun _ _ h ↦ h
              map_d := rfl }
          hom_inv_id := rfl
          inv_hom_id := rfl }
    let e1 : (regK k0 ⟶ (toHomotopyCategory k0).obj (shift X₀ p)) ≃
        ((toD' U).obj Pk ⟶ (toD' U).obj (shift M.rightModule p)) :=
      ((Iso.refl _).homCongr ((toHomotopyCategory k0).mapIso eL_row)).trans
        ((regHomEquivTwistCol Te (shift M.rightModule p)).symm.trans
          (Equiv.ofBijective ((quasiIsomorphisms' U).Q.map)
            (bijective_q_map_of_leftOrthogonal hPkkP _)))
    haveI : IsIso (adjD M).counit := hEquiv1.1
    haveI : IsIso (adjD M).unit := hEquiv1.2
    let eM : derivedCategory' V ≌ derivedCategory' U :=
      CategoryTheory.Equivalence.mk (derivedTensorFunctor M) (rHomD M)
        (asIso (adjD M).unit) (asIso (adjD M).counit)
    let eTP := twistRowDerivedIso T Pk SuccIdx.wt (p1SuccDataU_wt R true) ρ
    let eTM := twistRowDerivedIso T (shift M.rightModule p) SuccIdx.wt (p1SuccDataU_wt R true) ρ
    let eSelf : twistRowMod T (shift M.rightModule p) ρ ≅
        shift (restrictScalars ρ (regularModule E)) p :=
      twistRowShiftIso T M.rightModule ρ p ≪≫
        { hom := shiftMap (twistRowSelfIsoTwistEnd T ρ).hom p
          inv := shiftMap (twistRowSelfIsoTwistEnd T ρ).inv p
          hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦
            LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (twistRowSelfIsoTwistEnd T ρ).hom_inv_id) x)
          inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦
            LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (twistRowSelfIsoTwistEnd T ρ).inv_hom_id) x) }
    let e2 : ((toD' U).obj Pk ⟶ (toD' U).obj (shift M.rightModule p)) ≃
        ((toD' V).obj Qmod ⟶ (toD' V).obj (shift (restrictScalars ρ (regularModule E)) p)) :=
      (eM.fullyFaithfulInverse.homEquiv).trans
        ((eTP.symm.trans (asIso ((toD' V).map q)).symm).homCongr (eTM.symm.trans ((toD' V).mapIso eSelf)))
    let e3 : ((toD' V).obj Qmod ⟶ (toD' V).obj (shift (restrictScalars ρ (regularModule E)) p)) ≃
        (regK k0 ⟶ (toHomotopyCategory k0).obj (shift Y₀ p)) :=
      (Equiv.ofBijective ((quasiIsomorphisms' V).Q.map)
          (bijective_q_map_of_leftOrthogonal hQkP _)).symm.trans
        ((regHomEquivTwistCol Qdata (shift (restrictScalars ρ (regularModule E)) p)).trans
          ((Iso.refl _).homCongr ((toHomotopyCategory k0).mapIso eR_row)))
    have hcomp : (fun g : regK k0 ⟶ (toHomotopyCategory k0).obj (shift X₀ p) ↦
        g ≫ (toHomotopyCategory k0).map
          (shiftMap ((restrictScalarsFunctor (oppAlgebra V).baseHom).map Φ) p)) =
        e3 ∘ e2 ∘ e1 := by
      funext g
      obtain ⟨gs, rfl⟩ := (toHomotopyCategory k0).map_surjective g
      let m0 : L.M := gs.toFun 1
      let g1 : Pk ⟶ shift M.rightModule p :=
        (regHomEquivTwistCol_ofStrict Te (shift M.rightModule p) (gs ≫ eL_row.hom))
      let g2 : Qmod ⟶ shift (restrictScalars ρ (regularModule E)) p :=
        q ≫ twistRowMap T ρ g1 ≫ eSelf.hom
      have he1 : e1 ((toHomotopyCategory k0).map gs) = (toD' U).map g1 := by
        change (quasiIsomorphisms' U).Q.map ((regHomEquivTwistCol Te (shift M.rightModule p)).symm
          (𝟙 _ ≫ (toHomotopyCategory k0).map gs ≫ (toHomotopyCategory k0).map eL_row.hom)) = _
        rw [Category.id_comp, ← CategoryTheory.Functor.map_comp]
        exact rfl
      have he2 : e2 ((toD' U).map g1) = (toD' V).map g2 := by
        have hstep : e2 ((toD' U).map g1) =
            ((toD' V).map q) ≫ (eTP.hom ≫ (rHomD M).map ((toD' U).map g1)) ≫ eTM.inv ≫ (toD' V).map eSelf.hom := by
          have h1 : e2 ((toD' U).map g1) =
              (eTP.symm ≪≫ (asIso ((toD' V).map q)).symm).inv ≫
                (rHomD M).map ((toD' U).map g1) ≫ (eTM.symm ≪≫ (toD' V).mapIso eSelf).hom := by
            simp only [e2, Equiv.trans_apply, Iso.homCongr, Equiv.coe_fn_mk, Category.assoc]
            rfl
          rw [h1]
          simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, asIso_hom,
            Functor.mapIso_hom, Category.assoc]
        have hnat' : (toD' V).map (twistRowMap T ρ g1) ≫ eTM.hom =
            eTP.hom ≫ (rHomD M).map ((toD' U).map g1) :=
          twistRowDerivedIso_natural T SuccIdx.wt (p1SuccDataU_wt R true) ρ g1
        rw [hstep, ← hnat', Category.assoc, Iso.hom_inv_id_assoc]
        simp only [g2, CategoryTheory.Functor.map_comp, Category.assoc]
      have he3 : e3 ((toD' V).map g2) =
          (toHomotopyCategory k0).map (regHomEquivTwistCol_toStrict Qdata (shift (restrictScalars ρ (regularModule E)) p) g2 ≫ eR_row.hom) := by
        change 𝟙 _ ≫ (regHomEquivTwistCol Qdata (shift (restrictScalars ρ (regularModule E)) p))
          ((Equiv.ofBijective ((quasiIsomorphisms' V).Q.map)
            (bijective_q_map_of_leftOrthogonal hQkP _)).symm ((toD' V).map g2)) ≫
          (toHomotopyCategory k0).map eR_row.hom = _
        have hinv : (Equiv.ofBijective ((quasiIsomorphisms' V).Q.map)
            (bijective_q_map_of_leftOrthogonal hQkP _)).symm ((toD' V).map g2) =
            (toHomotopyCategory V).map g2 :=
          (Equiv.symm_apply_eq _).mpr rfl
        have hto : (regHomEquivTwistCol Qdata (shift (restrictScalars ρ (regularModule E)) p))
            ((toHomotopyCategory V).map g2) =
            (toHomotopyCategory k0).map (regHomEquivTwistCol_toStrict Qdata (shift (restrictScalars ρ (regularModule E)) p) g2) := rfl
        rw [Category.id_comp, hinv, hto]
        exact (CategoryTheory.Functor.map_comp (toHomotopyCategory k0) _ _).symm
      rw [Function.comp_apply, Function.comp_apply, he1, he2, he3, ← CategoryTheory.Functor.map_comp]
      congr 1
      refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun a ↦ ?_)
      have ha : ∀ (f : regularModule k0 ⟶ shift Y₀ p), f.toFun a = (shift Y₀ p).rmodule.smul (op a) (f.toFun 1) :=
        fun f ↦ by
          letI := (shift Y₀ p).rmodule
          have hf := f.map_smul (1 : k0.A) a
          change f.toFun (1 * a) = op a • f.toFun 1 at hf
          rwa [one_mul] at hf
      exact (ha (gs ≫ shiftMap ((restrictScalarsFunctor (oppAlgebra V).baseHom).map Φ) p)).trans
        ((congrArg ((shift Y₀ p).rmodule.smul (op a)) (Subtype.ext (funext fun b ↦ TwistEnd.ext T fun j i ↦ by
          let RowQ := twistRowMod Qdata (shift (restrictScalars ρ (regularModule E)) p) (TwistEnd.dga Qdata).baseHom
          have hone : (regHomEquivTwistCol_toStrict Qdata (shift (restrictScalars ρ (regularModule E)) p) g2).toFun 1 =
              ⟨fun b' ↦ g2.toFun (TwistCol.gen Qdata b'), fun b' ↦ by
                rw [← g2.map_smul]; exact congrArg g2.toFun ((TwistCol.basis Qdata).gen_f b')⟩ :=
            RowQ.rmodule.one_smul _
          change TwistCol.ent T m0.1 j * qent b i =
            TwistEnd.val T (id (α := E.A) (((regHomEquivTwistCol_toStrict Qdata (shift (restrictScalars ρ (regularModule E)) p) g2).toFun 1).1 b)) j i
          rw [hone]
          change TwistCol.ent T m0.1 j * qent b i =
            TwistEnd.val T ((twistRowSelfIsoTwistEnd T ρ).hom.toFun
              ((twistRowMap T ρ g1).toFun (q.toFun (TwistCol.gen Qdata b)))) j i
          rw [twistRowSelfIsoTwistEnd_val]
          change TwistCol.ent T m0.1 j * qent b i =
            TwistCol.ent T (toM (g1.toFun ((q.toFun (TwistCol.gen Qdata b)).1 i))) j
          rw [show toM (g1.toFun ((q.toFun (TwistCol.gen Qdata b)).1 i)) =
            ∑ _ : Unit, M.rightModule.rmodule.smul (op (qent b i)) m0.1 from rfl,
            Fintype.sum_unique]
          exact (TwistCol.ent_smul T (qent b i) m0.1 j).symm))).trans
          (ha (regHomEquivTwistCol_toStrict Qdata (shift (restrictScalars ρ (regularModule E)) p) g2 ≫ eR_row.hom)).symm)
    rw [hcomp]
    exact e3.bijective.comp (e2.bijective.comp e1.bijective)
  -- Assemble the final isomorphism in `derivedCategory' (oppAlgebra V)`
  have hρ_qi : QuasiIso ((forgetToCochainComplex V).map (dgaHomToModHom ρ)) := by
    have hu : IsIso ((adjD (TwistEnd.bimodule T ρ)).unit.app ((quasiIsomorphisms' V).Q.obj (regK V))) := by
      haveI : IsIso (adjD M).unit := hEquiv1.2
      exact NatIso.isIso_app_of_isIso (adjD M).unit _
    exact (twistEnd_unit_regular_iff_quasiIso T SuccIdx.wt (p1SuccDataU_wt R true) ρ).mp hu
  haveI : IsIso ((toD' V).map (dgaHomToModHom ρ)) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr hρ_qi
  haveI : IsIso ((toD' (oppAlgebra V)).map (twistRowOppMap Qdata ρ)) :=
    twistRowOppMap_isIso Qdata wQ hwQ ρ inferInstance
  let D := TwistCol.dualData Qdata
  let wMax := Finset.univ.sup w
  let wD : { b : β // v b = k } → ℕ := fun b ↦ wMax - w b.1
  refine ⟨D, wD, ?_, ?_, ⟨?_⟩⟩
  · intro j i hne
    have hq : Qdata.δ i j ≠ 0 := by
      intro h0
      apply hne
      change -(((Qdata.deg j * (1 + Qdata.deg i)).negOnePow : ℤ) • rev V (Qdata.δ i j)) = 0
      rw [h0, map_zero, smul_zero, neg_zero]
    have hlt : w i.1 < w j.1 := hw i.1 j.1 hq
    have hle : w j.1 ≤ wMax := Finset.le_sup (Finset.mem_univ j.1)
    dsimp only [wD]; omega
  · intro b
    change rev V (predData.f b.1) = _
    rw [hu b.1, DifferentialGradedAlgebra.oppHom_apply]
    change rev V ((p1LocVHom R true).toAlgebraHom (eP1 R (u b.1))) =
      rev V ((p1LocVHom R true).toAlgebraHom ((rev (p1Alg R true)).symm (rev (p1Alg R true) (eP1 R (u b.1)))))
    rw [LinearEquiv.symm_apply_apply]
  · exact ((toD' (oppAlgebra V)).mapIso (twistRowOppIdIsoDual Qdata).symm) ≪≫
      asIso ((toD' (oppAlgebra V)).map (twistRowOppMap Qdata ρ)) ≪≫
      (asIso ((toD' (oppAlgebra V)).map Φ)).symm

/-- Given a finite strictly weighted inverse twisted complex `predData : TwistCol.Data (p1LocV R true) β`
with vertex-preserving left `p1LocU R true`-action `σ`, identifies `leftIdemCut (p1SuccBim R true)
(p1LocUHom R true (eP1 R k))` in `derivedCategory' (oppAlgebra (p1LocV R true))` with the finite
strictly weighted dual twisted complex on `{ b : β // v b = k }`. -/
theorem p1Succ_leftIdemCut_twistCol_of_inverse
    (R : Type) [CommRing R]
    {β : Type} [Fintype β] [DecidableEq β]
    (predData : TwistCol.Data (p1LocV R true) β)
    (w : β → ℕ) (hw : ∀ j i, predData.δ j i ≠ 0 → w j < w i)
    (u : β → Fin 8)
    (hu : ∀ b, predData.f b = (p1LocVHom R true).toAlgebraHom (eP1 R (u b)))
    (σ : (p1LocU R true).Hom (TwistEnd.dga predData))
    (v : β → Fin 8)
    (hv : ∀ k j i, TwistEnd.val predData ((σ.comp (p1LocUHom R true)).toAlgebraHom (eP1 R k)) j i =
      if j = i ∧ v j = k then predData.f j else 0)
    (hEquiv1 : IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit)
    (hinv : Nonempty (rHomD (p1SuccBim R true) ⋙ rHomD (TwistEnd.bimodule predData σ) ≅
      𝟭 (derivedCategory' (p1LocU R true))))
    (k : Fin 8) :
    let ek := (p1LocUHom R true).toAlgebraHom (eP1 R k)
    let hek0 : ek ∈ (p1LocU R true).grading 0 :=
      (p1LocUHom R true).map_grading 0 _ (eP1_mem R k)
    let heki : ek * ek = ek := by dsimp only [ek]; rw [← map_mul, eP1_idem]
    let hekd : (p1LocU R true).d ek = 0 :=
      ((p1LocUHom R true).map_d _).symm.trans
        (by rw [show (p1Alg R true).d _ = dP1 R _ from rfl, eP1_d, map_zero])
    ∃ (D : TwistCol.Data (oppAlgebra (p1LocV R true)) { b : β // v b = k })
      (wD : { b : β // v b = k } → ℕ),
      (∀ j i, D.δ j i ≠ 0 → wD j < wD i) ∧
      (∀ b, D.f b = (DifferentialGradedAlgebra.oppHom (p1LocVHom R true)).toAlgebraHom
        (rev (p1Alg R true) (eP1 R (u b.1)))) ∧
      Nonempty ((toDerivedCategory' (oppAlgebra (p1LocV R true))).obj (TwistCol.module D) ≅
        (toDerivedCategory' (oppAlgebra (p1LocV R true))).obj
          (leftIdemCut (p1SuccBim R true) ek hek0 heki hekd)) := by
  obtain ⟨einv⟩ := hinv
  exact p1Succ_leftIdemCut_twistCol_of_derivedTensor_iso R predData w hw u hu σ v hv hEquiv1
    (derivedTensor_iso_rHom_of_inv (p1SuccBim R true) (TwistEnd.bimodule predData σ) hEquiv1 einv) k

/-- Variant of `p1Succ_leftIdemCut_twistCol_of_inverse` taking a derived-tensor inverse
`derivedTensorFunctor (p1SuccBim R true) ⋙ derivedTensorFunctor (TwistEnd.bimodule predData σ) ≅ 𝟭`. -/
theorem p1Succ_leftIdemCut_twistCol_of_lTensor_inverse
    (R : Type) [CommRing R]
    {β : Type} [Fintype β] [DecidableEq β]
    (predData : TwistCol.Data (p1LocV R true) β)
    (w : β → ℕ) (hw : ∀ j i, predData.δ j i ≠ 0 → w j < w i)
    (u : β → Fin 8)
    (hu : ∀ b, predData.f b = (p1LocVHom R true).toAlgebraHom (eP1 R (u b)))
    (σ : (p1LocU R true).Hom (TwistEnd.dga predData))
    (v : β → Fin 8)
    (hv : ∀ k j i, TwistEnd.val predData ((σ.comp (p1LocUHom R true)).toAlgebraHom (eP1 R k)) j i =
      if j = i ∧ v j = k then predData.f j else 0)
    (hEquiv1 : IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit)
    (hinv : Nonempty (derivedTensorFunctor (p1SuccBim R true) ⋙
      derivedTensorFunctor (TwistEnd.bimodule predData σ) ≅
      𝟭 (derivedCategory' (p1LocV R true))))
    (k : Fin 8) :
    let ek := (p1LocUHom R true).toAlgebraHom (eP1 R k)
    let hek0 : ek ∈ (p1LocU R true).grading 0 :=
      (p1LocUHom R true).map_grading 0 _ (eP1_mem R k)
    let heki : ek * ek = ek := by dsimp only [ek]; rw [← map_mul, eP1_idem]
    let hekd : (p1LocU R true).d ek = 0 :=
      ((p1LocUHom R true).map_d _).symm.trans
        (by rw [show (p1Alg R true).d _ = dP1 R _ from rfl, eP1_d, map_zero])
    ∃ (D : TwistCol.Data (oppAlgebra (p1LocV R true)) { b : β // v b = k })
      (wD : { b : β // v b = k } → ℕ),
      (∀ j i, D.δ j i ≠ 0 → wD j < wD i) ∧
      (∀ b, D.f b = (DifferentialGradedAlgebra.oppHom (p1LocVHom R true)).toAlgebraHom
        (rev (p1Alg R true) (eP1 R (u b.1)))) ∧
      Nonempty ((toDerivedCategory' (oppAlgebra (p1LocV R true))).obj (TwistCol.module D) ≅
        (toDerivedCategory' (oppAlgebra (p1LocV R true))).obj
          (leftIdemCut (p1SuccBim R true) ek hek0 heki hekd)) := by
  obtain ⟨einv⟩ := hinv
  exact p1Succ_leftIdemCut_twistCol_of_derivedTensor_iso R predData w hw u hu σ v hv hEquiv1
    (derivedTensor_iso_rHom_of_lTensor_inv (p1SuccBim R true) (TwistEnd.bimodule predData σ) hEquiv1 einv) k

end LeftIdemCutDuality

end IntegralARC.ProjectiveLine
