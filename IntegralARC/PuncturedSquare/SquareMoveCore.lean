/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.PuncturedSquare.SquareMoveEssSurj
public import IntegralARC.PuncturedSquare.ShuffleCompact
public import IntegralARC.PuncturedSquare.SquareSucc
public import IntegralARC.ProjectiveLine.SuccPin
public import IntegralARC.ProjectiveLine.SuccH
public import IntegralARC.Kernel.ProjectiveComposition
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorBimoduleMap
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorRestrictLeft
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionComposite
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorPureSpan

/-! # Two-coordinate Morita-equivalence lift on the punctured square (Lemma 4.3)

Assembles the one-coordinate shuffle equivalence `shuffleSuccBim1_equiv` into the full
two-coordinate derived equivalence for `psSuccBim R : Bimodule (psShuffleV R) (psShuffleU R)`
over an arbitrary commutative ring `R`, parameterized by the one-coordinate Proposition 3.9
hypotheses `hEquiv1` and `hFF0`:

1. **Single-pin extensions and homotopical projectivity** (`p1DrinU_singlePinExt`,
   `p1DrinV_singlePinExt`, `p1LocU_kProj_over_false`, `p1LocV_kProj_over_false`): constructs
   the `SinglePinExt` data, weighted presentations, and homotopical projectivity over the
   pin-free Drinfeld localizations `p1LocU R false` and `p1LocV R false`.
2. **Derived equivalence transport helpers**: invariance of `IsIso (adjD P).counit ∧
   IsIso (adjD P).unit` under bimodule isomorphisms and left/right restriction along strict
   DG algebra isomorphisms.
3. **Composite comparison** (`compTwistCol_commProd_iso`): identifies the relative tensor
   product `compTensor psSuccBim2 psSuccBim1` with the pushed-back `psSuccBim R` via
   `TwistCol.Data.commProd` and `shuffleHom2_ext`.
4. **Main exports**: `psSuccData1`, `psSuccHom1`, `psSuccBim1`, `psSuccData2`, `psSuccHom2`,
   `psSuccBim2`, `psSuccBim_isIso_counit_and_unit`, and `psSuccHom_bijective_cohomology`.
-/

@[expose] public noncomputable section

namespace IntegralARC.PuncturedSquare

open CategoryTheory CategoryTheory.Limits
open MulOpposite TauCeti TauCeti.PathAlgebra
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Lift IntegralARC.Kernel IntegralARC.ProjectiveLine
open scoped TensorProduct GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

local instance (priority := high) smcAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) smcModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

lemma smc_sgn_sq (n : ℤ) : (n.negOnePow : ℤ) * (n.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

lemma smc_sgn_add (a b : ℤ) :
    ((a + b).negOnePow : ℤ) = (a.negOnePow : ℤ) * (b.negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Units.val_mul]

lemma smc_sgn_eq_of_even_sub {a b : ℤ} (h : Even (a - b)) :
    (a.negOnePow : ℤ) = (b.negOnePow : ℤ) :=
  congrArg Units.val (negOnePow_eq_of_even_sub h)

lemma smc_val_zero {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data A ι) (j i : ι) :
    TwistEnd.val T (0 : (TwistEnd.dga T).A) j i = 0 := rfl

lemma smc_dgaHom_ext {R : Type} [CommRing R] {A B : DifferentialGradedAlgebra.{0, 0} R}
    {f g : A.Hom B} (h : f.toAlgebraHom = g.toAlgebraHom) : f = g := by
  cases f; cases g; congr 1

lemma smc_val_sum {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data A ι)
    (s : Finset κ) (f : κ → (TwistEnd.dga T).A) (j i : ι) :
    TwistEnd.val T (∑ k ∈ s, f k) j i = ∑ k ∈ s, TwistEnd.val T (f k) j i :=
  TwistEnd.val_sum T s f j i

/-! ## Section 1: Drinfeld single-pin extensions, weightedness, and homotopical projectivity -/

section DrinPin

variable (R : Type) [CommRing R]

lemma cast_fin_symm_cancel {n m : ℕ} (h : n = m) (x : Fin m) :
    cast (congrArg Fin h) (cast (congrArg Fin h.symm) x) = x := by
  subst h; rfl

lemma cast_fin_cancel {n m : ℕ} (h : n = m) (x : Fin n) :
    cast (congrArg Fin h.symm) (cast (congrArg Fin h) x) = x := by
  subst h; rfl

lemma p1Label_eq_eta_of_isPin {l : P1Label} (hl : l.isPin = true) : l = .eta := by
  cases l <;> simp [P1Label.isPin] at hl ⊢

/-- Arrow splitting of a Drinfeld-localized `p1` quiver (`withPin = true`) into the pin-free
Drinfeld arrows plus the unique pin arrow `η : 5 ⟶ 4`. -/
def p1DrinCls {ι : Type}
    (TF : ι → @DrinfeldTest R _ 8 (p1DiagQuiver false) (p1QD R false))
    (TT : ι → @DrinfeldTest R _ 8 (p1DiagQuiver true) (p1QD R true))
    (hsize : ∀ k, @DrinfeldTest.size R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k) =
      @DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k))
    (hv : ∀ k a, @DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k) a =
      @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k) (cast (congrArg Fin (hsize k)) a))
    {i j : Fin 8} :
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT).Hom i j ≃
      ((@drinQuiver R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF).Hom i j ⊕
        PLift (i = 5 ∧ j = 4)) where
  toFun
    | .inl α =>
      if h : α.1.isPin = true then
        have hη : α.1 = .eta := p1Label_eq_eta_of_isPin h
        .inr ⟨⟨by simpa [hη] using α.2.2.1.symm, by simpa [hη] using α.2.2.2.symm⟩⟩
      else
        .inl (.inl ⟨α.1, Or.inr (Bool.eq_false_iff.mpr h), α.2.2.1, α.2.2.2⟩)
    | .inr e =>
      letI := p1DiagQuiver true
      let k := @DrinArrow.k R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT i j e
      let a := @DrinArrow.a R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT i j e
      let b := @DrinArrow.b R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT i j e
      let hs := @DrinArrow.hs R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT i j e
      let ht := @DrinArrow.ht R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT i j e
      let a₀ := cast (congrArg Fin (hsize k).symm) a
      let b₀ := cast (congrArg Fin (hsize k).symm) b
      .inl (.inr (@DrinArrow.mk R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF i j k a₀ b₀
        ((hv k b₀).trans (by rw [cast_fin_symm_cancel (hsize k)]; exact hs))
        ((hv k a₀).trans (by rw [cast_fin_symm_cancel (hsize k)]; exact ht))))
  invFun
    | .inl (.inl β) => .inl ⟨β.1, Or.inl rfl, β.2.2.1, β.2.2.2⟩
    | .inl (.inr e) =>
      let k := @DrinArrow.k R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF i j e
      let a₀ := @DrinArrow.a R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF i j e
      let b₀ := @DrinArrow.b R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF i j e
      let hs := @DrinArrow.hs R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF i j e
      let ht := @DrinArrow.ht R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF i j e
      .inr (@DrinArrow.mk R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT i j k
        (cast (congrArg Fin (hsize k)) a₀) (cast (congrArg Fin (hsize k)) b₀)
        ((hv k b₀).symm.trans hs) ((hv k a₀).symm.trans ht))
    | .inr ⟨⟨hi, hj⟩⟩ => hi ▸ hj ▸ .inl mkEta
  left_inv e := by
    rcases e with α | ⟨k, a, b, hs, ht⟩
    · dsimp only
      split_ifs with h
      · have hη : α.1 = .eta := p1Label_eq_eta_of_isPin h
        have hi : i = 5 := by simpa [hη] using α.2.2.1.symm
        have hj : j = 4 := by simpa [hη] using α.2.2.2.symm
        subst hi; subst hj
        exact congrArg Sum.inl (Subtype.ext hη.symm)
      · rfl
    · refine congrArg Sum.inr ?_
      cases a; cases b
      dsimp only
      congr 1
      · exact cast_fin_symm_cancel (hsize k) _
      · exact cast_fin_symm_cancel (hsize k) _
  right_inv x := by
    rcases x with (β | ⟨k, a₀, b₀, hs, ht⟩) | ⟨⟨hi, hj⟩⟩
    · dsimp only
      have hβ : β.1.isPin = false := β.2.1.resolve_left (by decide)
      rw [dite_eq_right (by simp [hβ])]
      exact congrArg (fun u ↦ Sum.inl (Sum.inl u)) (Subtype.ext rfl)
    · refine congrArg Sum.inl (congrArg Sum.inr ?_)
      have hex : ∀ {k₁ k₂ : ι} {a₁ a₂ : Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k₁))}
          {b₁ b₂ : Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k₁))}
          {hs₁ hs₂ ht₁ ht₂} (hk : k₁ = k₂), a₁ = a₂ → b₁ = b₂ →
          @DrinArrow.mk R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF i j k₁ a₁ b₁ hs₁ ht₁ =
            @DrinArrow.mk R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF i j k₁ a₂ b₂ hs₂ ht₂ := by
        rintro k₁ _ a₁ _ b₁ _ _ _ _ _ rfl rfl rfl; rfl
      exact hex rfl (cast_fin_cancel (hsize k) a₀) (cast_fin_cancel (hsize k) b₀)
    · subst hi; subst hj; rfl

lemma p1Drin_isWeighted (withPin : Bool) {ι : Type}
    (T : ι → @DrinfeldTest R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)) :
    letI : Quiver.{0} (Fin 8) := @drinQuiver R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) ι T
    ∃ wt : ∀ {i j : Fin 8}, (i ⟶ j) → ℕ, IsWeighted R wt (@drinData R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) ι T) := by
  have hfin : ∀ i j : Fin 8, Finite ((p1DiagQuiver withPin).Hom i j) := fun _ _ ↦ Subtype.finite
  obtain ⟨wt₀, hwt₀⟩ := @ordered_weights R _ 8 (p1DiagQuiver withPin) hfin (p1Data R withPin)
  choose M hM using @exists_drin_weight_bound R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) ι T wt₀
  exact ⟨_, @isWeighted_drinData R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) ι T wt₀ M hwt₀ hM⟩

/-- The Drinfeld DG algebra associated to `T`. -/
abbrev p1DrinAlg (withPin : Bool) {ι : Type}
    (T : ι → @DrinfeldTest R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)) :
    DifferentialGradedAlgebra.{0, 0} R :=
  qAlg R (@drinQuiver R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) ι T)
    (@drinData R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) ι T)

lemma p1DrinForget_eq_ofPath {ι : Type}
    (TF : ι → @DrinfeldTest R _ 8 (p1DiagQuiver false) (p1QD R false))
    (TT : ι → @DrinfeldTest R _ 8 (p1DiagQuiver true) (p1QD R true))
    (hsize : ∀ k, @DrinfeldTest.size R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k) =
      @DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k))
    (hv : ∀ k a, @DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k) a =
      @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k) (cast (congrArg Fin (hsize k)) a))
    (fg : (p1DrinAlg R false TF).Hom (p1DrinAlg R true TT))
    (hfg_incl : ∀ x : (p1Alg R false).A,
      fg.toAlgebraHom (@drinInclAlg R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF x) =
        @drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT ((p1AlgForget R).toAlgebraHom x))
    (hfg_gen : ∀ k a b,
      fg.toAlgebraHom (@drinGen R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF k a b) =
        @drinGen R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT k
          (cast (congrArg Fin (hsize k)) a) (cast (congrArg Fin (hsize k)) b)) :
    letI QF := @drinQuiver R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF
    letI QT := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT
    ∀ {a b : Fin 8} (q : @Quiver.Path (Fin 8) (oldQuiver QF.Hom) a b),
      fg.toAlgebraHom (@oldPath R _ 8 QF.Hom (@drinData R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF) a b q) =
        @ofPath R (Fin 8) _ QT ⟨a, b, @liftOld (Fin 8) QF.Hom (fun i j ↦ PLift (i = 5 ∧ j = 4)) QT
          (fun {i j} ↦ p1DrinCls R TF TT hsize hv (i := i) (j := j)) a b q⟩ := by
  classical
  let QF := @drinQuiver R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF
  let QT := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT
  let cls := fun {i j : Fin 8} ↦ p1DrinCls R TF TT hsize hv (i := i) (j := j)
  intro a b q
  induction q with
  | nil =>
    rw [@liftOld_nil (Fin 8) QF.Hom (fun i j ↦ PLift (i = 5 ∧ j = 4)) QT (@cls) a]
    change fg.toAlgebraHom (@ofPath R (Fin 8) _ QF ⟨a, a, @Quiver.Path.nil (Fin 8) QF a⟩) =
      @ofPath R (Fin 8) _ QT ⟨a, a, @Quiver.Path.nil (Fin 8) QT a⟩
    rw [← @vertexIdempotent_eq_ofPath R (Fin 8) _ QF a,
      ← @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF a,
      hfg_incl,
      show (p1AlgForget R).toAlgebraHom (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver false) a) =
        @vertexIdempotent R (Fin 8) _ (p1DiagQuiver true) a from p1ForgetAlgHom_vertexIdempotent R a,
      @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT a,
      @vertexIdempotent_eq_ofPath R (Fin 8) _ QT a]
  | @cons b c q e ih =>
    rw [@liftOld_cons (Fin 8) QF.Hom (fun i j ↦ PLift (i = 5 ∧ j = 4)) QT (@cls) a b c q e]
    have hsplitF : @ofPath R (Fin 8) _ QF ⟨a, c, @Quiver.Path.cons (Fin 8) QF a b c q e⟩ =
        @ofArrow R (Fin 8) _ QF b c e * @ofPath R (Fin 8) _ QF ⟨a, b, q⟩ :=
      @ofPath_cons_eq R _ (Fin 8) QF a b c q e
    have hsplitT : @ofPath R (Fin 8) _ QT ⟨a, c, (@liftOld (Fin 8) QF.Hom (fun i j ↦ PLift (i = 5 ∧ j = 4)) QT (@cls) a b q).cons (cls.symm (.inl e))⟩ =
        @ofArrow R (Fin 8) _ QT b c (cls.symm (.inl e)) *
          @ofPath R (Fin 8) _ QT ⟨a, b, @liftOld (Fin 8) QF.Hom (fun i j ↦ PLift (i = 5 ∧ j = 4)) QT (@cls) a b q⟩ := by
      rw [@ofArrow_eq_ofPath R (Fin 8) _ QT, @ofPath_mul_ofPath_of_comp R (Fin 8) _ QT]; rfl
    change fg.toAlgebraHom (@ofPath R (Fin 8) _ QF ⟨a, c, @Quiver.Path.cons (Fin 8) QF a b c q e⟩) = _
    rw [hsplitF, map_mul, show fg.toAlgebraHom (@ofPath R (Fin 8) _ QF ⟨a, b, q⟩) = _ from ih, hsplitT]
    congr 1
    rcases e with β | ⟨k, a₀, b₀, rfl, rfl⟩
    · change fg.toAlgebraHom (@ofArrow R (Fin 8) _ QF b c (Sum.inl β)) = _
      rw [← @drinInclAlg_ofArrow R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF b c β,
        hfg_incl,
        show (p1AlgForget R).toAlgebraHom (@ofArrow R (Fin 8) _ (p1DiagQuiver false) b c β) =
          @ofArrow R (Fin 8) _ (p1DiagQuiver true) b c (p1ForgetArrow β) from p1ForgetAlgHom_ofArrow R β,
        @drinInclAlg_ofArrow R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT]
      rfl
    · have hgen := hfg_gen k a₀ b₀
      have h1 : @Equiv.symm _ _ (@cls _ _) (.inl (Sum.inr (@DrinArrow.mk R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF _ _ k a₀ b₀ rfl rfl))) =
          Sum.inr (@DrinArrow.mk R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT _ _ k
            (cast (congrArg Fin (hsize k)) a₀) (cast (congrArg Fin (hsize k)) b₀)
            (hv k b₀).symm (hv k a₀).symm) := rfl
      have h2 : ∀ {i' j' : Fin 8} (hi : @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k) (cast (congrArg Fin (hsize k)) b₀) = i')
          (hj : @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k) (cast (congrArg Fin (hsize k)) a₀) = j'),
          @ofArrow R (Fin 8) _ QT i' j' (Sum.inr (@DrinArrow.mk R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT i' j' k
            (cast (congrArg Fin (hsize k)) a₀) (cast (congrArg Fin (hsize k)) b₀) hi hj)) =
          @drinGen R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT k
            (cast (congrArg Fin (hsize k)) a₀) (cast (congrArg Fin (hsize k)) b₀) := by
        rintro _ _ rfl rfl; rfl
      change fg.toAlgebraHom (@drinGen R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF k a₀ b₀) = _
      rw [hgen]
      refine Eq.symm (Eq.trans ?_ (h2 (hv k b₀).symm (hv k a₀).symm))
      exact congrArg (@ofArrow R (Fin 8) _ QT _ _) h1

lemma p1Drin_pinFree_liftOld {ι : Type}
    (TF : ι → @DrinfeldTest R _ 8 (p1DiagQuiver false) (p1QD R false))
    (TT : ι → @DrinfeldTest R _ 8 (p1DiagQuiver true) (p1QD R true))
    (hsize : ∀ k, @DrinfeldTest.size R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k) =
      @DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k))
    (hv : ∀ k a, @DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k) a =
      @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k) (cast (congrArg Fin (hsize k)) a))
    {a b : Fin 8}
    (q : @Quiver.Path (Fin 8) (oldQuiver (@drinQuiver R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF).Hom) a b) :
    letI QF := @drinQuiver R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF
    letI QT := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT
    @pinCount 8 QT (p1DrinIsPin R TT) a b
      (@liftOld (Fin 8) QF.Hom (fun i j ↦ PLift (i = 5 ∧ j = 4)) QT
        (fun {i j} ↦ p1DrinCls R TF TT hsize hv (i := i) (j := j)) a b q) = 0 := by
  classical
  let QF := @drinQuiver R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF
  let QT := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT
  let cls := fun {i j : Fin 8} ↦ p1DrinCls R TF TT hsize hv (i := i) (j := j)
  induction q with
  | nil => rfl
  | @cons b c q e ih =>
    rw [@liftOld_cons (Fin 8) QF.Hom (fun i j ↦ PLift (i = 5 ∧ j = 4)) QT (@cls) a b c q e,
      @pinCount_cons 8 QT (p1DrinIsPin R TT), ih, add_zero]
    have he : p1DrinIsPin R TT (cls.symm (.inl e)) = false := by
      rcases e with β | ⟨k, a₀, b₀, hs, ht⟩
      · exact β.2.1.resolve_left (by decide)
      · rfl
    simp [he]

lemma p1DrinForget_injective {ι : Type}
    (TF : ι → @DrinfeldTest R _ 8 (p1DiagQuiver false) (p1QD R false))
    (TT : ι → @DrinfeldTest R _ 8 (p1DiagQuiver true) (p1QD R true))
    (hsize : ∀ k, @DrinfeldTest.size R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k) =
      @DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k))
    (hv : ∀ k a, @DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k) a =
      @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k) (cast (congrArg Fin (hsize k)) a))
    (fg : (p1DrinAlg R false TF).Hom (p1DrinAlg R true TT))
    (hfg_incl : ∀ x : (p1Alg R false).A,
      fg.toAlgebraHom (@drinInclAlg R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF x) =
        @drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT ((p1AlgForget R).toAlgebraHom x))
    (hfg_gen : ∀ k a b,
      fg.toAlgebraHom (@drinGen R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF k a b) =
        @drinGen R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT k
          (cast (congrArg Fin (hsize k)) a) (cast (congrArg Fin (hsize k)) b)) :
    Function.Injective fg.toAlgebraHom := by
  classical
  let QF := @drinQuiver R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF
  let QT := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT
  let cls := fun {i j : Fin 8} ↦ p1DrinCls R TF TT hsize hv (i := i) (j := j)
  have hpath := fun {a b} q ↦ p1DrinForget_eq_ofPath R TF TT hsize hv fg hfg_incl hfg_gen (a := a) (b := b) q
  let liftTP : @TauCeti.Quiver.TotalPath (Fin 8) QF → @TauCeti.Quiver.TotalPath (Fin 8) QT :=
    fun p ↦ ⟨p.1, p.2.1, @liftOld (Fin 8) QF.Hom (fun i j ↦ PLift (i = 5 ∧ j = 4)) QT (@cls) p.1 p.2.1 p.2.2⟩
  have hlift_inj : Function.Injective liftTP := by
    rintro ⟨a₁, b₁, q₁⟩ ⟨a₂, b₂, q₂⟩ h
    rcases Sigma.mk.inj_iff.mp h with ⟨rfl, h1⟩
    rcases Sigma.mk.inj_iff.mp (eq_of_heq h1) with ⟨rfl, h2⟩
    have hs := congrArg (@splitPath (Fin 8) QF.Hom (fun i j ↦ PLift (i = 5 ∧ j = 4)) QT (@cls) a₁ b₁) (eq_of_heq h2)
    rw [@splitPath_liftOld (Fin 8) QF.Hom (fun i j ↦ PLift (i = 5 ∧ j = 4)) QT (@cls) a₁ b₁ q₁,
      @splitPath_liftOld (Fin 8) QF.Hom (fun i j ↦ PLift (i = 5 ∧ j = 4)) QT (@cls) a₁ b₁ q₂] at hs
    exact congrArg (fun q ↦ (⟨a₁, b₁, q⟩ : @TauCeti.Quiver.TotalPath (Fin 8) QF)) (Sum.inl.inj hs)
  let bF := @pathAlgebraBasis R (Fin 8) _ QF
  let bT := @pathAlgebraBasis R (Fin 8) _ QT
  have hcoeff : ∀ (x : @pathAlgebra R (Fin 8) _ QF) (p : @TauCeti.Quiver.TotalPath (Fin 8) QF),
      bT.repr (fg.toAlgebraHom x) (liftTP p) = bF.repr x p := by
    intro x p
    have hx := bF.linearCombination_repr x
    rw [Finsupp.linearCombination_apply] at hx
    conv_lhs => rw [← hx]
    rw [Finsupp.sum, map_sum, map_sum,
      show (∑ q ∈ (bF.repr x).support, bT.repr (fg.toAlgebraHom (bF.repr x q • bF q))) (liftTP p) =
        ∑ q ∈ (bF.repr x).support, bT.repr (fg.toAlgebraHom (bF.repr x q • bF q)) (liftTP p) from
        map_sum (Finsupp.applyAddHom (liftTP p)) _ _]
    have hterm : ∀ q, bT.repr (fg.toAlgebraHom (bF.repr x q • bF q)) (liftTP p) =
        if liftTP q = liftTP p then bF.repr x q else 0 := by
      intro ⟨a, b, q⟩
      rw [map_smul, show fg.toAlgebraHom (bF ⟨a, b, q⟩) = @ofPath R (Fin 8) _ QT (liftTP ⟨a, b, q⟩) from by
          rw [show bF ⟨a, b, q⟩ = @ofPath R (Fin 8) _ QF ⟨a, b, q⟩ from by
            simp only [bF, coe_pathAlgebraBasis]]
          exact hpath q,
        map_smul, Finsupp.smul_apply]
      rw [show @ofPath R (Fin 8) _ QT (liftTP ⟨a, b, q⟩) = bT (liftTP ⟨a, b, q⟩) from by
          simp only [bT, coe_pathAlgebraBasis],
        bT.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp_rw [hterm]
    by_cases hp : p ∈ (bF.repr x).support
    · rw [Finset.sum_eq_single p (fun q _ hq ↦ ite_eq_right fun h ↦ (hq (hlift_inj h)).elim) (fun h ↦ (h hp).elim),
        ite_eq_left rfl]
    · rw [Finset.sum_eq_zero fun q hq ↦ ite_eq_right fun h ↦ (hp (by rwa [← hlift_inj h])).elim,
        Finsupp.notMem_support_iff.mp hp]
  intro x y hxy
  refine bF.repr.injective (Finsupp.ext fun p ↦ ?_)
  rw [← hcoeff x p, ← hcoeff y p, hxy]

/-- Generic `SinglePinExt` structure on `drinData TT` over `drinData TF`. -/
def p1Drin_singlePinExt {ι : Type}
    (TF : ι → @DrinfeldTest R _ 8 (p1DiagQuiver false) (p1QD R false))
    (TT : ι → @DrinfeldTest R _ 8 (p1DiagQuiver true) (p1QD R true))
    (hsize : ∀ k, @DrinfeldTest.size R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k) =
      @DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k))
    (hv : ∀ k a, @DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k) a =
      @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k) (cast (congrArg Fin (hsize k)) a))
    (hdeg : ∀ k a, @DrinfeldTest.deg R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k) a =
      @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k) (cast (congrArg Fin (hsize k)) a))
    (fg : (p1DrinAlg R false TF).Hom (p1DrinAlg R true TT))
    (hfg_incl : ∀ x : (p1Alg R false).A,
      fg.toAlgebraHom (@drinInclAlg R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF x) =
        @drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT ((p1AlgForget R).toAlgebraHom x))
    (hfg_gen : ∀ k a b,
      fg.toAlgebraHom (@drinGen R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF k a b) =
        @drinGen R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT k
          (cast (congrArg Fin (hsize k)) a) (cast (congrArg Fin (hsize k)) b)) :
    @SinglePinExt R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT)
      (p1DrinAlg R false TF)
      (@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT)
      (p1DrinIsPin R TT) :=
  letI QF := @drinQuiver R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF
  letI QT := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT
  { forget := fg
    idem := fun i ↦ @vertexIdempotent R (Fin 8) _ QF i
    idem_mem := fun i ↦ by
      letI := QF; exact vertexIdempotent_mem_gradeBy_zero (k := R) (@drinData R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF).degree i
    idem_d := fun i ↦ by
      letI := QF; exact liftDerivation_vertexIdempotent R (@drinData R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF).degree
        (@drinData R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF).boundary i
    idem_idem := fun i ↦ @vertexIdempotent_mul_self R (Fin 8) _ QF i
    forget_idem := fun i ↦ by
      rw [← @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF i,
        hfg_incl,
        show (p1AlgForget R).toAlgebraHom (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver false) i) =
          @vertexIdempotent R (Fin 8) _ (p1DiagQuiver true) i from p1ForgetAlgHom_vertexIdempotent R i,
        @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT i]
    forget_isPinFree := fun x ↦ by
      have hpath := fun {a b} q ↦ p1DrinForget_eq_ofPath R TF TT hsize hv fg hfg_incl hfg_gen (a := a) (b := b) q
      induction x using @induction_old R _ 8 QF.Hom (@drinData R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF) with
      | zero => rw [map_zero]; exact HasPinCount.zero (R := R) (p1DrinIsPin R TT) _
      | add y z hy hz => rw [map_add]; exact hy.add hz
      | smul c q =>
        rw [map_smul, hpath q]
        exact (HasPinCount.ofPath (R := R) (isPin := p1DrinIsPin R TT) _
          (p1Drin_pinFree_liftOld R TF TT hsize hv q)).smul c
    liftArrow := fun {i j} e he ↦
      match e, he with
      | .inl α, he => @ofArrow R (Fin 8) _ QF i j (.inl ⟨α.1, Or.inr he, α.2.2.1, α.2.2.2⟩)
      | .inr da, _ =>
        let k := @DrinArrow.k R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT i j da
        let a := @DrinArrow.a R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT i j da
        let b := @DrinArrow.b R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT i j da
        let hs := @DrinArrow.hs R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT i j da
        let ht := @DrinArrow.ht R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT i j da
        let a₀ := cast (congrArg Fin (hsize k).symm) a
        let b₀ := cast (congrArg Fin (hsize k).symm) b
        @ofArrow R (Fin 8) _ QF i j (.inr (@DrinArrow.mk R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF i j k a₀ b₀
          ((hv k b₀).trans (by rw [cast_fin_symm_cancel (hsize k)]; exact hs))
          ((hv k a₀).trans (by rw [cast_fin_symm_cancel (hsize k)]; exact ht))))
    liftArrow_mem := fun {i j} e he ↦ by
      letI := QF
      let DF := @drinData R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF
      rcases e with α | ⟨k, a, b, hs, ht⟩
      · exact ofArrow_mem_gradeBy (k := R) DF.degree (a := i) (b := j) (.inl ⟨α.1, Or.inr he, α.2.2.1, α.2.2.2⟩)
      · dsimp only
        let a₀ := cast (congrArg Fin (hsize k).symm) a
        let b₀ := cast (congrArg Fin (hsize k).symm) b
        have hm := ofArrow_mem_gradeBy (k := R) DF.degree (a := i) (b := j)
          (.inr (@DrinArrow.mk R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF i j k a₀ b₀
            ((hv k b₀).trans (by rw [cast_fin_symm_cancel (hsize k)]; exact hs))
            ((hv k a₀).trans (by rw [cast_fin_symm_cancel (hsize k)]; exact ht))))
        have hdeq : @QuiverDGData.degree R _ 8 QF DF i j
            (.inr (@DrinArrow.mk R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF i j k a₀ b₀
              ((hv k b₀).trans (by rw [cast_fin_symm_cancel (hsize k)]; exact hs))
              ((hv k a₀).trans (by rw [cast_fin_symm_cancel (hsize k)]; exact ht)))) =
            @QuiverDGData.degree R _ 8 QT (@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT) i j
              (.inr (@DrinArrow.mk R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT i j k a b hs ht)) := by
          change @DrinfeldTest.deg R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k) b₀ -
              @DrinfeldTest.deg R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k) a₀ - 1 =
            @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k) b -
              @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k) a - 1
          rw [hdeg, hdeg, cast_fin_symm_cancel (hsize k), cast_fin_symm_cancel (hsize k)]
        exact hdeq ▸ hm
    forget_liftArrow := fun {i j} e he ↦ by
      rcases e with α | ⟨k, a, b, rfl, rfl⟩
      · let e₀ : @Quiver.Hom (Fin 8) (p1DiagQuiver false) i j := ⟨α.1, Or.inr he, α.2.2.1, α.2.2.2⟩
        change fg.toAlgebraHom (@ofArrow R (Fin 8) _ QF i j (.inl e₀)) = _
        rw [← @drinInclAlg_ofArrow R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF i j e₀, hfg_incl,
          show (p1AlgForget R).toAlgebraHom (@ofArrow R (Fin 8) _ (p1DiagQuiver false) i j e₀) =
            @ofArrow R (Fin 8) _ (p1DiagQuiver true) i j (p1ForgetArrow e₀) from p1ForgetAlgHom_ofArrow R e₀,
          @drinInclAlg_ofArrow R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT]
        rfl
      · dsimp only
        let a₀ := cast (congrArg Fin (hsize k).symm) a
        let b₀ := cast (congrArg Fin (hsize k).symm) b
        have hEq : ∀ {i' j' : Fin 8} (hi : @DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k) b₀ = i')
            (hj : @DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k) a₀ = j'),
            @ofArrow R (Fin 8) _ QF i' j' (.inr (@DrinArrow.mk R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF i' j' k a₀ b₀ hi hj)) =
              @drinGen R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF k a₀ b₀ := by
          rintro _ _ rfl rfl; rfl
        rw [hEq, hfg_gen]
        have hEqT : ∀ (a₁ a₂ : Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k)))
            (b₁ b₂ : Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k))),
            a₁ = a₂ → b₁ = b₂ → @drinGen R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT k a₁ b₁ =
              @drinGen R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT k a₂ b₂ := by
          rintro _ _ _ _ rfl rfl; rfl
        exact hEqT _ _ _ _ (cast_fin_symm_cancel (hsize k) a) (cast_fin_symm_cancel (hsize k) b)
    forget_injective := p1DrinForget_injective R TF TT hsize hv fg hfg_incl hfg_gen
    v₅ := 5
    v₄ := 4
    η := .inl mkEta
    η_pin := rfl
    η_deg := rfl
    isPin_unique := fun {i j} e he ↦ by
      rcases e with α | ⟨k, a, b, hs, ht⟩
      · have hη : α.1 = .eta := p1Label_eq_eta_of_isPin he
        have hi : i = 5 := by simpa [hη] using α.2.2.1.symm
        have hj : j = 4 := by simpa [hη] using α.2.2.2.symm
        subst hi; subst hj
        exact ⟨rfl, rfl, congrArg Sum.inl (Subtype.ext hη)⟩
      · exact Bool.false_ne_true he |>.elim
    b := @drinInclAlg R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF (ag (withPin := false) R - at_ (withPin := false) R)
    b_mem := by
      have hg : ag (withPin := false) R ∈ (p1Alg R false).grading 0 :=
        @ofArrow_mem_gradeBy R _ (P1V false) (p1DiagQuiver false) ℤ _ (p1DiagDeg (withPin := false)) _ _ ⟨.g, Or.inr rfl, rfl, rfl⟩
      have ht : at_ (withPin := false) R ∈ (p1Alg R false).grading 0 :=
        @ofArrow_mem_gradeBy R _ (P1V false) (p1DiagQuiver false) ℤ _ (p1DiagDeg (withPin := false)) _ _ ⟨.t, Or.inr rfl, rfl, rfl⟩
      exact (@drinHom R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF).map_grading 0 _
        (Submodule.sub_mem _ hg ht)
    forget_b := by
      rw [hfg_incl]
      change @drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT
        (p1ForgetAlgHom R (ag (withPin := false) R - at_ (withPin := false) R)) =
        @drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT (p1DiagBoundary R mkEta)
      rw [map_sub, show ag (withPin := false) R = pA R .g rfl from rfl,
        show at_ (withPin := false) R = pA R .t rfl from rfl, p1ForgetAlgHom_pA, p1ForgetAlgHom_pA]
      rfl }

private lemma p1Drin_kProj_over_false {ι : Type}
    (TF : ι → @DrinfeldTest R _ 8 (p1DiagQuiver false) (p1QD R false))
    (TT : ι → @DrinfeldTest R _ 8 (p1DiagQuiver true) (p1QD R true))
    (hsize : ∀ k, @DrinfeldTest.size R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k) =
      @DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k))
    (hv : ∀ k a, @DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k) a =
      @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k) (cast (congrArg Fin (hsize k)) a))
    (hdeg : ∀ k a, @DrinfeldTest.deg R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k) a =
      @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k) (cast (congrArg Fin (hsize k)) a))
    (fg : (p1DrinAlg R false TF).Hom (p1DrinAlg R true TT))
    (hfg_incl : ∀ x : (p1Alg R false).A,
      fg.toAlgebraHom (@drinInclAlg R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF x) =
        @drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT ((p1AlgForget R).toAlgebraHom x))
    (hfg_gen : ∀ k a b,
      fg.toAlgebraHom (@drinGen R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF k a b) =
        @drinGen R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT k
          (cast (congrArg Fin (hsize k)) a) (cast (congrArg Fin (hsize k)) b)) :
    kProj (p1DrinAlg R false TF) (restrictScalars fg (regularModule (p1DrinAlg R true TT))) := by
  letI QT := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT
  classical
  let QF := @drinQuiver R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF
  obtain ⟨wt, hwt⟩ := p1Drin_isWeighted R true TT
  exact @leftOrthogonal_restrictScalars_of_isWeighted R _ 8 QT QF.Hom (fun i j ↦ PLift (i = 5 ∧ j = 4))
    (fun {i j} ↦ p1DrinCls R TF TT hsize hv (i := i) (j := j)) wt
    (@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι TT)
    (@drinData R _ 8 (p1DiagQuiver false) (p1QD R false) ι TF)
    fg (p1DrinForget_eq_ofPath R TF TT hsize hv fg hfg_incl hfg_gen)
    (fun {i j} a ↦ by
      rcases a with β | ⟨k, a₀, b₀, hs, ht⟩
      · rfl
      · change @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k) _ -
            @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (TT k) _ - 1 =
          @DrinfeldTest.deg R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k) b₀ -
            @DrinfeldTest.deg R _ 8 (p1DiagQuiver false) (p1QD R false) (TF k) a₀ - 1
        rw [hdeg, hdeg])
    hwt

/-- Single-pin extension presentation of `p1LocU R true` over `p1LocU R false`. -/
def p1DrinU_singlePinExt :
    @SinglePinExt R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
      (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) :=
  p1Drin_singlePinExt R (p1TestsU R false) (p1TestsU R true) (p1TestsU_size R) (p1TestsU_v R)
    (p1TestsU_deg R) (p1LocForgetU R) (p1LocForgetU_apply_incl R) (p1LocForgetU_apply_gen R)

/-- Single-pin extension presentation of `p1LocV R true` over `p1LocV R false`. -/
def p1DrinV_singlePinExt :
    @SinglePinExt R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true))
      (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) :=
  p1Drin_singlePinExt R (p1TestsV R false) (p1TestsV R true) (p1TestsV_size R) (p1TestsV_v R)
    (p1TestsV_deg R) (p1LocForgetV R) (p1LocForgetV_apply_incl R) (p1LocForgetV_apply_gen R)

theorem p1LocU_kProj_over_false :
    kProj (p1LocU R false) (restrictScalars (p1LocForgetU R) (regularModule (p1LocU R true))) :=
  p1Drin_kProj_over_false R (p1TestsU R false) (p1TestsU R true) (p1TestsU_size R) (p1TestsU_v R)
    (p1TestsU_deg R) (p1LocForgetU R) (p1LocForgetU_apply_incl R) (p1LocForgetU_apply_gen R)

theorem p1LocV_kProj_over_false :
    kProj (p1LocV R false) (restrictScalars (p1LocForgetV R) (regularModule (p1LocV R true))) :=
  p1Drin_kProj_over_false R (p1TestsV R false) (p1TestsV R true) (p1TestsV_size R) (p1TestsV_v R)
    (p1TestsV_deg R) (p1LocForgetV R) (p1LocForgetV_apply_incl R) (p1LocForgetV_apply_gen R)

end DrinPin

/-! ## Section 2: Derived equivalence transport helpers -/

section EquivTransport

variable {R : Type} [CommRing R]

private lemma isEquiv_left_of_adj {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G) (h : IsIso adj.counit ∧ IsIso adj.unit) :
    L.IsEquivalence :=
  haveI := h.1; haveI := h.2; adj.toEquivalence.isEquivalence_functor

lemma isIso_adj_of_isEquiv_left {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G) [L.IsEquivalence] :
    IsIso adj.counit ∧ IsIso adj.unit := by
  let e := L.asEquivalence
  let hR : G ≅ e.inverse := adj.rightAdjointUniq e.toAdjunction
  refine ⟨?_, ?_⟩
  · have hc : adj.counit = Functor.whiskerLeft G (Iso.refl L).hom ≫ Functor.whiskerRight hR.hom L ≫ e.counit := by
      ext X; dsimp [hR, Adjunction.rightAdjointUniq]; simp
      have hn : L.map (e.inverse.map (adj.counit.app X)) ≫ e.counit.app X =
          e.counit.app (L.obj (G.obj X)) ≫ adj.counit.app X := e.counit.naturality (adj.counit.app X)
      rw [hn, ← Category.assoc]
      change adj.counit.app X = (e.functor.map (e.unit.app (G.obj X)) ≫ e.counit.app (e.functor.obj (G.obj X))) ≫ _
      rw [show e.functor.map (e.unit.app (G.obj X)) ≫ e.counit.app (e.functor.obj (G.obj X)) = 𝟙 _ from
        e.functor_unit_comp (G.obj X), Category.id_comp]
    rw [hc]; infer_instance
  · have hu : adj.unit = e.unit ≫ Functor.whiskerLeft L hR.inv := by
      ext X; dsimp [hR, Adjunction.rightAdjointUniq]; simp
      have hn : e.unit.app X ≫ adj.unit.app (e.inverse.obj (L.obj X)) =
          adj.unit.app X ≫ G.map (L.map (e.unit.app X)) := adj.unit.naturality (e.unit.app X)
      rw [← Category.assoc, hn, Category.assoc]
      change adj.unit.app X = adj.unit.app X ≫ G.map (e.functor.map (e.unit.app X)) ≫ G.map (e.counit.app (e.functor.obj X))
      rw [← G.map_comp, show e.functor.map (e.unit.app X) ≫ e.counit.app (e.functor.obj X) = 𝟙 (L.obj X) from
        e.functor_unit_comp X, G.map_id]
      erw [Category.comp_id]
    rw [hu]; infer_instance

lemma derivedRestrictionObjIso_natural {A S : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom S)
    {X Y : DifferentialGradedModule.{0, 0, 0} S} (f : X ⟶ Y) :
    (derivedRestriction φ).map ((toDerivedCategory' S).map f) ≫ (derivedRestrictionObjIso φ Y).hom =
      (derivedRestrictionObjIso φ X).hom ≫ (toDerivedCategory' A).map ((restrictScalarsFunctor φ).map f) := by
  simp only [derivedRestrictionObjIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, ← Category.assoc]
  have h1 : (derivedRestriction φ).map ((toDerivedCategory' S).map f) ≫
      (derivedRestrictionFactorization φ).hom.app ((toHomotopyCategory S).obj Y) =
      (derivedRestrictionFactorization φ).hom.app ((toHomotopyCategory S).obj X) ≫
        (quasiIsomorphisms' A).Q.map ((restrictScalarsHomotopyFunctor φ).map ((toHomotopyCategory S).map f)) :=
    (derivedRestrictionFactorization φ).hom.naturality ((toHomotopyCategory S).map f)
  have h2 := (restrictScalarsHomotopyFunctorIso φ).hom.naturality f
  rw [h1, Category.assoc, Category.assoc, ← (quasiIsomorphisms' A).Q.map_comp]
  exact congrArg _ ((congrArg (quasiIsomorphisms' A).Q.map h2).trans ((quasiIsomorphisms' A).Q.map_comp _ _))

/-- A strict isomorphism of DG algebras induces an equivalence of derived categories. -/
def derivedRestrictionEquiv {A B : DifferentialGradedAlgebra.{0, 0} R}
    (φ : A.Hom B) (ψ : B.Hom A) (h₁ : ψ.comp φ = A.idHom) (h₂ : φ.comp ψ = B.idHom) :
    derivedCategory' B ≌ derivedCategory' A :=
  CategoryTheory.Equivalence.mk (derivedRestriction φ) (derivedRestriction ψ)
    ((derivedRestrictionIdIso B).symm ≪≫ eqToIso (by rw [h₂]) ≪≫ (derivedRestrictionComp ψ φ).symm)
    (derivedRestrictionComp φ ψ ≪≫ eqToIso (by rw [h₁]) ≪≫ derivedRestrictionIdIso A)

/-- An isomorphism of DG bimodules induces a natural isomorphism of derived tensor functors. -/
def derivedTensorFunctorIso {A B : DifferentialGradedAlgebra.{0, 0} R}
    {P Q : Bimodule A B} (e : P ≅ Q) :
    derivedTensorFunctor P ≅ derivedTensorFunctor Q where
  hom := derivedTensorNatTrans e.hom
  inv := derivedTensorNatTrans e.inv
  hom_inv_id := by rw [← derivedTensorNatTrans_comp, e.hom_inv_id, derivedTensorNatTrans_id]
  inv_hom_id := by rw [← derivedTensorNatTrans_comp, e.inv_hom_id, derivedTensorNatTrans_id]

/-- Strict isomorphism on `tensorObj` along left-restriction by a strict DGA isomorphism. -/
def restrictLeftTensorIsoObj {A A' B : DifferentialGradedAlgebra.{0, 0} R}
    (φ : A.Hom A') (φ' : A'.Hom A) (h₁ : φ'.comp φ = A.idHom) (h₂ : φ.comp φ' = A'.idHom)
    (P : Bimodule A' B) (X : DifferentialGradedModule.{0, 0, 0} A') :
    tensorObj (Bimodule.restrictLeft φ P) (restrictScalars φ X) ≅ tensorObj P X := by
  let fwd : tensorObj (Bimodule.restrictLeft φ P) (restrictScalars φ X) ⟶ tensorObj P X :=
    restrictLeftTensorHom φ P X
  let tInv : BalancedBilinearMap X P (tensorObj (Bimodule.restrictLeft φ P) (restrictScalars φ X)) :=
    { toLinearMap := (tensorPure (Bimodule.restrictLeft φ P) (restrictScalars φ X)).toLinearMap
      map_grading := (tensorPure (Bimodule.restrictLeft φ P) (restrictScalars φ X)).map_grading
      map_d := (tensorPure (Bimodule.restrictLeft φ P) (restrictScalars φ X)).map_d
      balance := fun p q n x y a ↦ by
        have h := (tensorPure (Bimodule.restrictLeft φ P) (restrictScalars φ X)).balance p q n x y
          (φ'.gradingMap n a)
        have ha : φ.toAlgebraHom (φ'.toAlgebraHom a.1) = a.1 :=
          congrArg (fun g : A'.Hom A' ↦ g.toAlgebraHom a.1) h₂
        have hga : φ.gradingMap n (φ'.gradingMap n a) = a := Subtype.ext ha
        rw [Bimodule.restrictLeft_action] at h
        have hL : (restrictScalars φ X).rmodule.smul (op (φ'.toAlgebraHom a.1)) x.1 =
            X.rmodule.smul (op a.1) x.1 := by
          change X.rmodule.smul (op (φ.toAlgebraHom (φ'.toAlgebraHom a.1))) x.1 = _
          rw [ha]
        exact (congrArg (fun u ↦ (tensorPure (Bimodule.restrictLeft φ P) (restrictScalars φ X)).toLinearMap u y.1)
          hL.symm).trans (h.trans (by rw [hga]; rfl))
      map_right := (tensorPure (Bimodule.restrictLeft φ P) (restrictScalars φ X)).map_right }
  let inv : tensorObj P X ⟶ tensorObj (Bimodule.restrictLeft φ P) (restrictScalars φ X) :=
    bimTensorLift P X _ tInv
  refine { hom := fwd, inv := inv, hom_inv_id := ?_, inv_hom_id := ?_ }
  · refine tensorObj_hom_ext' _ _ _ _ fun x y ↦ ?_
    change inv.toFun (fwd.toFun ((tensorPure _ _).toLinearMap x y)) = (tensorPure _ _).toLinearMap x y
    rw [show fwd.toFun ((tensorPure _ _).toLinearMap x y) = (tensorPure P X).toLinearMap x y from
      restrictLeftTensorHom_pure φ P X x y, bimTensorLift_pure]; rfl
  · refine tensorObj_hom_ext' _ _ _ _ fun x y ↦ ?_
    change fwd.toFun (inv.toFun ((tensorPure _ _).toLinearMap x y)) = (tensorPure _ _).toLinearMap x y
    rw [bimTensorLift_pure]; exact restrictLeftTensorHom_pure φ P X x y

lemma kProj_restrictScalars_of_iso {A A' : DifferentialGradedAlgebra.{0, 0} R}
    (φ : A.Hom A') (φ' : A'.Hom A) (h₁ : φ'.comp φ = A.idHom) (h₂ : φ.comp φ' = A'.idHom)
    {X : DifferentialGradedModule.{0, 0, 0} A'} (hX : kProj A' X) :
    kProj A (restrictScalars φ X) := by
  change (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj (restrictScalars φ X))
  rw [leftOrthogonal_acyclic_iff]
  intro N hN g
  let g' : X ⟶ restrictScalars φ' N :=
    { toFun := g.toFun
      map_smul := fun x a' ↦ by
        have ha : φ.toAlgebraHom (φ'.toAlgebraHom a') = a' :=
          congrArg (fun h : A'.Hom A' ↦ h.toAlgebraHom a') h₂
        have h := g.map_smul x (φ'.toAlgebraHom a')
        exact (congrArg (fun u ↦ g.toFun (X.rmodule.smul (op u) x)) ha.symm).trans h
      map_grading := g.map_grading
      map_d := g.map_d }
  have hN' : acyclic' A' ((toHomotopyCategory A').obj (restrictScalars φ' N)) := hN
  obtain ⟨H⟩ := (leftOrthogonal_acyclic_iff _).mp hX (restrictScalars φ' N) hN' g'
  exact ⟨{ toLinearMap :=
             { toFun := H.toLinearMap
               map_add' := H.toLinearMap.map_add'
               map_smul' := fun a x ↦ by
                 have h := H.toLinearMap.map_smul (op (φ.toAlgebraHom a.unop)) x
                 have ha : φ'.toAlgebraHom (φ.toAlgebraHom a.unop) = a.unop :=
                   congrArg (fun g : A.Hom A ↦ g.toAlgebraHom a.unop) h₁
                 change H.toLinearMap (X.rmodule.smul (op (φ.toAlgebraHom a.unop)) x) = N.rmodule.smul a (H.toLinearMap x)
                 exact h.trans (by
                   change N.rmodule.smul (op (φ'.toAlgebraHom (φ.toAlgebraHom a.unop))) (H.toLinearMap x) = _
                   rw [ha, op_unop]) }
           map_grading := H.map_grading
           homotopy_eq := H.homotopy_eq }⟩

/-- Natural isomorphism `derivedRestriction φ ⋙ derivedTensorFunctor (restrictLeft φ P) ≅
derivedTensorFunctor P` for a strict DG algebra isomorphism `(φ, φ')`. -/
def derivedTensorFunctorRestrictLeftIso {A A' B : DifferentialGradedAlgebra.{0, 0} R}
    (φ : A.Hom A') (φ' : A'.Hom A) (h₁ : φ'.comp φ = A.idHom) (h₂ : φ.comp φ' = A'.idHom)
    (P : Bimodule A' B) :
    derivedRestriction φ ⋙ derivedTensorFunctor (Bimodule.restrictLeft φ P) ≅
      derivedTensorFunctor P := by
  have hk := fun (X : DifferentialGradedModule.{0, 0, 0} A') (hX : kProj A' X) ↦
    kProj_restrictScalars_of_iso φ φ' h₁ h₂ hX
  let atProj (X : DifferentialGradedModule.{0, 0, 0} A') (hX : kProj A' X) :
      (derivedTensorFunctor (Bimodule.restrictLeft φ P)).obj
          ((derivedRestriction φ).obj ((toDerivedCategory' A').obj X)) ≅
        (derivedTensorFunctor P).obj ((toDerivedCategory' A').obj X) :=
    (derivedTensorFunctor (Bimodule.restrictLeft φ P)).mapIso (derivedRestrictionObjIso φ X) ≪≫
      tensorDerivedIso (Bimodule.restrictLeft φ P) (hk X hX) ≪≫
      (toDerivedCategory' B).mapIso (restrictLeftTensorIsoObj φ φ' h₁ h₂ P X) ≪≫
      (tensorDerivedIso P hX).symm
  refine descendIso (kProjQ A') (NatIso.ofComponents (fun X ↦ atProj X.1 X.2) fun {X Y} f ↦ ?_)
  dsimp only [atProj, Functor.comp_map, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  have hnat_r := derivedRestrictionObjIso_natural φ f.hom
  have hnat_s : tensorModuleHom A B (Bimodule.restrictLeft φ P) ((restrictScalarsFunctor φ).map f.hom) ≫
      (restrictLeftTensorIsoObj φ φ' h₁ h₂ P Y.1).hom =
      (restrictLeftTensorIsoObj φ φ' h₁ h₂ P X.1).hom ≫ tensorModuleHom A' B P f.hom := by
    refine tensorObj_hom_ext' _ _ _ _ fun x y ↦ ?_
    change (restrictLeftTensorHom φ P Y.1).toFun ((tensorModuleHom A B (Bimodule.restrictLeft φ P)
        ((restrictScalarsFunctor φ).map f.hom)).toFun ((tensorPure _ _).toLinearMap x y)) =
      (tensorModuleHom A' B P f.hom).toFun ((restrictLeftTensorHom φ P X.1).toFun ((tensorPure _ _).toLinearMap x y))
    have hp1 : (tensorModuleHom A B (Bimodule.restrictLeft φ P) ((restrictScalarsFunctor φ).map f.hom)).toFun
        ((tensorPure (Bimodule.restrictLeft φ P) ((restrictScalarsFunctor φ).obj X.1)).toLinearMap x y) =
        (tensorPure (Bimodule.restrictLeft φ P) ((restrictScalarsFunctor φ).obj Y.1)).toLinearMap (f.hom.toFun x) y :=
      tensorCompFunctor_map_pure' (Bimodule.restrictLeft φ P) ((restrictScalarsFunctor φ).map f.hom) x y
    have hp2 : (tensorModuleHom A' B P f.hom).toFun ((tensorPure P X.1).toLinearMap x y) =
        (tensorPure P Y.1).toLinearMap (f.hom.toFun x) y :=
      tensorCompFunctor_map_pure' P f.hom x y
    rw [show (restrictLeftTensorHom φ P X.1).toFun ((tensorPure _ _).toLinearMap x y) =
        (tensorPure P X.1).toLinearMap x y from restrictLeftTensorHom_pure φ P X.1 x y, hp1, hp2,
      show (restrictLeftTensorHom φ P Y.1).toFun ((tensorPure _ _).toLinearMap _ y) =
        (tensorPure P Y.1).toLinearMap _ y from restrictLeftTensorHom_pure φ P Y.1 _ y]
  rw [show (quasiIsomorphisms' A').Q.map ((toHomotopyCategory A').map ((kProj A').ι.map f)) =
      (toDerivedCategory' A').map f.hom from rfl,
    show (quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map (restrictLeftTensorIsoObj φ φ' h₁ h₂ P Y.obj).hom) =
      (toDerivedCategory' B).map (restrictLeftTensorIsoObj φ φ' h₁ h₂ P Y.obj).hom from rfl,
    show (quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map (restrictLeftTensorIsoObj φ φ' h₁ h₂ P X.obj).hom) =
      (toDerivedCategory' B).map (restrictLeftTensorIsoObj φ φ' h₁ h₂ P X.obj).hom from rfl]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, hnat_r, Functor.map_comp, Category.assoc]
  congr 1
  rw [← Category.assoc, tensorDerivedIso_natural (Bimodule.restrictLeft φ P) (hk X.1 X.2) (hk Y.1 Y.2) ((restrictScalarsFunctor φ).map f.hom), Category.assoc,
    ← Category.assoc ((toDerivedCategory' B).map _), ← Functor.map_comp,
    hnat_s, Functor.map_comp, Category.assoc]
  congr 1; congr 1
  rw [← cancel_epi (tensorDerivedIso P X.2).hom, Iso.hom_inv_id_assoc,
    ← Category.assoc, ← tensorDerivedIso_natural _ X.2 Y.2, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma twistEnd_action_eq {A B : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data B ι) (ρ : A.Hom (TwistEnd.dga T))
    (n p : ℤ) (a : A.grading n) (x : (TwistCol.module T).grading p) :
    ((show (TwistCol.module T).grading (p + n) from
      ((TwistEnd.bimodule T ρ).leftAction.val.action n a).v p (p + n) (by omega) x) : (TwistCol.module T).M) =
      TwistEnd.mulVec T (ρ.toAlgebraHom a.1) x.1 := by
  letI := TwistEnd.leftModule T ρ
  haveI : IsScalarTower R A.A (TwistCol.module T).M := ⟨fun c b y ↦ TwistCol.ent_ext T (funext fun _ ↦ by
    change ∑ i, TwistEnd.val T (ρ.toAlgebraHom (c • b)) _ i * _ = c • ∑ i, TwistEnd.val T (ρ.toAlgebraHom b) _ i * _
    rw [map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [show TwistEnd.val T (c • ρ.toAlgebraHom b) _ _ = c • TwistEnd.val T (ρ.toAlgebraHom b) _ _ from
        TwistEnd.val_smul T c _ _ _, smul_mul_assoc])⟩
  exact bimoduleOfAction_action (TwistCol.module T) _ _ _ n p a x

/-- Natural isomorphism `derivedTensorFunctor (TwistEnd.bimodule (push ψ T) (pushHom ψ T ∘ ρ)) ⋙
derivedRestriction ψ ≅ derivedTensorFunctor (TwistEnd.bimodule T ρ)` for a strict DGA iso `(ψ, ψ')`. -/
def derivedTensorFunctorPushIso {A C S : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : C.Hom S) (ψ' : S.Hom C) (h₁ : ψ'.comp ψ = C.idHom) (h₂ : ψ.comp ψ' = S.idHom)
    (T : TwistCol.Data C ι) (ρ : A.Hom (TwistEnd.dga T)) :
    derivedTensorFunctor (TwistEnd.bimodule (TwistCol.push ψ T) ((TwistEnd.pushHom ψ T).comp ρ)) ⋙
        derivedRestriction ψ ≅
      derivedTensorFunctor (TwistEnd.bimodule T ρ) := by
  have h1 : ∀ c : C.A, ψ'.toAlgebraHom (ψ.toAlgebraHom c) = c := fun c ↦
    congrArg (fun g : C.Hom C ↦ g.toAlgebraHom c) h₁
  have h2 : ∀ s : S.A, ψ.toAlgebraHom (ψ'.toAlgebraHom s) = s := fun s ↦
    congrArg (fun g : S.Hom S ↦ g.toAlgebraHom s) h₂
  let Tp := TwistCol.push ψ T
  let P := TwistEnd.bimodule T ρ
  let Pp := TwistEnd.bimodule Tp ((TwistEnd.pushHom ψ T).comp ρ)
  let fwdM : restrictScalars ψ (TwistCol.module Tp) ⟶ TwistCol.module T :=
    { toFun :=
        { toFun := fun x ↦ ⟨fun i ↦ ψ'.toAlgebraHom (TwistCol.ent Tp x i), fun i ↦ by
            rw [← h1 (T.f i), ← map_mul]; exact congrArg ψ'.toAlgebraHom (x.2 i)⟩
          map_add' := fun _ _ ↦ TwistCol.ent_ext T (funext fun _ ↦ map_add _ _ _)
          map_smul' := fun _ _ ↦ TwistCol.ent_ext T (funext fun _ ↦ map_smul _ _ _) }
      map_smul := fun x c ↦ TwistCol.ent_ext T (funext fun i ↦ by
        change ψ'.toAlgebraHom (TwistCol.ent Tp x i * ψ.toAlgebraHom c) = ψ'.toAlgebraHom (TwistCol.ent Tp x i) * c
        rw [map_mul, h1])
      map_grading := fun _ _ hx i ↦ ψ'.map_grading _ _ (hx i)
      map_d := LinearMap.ext fun x ↦ TwistCol.ent_ext T (funext fun j ↦ by
        change ψ'.toAlgebraHom (∑ i, ψ.toAlgebraHom (T.δ j i) * TwistCol.ent Tp x i +
            TwistCol.sgn T j • S.d (TwistCol.ent Tp x j)) =
          ∑ i, T.δ j i * ψ'.toAlgebraHom (TwistCol.ent Tp x i) +
            TwistCol.sgn T j • C.d (ψ'.toAlgebraHom (TwistCol.ent Tp x j))
        rw [map_add, map_sum, map_zsmul, ψ'.map_d]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, h1]) }
  let invM : TwistCol.module T ⟶ restrictScalars ψ (TwistCol.module Tp) :=
    { toFun :=
        { toFun := fun x ↦ ⟨fun i ↦ ψ.toAlgebraHom (TwistCol.ent T x i), fun i ↦ by
            change ψ.toAlgebraHom (T.f i) * ψ.toAlgebraHom (TwistCol.ent T x i) = _
            rw [← map_mul, TwistCol.f_ent]⟩
          map_add' := fun _ _ ↦ TwistCol.ent_ext Tp (funext fun _ ↦ map_add _ _ _)
          map_smul' := fun _ _ ↦ TwistCol.ent_ext Tp (funext fun _ ↦ map_smul _ _ _) }
      map_smul := fun _ _ ↦ TwistCol.ent_ext Tp (funext fun _ ↦ map_mul _ _ _)
      map_grading := fun _ _ hx i ↦ ψ.map_grading _ _ (hx i)
      map_d := LinearMap.ext fun x ↦ TwistCol.ent_ext Tp (funext fun j ↦ by
        change ψ.toAlgebraHom (∑ i, T.δ j i * TwistCol.ent T x i + TwistCol.sgn T j • C.d (TwistCol.ent T x j)) =
          ∑ i, ψ.toAlgebraHom (T.δ j i) * ψ.toAlgebraHom (TwistCol.ent T x i) +
            TwistCol.sgn T j • S.d (ψ.toAlgebraHom (TwistCol.ent T x j))
        rw [map_add, map_sum, map_zsmul, ψ.map_d]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ map_mul _ _ _) }
  let objIso (X : DifferentialGradedModule.{0, 0, 0} A) :
      restrictScalars ψ (tensorObj Pp X) ≅ tensorObj P X := by
    let tFwd : BalancedBilinearMap X Pp (restrictScalars ψ' (tensorObj P X)) :=
      { toLinearMap := (tensorPure P X).toLinearMap.compl₂ fwdM.toFun
        map_grading := fun p q x y ↦ (tensorPure P X).map_grading p q x (fwdM.gradedMap q y)
        map_d := fun p x y ↦ by
          change (tensorObj P X).d ((tensorPure P X).toLinearMap x.1 (fwdM.toFun y)) =
            (tensorPure P X).toLinearMap (X.d x.1) (fwdM.toFun y) +
              (p.negOnePow : ℤ) • (tensorPure P X).toLinearMap x.1 (fwdM.toFun (Pp.rightModule.d y))
          rw [(tensorPure P X).map_d p x (fwdM.toFun y)]
          exact congrArg₂ (· + ·) rfl (congrArg ((p.negOnePow : ℤ) • ·)
            (congrArg ((tensorPure P X).toLinearMap x.1) (LinearMap.congr_fun fwdM.map_d y).symm))
        balance := fun p q n x y a ↦ by
          refine ((tensorPure P X).balance p q n x (fwdM.gradedMap q y) a).trans ?_
          exact congrArg ((tensorPure P X).toLinearMap x.1) (TwistCol.ent_ext T (funext fun j ↦ by
          change TwistCol.ent T _ j = ψ'.toAlgebraHom (TwistCol.ent Tp _ j)
          rw [twistEnd_action_eq T ρ n q a (fwdM.gradedMap q y),
            twistEnd_action_eq Tp ((TwistEnd.pushHom ψ T).comp ρ) n q a y]
          change ∑ i, TwistEnd.val T (ρ.toAlgebraHom a.1) j i * ψ'.toAlgebraHom (TwistCol.ent Tp y.1 i) =
            ψ'.toAlgebraHom (∑ i, ψ.toAlgebraHom (TwistEnd.val T (ρ.toAlgebraHom a.1) j i) * TwistCol.ent Tp y.1 i)
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, h1]))
        map_right := fun x y s ↦ by
          have hs : fwdM.toFun (Pp.rightModule.rmodule.smul (op s) y) =
              P.rightModule.rmodule.smul (op (ψ'.toAlgebraHom s)) (fwdM.toFun y) :=
            TwistCol.ent_ext T (funext fun i ↦ by
              change ψ'.toAlgebraHom (TwistCol.ent Tp y i * s) = ψ'.toAlgebraHom (TwistCol.ent Tp y i) * ψ'.toAlgebraHom s
              exact map_mul _ _ _)
          change (tensorPure P X).toLinearMap x (fwdM.toFun (Pp.rightModule.rmodule.smul (op s) y)) = _
          rw [hs]; exact (tensorPure P X).map_right x (fwdM.toFun y) (ψ'.toAlgebraHom s) }
    let fS := bimTensorLift Pp X (restrictScalars ψ' (tensorObj P X)) tFwd
    let hom : restrictScalars ψ (tensorObj Pp X) ⟶ tensorObj P X :=
      { toFun := fS.toFun
        map_smul := fun u c ↦ (fS.map_smul u (ψ.toAlgebraHom c)).trans (by
          change (tensorObj P X).rmodule.smul (op (ψ'.toAlgebraHom (ψ.toAlgebraHom c))) (fS.toFun u) = _
          rw [h1]; rfl)
        map_grading := fS.map_grading
        map_d := fS.map_d }
    let tInv : BalancedBilinearMap X P (restrictScalars ψ (tensorObj Pp X)) :=
      { toLinearMap := (tensorPure Pp X).toLinearMap.compl₂ invM.toFun
        map_grading := fun p q x y ↦ (tensorPure Pp X).map_grading p q x (invM.gradedMap q y)
        map_d := fun p x y ↦ by
          change (tensorObj Pp X).d ((tensorPure Pp X).toLinearMap x.1 (invM.toFun y)) =
            (tensorPure Pp X).toLinearMap (X.d x.1) (invM.toFun y) +
              (p.negOnePow : ℤ) • (tensorPure Pp X).toLinearMap x.1 (invM.toFun (P.rightModule.d y))
          rw [(tensorPure Pp X).map_d p x (invM.toFun y)]
          exact congrArg₂ (· + ·) rfl (congrArg ((p.negOnePow : ℤ) • ·)
            (congrArg ((tensorPure Pp X).toLinearMap x.1) (LinearMap.congr_fun invM.map_d y).symm))
        balance := fun p q n x y a ↦ by
          refine ((tensorPure Pp X).balance p q n x (invM.gradedMap q y) a).trans ?_
          exact congrArg ((tensorPure Pp X).toLinearMap x.1) (TwistCol.ent_ext Tp (funext fun j ↦ by
          change TwistCol.ent Tp _ j = ψ.toAlgebraHom (TwistCol.ent T _ j)
          rw [twistEnd_action_eq Tp ((TwistEnd.pushHom ψ T).comp ρ) n q a (invM.gradedMap q y),
            twistEnd_action_eq T ρ n q a y]
          change ∑ i, ψ.toAlgebraHom (TwistEnd.val T (ρ.toAlgebraHom a.1) j i) * ψ.toAlgebraHom (TwistCol.ent T y.1 i) =
            ψ.toAlgebraHom (∑ i, TwistEnd.val T (ρ.toAlgebraHom a.1) j i * TwistCol.ent T y.1 i)
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (map_mul _ _ _).symm))
        map_right := fun x y c ↦ by
          have hc' : invM.toFun (P.rightModule.rmodule.smul (op c) y) =
              Pp.rightModule.rmodule.smul (op (ψ.toAlgebraHom c)) (invM.toFun y) := invM.map_smul y c
          change (tensorPure Pp X).toLinearMap x (invM.toFun (P.rightModule.rmodule.smul (op c) y)) = _
          rw [hc']; exact (tensorPure Pp X).map_right x (invM.toFun y) (ψ.toAlgebraHom c) }
    let inv := bimTensorLift P X (restrictScalars ψ (tensorObj Pp X)) tInv
    refine { hom := hom, inv := inv, hom_inv_id := ?_, inv_hom_id := ?_ }
    · refine DifferentialGradedModule.Hom.ext (tensorObj_linearMap_ext Pp X _ _ fun x y ↦ ?_)
      change inv.toFun (fS.toFun ((tensorPure Pp X).toLinearMap x y)) = (tensorPure Pp X).toLinearMap x y
      rw [bimTensorLift_pure Pp X _ tFwd x y,
        show tFwd.toLinearMap x y = (tensorPure P X).toLinearMap x (fwdM.toFun y) from rfl,
        bimTensorLift_pure P X _ tInv x (fwdM.toFun y)]
      exact congrArg ((tensorPure Pp X).toLinearMap x) (TwistCol.ent_ext Tp (funext fun i ↦ h2 (TwistCol.ent Tp y i)))
    · refine DifferentialGradedModule.Hom.ext (tensorObj_linearMap_ext P X _ _ fun x y ↦ ?_)
      change fS.toFun (inv.toFun ((tensorPure P X).toLinearMap x y)) = (tensorPure P X).toLinearMap x y
      rw [bimTensorLift_pure P X _ tInv x y,
        show tInv.toLinearMap x y = (tensorPure Pp X).toLinearMap x (invM.toFun y) from rfl,
        bimTensorLift_pure Pp X _ tFwd x (invM.toFun y)]
      exact congrArg ((tensorPure P X).toLinearMap x) (TwistCol.ent_ext T (funext fun i ↦ h1 (TwistCol.ent T y i)))
  let atProj (X : DifferentialGradedModule.{0, 0, 0} A) (hX : kProj A X) :
      (derivedRestriction ψ).obj ((derivedTensorFunctor Pp).obj ((toDerivedCategory' A).obj X)) ≅
        (derivedTensorFunctor P).obj ((toDerivedCategory' A).obj X) :=
    (derivedRestriction ψ).mapIso (tensorDerivedIso Pp hX) ≪≫
      derivedRestrictionObjIso ψ (tensorObj Pp X) ≪≫
      (toDerivedCategory' C).mapIso (objIso X) ≪≫
      (tensorDerivedIso P hX).symm
  refine descendIso (kProjQ A) (NatIso.ofComponents (fun X ↦ atProj X.1 X.2) fun {X Y} f ↦ ?_)
  dsimp only [atProj, Functor.comp_map, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  have hnat_r := derivedRestrictionObjIso_natural ψ (tensorModuleHom A S Pp f.hom)
  have hnat_s : (restrictScalarsFunctor ψ).map (tensorModuleHom A S Pp f.hom) ≫ (objIso Y.1).hom =
      (objIso X.1).hom ≫ tensorModuleHom A C P f.hom := by
    refine DifferentialGradedModule.Hom.ext (tensorObj_linearMap_ext Pp X.1 _ _ fun x y ↦ ?_)
    have h1 : (tensorModuleHom A S Pp f.hom).toFun ((tensorPure Pp X.1).toLinearMap x y) =
        (tensorPure Pp Y.1).toLinearMap (f.hom.toFun x) y := tensorCompFunctor_map_pure' Pp f.hom x y
    have h2 : (tensorModuleHom A C P f.hom).toFun ((tensorPure P X.1).toLinearMap x (fwdM.toFun y)) =
        (tensorPure P Y.1).toLinearMap (f.hom.toFun x) (fwdM.toFun y) :=
      tensorCompFunctor_map_pure' P f.hom x (fwdM.toFun y)
    have hX : (objIso X.1).hom.toFun ((tensorPure Pp X.1).toLinearMap x y) = (tensorPure P X.1).toLinearMap x (fwdM.toFun y) :=
      bimTensorLift_pure Pp X.1 _ _ x y
    have hY : (objIso Y.1).hom.toFun ((tensorPure Pp Y.1).toLinearMap (f.hom.toFun x) y) =
        (tensorPure P Y.1).toLinearMap (f.hom.toFun x) (fwdM.toFun y) :=
      bimTensorLift_pure Pp Y.1 _ _ (f.hom.toFun x) y
    change (objIso Y.1).hom.toFun ((tensorModuleHom A S Pp f.hom).toFun ((tensorPure Pp X.1).toLinearMap x y)) =
      (tensorModuleHom A C P f.hom).toFun ((objIso X.1).hom.toFun ((tensorPure Pp X.1).toLinearMap x y))
    rw [h1, hY, hX, h2]
  rw [show (quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map ((kProj A).ι.map f)) =
      (toDerivedCategory' A).map f.hom from rfl,
    show (quasiIsomorphisms' C).Q.map ((toHomotopyCategory C).map (objIso Y.obj).hom) =
      (toDerivedCategory' C).map (objIso Y.obj).hom from rfl,
    show (quasiIsomorphisms' C).Q.map ((toHomotopyCategory C).map (objIso X.obj).hom) =
      (toDerivedCategory' C).map (objIso X.obj).hom from rfl]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, show (derivedTensorFunctor (TwistEnd.bimodule (TwistCol.push ψ T) ((TwistEnd.pushHom ψ T).comp ρ))).map
      ((toDerivedCategory' A).map f.hom) ≫ (tensorDerivedIso Pp Y.2).hom =
      (tensorDerivedIso Pp X.2).hom ≫ (toDerivedCategory' S).map (tensorModuleHom A S Pp f.hom) from
      tensorDerivedIso_natural Pp X.2 Y.2 f.hom, Functor.map_comp, Category.assoc]
  congr 1
  rw [← Category.assoc, hnat_r, Category.assoc,
    ← Category.assoc ((toDerivedCategory' C).map _), ← Functor.map_comp, hnat_s, Functor.map_comp, Category.assoc]
  congr 1; congr 1
  rw [← cancel_epi (tensorDerivedIso P X.2).hom, Iso.hom_inv_id_assoc,
    ← Category.assoc, ← tensorDerivedIso_natural _ X.2 Y.2, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma tensorModuleHom_pure' {A B : DifferentialGradedAlgebra.{0, 0} R} (P : Bimodule A B)
    {X Y : DifferentialGradedModule.{0, 0, 0} A} (f : X ⟶ Y) (x : X.M) (y : P.rightModule.M) :
    (tensorModuleHom A B P f).toFun ((tensorPure P X).toLinearMap x y) =
      (tensorPure P Y).toLinearMap (f.toFun x) y :=
  tensorCompFunctor_map_pure' P f x y

lemma derivedTensor_isEquiv_of_push_left {A A' C S : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : C.Hom S) (ψ' : S.Hom C) (h₁ : ψ'.comp ψ = C.idHom) (h₂ : ψ.comp ψ' = S.idHom)
    (φ : A.Hom A') (φ' : A'.Hom A) (k₁ : φ'.comp φ = A.idHom) (k₂ : φ.comp φ' = A'.idHom)
    (T : TwistCol.Data C ι) (ρ : A'.Hom (TwistEnd.dga T))
    (hP : (derivedTensorFunctor (TwistEnd.bimodule T ρ)).IsEquivalence) :
    (derivedTensorFunctor (TwistEnd.bimodule (TwistCol.push ψ T) (((TwistEnd.pushHom ψ T).comp ρ).comp φ))).IsEquivalence := by
  let P2m := TwistEnd.bimodule (TwistCol.push ψ T) ((TwistEnd.pushHom ψ T).comp ρ)
  have : (derivedRestriction ψ).IsEquivalence := (derivedRestrictionEquiv ψ ψ' h₁ h₂).isEquivalence_functor
  have : (derivedRestriction φ).IsEquivalence := (derivedRestrictionEquiv φ φ' k₁ k₂).isEquivalence_functor
  have eR : derivedTensorFunctor P2m ⋙ derivedRestriction ψ ≅ derivedTensorFunctor (TwistEnd.bimodule T ρ) :=
    derivedTensorFunctorPushIso ψ ψ' h₁ h₂ T ρ
  have : (derivedTensorFunctor P2m ⋙ derivedRestriction ψ).IsEquivalence :=
    Functor.isEquivalence_of_iso eR.symm
  have : (derivedTensorFunctor P2m).IsEquivalence :=
    Functor.isEquivalence_of_comp_right (derivedTensorFunctor P2m) (derivedRestriction ψ)
  have eL : derivedRestriction φ ⋙ derivedTensorFunctor (Bimodule.restrictLeft φ P2m) ≅ derivedTensorFunctor P2m :=
    derivedTensorFunctorRestrictLeftIso φ φ' k₁ k₂ P2m
  have : (derivedRestriction φ ⋙ derivedTensorFunctor (Bimodule.restrictLeft φ P2m)).IsEquivalence :=
    Functor.isEquivalence_of_iso eL.symm
  have : (derivedTensorFunctor (Bimodule.restrictLeft φ P2m)).IsEquivalence :=
    Functor.isEquivalence_of_comp_left (derivedRestriction φ) (derivedTensorFunctor (Bimodule.restrictLeft φ P2m))
  exact this

lemma derivedTensor_isEquiv_of_push_comp_inv {A A' C S : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : C.Hom S) (ψ' : S.Hom C) (h₁ : ψ'.comp ψ = C.idHom) (h₂ : ψ.comp ψ' = S.idHom)
    (φ : A.Hom A') (φ' : A'.Hom A) (k₁ : φ'.comp φ = A.idHom) (k₂ : φ.comp φ' = A'.idHom)
    (T : TwistCol.Data C ι) (ρ : A'.Hom (TwistEnd.dga T))
    (hP : (derivedTensorFunctor (TwistEnd.bimodule (TwistCol.push ψ T) ((TwistEnd.pushHom ψ T).comp (ρ.comp φ)))).IsEquivalence) :
    (derivedTensorFunctor (TwistEnd.bimodule T ρ)).IsEquivalence := by
  have : (derivedRestriction ψ).IsEquivalence := (derivedRestrictionEquiv ψ ψ' h₁ h₂).isEquivalence_functor
  have : (derivedRestriction φ).IsEquivalence := (derivedRestrictionEquiv φ φ' k₁ k₂).isEquivalence_functor
  have eR := derivedTensorFunctorPushIso ψ ψ' h₁ h₂ T (ρ.comp φ)
  have hreg : Bimodule.restrictLeft φ (TwistEnd.bimodule T ρ) = TwistEnd.bimodule T (ρ.comp φ) := rfl
  have : (derivedTensorFunctor (Bimodule.restrictLeft φ (TwistEnd.bimodule T ρ))).IsEquivalence := by
    rw [hreg]; exact Functor.isEquivalence_of_iso eR
  have eL := derivedTensorFunctorRestrictLeftIso φ φ' k₁ k₂ (TwistEnd.bimodule T ρ)
  exact Functor.isEquivalence_of_iso eL

end EquivTransport

/-! ## Section 3: Composite of coordinate twisted complexes vs. `commProd` -/

section CompCommProd

variable {R : Type} [CommRing R]

/-- Polymorphic isomorphism identifying `compTensor (TwistEnd.bimodule T₂ ρ₂)
(TwistEnd.bimodule T₁ ρ₁)` with `TwistEnd.bimodule (T₁.commProd T_R hc) ρ_prod`, sending
`gen₂ i₂ ⊗ gen₁ i₁` to `(-1)^(deg i₁ * deg i₂) • gen_prod (i₁, i₂)`. -/
def compTwistColCommProdIso {SV SB SU : DifferentialGradedAlgebra.{0, 0} R}
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (T₁ : TwistCol.Data SU ι₁) (T_R : TwistCol.Data SU ι₂) (hc : T₁.Commute T_R)
    (T₂ : TwistCol.Data SB ι₂) (hdeg₂ : ∀ i₂, T_R.deg i₂ = T₂.deg i₂)
    (ρ₁ : SB.Hom (TwistEnd.dga T₁)) (ρ₂ : SV.Hom (TwistEnd.dga T₂))
    (ρ_prod : SV.Hom (TwistEnd.dga (T₁.commProd T_R hc)))
    (hρ₁_f : ∀ i₂ j₁ k₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (T₂.f i₂)) j₁ k₁ =
      if j₁ = k₁ then T₁.f k₁ * T_R.f i₂ else 0)
    (hρ₁_δ : ∀ j₂ i₂ j₁ k₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (T₂.δ j₂ i₂)) j₁ k₁ =
      if j₁ = k₁ then ((T₁.deg k₁ * (T₂.deg i₂ - T₂.deg j₂ + 1)).negOnePow : ℤ) •
        (T₁.f k₁ * T_R.δ j₂ i₂) else 0)
    (hleft : ∀ (a : SV.A) (j₁ i₁ : ι₁) (j₂ i₂ : ι₂),
      TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistEnd.val T₂ (ρ₂.toAlgebraHom a) j₂ i₂)) j₁ i₁ =
        (((T₁.deg j₁ * T₂.deg j₂ + T₁.deg i₁ * T₂.deg i₂).negOnePow : ℤ)) •
          TwistEnd.val (T₁.commProd T_R hc) (ρ_prod.toAlgebraHom a) (j₁, j₂) (i₁, i₂)) :
    compTensor (TwistEnd.bimodule T₂ ρ₂) (TwistEnd.bimodule T₁ ρ₁) ≅
      TwistEnd.bimodule (T₁.commProd T_R hc) ρ_prod := by
  let P₁ := TwistEnd.bimodule T₁ ρ₁
  let P₂ := TwistEnd.bimodule T₂ ρ₂
  let Tp := T₁.commProd T_R hc
  let Pp := TwistEnd.bimodule Tp ρ_prod
  let ε : ι₁ → ι₂ → ℤ := fun j₁ j₂ ↦ ((T₁.deg j₁ * T₂.deg j₂).negOnePow : ℤ)
  have hε_sq : ∀ j₁ j₂, ε j₁ j₂ * ε j₁ j₂ = 1 := fun j₁ j₂ ↦ smc_sgn_sq _
  have hcut_fR : ∀ (i₂ : ι₂) (z : (TwistCol.module T₁).M) (j₁ : ι₁),
      TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom (T₂.f i₂)) z) j₁ =
        T_R.f i₂ * TwistCol.ent T₁ z j₁ := fun i₂ z j₁ ↦ by
    change ∑ k₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (T₂.f i₂)) j₁ k₁ * TwistCol.ent T₁ z k₁ = _
    simp only [hρ₁_f]
    rw [Finset.sum_eq_single j₁ (fun k₁ _ hk ↦ by simp [hk.symm]) (by simp), ite_eq_left rfl,
      ← hc.ff, mul_assoc, TwistCol.f_ent]
  have hmul_fR : ∀ (x : (TwistCol.module T₂).M) (y : (TwistCol.module T₁).M) (j₁ : ι₁) (j₂ : ι₂),
      T_R.f j₂ * TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x j₂)) y) j₁ =
        TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x j₂)) y) j₁ := fun x y j₁ j₂ ↦ by
    rw [← hcut_fR, ← TwistEnd.mulVec_mul,
      show ρ₁.toAlgebraHom (T₂.f j₂) * ρ₁.toAlgebraHom (TwistCol.ent T₂ x j₂) =
        ρ₁.toAlgebraHom (T₂.f j₂ * TwistCol.ent T₂ x j₂) from (map_mul ρ₁.toAlgebraHom _ _).symm,
      TwistCol.f_ent]
  have hcut_δR : ∀ (j₂ i₂ : ι₂) (z : (TwistCol.module T₁).M) (j₁ : ι₁),
      TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom (T₂.δ j₂ i₂)) z) j₁ =
        ((T₁.deg j₁ * (T₂.deg i₂ - T₂.deg j₂ + 1)).negOnePow : ℤ) •
          ((T₁.f j₁ * T_R.δ j₂ i₂) * TwistCol.ent T₁ z j₁) := fun j₂ i₂ z j₁ ↦ by
    change ∑ k₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (T₂.δ j₂ i₂)) j₁ k₁ * TwistCol.ent T₁ z k₁ = _
    simp only [hρ₁_δ]
    rw [Finset.sum_eq_single j₁ (fun k₁ _ hk ↦ by simp [hk.symm]) (by simp), ite_eq_left rfl,
      smul_mul_assoc]
  let mkCol : (TwistCol.module T₂).M → (TwistCol.module T₁).M → (TwistCol.module Tp).M := fun x y ↦
    ⟨fun j ↦ ε j.1 j.2 • TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x j.2)) y) j.1,
     fun ⟨j₁, j₂⟩ ↦ by
      change (T₁.f j₁ * T_R.f j₂) * (ε j₁ j₂ • _) = _
      rw [mul_smul_comm, mul_assoc, hmul_fR, TwistCol.f_ent]⟩
  have hmr : ∀ (x : P₂.rightModule.M) (y : P₁.rightModule.M) (u : SU.A),
      mkCol x (P₁.rightModule.rmodule.smul (op u) y) = Pp.rightModule.rmodule.smul (op u) (mkCol x y) :=
    fun x y u ↦ TwistCol.ent_ext Tp (funext fun ⟨j₁, j₂⟩ ↦ by
      change ε j₁ j₂ • ∑ k₁ : ι₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x j₂)) j₁ k₁ * (TwistCol.ent T₁ y k₁ * u) =
        (ε j₁ j₂ • ∑ k₁ : ι₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x j₂)) j₁ k₁ * TwistCol.ent T₁ y k₁) * u
      rw [smul_mul_assoc, Finset.sum_mul]
      exact congrArg (fun w : SU.A ↦ ε j₁ j₂ • w) (Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm))
  let t : BalancedBilinearMap P₂.rightModule P₁ Pp.rightModule :=
    { toLinearMap :=
        { toFun := fun x ↦
            { toFun := fun y ↦ mkCol x y
              map_add' := fun y₁ y₂ ↦ TwistCol.ent_ext Tp (funext fun ⟨j₁, j₂⟩ ↦ by
                change ε j₁ j₂ • ∑ k₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x j₂)) j₁ k₁ * (TwistCol.ent T₁ y₁ k₁ + TwistCol.ent T₁ y₂ k₁) =
                  ε j₁ j₂ • ∑ k₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x j₂)) j₁ k₁ * TwistCol.ent T₁ y₁ k₁ +
                  ε j₁ j₂ • ∑ k₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x j₂)) j₁ k₁ * TwistCol.ent T₁ y₂ k₁
                simp only [mul_add, Finset.sum_add_distrib, smul_add])
              map_smul' := fun r y ↦ TwistCol.ent_ext Tp (funext fun ⟨j₁, j₂⟩ ↦ by
                change ε j₁ j₂ • ∑ k₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x j₂)) j₁ k₁ * (r • TwistCol.ent T₁ y k₁) =
                  r • (ε j₁ j₂ • ∑ k₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x j₂)) j₁ k₁ * TwistCol.ent T₁ y k₁)
                rw [smul_comm r (ε j₁ j₂)]
                exact congrArg (fun u : SU.A ↦ ε j₁ j₂ • u)
                  ((Finset.sum_congr rfl fun k₁ _ ↦ mul_smul_comm r (TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x j₂)) j₁ k₁) (TwistCol.ent T₁ y k₁)).trans
                    Finset.smul_sum.symm)) }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ TwistCol.ent_ext Tp (funext fun ⟨j₁, j₂⟩ ↦ by
            change ε j₁ j₂ • TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x₁ j₂ + TwistCol.ent T₂ x₂ j₂)) y) j₁ =
              ε j₁ j₂ • TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x₁ j₂)) y) j₁ +
              ε j₁ j₂ • TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x₂ j₂)) y) j₁
            rw [map_add, TwistEnd.mulVec_add, TwistCol.ent_add, Pi.add_apply, smul_add])
          map_smul' := fun r x ↦ LinearMap.ext fun y ↦ TwistCol.ent_ext Tp (funext fun ⟨j₁, j₂⟩ ↦ by
            change ε j₁ j₂ • TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom (r • TwistCol.ent T₂ x j₂)) y) j₁ =
              r • (ε j₁ j₂ • TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x j₂)) y) j₁)
            rw [map_smul, smul_comm r (ε j₁ j₂)]
            exact congrArg (fun u : SU.A ↦ ε j₁ j₂ • u) (by
              change ∑ k₁, TwistEnd.val T₁ (r • ρ₁.toAlgebraHom (TwistCol.ent T₂ x j₂)) j₁ k₁ * TwistCol.ent T₁ y k₁ =
                r • ∑ k₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x j₂)) j₁ k₁ * TwistCol.ent T₁ y k₁
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun k₁ _ ↦ by
                rw [show TwistEnd.val T₁ (r • ρ₁.toAlgebraHom (TwistCol.ent T₂ x j₂)) j₁ k₁ =
                  r • TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x j₂)) j₁ k₁ from TwistEnd.val_smul T₁ r _ _ _,
                  smul_mul_assoc])) }
      map_grading := fun p q x y ⟨j₁, j₂⟩ ↦ by
        refine zsmul_mem (Submodule.sum_mem _ fun k₁ _ ↦ ?_) _
        have hm := SetLike.mul_mem_graded (ρ₁.map_grading (p - T₂.deg j₂) _ (x.2 j₂) j₁ k₁) (y.2 k₁)
        have hdeq : p - T₂.deg j₂ + T₁.deg k₁ - T₁.deg j₁ + (q - T₁.deg k₁) = p + q - (T₁.deg j₁ + T_R.deg j₂) := by
          rw [hdeg₂ j₂]; ring
        exact hdeq ▸ hm
      map_d := fun p x y ↦ TwistCol.ent_ext Tp (funext fun ⟨j₁, j₂⟩ ↦ by
        set a : SB.A := TwistCol.ent T₂ x.1 j₂
        have ha : a ∈ SB.grading (p - T₂.deg j₂) := x.2 j₂
        change ∑ i : ι₁ × ι₂, TwistCol.commProdDelta T₁ T_R (j₁, j₂) i * TwistCol.ent Tp (mkCol x.1 y) i +
            ((T₁.deg j₁ + T_R.deg j₂).negOnePow : ℤ) • SU.d (TwistCol.ent Tp (mkCol x.1 y) (j₁, j₂)) =
          ε j₁ j₂ • TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom (∑ i₂, T₂.δ j₂ i₂ * TwistCol.ent T₂ x.1 i₂ +
            TwistCol.sgn T₂ j₂ • SB.d a)) y) j₁ +
          (p.negOnePow : ℤ) • (ε j₁ j₂ • TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom a) ((TwistCol.module T₁).d y)) j₁)
        unfold TwistCol.commProdDelta
        simp only [add_mul, Finset.sum_add_distrib]
        have hs1 : (∑ i : ι₁ × ι₂, (if j₂ = i.2 then
              ((T_R.deg i.2 * (T₁.deg i.1 - T₁.deg j₁ + 1)).negOnePow : ℤ) • (T₁.δ j₁ i.1 * T_R.f i.2) else 0) *
              TwistCol.ent Tp (mkCol x.1 y) i) =
            (ε j₁ j₂ * ((T₂.deg j₂).negOnePow : ℤ)) •
              ∑ i₁ : ι₁, T₁.δ j₁ i₁ * TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom a) y) i₁ := by
          rw [Fintype.sum_prod_type, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [Finset.sum_eq_single j₂ (fun i₂ _ hi₂ ↦ by simp [hi₂.symm]) (by simp), ite_eq_left rfl]
          change (((T_R.deg j₂ * (T₁.deg i₁ - T₁.deg j₁ + 1)).negOnePow : ℤ) • (T₁.δ j₁ i₁ * T_R.f j₂)) *
            (ε i₁ j₂ • TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom a) y) i₁) = _
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, hmul_fR]
          congr 1; rw [← smc_sgn_add, ← smc_sgn_add, hdeg₂ j₂]
          exact smc_sgn_eq_of_even_sub ⟨T₁.deg i₁ * T₂.deg j₂ - T₁.deg j₁ * T₂.deg j₂, by ring⟩
        have hs2 : (∑ i : ι₁ × ι₂, (if j₁ = i.1 then
              ((T₁.deg i.1).negOnePow : ℤ) • (T₁.f i.1 * T_R.δ j₂ i.2) else 0) *
              TwistCol.ent Tp (mkCol x.1 y) i) =
            ε j₁ j₂ • ∑ i₂ : ι₂, TwistCol.ent T₁ (TwistEnd.mulVec T₁
              (ρ₁.toAlgebraHom (T₂.δ j₂ i₂ * TwistCol.ent T₂ x.1 i₂)) y) j₁ := by
          rw [Fintype.sum_prod_type,
            Finset.sum_eq_single j₁ (fun i₁ _ hi₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi₁.symm]) (by simp),
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
          rw [ite_eq_left rfl, map_mul, TwistEnd.mulVec_mul, hcut_δR]
          change (((T₁.deg j₁).negOnePow : ℤ) • (T₁.f j₁ * T_R.δ j₂ i₂)) * (ε j₁ i₂ • _) = ε j₁ j₂ • _ • _
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
          congr 1; rw [← smc_sgn_add, ← smc_sgn_add]
          exact smc_sgn_eq_of_even_sub ⟨0, by ring⟩
        have hmd := TwistEnd.mulVec_d T₁ (ρ₁.map_grading (p - T₂.deg j₂) a ha) y
        rw [show TwistEnd.dLin T₁ (ρ₁.toAlgebraHom a) = ρ₁.toAlgebraHom (SB.d a) from (ρ₁.map_d a).symm] at hmd
        have hmd_ent : TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom (SB.d a)) y) j₁ =
            TwistCol.ent T₁ ((TwistCol.module T₁).d (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom a) y)) j₁ -
              ((p - T₂.deg j₂).negOnePow : ℤ) •
                TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom a) ((TwistCol.module T₁).d y)) j₁ := by
          rw [hmd]; rfl
        rw [hs1, hs2, map_add, map_sum, map_zsmul, TwistEnd.mulVec_add, TwistEnd.mulVec_zsmul,
          TwistCol.ent_add, Pi.add_apply, TwistCol.ent_zsmul, Pi.smul_apply, hmd_ent]
        have hsum_mv : TwistCol.ent T₁ (TwistEnd.mulVec T₁ (∑ i₂ : ι₂, ρ₁.toAlgebraHom (T₂.δ j₂ i₂ * TwistCol.ent T₂ x.1 i₂)) y) j₁ =
            ∑ i₂ : ι₂, TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom (T₂.δ j₂ i₂ * TwistCol.ent T₂ x.1 i₂)) y) j₁ := by
          change ∑ k₁ : ι₁, TwistEnd.val T₁ (∑ i₂ : ι₂, ρ₁.toAlgebraHom (T₂.δ j₂ i₂ * TwistCol.ent T₂ x.1 i₂)) j₁ k₁ * TwistCol.ent T₁ y k₁ =
            ∑ i₂ : ι₂, ∑ k₁ : ι₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (T₂.δ j₂ i₂ * TwistCol.ent T₂ x.1 i₂)) j₁ k₁ * TwistCol.ent T₁ y k₁
          simp only [smc_val_sum T₁, Finset.sum_mul]; exact Finset.sum_comm
        rw [hsum_mv]
        change (ε j₁ j₂ * ((T₂.deg j₂).negOnePow : ℤ)) • ∑ i₁, _ +
            ε j₁ j₂ • ∑ i₂, _ +
            ((T₁.deg j₁ + T_R.deg j₂).negOnePow : ℤ) • SU.d (ε j₁ j₂ • TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom a) y) j₁) =
          ε j₁ j₂ • (∑ i₂, _ + ((T₂.deg j₂).negOnePow : ℤ) •
            ((∑ i₁, T₁.δ j₁ i₁ * TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom a) y) i₁ +
              ((T₁.deg j₁).negOnePow : ℤ) • SU.d (TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom a) y) j₁)) -
              ((p - T₂.deg j₂).negOnePow : ℤ) • TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom a) ((TwistCol.module T₁).d y)) j₁)) +
          (p.negOnePow : ℤ) • (ε j₁ j₂ • _)
        simp only [map_zsmul, smul_add, smul_sub, smul_smul, ← mul_assoc]
        rw [show ((T₁.deg j₁ + T_R.deg j₂).negOnePow : ℤ) * ε j₁ j₂ =
              ε j₁ j₂ * ((T₂.deg j₂).negOnePow : ℤ) * ((T₁.deg j₁).negOnePow : ℤ) by
            rw [← smc_sgn_add, ← smc_sgn_add, ← smc_sgn_add, hdeg₂ j₂]; congr 2; ring,
          show ε j₁ j₂ * ((T₂.deg j₂).negOnePow : ℤ) * ((p - T₂.deg j₂).negOnePow : ℤ) =
              (p.negOnePow : ℤ) * ε j₁ j₂ by
            rw [mul_assoc, ← smc_sgn_add, show T₂.deg j₂ + (p - T₂.deg j₂) = p by ring, mul_comm]]
        abel)
      balance := fun p q n x y b ↦ TwistCol.ent_ext Tp (funext fun ⟨j₁, j₂⟩ ↦ by
        rw [twistEnd_action_eq T₁ ρ₁ n q b y]
        change ε j₁ j₂ • TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x.1 j₂ * b.1)) y.1) j₁ =
          ε j₁ j₂ • TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x.1 j₂))
            (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom b.1) y.1)) j₁
        rw [map_mul, TwistEnd.mulVec_mul])
      map_right := hmr }
  let fwdM : (compTensor P₂ P₁).rightModule ⟶ Pp.rightModule := bimTensorLift P₁ P₂.rightModule Pp.rightModule t
  have hfwd_pure : ∀ x y, fwdM.toFun ((tensorPure P₁ P₂.rightModule).toLinearMap x y) = mkCol x y :=
    bimTensorLift_pure P₁ P₂.rightModule Pp.rightModule t
  let invFun : Pp.rightModule.M → (compTensor P₂ P₁).rightModule.M := fun z ↦
    ∑ p : ι₁ × ι₂, ε p.1 p.2 • (tensorPure P₁ P₂.rightModule).toLinearMap (TwistCol.gen T₂ p.2)
      (P₁.rightModule.rmodule.smul (op (TwistCol.ent Tp z p)) (TwistCol.gen T₁ p.1))
  have hfwd_inv : ∀ z, fwdM.toFun (invFun z) = z := fun z ↦ by
    dsimp only [invFun]
    rw [map_sum]
    refine TwistCol.ent_ext Tp (funext fun ⟨j₁, j₂⟩ ↦ ?_)
    rw [TwistCol.ent_sum, Finset.sum_apply]
    have hterm : ∀ p : ι₁ × ι₂, TwistCol.ent Tp (fwdM.toFun (ε p.1 p.2 • (tensorPure P₁ P₂.rightModule).toLinearMap
        (TwistCol.gen T₂ p.2) (P₁.rightModule.rmodule.smul (op (TwistCol.ent Tp z p)) (TwistCol.gen T₁ p.1)))) (j₁, j₂) =
        if p = (j₁, j₂) then TwistCol.ent Tp z (j₁, j₂) else 0 := fun ⟨p₁, p₂⟩ ↦ by
      rw [map_zsmul, hfwd_pure]
      change ε p₁ p₂ • (ε j₁ j₂ • ∑ k₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ (TwistCol.gen T₂ p₂) j₂)) j₁ k₁ *
        (TwistCol.ent T₁ (TwistCol.gen T₁ p₁) k₁ * TwistCol.ent Tp z (p₁, p₂))) = _
      rw [TwistCol.ent_gen, TwistCol.ent_gen]
      by_cases h2 : j₂ = p₂
      · subst h2
        rw [Pi.single_eq_same, Finset.sum_eq_single p₁
          (fun k₁ _ hk ↦ by rw [Pi.single_eq_of_ne hk, zero_mul, mul_zero]) (by simp),
          Pi.single_eq_same, hρ₁_f]
        by_cases h1 : p₁ = j₁
        · subst h1
          rw [ite_eq_left rfl, ite_eq_left rfl, smul_smul, hε_sq, one_zsmul,
            mul_assoc (T₁.f p₁), ← mul_assoc (T_R.f j₂) (T₁.f p₁), hc.ff,
            mul_assoc (T₁.f p₁) (T_R.f j₂), ← mul_assoc (T₁.f p₁) (T₁.f p₁), T₁.f_idem,
            ← mul_assoc (T₁.f p₁) (T_R.f j₂), show (T₁.f p₁ * T_R.f j₂) * TwistCol.ent Tp z (p₁, j₂) =
              TwistCol.ent Tp z (p₁, j₂) from z.2 (p₁, j₂)]
        · rw [ite_eq_right (Ne.symm h1), ite_eq_right (fun h ↦ (h1 (Prod.mk.inj h).1).elim), zero_mul, smul_zero, smul_zero]
      · rw [Pi.single_eq_of_ne h2, ite_eq_right (fun h ↦ (h2 (Prod.mk.inj h).2.symm).elim), map_zero]
        exact (congrArg (fun u : SU.A ↦ ε p₁ p₂ • ε j₁ j₂ • u) (Finset.sum_eq_zero fun _ _ ↦ by
          rw [smc_val_zero, zero_mul])).trans (by simp)
    simp_rw [hterm]
    rw [Finset.sum_eq_single (j₁, j₂) (fun _ _ h ↦ if_neg h) (by simp), ite_eq_left rfl]
  have hinv_lin : ∀ z₁ z₂, invFun (z₁ + z₂) = invFun z₁ + invFun z₂ := fun z₁ z₂ ↦ by
    dsimp only [invFun]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← smul_add, TwistCol.ent_add, Pi.add_apply, MulOpposite.op_add,
      show P₁.rightModule.rmodule.smul (op (TwistCol.ent Tp z₁ p) + op (TwistCol.ent Tp z₂ p)) (TwistCol.gen T₁ p.1) =
        P₁.rightModule.rmodule.smul (op (TwistCol.ent Tp z₁ p)) (TwistCol.gen T₁ p.1) +
          P₁.rightModule.rmodule.smul (op (TwistCol.ent Tp z₂ p)) (TwistCol.gen T₁ p.1) from
        P₁.rightModule.rmodule.add_smul _ _ _, map_add]
  have hinv_smul : ∀ (r : R) z, invFun (r • z) = r • invFun z := fun r z ↦ by
    dsimp only [invFun]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_comm]
    congr 1
    change (tensorPure P₁ P₂.rightModule).toLinearMap (TwistCol.gen T₂ p.2)
      (P₁.rightModule.rmodule.smul (op (r • TwistCol.ent Tp z p)) (TwistCol.gen T₁ p.1)) = _
    rw [show P₁.rightModule.rmodule.smul (op (r • TwistCol.ent Tp z p)) (TwistCol.gen T₁ p.1) =
        r • P₁.rightModule.rmodule.smul (op (TwistCol.ent Tp z p)) (TwistCol.gen T₁ p.1) from
      TwistCol.ent_ext T₁ (funext fun k₁ ↦ by
        change TwistCol.ent T₁ (TwistCol.gen T₁ p.1) k₁ * (r • TwistCol.ent Tp z p) =
          r • (TwistCol.ent T₁ (TwistCol.gen T₁ p.1) k₁ * TwistCol.ent Tp z p)
        exact mul_smul_comm r _ _), map_smul]
  have hinv_fwd_pure : ∀ x y, invFun (fwdM.toFun ((tensorPure P₁ P₂.rightModule).toLinearMap x y)) =
      (tensorPure P₁ P₂.rightModule).toLinearMap x y := by
    intro x y
    rw [hfwd_pure]
    dsimp only [invFun]
    have hbal : ∀ (j₂ : ι₂) (b : SB.A) (w : P₁.rightModule.M),
        (tensorPure P₁ P₂.rightModule).toLinearMap (TwistCol.gen T₂ j₂) (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom b) w) =
          (tensorPure P₁ P₂.rightModule).toLinearMap (P₂.rightModule.rmodule.smul (op b) (TwistCol.gen T₂ j₂)) w := by
      intro j₂ b w
      induction b using DirectSum.Decomposition.inductionOn SB.grading with
      | zero =>
        have h0 : TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom 0) w = 0 := by
          rw [map_zero]
          refine TwistCol.ent_ext T₁ (funext fun k₁ ↦ Finset.sum_eq_zero fun l₁ _ ↦ ?_)
          change TwistEnd.val T₁ (0 : (TwistEnd.dga T₁).A) k₁ l₁ * TwistCol.ent T₁ w l₁ = 0
          rw [smc_val_zero, zero_mul]
        rw [h0, map_zero, MulOpposite.op_zero,
          show P₂.rightModule.rmodule.smul 0 (TwistCol.gen T₂ j₂) = 0 from P₂.rightModule.rmodule.zero_smul _,
          map_zero]; rfl
      | add b₁ b₂ hb₁ hb₂ =>
        rw [show TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom (b₁ + b₂)) w =
            TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom b₁) w + TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom b₂) w from by
              rw [map_add, TwistEnd.mulVec_add], map_add, hb₁, hb₂, MulOpposite.op_add,
          show P₂.rightModule.rmodule.smul (op b₁ + op b₂) (TwistCol.gen T₂ j₂) =
            P₂.rightModule.rmodule.smul (op b₁) (TwistCol.gen T₂ j₂) +
              P₂.rightModule.rmodule.smul (op b₂) (TwistCol.gen T₂ j₂) from P₂.rightModule.rmodule.add_smul _ _ _,
          LinearMap.map_add, LinearMap.add_apply]
      | homogeneous b =>
        induction w using DirectSum.Decomposition.inductionOn P₁.rightModule.grading with
        | zero =>
          have h0w : TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom b.1) 0 = 0 :=
            TwistCol.ent_ext T₁ (funext fun k₁ ↦ Finset.sum_eq_zero fun l₁ _ ↦ mul_zero _)
          rw [h0w, map_zero, map_zero]
        | add w₁ w₂ hw₁ hw₂ =>
          have had : TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom b.1) (w₁ + w₂) =
              TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom b.1) w₁ + TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom b.1) w₂ :=
            (TwistEnd.leftModule T₁ ρ₁).smul_add b.1 w₁ w₂
          rw [had, map_add, hw₁, hw₂, map_add]
        | homogeneous w =>
          rw [← twistEnd_action_eq T₁ ρ₁ _ _ b w]
          exact ((tensorPure P₁ P₂.rightModule).balance (T₂.deg j₂) _ _
            ⟨TwistCol.gen T₂ j₂, (TwistCol.basis T₂).gen_mem j₂⟩ w b).symm
    rw [Fintype.sum_prod_type_right]
    have hinner : ∀ j₂ : ι₂,
        (∑ j₁ : ι₁, ε j₁ j₂ • (tensorPure P₁ P₂.rightModule).toLinearMap (TwistCol.gen T₂ j₂)
          (P₁.rightModule.rmodule.smul (op (TwistCol.ent Tp (mkCol x y) (j₁, j₂))) (TwistCol.gen T₁ j₁))) =
        (tensorPure P₁ P₂.rightModule).toLinearMap
          (P₂.rightModule.rmodule.smul (op (TwistCol.ent T₂ x j₂)) (TwistCol.gen T₂ j₂)) y := fun j₂ ↦ by
      rw [← hbal j₂ (TwistCol.ent T₂ x j₂) y]
      have hexp : ∀ j₁ : ι₁, ε j₁ j₂ • (tensorPure P₁ P₂.rightModule).toLinearMap (TwistCol.gen T₂ j₂)
            (P₁.rightModule.rmodule.smul (op (TwistCol.ent Tp (mkCol x y) (j₁, j₂))) (TwistCol.gen T₁ j₁)) =
          (tensorPure P₁ P₂.rightModule).toLinearMap (TwistCol.gen T₂ j₂)
            (P₁.rightModule.rmodule.smul (op (TwistCol.ent T₁ (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x j₂)) y) j₁))
              (TwistCol.gen T₁ j₁)) := fun j₁ ↦ by
        rw [← map_zsmul]
        refine congrArg ((tensorPure P₁ P₂.rightModule).toLinearMap (TwistCol.gen T₂ j₂)) ?_
        refine TwistCol.ent_ext T₁ (funext fun k₁ ↦ ?_)
        change ε j₁ j₂ • (TwistCol.ent T₁ (TwistCol.gen T₁ j₁) k₁ * (ε j₁ j₂ • _)) =
          TwistCol.ent T₁ (TwistCol.gen T₁ j₁) k₁ * _
        rw [mul_smul_comm, smul_smul, hε_sq, one_zsmul]; rfl
      simp_rw [hexp, ← map_sum]
      exact congrArg ((tensorPure P₁ P₂.rightModule).toLinearMap (TwistCol.gen T₂ j₂))
        ((TwistCol.basis T₁).expand (TwistEnd.mulVec T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x j₂)) y))
    simp_rw [hinner]
    rw [show (∑ j₂ : ι₂, (tensorPure P₁ P₂.rightModule).toLinearMap
        (P₂.rightModule.rmodule.smul (op (TwistCol.ent T₂ x j₂)) (TwistCol.gen T₂ j₂)) y) =
        (tensorPure P₁ P₂.rightModule).toLinearMap
          (∑ j₂ : ι₂, P₂.rightModule.rmodule.smul (op (TwistCol.ent T₂ x j₂)) (TwistCol.gen T₂ j₂)) y from
      (map_sum ((tensorPure P₁ P₂.rightModule).toLinearMap.flip y) _ _).symm]
    exact congrArg (fun u ↦ (tensorPure P₁ P₂.rightModule).toLinearMap u y) ((TwistCol.basis T₂).expand x)
  have hbij : Function.Bijective fwdM.toFun := by
    refine ⟨?_, fun z ↦ ⟨invFun z, hfwd_inv z⟩⟩
    have hinv_fwd : ∀ u, invFun (fwdM.toFun u) = u := by
      let eM := (tensorObj P₁ P₂.rightModule)
      let gLin : eM.M →ₗ[R] eM.M :=
        { toFun := fun u ↦ invFun (fwdM.toFun u)
          map_add' := fun u v ↦ by rw [map_add, hinv_lin]
          map_smul' := fun r u ↦ by rw [map_smul, hinv_smul]; rfl }
      exact fun u ↦ LinearMap.congr_fun (tensorObj_linearMap_ext P₁ P₂.rightModule gLin LinearMap.id
        fun x y ↦ hinv_fwd_pure x y) u
    intro u v huv
    rw [← hinv_fwd u, ← hinv_fwd v, huv]
  let isoM := dgModIsoOfBijective fwdM hbij
  have hmap_left : ∀ (n p : ℤ) (a : SV.grading n) (u : (compTensor P₂ P₁).rightModule.grading p),
      fwdM.toFun ((show (compTensor P₂ P₁).rightModule.grading (p + n) from
        ((compTensor P₂ P₁).leftAction.val.action n a).v p (p + n) (by omega) u) : (compTensor P₂ P₁).rightModule.M) =
        ((show Pp.rightModule.grading (p + n) from
          (Pp.leftAction.val.action n a).v p (p + n) (by omega) (fwdM.gradedMap p u)) : Pp.rightModule.M) := by
    intro n p a u
    have huL : ((show (compTensor P₂ P₁).rightModule.grading (p + n) from
        ((compTensor P₂ P₁).leftAction.val.action n a).v p (p + n) (by omega) u) : (compTensor P₂ P₁).rightModule.M) =
        leftActionTotal SV SU (compTensor P₂ P₁).rightModule (compTensor P₂ P₁).leftAction.val a.1 u.1 := by
      rw [LinearMap.congr_fun (leftActionTotal_apply SV SU (compTensor P₂ P₁).rightModule (compTensor P₂ P₁).leftAction.val n a) u.1]
      exact (totalizeCochain_apply_of_eq SU (compTensor P₂ P₁).rightModule n p (p + n) rfl
        ((compTensor P₂ P₁).leftAction.val.action n a) u).symm
    rw [huL, twistEnd_action_eq Tp ρ_prod n p a (fwdM.gradedMap p u)]
    let mulA : Pp.rightModule.M →ₗ[R] Pp.rightModule.M :=
      { toFun := fun z ↦ TwistEnd.mulVec Tp (ρ_prod.toAlgebraHom a.1) z
        map_add' := fun z₁ z₂ ↦ (TwistEnd.leftModule Tp ρ_prod).smul_add a.1 z₁ z₂
        map_smul' := fun r z ↦ TwistCol.ent_ext Tp (funext fun j ↦ by
          change ∑ i, TwistEnd.val Tp (ρ_prod.toAlgebraHom a.1) j i * (r • TwistCol.ent Tp z i) =
            r • ∑ i, TwistEnd.val Tp (ρ_prod.toAlgebraHom a.1) j i * TwistCol.ent Tp z i
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ mul_smul_comm r _ _) }
    refine LinearMap.congr_fun (tensorObj_linearMap_ext P₁ P₂.rightModule
      (fwdM.toFun.comp (leftActionTotal SV SU (compTensor P₂ P₁).rightModule (compTensor P₂ P₁).leftAction.val a.1))
      (mulA.comp fwdM.toFun) ?_) u.1
    intro x y
    change fwdM.toFun (leftActionTotal SV SU (compTensor P₂ P₁).rightModule (compTensor P₂ P₁).leftAction.val a.1
        ((tensorPure P₁ P₂.rightModule).toLinearMap x y)) =
      TwistEnd.mulVec Tp (ρ_prod.toAlgebraHom a.1) (fwdM.toFun ((tensorPure P₁ P₂.rightModule).toLinearMap x y))
    rw [compTensor_leftActionTotal_tensorPure P₂ P₁ a x y, hfwd_pure, hfwd_pure]
    have hact2 : leftActionTotal SV SB P₂.rightModule P₂.leftAction.val a.1 x =
        TwistEnd.mulVec T₂ (ρ₂.toAlgebraHom a.1) x := by
      induction x using DirectSum.Decomposition.inductionOn P₂.rightModule.grading with
      | zero => rw [map_zero]; exact ((TwistEnd.leftModule T₂ ρ₂).smul_zero a.1).symm
      | add x₁ x₂ hx₁ hx₂ => rw [map_add, hx₁, hx₂]; exact ((TwistEnd.leftModule T₂ ρ₂).smul_add a.1 x₁ x₂).symm
      | homogeneous x =>
        rw [LinearMap.congr_fun (leftActionTotal_apply SV SB P₂.rightModule P₂.leftAction.val n a) x.1,
          totalizeCochain_apply_of_eq SB P₂.rightModule n _ _ rfl _ x]
        exact twistEnd_action_eq T₂ ρ₂ n _ a x
    rw [hact2]
    refine TwistCol.ent_ext Tp (funext fun ⟨j₁, j₂⟩ ↦ ?_)
    change ε j₁ j₂ • ∑ i₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (∑ i₂, TwistEnd.val T₂ (ρ₂.toAlgebraHom a.1) j₂ i₂ * TwistCol.ent T₂ x i₂)) j₁ i₁ *
        TwistCol.ent T₁ y i₁ =
      ∑ i : ι₁ × ι₂, TwistEnd.val Tp (ρ_prod.toAlgebraHom a.1) (j₁, j₂) i *
        (ε i.1 i.2 • ∑ k₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x i.2)) i.1 k₁ * TwistCol.ent T₁ y k₁)
    rw [Fintype.sum_prod_type_right]
    simp only [map_sum, map_mul, smc_val_sum T₁, Finset.sum_mul, Finset.mul_sum,
      Finset.smul_sum, mul_smul_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    trans (∑ k₁ : ι₁, ∑ i₁ : ι₁, ε j₁ j₂ •
        ((TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistEnd.val T₂ (ρ₂.toAlgebraHom a.1) j₂ i₂)) j₁ i₁ *
          TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x i₂)) i₁ k₁) * TwistCol.ent T₁ y k₁))
    · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      change ε j₁ j₂ • ((∑ i₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistEnd.val T₂ (ρ₂.toAlgebraHom a.1) j₂ i₂)) j₁ i₁ *
          TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x i₂)) i₁ k₁) * TwistCol.ent T₁ y k₁) = _
      simp only [Finset.sum_mul, Finset.smul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [hleft a.1 j₁ i₁ j₂ i₂, smul_mul_assoc, smul_mul_assoc, smul_smul, ← smc_sgn_add]
      rw [mul_assoc]
      exact congrArg (fun c : ℤ ↦ c • (TwistEnd.val Tp (ρ_prod.toAlgebraHom a.1) (j₁, j₂) (i₁, i₂) *
        (TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistCol.ent T₂ x i₂)) i₁ k₁ * TwistCol.ent T₁ y k₁)))
        (smc_sgn_eq_of_even_sub ⟨T₁.deg j₁ * T₂.deg j₂, by ring⟩)
  have hinv_id : ∀ w : Pp.rightModule.M, fwdM.toFun (isoM.inv.toFun w) = w := fun w ↦
    congrArg (fun g : Pp.rightModule ⟶ Pp.rightModule ↦ g.toFun w) isoM.inv_hom_id
  refine
    { hom := { rightHom := isoM.hom, map_left := hmap_left }
      inv :=
        { rightHom := isoM.inv
          map_left := fun n p a z ↦ by
            apply hbij.1
            rw [hinv_id, hmap_left n p a (isoM.inv.gradedMap p z)]
            exact congrArg (fun z' : Pp.rightModule.grading p ↦
              ((show Pp.rightModule.grading (p + n) from (Pp.leftAction.val.action n a).v p (p + n) (by omega) z') : Pp.rightModule.M))
              (Subtype.ext (hinv_id z.1).symm) }
      hom_inv_id := Bimodule.Hom.ext isoM.hom_inv_id
      inv_hom_id := Bimodule.Hom.ext isoM.inv_hom_id }

end CompCommProd

/-! ## Section 4: First- and second-coordinate successors and the Lemma 4.3 lift -/

lemma twistColData_eq {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] {T₁ T₂ : TwistCol.Data A ι}
    (hdeg : ∀ i, T₁.deg i = T₂.deg i) (hf : ∀ i, T₁.f i = T₂.f i)
    (hδ : ∀ j i, T₁.δ j i = T₂.δ j i) : T₁ = T₂ := by
  cases T₁; cases T₂
  have hd : _ := funext hdeg
  have hfe : _ := funext hf
  have hδe : _ := funext fun j ↦ funext (hδ j)
  dsimp only at hd hfe hδe
  subst hd; subst hfe; subst hδe; rfl

lemma twistEnd_val_cast {R : Type} [CommRing R] {A B : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι] {T₁ T₂ : TwistCol.Data A ι} (h : T₁ = T₂)
    (ρ : B.Hom (TwistEnd.dga T₁)) (b : B.A) (j i : ι) :
    TwistEnd.val T₂ ((h ▸ ρ).toAlgebraHom b) j i = TwistEnd.val T₁ (ρ.toAlgebraHom b) j i := by
  subst h; rfl

lemma twistEnd_bimodule_cast {R : Type} [CommRing R] {A B : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι] {T₁ T₂ : TwistCol.Data A ι} (h : T₁ = T₂)
    (ρ : B.Hom (TwistEnd.dga T₁)) :
    TwistEnd.bimodule T₂ (h ▸ ρ) = TwistEnd.bimodule T₁ ρ := by
  subst h; rfl

/-- Auxiliary `SV.Hom (TwistEnd.dga (T₁.commProd T_R hc))` induced by `ρ₂` followed by `ρ₁`. -/
def compTwistEndHom {R : Type} [CommRing R] {SV SB SU : DifferentialGradedAlgebra.{0, 0} R}
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (T₁ : TwistCol.Data SU ι₁) (T_R : TwistCol.Data SU ι₂) (hc : T₁.Commute T_R)
    (T₂ : TwistCol.Data SB ι₂) (hdeg₂ : ∀ i₂, T_R.deg i₂ = T₂.deg i₂)
    (ρ₁ : SB.Hom (TwistEnd.dga T₁)) (ρ₂ : SV.Hom (TwistEnd.dga T₂))
    (hρ₁_f : ∀ i₂ j₁ k₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (T₂.f i₂)) j₁ k₁ =
      if j₁ = k₁ then T₁.f k₁ * T_R.f i₂ else 0)
    (hρ₁_δ : ∀ j₂ i₂ j₁ k₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (T₂.δ j₂ i₂)) j₁ k₁ =
      if j₁ = k₁ then ((T₁.deg k₁ * (T₂.deg i₂ - T₂.deg j₂ + 1)).negOnePow : ℤ) •
        (T₁.f k₁ * T_R.δ j₂ i₂) else 0) :
    SV.Hom (TwistEnd.dga (T₁.commProd T_R hc)) := by
  let Tp := T₁.commProd T_R hc
  let ε : ι₁ → ι₂ → ℤ := fun j₁ j₂ ↦ ((T₁.deg j₁ * T₂.deg j₂).negOnePow : ℤ)
  have hε_sq : ∀ j₁ j₂, ε j₁ j₂ * ε j₁ j₂ = 1 := fun j₁ j₂ ↦ smc_sgn_sq _
  let entry : SV.A → ι₁ × ι₂ → ι₁ × ι₂ → SU.A := fun a j i ↦
    (ε j.1 j.2 * ε i.1 i.2) •
      TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistEnd.val T₂ (ρ₂.toAlgebraHom a) j.2 i.2)) j.1 i.1
  let toMat : SV.A → TwistEnd.Mat Tp := fun a ↦
    ⟨Matrix.of (entry a), fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ by
      dsimp only [Matrix.of_apply, entry, Tp, TwistCol.Data.commProd]
      have hL_f : T_R.f j₂ * TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistEnd.val T₂ (ρ₂.toAlgebraHom a) j₂ i₂)) j₁ i₁ =
          TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistEnd.val T₂ (ρ₂.toAlgebraHom a) j₂ i₂)) j₁ i₁ := by
        have h := congrArg (fun b ↦ TwistEnd.val T₁ (ρ₁.toAlgebraHom b) j₁ i₁) ((ρ₂.toAlgebraHom a).cut j₂ i₂).1
        rw [map_mul] at h
        refine (Eq.trans ?_ h)
        change T_R.f j₂ * _ = ∑ k₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (T₂.f j₂)) j₁ k₁ * _
        simp only [hρ₁_f]
        rw [Finset.sum_eq_single j₁ (fun k₁ _ hk ↦ by simp [hk.symm]) (by simp), ite_eq_left rfl,
          ← hc.ff, mul_assoc, ((ρ₁.toAlgebraHom _).cut j₁ i₁).1]
      have hR_f : TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistEnd.val T₂ (ρ₂.toAlgebraHom a) j₂ i₂)) j₁ i₁ * T_R.f i₂ =
          TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistEnd.val T₂ (ρ₂.toAlgebraHom a) j₂ i₂)) j₁ i₁ := by
        have h := congrArg (fun b ↦ TwistEnd.val T₁ (ρ₁.toAlgebraHom b) j₁ i₁) ((ρ₂.toAlgebraHom a).cut j₂ i₂).2
        rw [map_mul] at h
        refine (Eq.trans ?_ h)
        change _ * T_R.f i₂ = ∑ k₁, _ * TwistEnd.val T₁ (ρ₁.toAlgebraHom (T₂.f i₂)) k₁ i₁
        simp only [hρ₁_f]
        rw [Finset.sum_eq_single i₁ (fun k₁ _ hk ↦ by simp [hk]) (by simp), ite_eq_left rfl,
          ← mul_assoc, ((ρ₁.toAlgebraHom _).cut j₁ i₁).2]
      constructor
      · rw [mul_smul_comm, mul_assoc, hL_f, ((ρ₁.toAlgebraHom _).cut j₁ i₁).1]
      · rw [smul_mul_assoc, ← mul_assoc, ((ρ₁.toAlgebraHom _).cut j₁ i₁).2, hR_f]⟩
  have hρ₁_d := fun (b : SB.A) j₁ l₁ ↦ congrArg (fun M ↦ TwistEnd.val T₁ M j₁ l₁) (ρ₁.map_d b)
  have hρ₂_d := fun (a : SV.A) j₂ l₂ ↦ congrArg (fun M ↦ TwistEnd.val T₂ M j₂ l₂) (ρ₂.map_d a)
  refine
    { toAlgebraHom :=
        { toFun := toMat
          map_one' := TwistEnd.ext Tp fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ by
            change entry 1 (j₁, j₂) (i₁, i₂) = Matrix.diagonal Tp.f (j₁, j₂) (i₁, i₂)
            dsimp only [entry]
            rw [map_one]
            change (ε j₁ j₂ * ε i₁ i₂) • TwistEnd.val T₁ (ρ₁.toAlgebraHom (Matrix.diagonal T₂.f j₂ i₂)) j₁ i₁ = _
            by_cases h2 : j₂ = i₂
            · subst h2
              rw [Matrix.diagonal_apply_eq, hρ₁_f]
              by_cases h1 : j₁ = i₁
              · subst h1; rw [ite_eq_left rfl, hε_sq, one_zsmul, Matrix.diagonal_apply_eq]; rfl
              · rw [if_neg h1, smul_zero, Matrix.diagonal_apply_ne _ (fun h ↦ h1 (Prod.mk.inj h).1)]
            · rw [Matrix.diagonal_apply_ne _ h2, map_zero, Matrix.diagonal_apply_ne _ (fun h ↦ h2 (Prod.mk.inj h).2),
                smc_val_zero, smul_zero]
          map_mul' := fun a b ↦ TwistEnd.ext Tp fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ by
            change entry (a * b) (j₁, j₂) (i₁, i₂) = ∑ k : ι₁ × ι₂, entry a (j₁, j₂) k * entry b k (i₁, i₂)
            dsimp only [entry]
            rw [map_mul, Fintype.sum_prod_type_right]
            change (ε j₁ j₂ * ε i₁ i₂) • TwistEnd.val T₁ (ρ₁.toAlgebraHom (∑ k₂, TwistEnd.val T₂ (ρ₂.toAlgebraHom a) j₂ k₂ *
              TwistEnd.val T₂ (ρ₂.toAlgebraHom b) k₂ i₂)) j₁ i₁ =
              ∑ k₂, ∑ k₁, (ε j₁ j₂ * ε k₁ k₂) • TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistEnd.val T₂ (ρ₂.toAlgebraHom a) j₂ k₂)) j₁ k₁ *
                ((ε k₁ k₂ * ε i₁ i₂) • TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistEnd.val T₂ (ρ₂.toAlgebraHom b) k₂ i₂)) k₁ i₁)
            rw [map_sum, smc_val_sum T₁, Finset.smul_sum]
            refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
            rw [map_mul]
            change (ε j₁ j₂ * ε i₁ i₂) • ∑ k₁ : ι₁,
                TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistEnd.val T₂ (ρ₂.toAlgebraHom a) j₂ k₂)) j₁ k₁ *
                TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistEnd.val T₂ (ρ₂.toAlgebraHom b) k₂ i₂)) k₁ i₁ =
              ∑ k₁ : ι₁, _
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
            rw [smul_mul_assoc, mul_smul_comm, smul_smul]
            congr 1
            have : ε j₁ j₂ * ε k₁ k₂ * (ε k₁ k₂ * ε i₁ i₂) = ε j₁ j₂ * ε i₁ i₂ * (ε k₁ k₂ * ε k₁ k₂) := by ring
            rw [this, hε_sq, mul_one]
          map_zero' := TwistEnd.ext Tp fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ by
            change (ε j₁ j₂ * ε i₁ i₂) • TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistEnd.val T₂ (ρ₂.toAlgebraHom 0) j₂ i₂)) j₁ i₁ = 0
            rw [map_zero, smc_val_zero, map_zero, smc_val_zero, smul_zero]
          map_add' := fun a b ↦ TwistEnd.ext Tp fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ by
            change (ε j₁ j₂ * ε i₁ i₂) • TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistEnd.val T₂ (ρ₂.toAlgebraHom (a + b)) j₂ i₂)) j₁ i₁ =
              entry a (j₁, j₂) (i₁, i₂) + entry b (j₁, j₂) (i₁, i₂)
            rw [map_add, TwistEnd.val_add, map_add, TwistEnd.val_add, smul_add]
          commutes' := fun r ↦ TwistEnd.ext Tp fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ by
            change entry (algebraMap R SV.A r) (j₁, j₂) (i₁, i₂) = r • Matrix.diagonal Tp.f (j₁, j₂) (i₁, i₂)
            rw [Algebra.algebraMap_eq_smul_one]
            dsimp only [entry]
            rw [map_smul, TwistEnd.val_smul, map_smul, TwistEnd.val_smul, map_one, smul_comm (ε j₁ j₂ * ε i₁ i₂) r]
            congr 1
            change (ε j₁ j₂ * ε i₁ i₂) • TwistEnd.val T₁ (ρ₁.toAlgebraHom (Matrix.diagonal T₂.f j₂ i₂)) j₁ i₁ = _
            by_cases h2 : j₂ = i₂
            · subst h2
              rw [Matrix.diagonal_apply_eq, hρ₁_f]
              by_cases h1 : j₁ = i₁
              · subst h1; rw [ite_eq_left rfl, hε_sq, one_zsmul, Matrix.diagonal_apply_eq]; rfl
              · rw [if_neg h1, smul_zero, Matrix.diagonal_apply_ne _ (fun h ↦ h1 (Prod.mk.inj h).1)]
            · rw [Matrix.diagonal_apply_ne _ h2, map_zero, Matrix.diagonal_apply_ne _ (fun h ↦ h2 (Prod.mk.inj h).2),
                smc_val_zero, smul_zero] }
      map_grading := fun m a ha ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ by
        refine zsmul_mem ?_ _
        have hm := ρ₁.map_grading _ _ (ρ₂.map_grading m a ha j₂ i₂) j₁ i₁
        have hd : m + T₂.deg i₂ - T₂.deg j₂ + T₁.deg i₁ - T₁.deg j₁ =
            m + (T₁.deg i₁ + T_R.deg i₂) - (T₁.deg j₁ + T_R.deg j₂) := by
          rw [hdeg₂ i₂, hdeg₂ j₂]; ring
        exact hd ▸ hm
      map_d := fun a ↦ by
        let f : SV.A →ₗ[R] (TwistEnd.dga Tp).A :=
          { toFun := toMat
            map_add' := fun u v ↦ TwistEnd.ext Tp fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ by
              change (ε j₁ j₂ * ε i₁ i₂) • TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistEnd.val T₂ (ρ₂.toAlgebraHom (u + v)) j₂ i₂)) j₁ i₁ =
                entry u (j₁, j₂) (i₁, i₂) + entry v (j₁, j₂) (i₁, i₂)
              rw [map_add, TwistEnd.val_add, map_add, TwistEnd.val_add, smul_add]
            map_smul' := fun r u ↦ TwistEnd.ext Tp fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ by
              change (ε j₁ j₂ * ε i₁ i₂) • TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistEnd.val T₂ (ρ₂.toAlgebraHom (r • u)) j₂ i₂)) j₁ i₁ =
                r • entry u (j₁, j₂) (i₁, i₂)
              rw [map_smul, TwistEnd.val_smul, map_smul, TwistEnd.val_smul, smul_comm] }
        refine LinearMap.congr_fun (show f.comp SV.d = (TwistEnd.dga Tp).d.comp f from LinearMap.ext fun b ↦ ?_) a
        induction b using DirectSum.Decomposition.inductionOn SV.grading with
        | zero => simp
        | add x y hx hy => rw [map_add, hx, hy, ← map_add]
        | @homogeneous m a =>
          refine TwistEnd.ext Tp fun ⟨j₁, j₂⟩ ⟨l₁, l₂⟩ ↦ ?_
          set M := TwistEnd.val T₂ (ρ₂.toAlgebraHom a.1)
          have hM : ∀ u v, M u v ∈ SB.grading (m + T₂.deg v - T₂.deg u) := ρ₂.map_grading m a.1 a.2
          have hN : ∀ u v r c, TwistEnd.val T₁ (ρ₁.toAlgebraHom (M u v)) r c ∈
              SU.grading (m + T₂.deg v - T₂.deg u + T₁.deg c - T₁.deg r) :=
            fun u v r c ↦ ρ₁.map_grading _ _ (hM u v) r c
          change entry (SV.d a.1) (j₁, j₂) (l₁, l₂) = TwistEnd.dFun Tp (toMat a.1) (j₁, j₂) (l₁, l₂)
          dsimp only [entry]
          rw [hρ₂_d a.1 j₂ l₂]
          change (ε j₁ j₂ * ε l₁ l₂) • TwistEnd.val T₁ (ρ₁.toAlgebraHom
              (∑ i₂, T₂.δ j₂ i₂ * M i₂ l₂ + TwistCol.sgn T₂ j₂ • SB.d (M j₂ l₂) -
                ∑ i₂, (TwistCol.sgn T₂ j₂ * TwistCol.sgn T₂ i₂) • (signTwist SB (M j₂ i₂) * T₂.δ i₂ l₂))) j₁ l₁ =
            ∑ i : ι₁ × ι₂, Tp.δ (j₁, j₂) i * entry a.1 i (l₁, l₂) +
              TwistCol.sgn Tp (j₁, j₂) • SU.d (entry a.1 (j₁, j₂) (l₁, l₂)) -
            ∑ i : ι₁ × ι₂, (TwistCol.sgn Tp (j₁, j₂) * TwistCol.sgn Tp i) •
              (signTwist SU (entry a.1 (j₁, j₂) i) * Tp.δ i (l₁, l₂))
          have hcutL_δ : ∀ i₂, TwistEnd.val T₁ (ρ₁.toAlgebraHom (T₂.δ j₂ i₂ * M i₂ l₂)) j₁ l₁ =
              ((T₁.deg j₁ * (T₂.deg i₂ - T₂.deg j₂ + 1)).negOnePow : ℤ) •
                ((T₁.f j₁ * T_R.δ j₂ i₂) * TwistEnd.val T₁ (ρ₁.toAlgebraHom (M i₂ l₂)) j₁ l₁) := fun i₂ ↦ by
            rw [map_mul]
            change ∑ k₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (T₂.δ j₂ i₂)) j₁ k₁ * _ = _
            simp only [hρ₁_δ]
            rw [Finset.sum_eq_single j₁ (fun k₁ _ hk ↦ by simp [hk.symm]) (by simp), ite_eq_left rfl, smul_mul_assoc]
          have hcutR_δ : ∀ i₂, TwistEnd.val T₁ (ρ₁.toAlgebraHom (M j₂ i₂ * T₂.δ i₂ l₂)) j₁ l₁ =
              ((T₁.deg l₁ * (T₂.deg l₂ - T₂.deg i₂ + 1)).negOnePow : ℤ) •
                (TwistEnd.val T₁ (ρ₁.toAlgebraHom (M j₂ i₂)) j₁ l₁ * (T₁.f l₁ * T_R.δ i₂ l₂)) := fun i₂ ↦ by
            rw [map_mul]
            change ∑ k₁, _ * TwistEnd.val T₁ (ρ₁.toAlgebraHom (T₂.δ i₂ l₂)) k₁ l₁ = _
            simp only [hρ₁_δ]
            rw [Finset.sum_eq_single l₁ (fun k₁ _ hk ↦ by simp [hk]) (by simp), ite_eq_left rfl, mul_smul_comm]
          have hcutL_f : ∀ i₁, T_R.f j₂ * TwistEnd.val T₁ (ρ₁.toAlgebraHom (M j₂ l₂)) i₁ l₁ =
              TwistEnd.val T₁ (ρ₁.toAlgebraHom (M j₂ l₂)) i₁ l₁ := fun i₁ ↦ by
            have h := congrArg (fun b ↦ TwistEnd.val T₁ (ρ₁.toAlgebraHom b) i₁ l₁) ((ρ₂.toAlgebraHom a.1).cut j₂ l₂).1
            rw [map_mul] at h
            refine Eq.trans ?_ h
            change T_R.f j₂ * _ = ∑ k₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (T₂.f j₂)) i₁ k₁ * _
            simp only [hρ₁_f]
            rw [Finset.sum_eq_single i₁ (fun k₁ _ hk ↦ by simp [hk.symm]) (by simp), ite_eq_left rfl,
              ← hc.ff, mul_assoc, ((ρ₁.toAlgebraHom _).cut i₁ l₁).1]
          have hcutR_f : ∀ i₁, TwistEnd.val T₁ (ρ₁.toAlgebraHom (M j₂ l₂)) j₁ i₁ * T_R.f l₂ =
              TwistEnd.val T₁ (ρ₁.toAlgebraHom (M j₂ l₂)) j₁ i₁ := fun i₁ ↦ by
            have h := congrArg (fun b ↦ TwistEnd.val T₁ (ρ₁.toAlgebraHom b) j₁ i₁) ((ρ₂.toAlgebraHom a.1).cut j₂ l₂).2
            rw [map_mul] at h
            refine Eq.trans ?_ h
            change _ * T_R.f l₂ = ∑ k₁, _ * TwistEnd.val T₁ (ρ₁.toAlgebraHom (T₂.f l₂)) k₁ i₁
            simp only [hρ₁_f]
            rw [Finset.sum_eq_single i₁ (fun k₁ _ hk ↦ by simp [hk]) (by simp), ite_eq_left rfl,
              ← mul_assoc, ((ρ₁.toAlgebraHom _).cut j₁ i₁).2]
          rw [show TwistEnd.val T₁ (ρ₁.toAlgebraHom
              (∑ i₂ : ι₂, T₂.δ j₂ i₂ * M i₂ l₂ + TwistCol.sgn T₂ j₂ • SB.d (M j₂ l₂) -
                ∑ i₂ : ι₂, (TwistCol.sgn T₂ j₂ * TwistCol.sgn T₂ i₂) • (signTwist SB (M j₂ i₂) * T₂.δ i₂ l₂))) j₁ l₁ =
              (∑ i₂ : ι₂, TwistEnd.val T₁ (ρ₁.toAlgebraHom (T₂.δ j₂ i₂ * M i₂ l₂)) j₁ l₁) +
                TwistCol.sgn T₂ j₂ • TwistEnd.val T₁ (ρ₁.toAlgebraHom (SB.d (M j₂ l₂))) j₁ l₁ -
              ∑ i₂ : ι₂, (TwistCol.sgn T₂ j₂ * TwistCol.sgn T₂ i₂) •
                TwistEnd.val T₁ (ρ₁.toAlgebraHom (signTwist SB (M j₂ i₂) * T₂.δ i₂ l₂)) j₁ l₁ by
            simp only [map_sub, map_add, map_sum, map_zsmul]
            rw [show TwistEnd.val T₁ (_ + _ - _) j₁ l₁ = TwistEnd.val T₁ _ j₁ l₁ + TwistEnd.val T₁ _ j₁ l₁ - TwistEnd.val T₁ _ j₁ l₁ from rfl,
              smc_val_sum T₁, smc_val_sum T₁]
            rfl]
          simp only [hρ₁_d (M j₂ l₂) j₁ l₁, TwistEnd.dFun, signTwist_of_mem SB (hM _ _), smul_mul_assoc,
            map_zsmul, TwistEnd.val_zsmul, hcutL_δ, hcutR_δ]
          change (ε j₁ j₂ * ε l₁ l₂) • ((∑ i₂ : ι₂, _) + TwistCol.sgn T₂ j₂ •
              ((∑ i₁ : ι₁, T₁.δ j₁ i₁ * TwistEnd.val T₁ (ρ₁.toAlgebraHom (M j₂ l₂)) i₁ l₁ +
                TwistCol.sgn T₁ j₁ • SU.d (TwistEnd.val T₁ (ρ₁.toAlgebraHom (M j₂ l₂)) j₁ l₁)) -
                ∑ i₁ : ι₁, (TwistCol.sgn T₁ j₁ * TwistCol.sgn T₁ i₁) •
                  (signTwist SU (TwistEnd.val T₁ (ρ₁.toAlgebraHom (M j₂ l₂)) j₁ i₁) * T₁.δ i₁ l₁)) -
              ∑ i₂ : ι₂, _) = _
          simp only [signTwist_of_mem SU (hN _ _ _ _), entry, map_zsmul,
            show Tp.δ = TwistCol.commProdDelta T₁ T_R from rfl]
          unfold TwistCol.commProdDelta
          simp only [add_mul (R := SU.A), mul_add (R := SU.A), smul_add, smul_sub, Finset.sum_add_distrib,
            Fintype.sum_prod_type]
          have hL1 : (∑ i₁, ∑ i₂, (if j₂ = i₂ then
                ((T_R.deg i₂ * (T₁.deg i₁ - T₁.deg j₁ + 1)).negOnePow : ℤ) • (T₁.δ j₁ i₁ * T_R.f i₂) else 0) *
                ((ε i₁ i₂ * ε l₁ l₂) • TwistEnd.val T₁ (ρ₁.toAlgebraHom (M i₂ l₂)) i₁ l₁)) =
              ∑ i₁, ((ε j₁ j₂ * ε l₁ l₂) * TwistCol.sgn T₂ j₂) •
                (T₁.δ j₁ i₁ * TwistEnd.val T₁ (ρ₁.toAlgebraHom (M j₂ l₂)) i₁ l₁) := by
            refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
            rw [Finset.sum_eq_single j₂ (fun i₂ _ hi₂ ↦ by simp [hi₂.symm]) (by simp), ite_eq_left rfl,
              smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, hcutL_f]
            congr 1; simp only [ε, TwistCol.sgn, ← smc_sgn_add, hdeg₂ j₂]
            exact smc_sgn_eq_of_even_sub ⟨T₁.deg i₁ * T₂.deg j₂ - T₁.deg j₁ * T₂.deg j₂, by ring⟩
          have hL2 : (∑ i₁, ∑ i₂, (if j₁ = i₁ then
                ((T₁.deg i₁).negOnePow : ℤ) • (T₁.f i₁ * T_R.δ j₂ i₂) else 0) *
                ((ε i₁ i₂ * ε l₁ l₂) • TwistEnd.val T₁ (ρ₁.toAlgebraHom (M i₂ l₂)) i₁ l₁)) =
              ∑ i₂, ((ε j₁ j₂ * ε l₁ l₂) * ((T₁.deg j₁ * (T₂.deg i₂ - T₂.deg j₂ + 1)).negOnePow : ℤ)) •
                ((T₁.f j₁ * T_R.δ j₂ i₂) * TwistEnd.val T₁ (ρ₁.toAlgebraHom (M i₂ l₂)) j₁ l₁) := by
            rw [Finset.sum_eq_single j₁ (fun i₁ _ hi₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi₁.symm]) (by simp)]
            refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
            rw [ite_eq_left rfl, smul_mul_assoc, mul_smul_comm, smul_smul]
            congr 1; simp only [ε, ← smc_sgn_add]
            exact smc_sgn_eq_of_even_sub ⟨0, by ring⟩
          have hR1 : (∑ i₁, ∑ i₂, (TwistCol.sgn Tp (j₁, j₂) * TwistCol.sgn Tp (i₁, i₂)) •
                ((ε j₁ j₂ * ε i₁ i₂) • (((m + T₂.deg i₂ - T₂.deg j₂ + T₁.deg i₁ - T₁.deg j₁).negOnePow : ℤ) •
                  TwistEnd.val T₁ (ρ₁.toAlgebraHom (M j₂ i₂)) j₁ i₁) *
                (if i₂ = l₂ then ((T_R.deg l₂ * (T₁.deg l₁ - T₁.deg i₁ + 1)).negOnePow : ℤ) • (T₁.δ i₁ l₁ * T_R.f l₂) else 0))) =
              ∑ i₁, ((ε j₁ j₂ * ε l₁ l₂) * TwistCol.sgn T₂ j₂ * (TwistCol.sgn T₁ j₁ * TwistCol.sgn T₁ i₁) *
                ((m + T₂.deg l₂ - T₂.deg j₂ + T₁.deg i₁ - T₁.deg j₁).negOnePow : ℤ)) •
                (TwistEnd.val T₁ (ρ₁.toAlgebraHom (M j₂ l₂)) j₁ i₁ * T₁.δ i₁ l₁) := by
            refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
            rw [Finset.sum_eq_single l₂ (fun i₂ _ hi₂ ↦ by simp [hi₂]) (by simp), ite_eq_left rfl,
              smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul,
              ← hc.df, ← mul_assoc (TwistEnd.val T₁ (ρ₁.toAlgebraHom (M j₂ l₂)) j₁ i₁) (T_R.f l₂) (T₁.δ i₁ l₁), hcutR_f]
            congr 1; simp only [ε, TwistCol.sgn, Tp, TwistCol.Data.commProd, ← smc_sgn_add, hdeg₂ j₂, hdeg₂ l₂]
            exact smc_sgn_eq_of_even_sub ⟨T₂.deg l₂, by ring⟩
          have hR2 : (∑ i₁, ∑ i₂, (TwistCol.sgn Tp (j₁, j₂) * TwistCol.sgn Tp (i₁, i₂)) •
                ((ε j₁ j₂ * ε i₁ i₂) • (((m + T₂.deg i₂ - T₂.deg j₂ + T₁.deg i₁ - T₁.deg j₁).negOnePow : ℤ) •
                  TwistEnd.val T₁ (ρ₁.toAlgebraHom (M j₂ i₂)) j₁ i₁) *
                (if i₁ = l₁ then ((T₁.deg l₁).negOnePow : ℤ) • (T₁.f l₁ * T_R.δ i₂ l₂) else 0))) =
              ∑ i₂, ((ε j₁ j₂ * ε l₁ l₂) * (TwistCol.sgn T₂ j₂ * TwistCol.sgn T₂ i₂) *
                ((m + T₂.deg i₂ - T₂.deg j₂).negOnePow : ℤ) *
                ((T₁.deg l₁ * (T₂.deg l₂ - T₂.deg i₂ + 1)).negOnePow : ℤ)) •
                (TwistEnd.val T₁ (ρ₁.toAlgebraHom (M j₂ i₂)) j₁ l₁ * (T₁.f l₁ * T_R.δ i₂ l₂)) := by
            rw [Finset.sum_eq_single l₁ (fun i₁ _ hi₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi₁]) (by simp)]
            refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
            rw [ite_eq_left rfl, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul]
            congr 1; simp only [ε, TwistCol.sgn, Tp, TwistCol.Data.commProd, ← smc_sgn_add, hdeg₂ j₂, hdeg₂ i₂]
            exact smc_sgn_eq_of_even_sub ⟨T₁.deg l₁ + T₁.deg l₁ * T₂.deg i₂ - T₁.deg l₁ * T₂.deg l₂, by ring⟩
          have hd_sgn : TwistCol.sgn Tp (j₁, j₂) * (ε j₁ j₂ * ε l₁ l₂) =
              (ε j₁ j₂ * ε l₁ l₂) * TwistCol.sgn T₂ j₂ * TwistCol.sgn T₁ j₁ := by
            simp only [ε, TwistCol.sgn, Tp, TwistCol.Data.commProd, ← smc_sgn_add, hdeg₂ j₂]
            congr 2; ring
          have hsplit2 : ∀ f g : ι₁ → ι₂ → SU.A,
              (∑ i₁ : ι₁, ∑ i₂ : ι₂, (f i₁ i₂ + g i₁ i₂)) =
                (∑ i₁ : ι₁, ∑ i₂ : ι₂, f i₁ i₂) + ∑ i₁ : ι₁, ∑ i₂ : ι₂, g i₁ i₂ := fun f g ↦
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib).trans Finset.sum_add_distrib
          have hst : ∀ u v r c, signTwist SU (TwistEnd.val T₁ (ρ₁.toAlgebraHom (M u v)) r c) =
              ((m + T₂.deg v - T₂.deg u + T₁.deg c - T₁.deg r).negOnePow : ℤ) •
                TwistEnd.val T₁ (ρ₁.toAlgebraHom (M u v)) r c := fun u v r c ↦ signTwist_of_mem SU (hN u v r c)
          simp only [show ∀ u v r c, signTwist SU (TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistEnd.val T₂ (ρ₂.toAlgebraHom a.1) u v)) r c) =
              ((m + T₂.deg v - T₂.deg u + T₁.deg c - T₁.deg r).negOnePow : ℤ) •
                TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistEnd.val T₂ (ρ₂.toAlgebraHom a.1) u v)) r c from hst]
          rw [smul_smul (TwistCol.sgn Tp (j₁, j₂)) (ε j₁ j₂ * ε l₁ l₂), hd_sgn]
          change _ = _ + _ - _
          rw [show (∑ x : ι₁, ∑ x_1 : ι₂,
                (if j₂ = x_1 then ((T_R.deg x_1 * (T₁.deg x - T₁.deg j₁ + 1)).negOnePow : ℤ) • (T₁.δ j₁ x * T_R.f x_1) else 0) *
                  ((ε x x_1 * ε l₁ l₂) • TwistEnd.val T₁ (ρ₁.toAlgebraHom (M x_1 l₂)) x l₁)) = _ from hL1,
              show (∑ x : ι₁, ∑ x_1 : ι₂,
                (if j₁ = x then ((T₁.deg x).negOnePow : ℤ) • (T₁.f x * T_R.δ j₂ x_1) else 0) *
                  ((ε x x_1 * ε l₁ l₂) • TwistEnd.val T₁ (ρ₁.toAlgebraHom (M x_1 l₂)) x l₁)) = _ from hL2]
          erw [hR1, hR2]
          simp only [show ∀ (c : ℤ) (N : (TwistEnd.dga T₁).A), TwistEnd.val T₁ (c • N) j₁ l₁ = c • TwistEnd.val T₁ N j₁ l₁ from fun _ _ ↦ rfl,
            hcutR_δ, smul_mul_assoc, Finset.smul_sum, smul_add, smul_sub, smul_smul, ← mul_assoc]
          dsimp only [M]
          abel }

lemma compTwistEndHom_val {R : Type} [CommRing R] {SV SB SU : DifferentialGradedAlgebra.{0, 0} R}
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (T₁ : TwistCol.Data SU ι₁) (T_R : TwistCol.Data SU ι₂) (hc : T₁.Commute T_R)
    (T₂ : TwistCol.Data SB ι₂) (hdeg₂ : ∀ i₂, T_R.deg i₂ = T₂.deg i₂)
    (ρ₁ : SB.Hom (TwistEnd.dga T₁)) (ρ₂ : SV.Hom (TwistEnd.dga T₂))
    (hρ₁_f) (hρ₁_δ) (a : SV.A) (j i : ι₁ × ι₂) :
    TwistEnd.val (T₁.commProd T_R hc)
      ((compTwistEndHom T₁ T_R hc T₂ hdeg₂ ρ₁ ρ₂ hρ₁_f hρ₁_δ).toAlgebraHom a) j i =
      (((T₁.deg j.1 * T₂.deg j.2).negOnePow : ℤ) * ((T₁.deg i.1 * T₂.deg i.2).negOnePow : ℤ)) •
        TwistEnd.val T₁ (ρ₁.toAlgebraHom (TwistEnd.val T₂ (ρ₂.toAlgebraHom a) j.2 i.2)) j.1 i.1 := by
  dsimp only [compTwistEndHom]; rfl

section MainLift

variable (R : Type) [CommRing R]

abbrev QU' := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
abbrev QV' := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
abbrev QUF' := @drinQuiver R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10) (p1TestsU R false)
abbrev QVF' := @drinQuiver R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2) (p1TestsV R false)

/-- Asymmetric shuffle DG algebra `𝒰 ⊔_{A₀} 𝒰`. -/
abbrev psS_UU : DifferentialGradedAlgebra.{0, 0} R :=
  @shuffleDGA2 R _ 8 8 (QU' R) (QU' R) (p1DrinUData R) (p1DrinUData R)
    (p1DrinUIsPin R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (p1DrinU_pinFree R)

/-- Asymmetric shuffle DG algebra `𝒱 ⊔_{A₀} 𝒰`. -/
abbrev psS_VU : DifferentialGradedAlgebra.{0, 0} R :=
  @shuffleDGA2 R _ 8 8 (QV' R) (QU' R) (p1DrinVData R) (p1DrinUData R)
    (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R)

/-- Asymmetric shuffle DG algebra `𝒰 ⊔_{A₀} 𝒱`. -/
abbrev psS_UV : DifferentialGradedAlgebra.{0, 0} R :=
  @shuffleDGA2 R _ 8 8 (QU' R) (QV' R) (p1DrinUData R) (p1DrinVData R)
    (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)

/-- Asymmetric shuffle DG algebra `𝒱 ⊔_{A₀} 𝒱`. -/
abbrev psS_VV : DifferentialGradedAlgebra.{0, 0} R :=
  @shuffleDGA2 R _ 8 8 (QV' R) (QV' R) (p1DrinVData R) (p1DrinVData R)
    (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)

/-- First-coordinate successor twisted complex over `psS_UU R`. -/
abbrev psSuccData1 : TwistCol.Data (psS_UU R) SuccIdx :=
  @shuffleSuccData1 R _ 8 (QU' R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)

/-- First-coordinate successor DG algebra homomorphism `psS_VU R → TwistEnd.dga (psSuccData1 R)`. -/
def psSuccHom1 : (psS_VU R).Hom (TwistEnd.dga (psSuccData1 R)) :=
  @shuffleSuccHom1 R _ 8 (QU' R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)

/-- First-coordinate successor bimodule `psS_VU R → psS_UU R`. -/
def psSuccBim1 : Bimodule (psS_VU R) (psS_UU R) :=
  TwistEnd.bimodule (psSuccData1 R) (psSuccHom1 R)

/-- Second-coordinate successor twisted complex over `psS_VU R`, obtained by swapping the
first-coordinate successor over `psS_UV R`. -/
abbrev psSuccData2 : TwistCol.Data (psS_VU R) SuccIdx :=
  TwistCol.push
    (@shuffleSwap2 R _ 8 8 (QU' R) (QV' R) (p1DrinUData R) (p1DrinVData R)
      (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R))
    (@shuffleSuccData1 R _ 8 (QV' R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R))

/-- Second-coordinate successor DG algebra homomorphism `psS_VV R → TwistEnd.dga (psSuccData2 R)`. -/
def psSuccHom2 : (psS_VV R).Hom (TwistEnd.dga (psSuccData2 R)) :=
  (TwistEnd.pushHom
    (@shuffleSwap2 R _ 8 8 (QU' R) (QV' R) (p1DrinUData R) (p1DrinVData R)
      (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R))
    (@shuffleSuccData1 R _ 8 (QV' R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R))).comp
  ((@shuffleSuccHom1 R _ 8 (QV' R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)).comp
    (@shuffleSwap2 R _ 8 8 (QV' R) (QV' R) (p1DrinVData R) (p1DrinVData R)
      (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)))

/-- Second-coordinate successor bimodule `psS_VV R → psS_VU R`. -/
def psSuccBim2 : Bimodule (psS_VV R) (psS_VU R) :=
  TwistEnd.bimodule (psSuccData2 R) (psSuccHom2 R)

theorem psSuccBim1_equiv
    (hEquiv1 : IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit)
    (hFF0 : ∀ (X Z : derivedCategory' (p1LocU R true)),
      Function.Bijective (fun f : (derivedRestriction (p1LocForgetU R)).obj X ⟶
          (derivedRestriction (p1LocForgetU R)).obj Z ↦ (rHomD (p1SuccBim R false)).map f)) :
    IsIso (adjD (psSuccBim1 R)).counit ∧ IsIso (adjD (psSuccBim1 R)).unit := by
  obtain ⟨_, hwUF⟩ := p1Drin_isWeighted R false (p1TestsU R false)
  obtain ⟨_, hwU⟩ := p1Drin_isWeighted R true (p1TestsU R true)
  obtain ⟨_, hwV⟩ := p1Drin_isWeighted R true (p1TestsV R true)
  exact @shuffleSuccBim1_equiv R _ 8 (QUF' R)
    (@drinData R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10) (p1TestsU R false))
    (QU' R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)
    (@SinglePinExt.toPinFreeSub R _ 8 (QU' R) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_singlePinExt R))
    (@SinglePinExt.toPinFreeSub R _ 8 (QV' R) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_singlePinExt R))
    (p1DrinU_singlePinExt R) _ hwUF _ hwU _ hwV _ hwU rfl rfl
    (p1LocU_kProj_over_false R) (p1LocV_kProj_over_false R) hEquiv1 hFF0

theorem psSuccBim2_equiv
    (hEquiv1 : IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit)
    (hFF0 : ∀ (X Z : derivedCategory' (p1LocU R true)),
      Function.Bijective (fun f : (derivedRestriction (p1LocForgetU R)).obj X ⟶
          (derivedRestriction (p1LocForgetU R)).obj Z ↦ (rHomD (p1SuccBim R false)).map f)) :
    IsIso (adjD (psSuccBim2 R)).counit ∧ IsIso (adjD (psSuccBim2 R)).unit := by
  obtain ⟨_, hwVF⟩ := p1Drin_isWeighted R false (p1TestsV R false)
  obtain ⟨_, hwU⟩ := p1Drin_isWeighted R true (p1TestsU R true)
  obtain ⟨_, hwV⟩ := p1Drin_isWeighted R true (p1TestsV R true)
  have h2' := @shuffleSuccBim1_equiv R _ 8 (QVF' R)
    (@drinData R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10 ⊕ Fin 2) (p1TestsV R false))
    (QV' R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)
    (@SinglePinExt.toPinFreeSub R _ 8 (QU' R) (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_singlePinExt R))
    (@SinglePinExt.toPinFreeSub R _ 8 (QV' R) (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_singlePinExt R))
    (p1DrinV_singlePinExt R) _ hwVF _ hwU _ hwV _ hwV rfl rfl
    (p1LocU_kProj_over_false R) (p1LocV_kProj_over_false R) hEquiv1 hFF0
  let sUV := @shuffleSwap2 R _ 8 8 (QU' R) (QV' R) (p1DrinUData R) (p1DrinVData R)
    (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)
  let sVU := @shuffleSwap2 R _ 8 8 (QV' R) (QU' R) (p1DrinVData R) (p1DrinUData R)
    (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R)
  let sVV := @shuffleSwap2 R _ 8 8 (QV' R) (QV' R) (p1DrinVData R) (p1DrinVData R)
    (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)
  have hsUV_VU : sVU.comp sUV = (psS_UV R).idHom :=
    @shuffleSwap2_comp_swap2 R _ 8 8 (QU' R) (QV' R) _ _ _ _ _ _
  have hsVU_UV : sUV.comp sVU = (psS_VU R).idHom :=
    @shuffleSwap2_comp_swap2 R _ 8 8 (QV' R) (QU' R) _ _ _ _ _ _
  have hsVV_VV : sVV.comp sVV = (psS_VV R).idHom :=
    @shuffleSwap2_comp_swap2 R _ 8 8 (QV' R) (QV' R) _ _ _ _ _ _
  let T2' := @shuffleSuccData1 R _ 8 (QV' R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)
  let ρ2' := @shuffleSuccHom1 R _ 8 (QV' R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)
  have hP2' : (derivedTensorFunctor (TwistEnd.bimodule T2' ρ2')).IsEquivalence :=
    isEquiv_left_of_adj (adjD (TwistEnd.bimodule T2' ρ2')) h2'
  haveI : (derivedTensorFunctor (psSuccBim2 R)).IsEquivalence :=
    derivedTensor_isEquiv_of_push_left sUV sVU hsUV_VU hsVU_UV sVV sVV hsVV_VV hsVV_VV T2' ρ2' hP2'
  exact isIso_adj_of_isEquiv_left (adjD (psSuccBim2 R))

/-- **Lemma 4.3 (two-coordinate Morita-equivalence lift):** `rHomD (psSuccBim R)` is a derived
equivalence whenever the one-coordinate Proposition 3.9 hypotheses `hEquiv1` and `hFF0` hold. -/
theorem psSuccBim_isIso_counit_and_unit
    (hEquiv1 : IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit)
    (hFF0 : ∀ (X Z : derivedCategory' (p1LocU R true)),
      Function.Bijective (fun f : (derivedRestriction (p1LocForgetU R)).obj X ⟶
          (derivedRestriction (p1LocForgetU R)).obj Z ↦ (rHomD (p1SuccBim R false)).map f)) :
    IsIso (adjD (psSuccBim R)).counit ∧ IsIso (adjD (psSuccBim R)).unit := by
  let iLUU := @shuffleInclL2 R _ 8 8 (QU' R) (QU' R) (p1DrinUData R) (p1DrinUData R)
    (p1DrinUIsPin R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (p1DrinU_pinFree R)
  let iRUU := @shuffleInclR2 R _ 8 8 (QU' R) (QU' R) (p1DrinUData R) (p1DrinUData R)
    (p1DrinUIsPin R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (p1DrinU_pinFree R)
  let iLVU := @shuffleInclL2 R _ 8 8 (QV' R) (QU' R) (p1DrinVData R) (p1DrinUData R)
    (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R)
  let iRVU := @shuffleInclR2 R _ 8 8 (QV' R) (QU' R) (p1DrinVData R) (p1DrinUData R)
    (p1DrinVIsPin R) (p1DrinUIsPin R) (p1DrinV_pinFree R) (p1DrinU_pinFree R)
  let iLUV := @shuffleInclL2 R _ 8 8 (QU' R) (QV' R) (p1DrinUData R) (p1DrinVData R)
    (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)
  let iRUV := @shuffleInclR2 R _ 8 8 (QU' R) (QV' R) (p1DrinUData R) (p1DrinVData R)
    (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)
  let iLVV := @shuffleInclL2 R _ 8 8 (QV' R) (QV' R) (p1DrinVData R) (p1DrinVData R)
    (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)
  let iRVV := @shuffleInclR2 R _ 8 8 (QV' R) (QV' R) (p1DrinVData R) (p1DrinVData R)
    (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)
  let sUV := @shuffleSwap2 R _ 8 8 (QU' R) (QV' R) (p1DrinUData R) (p1DrinVData R)
    (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R)
  let sVV := @shuffleSwap2 R _ 8 8 (QV' R) (QV' R) (p1DrinVData R) (p1DrinVData R)
    (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R)
  let toDiagU := @shuffleDGA2ToDiag R _ 8 (QU' R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)
  let fromDiagU := @shuffleDiagToDGA2 R _ 8 (QU' R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)
  let toDiagV := @shuffleDGA2ToDiag R _ 8 (QV' R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)
  let fromDiagV := @shuffleDiagToDGA2 R _ 8 (QV' R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)
  let T := p1SuccDataU R true
  let T₁ := psSuccData1 R
  let T_R := TwistCol.push iRUU T
  let T₂ := psSuccData2 R
  have hc : T₁.Commute T_R :=
    { ff := fun i₁ i₂ ↦ by
        have h := @shuffleInclL2_comm_R2 R _ 8 8 (QU' R) (QU' R) (p1DrinUData R) (p1DrinUData R)
          (p1DrinUIsPin R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (p1DrinU_pinFree R) _ _ _ _
          (T.f_mem i₁) (T.f_mem i₂) (Or.inl ((p1SuccDataU_pinFree R).1 i₁))
        rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at h; exact h
      fd := fun i₁ j₂ i₂ ↦ by
        have h := @shuffleInclL2_comm_R2 R _ 8 8 (QU' R) (QU' R) (p1DrinUData R) (p1DrinUData R)
          (p1DrinUIsPin R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (p1DrinU_pinFree R) _ _ _ _
          (T.f_mem i₁) (T.δ_mem j₂ i₂) (Or.inl ((p1SuccDataU_pinFree R).1 i₁))
        rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at h; exact h
      df := fun j₁ i₁ i₂ ↦ by
        have h := @shuffleInclL2_comm_R2 R _ 8 8 (QU' R) (QU' R) (p1DrinUData R) (p1DrinUData R)
          (p1DrinUIsPin R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (p1DrinU_pinFree R) _ _ _ _
          (T.δ_mem j₁ i₁) (T.f_mem i₂) (Or.inl ((p1SuccDataU_pinFree R).2 j₁ i₁))
        rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h; exact h
      dd := fun j₁ i₁ j₂ i₂ ↦
        @shuffleInclL2_comm_R2 R _ 8 8 (QU' R) (QU' R) (p1DrinUData R) (p1DrinUData R)
          (p1DrinUIsPin R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (p1DrinU_pinFree R) _ _ _ _
          (T.δ_mem j₁ i₁) (T.δ_mem j₂ i₂) (Or.inl ((p1SuccDataU_pinFree R).2 j₁ i₁)) }
  have hsUV_L : ∀ x, sUV.toAlgebraHom (iLUV.toAlgebraHom x) = iRVU.toAlgebraHom x := fun x ↦
    congrArg (fun g : (p1LocU R true).Hom (psS_VU R) ↦ g.toAlgebraHom x)
      (@shuffleSwap2_comp_inclL2 R _ 8 8 (QU' R) (QV' R) (p1DrinUData R) (p1DrinVData R)
        (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R))
  have hsUV_R : ∀ y, sUV.toAlgebraHom (iRUV.toAlgebraHom y) = iLVU.toAlgebraHom y := fun y ↦
    congrArg (fun g : (p1LocV R true).Hom (psS_VU R) ↦ g.toAlgebraHom y)
      (@shuffleSwap2_comp_inclR2 R _ 8 8 (QU' R) (QV' R) (p1DrinUData R) (p1DrinVData R)
        (p1DrinUIsPin R) (p1DrinVIsPin R) (p1DrinU_pinFree R) (p1DrinV_pinFree R))
  have hsVV_L : ∀ x, sVV.toAlgebraHom (iLVV.toAlgebraHom x) = iRVV.toAlgebraHom x := fun x ↦
    congrArg (fun g : (p1LocV R true).Hom (psS_VV R) ↦ g.toAlgebraHom x)
      (@shuffleSwap2_comp_inclL2 R _ 8 8 (QV' R) (QV' R) (p1DrinVData R) (p1DrinVData R)
        (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R))
  have hsVV_R : ∀ y, sVV.toAlgebraHom (iRVV.toAlgebraHom y) = iLVV.toAlgebraHom y := fun y ↦
    congrArg (fun g : (p1LocV R true).Hom (psS_VV R) ↦ g.toAlgebraHom y)
      (@shuffleSwap2_comp_inclR2 R _ 8 8 (QV' R) (QV' R) (p1DrinVData R) (p1DrinVData R)
        (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R))
  have hT2_f : ∀ i₂, T₂.f i₂ = iRVU.toAlgebraHom (T.f i₂) := fun i₂ ↦ hsUV_L _
  have hT2_δ : ∀ j₂ i₂, T₂.δ j₂ i₂ = iRVU.toAlgebraHom (T.δ j₂ i₂) := fun j₂ i₂ ↦ hsUV_L _
  have hρ₁_R : ∀ {m : ℤ} {u : (p1LocU R true).A}, u ∈ (p1LocU R true).grading m → ∀ r c,
      TwistEnd.val T₁ ((psSuccHom1 R).toAlgebraHom (iRVU.toAlgebraHom u)) r c =
        if r = c then ((T₁.deg c * m).negOnePow : ℤ) • (T₁.f c * iRUU.toAlgebraHom u) else 0 :=
    fun {m} {u} hu r c ↦ @shuffleSuccHom1_val_inclR_homog R _ 8 (QU' R) (p1DrinUData R)
      (p1DrinUIsPin R) (p1DrinU_pinFree R) m u hu r c
  have hρ₁_L : ∀ (v : (p1LocV R true).A) r c,
      TwistEnd.val T₁ ((psSuccHom1 R).toAlgebraHom (iLVU.toAlgebraHom v)) r c =
        iLUU.toAlgebraHom (TwistEnd.val T ((p1SuccHom R true).toAlgebraHom v) r c) :=
    fun v r c ↦ @shuffleSuccHom1_val_inclL R _ 8 (QU' R) (p1DrinUData R)
      (p1DrinUIsPin R) (p1DrinU_pinFree R) v r c
  have hρ₁_f : ∀ i₂ j₁ k₁, TwistEnd.val T₁ ((psSuccHom1 R).toAlgebraHom (T₂.f i₂)) j₁ k₁ =
      if j₁ = k₁ then T₁.f k₁ * T_R.f i₂ else 0 := fun i₂ j₁ k₁ ↦ by
    rw [hT2_f, hρ₁_R (T.f_mem i₂)]; split_ifs <;> simp [T_R, TwistCol.push]
  have hρ₁_δ : ∀ j₂ i₂ j₁ k₁, TwistEnd.val T₁ ((psSuccHom1 R).toAlgebraHom (T₂.δ j₂ i₂)) j₁ k₁ =
      if j₁ = k₁ then ((T₁.deg k₁ * (T₂.deg i₂ - T₂.deg j₂ + 1)).negOnePow : ℤ) •
        (T₁.f k₁ * T_R.δ j₂ i₂) else 0 := fun j₂ i₂ j₁ k₁ ↦ by
    rw [hT2_δ, hρ₁_R (T.δ_mem j₂ i₂)]
    split_ifs <;> rfl
  let Tdiag := psSuccDataU R
  let Tpush := TwistCol.push fromDiagU Tdiag
  let Tp := T₁.commProd T_R hc
  have hfU_L : ∀ x, fromDiagU.toAlgebraHom ((psShuffleUInclL R).toAlgebraHom x) = iLUU.toAlgebraHom x := fun x ↦
    congrArg (fun g : (p1LocU R true).Hom (psS_UU R) ↦ g.toAlgebraHom x)
      (@shuffleDiagToDGA2_comp_inclL R _ 8 (QU' R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R))
  have hfU_R : ∀ y, fromDiagU.toAlgebraHom ((psShuffleUInclR R).toAlgebraHom y) = iRUU.toAlgebraHom y := fun y ↦
    congrArg (fun g : (p1LocU R true).Hom (psS_UU R) ↦ g.toAlgebraHom y)
      (@shuffleDiagToDGA2_comp_inclR R _ 8 (QU' R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R))
  have htoV_L : ∀ v, toDiagV.toAlgebraHom (iLVV.toAlgebraHom v) = (psShuffleVInclL R).toAlgebraHom v := fun v ↦
    congrArg (fun g : (p1LocV R true).Hom (psShuffleV R) ↦ g.toAlgebraHom v)
      (@shuffleDGA2ToDiag_comp_inclL2 R _ 8 (QV' R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R))
  have htoV_R : ∀ v, toDiagV.toAlgebraHom (iRVV.toAlgebraHom v) = (psShuffleVInclR R).toAlgebraHom v := fun v ↦
    congrArg (fun g : (p1LocV R true).Hom (psShuffleV R) ↦ g.toAlgebraHom v)
      (@shuffleDGA2ToDiag_comp_inclR2 R _ 8 (QV' R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R))
  have hTp_eq : Tpush = Tp := twistColData_eq (fun _ ↦ rfl)
    (fun ⟨i₁, i₂⟩ ↦ by
      change fromDiagU.toAlgebraHom ((psShuffleUInclL R).toAlgebraHom (T.f i₁) * (psShuffleUInclR R).toAlgebraHom (T.f i₂)) =
        iLUU.toAlgebraHom (T.f i₁) * iRUU.toAlgebraHom (T.f i₂)
      rw [map_mul, hfU_L, hfU_R])
    (fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ by
      change fromDiagU.toAlgebraHom (TwistCol.commProdDelta
          (TwistCol.push (psShuffleUInclL R) T) (TwistCol.push (psShuffleUInclR R) T) (j₁, j₂) (i₁, i₂)) =
        TwistCol.commProdDelta T₁ T_R (j₁, j₂) (i₁, i₂)
      unfold TwistCol.commProdDelta
      rw [map_add]; congr 1
      · split_ifs
        · rw [map_zsmul, map_mul]; erw [hfU_L, hfU_R]; rfl
        · exact map_zero _
      · split_ifs
        · rw [map_zsmul, map_mul]; erw [hfU_L, hfU_R]; rfl
        · exact map_zero _)
  let ρ_push : (psS_VV R).Hom (TwistEnd.dga Tpush) :=
    (TwistEnd.pushHom fromDiagU Tdiag).comp ((psSuccHom R).comp toDiagV)
  let ρ_prod : (psS_VV R).Hom (TwistEnd.dga Tp) := hTp_eq ▸ ρ_push
  let ρ_comp := compTwistEndHom T₁ T_R hc T₂ (fun _ ↦ rfl) (psSuccHom1 R) (psSuccHom2 R) hρ₁_f hρ₁_δ
  have hρ_eq : ρ_comp = ρ_prod := by
    have hprod_val : ∀ a j i, TwistEnd.val Tp (ρ_prod.toAlgebraHom a) j i =
        TwistEnd.val Tpush (ρ_push.toAlgebraHom a) j i := fun a j i ↦
      twistEnd_val_cast hTp_eq ρ_push a j i
    refine @shuffleHom2_ext R _ 8 8 (QV' R) (QV' R) (p1DrinVData R) (p1DrinVData R)
      (p1DrinVIsPin R) (p1DrinVIsPin R) (p1DrinV_pinFree R) (p1DrinV_pinFree R) _ _ _ ?_ ?_
    · refine smc_dgaHom_ext (AlgHom.ext fun v ↦ ?_)
      induction v using DirectSum.Decomposition.inductionOn (p1LocV R true).grading with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | @homogeneous m v =>
        refine TwistEnd.ext Tp fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ ?_
        change TwistEnd.val Tp (ρ_comp.toAlgebraHom (iLVV.toAlgebraHom v.1)) (j₁, j₂) (i₁, i₂) =
          TwistEnd.val Tp (ρ_prod.toAlgebraHom (iLVV.toAlgebraHom v.1)) (j₁, j₂) (i₁, i₂)
        rw [compTwistEndHom_val, hprod_val]
        have h2L : TwistEnd.val T₂ ((psSuccHom2 R).toAlgebraHom (iLVV.toAlgebraHom v.1)) j₂ i₂ =
            if j₂ = i₂ then ((T.deg i₂ * m).negOnePow : ℤ) • (iRVU.toAlgebraHom (T.f i₂) * iLVU.toAlgebraHom v.1) else 0 := by
          change sUV.toAlgebraHom (TwistEnd.val _ ((@shuffleSuccHom1 R _ 8 (QV' R) _ _ _).toAlgebraHom
            (sVV.toAlgebraHom (iLVV.toAlgebraHom v.1))) j₂ i₂) = _
          rw [hsVV_L, @shuffleSuccHom1_val_inclR_homog R _ 8 (QV' R) _ _ _ m v.1 v.2 j₂ i₂]
          split_ifs
          · rw [map_zsmul, map_mul]; erw [hsUV_L, hsUV_R]
          · exact map_zero _
        have hpL : TwistEnd.val Tpush (ρ_push.toAlgebraHom (iLVV.toAlgebraHom v.1)) (j₁, j₂) (i₁, i₂) =
            if j₂ = i₂ then ((T.deg i₂ * (m + T.deg i₁ - T.deg j₁)).negOnePow : ℤ) •
              (iLUU.toAlgebraHom (TwistEnd.val T ((p1SuccHom R true).toAlgebraHom v.1) j₁ i₁) * iRUU.toAlgebraHom (T.f i₂)) else 0 := by
          change fromDiagU.toAlgebraHom (TwistEnd.val Tdiag ((psSuccHom R).toAlgebraHom (toDiagV.toAlgebraHom (iLVV.toAlgebraHom v.1))) (j₁, j₂) (i₁, i₂)) = _
          rw [htoV_L, show (psSuccHom R).toAlgebraHom ((psShuffleVInclL R).toAlgebraHom v.1) = _ from
            congrArg (fun g ↦ g.toAlgebraHom v.1) (psSuccHom_comp_inclL R)]
          dsimp only [shuffleCommProdLeftHom]
          erw [TwistEnd.commProdLeftHom_apply_homog _ _ _ _ _ _ v.2, TwistEnd.val_commProdLeftMat]
          split_ifs
          · rw [map_zsmul, map_mul]; erw [hfU_L, hfU_R]; rfl
          · exact map_zero _
        rw [h2L, hpL]
        by_cases h2 : j₂ = i₂
        · subst h2; rw [ite_eq_left rfl, ite_eq_left rfl, map_zsmul, map_mul]
          change (((T.deg j₁ * T.deg j₂).negOnePow : ℤ) * ((T.deg i₁ * T.deg j₂).negOnePow : ℤ)) •
            (((T.deg j₂ * m).negOnePow : ℤ) • ∑ k₁, TwistEnd.val T₁ ((psSuccHom1 R).toAlgebraHom (iRVU.toAlgebraHom (T.f j₂))) j₁ k₁ *
              TwistEnd.val T₁ ((psSuccHom1 R).toAlgebraHom (iLVU.toAlgebraHom v.1)) k₁ i₁) = _
          simp only [← hT2_f, hρ₁_f]
          rw [Finset.sum_eq_single j₁ (fun k₁ _ hk ↦ by simp [hk.symm]) (by simp), ite_eq_left rfl, hρ₁_L]
          have hcomm_f : T_R.f j₂ * iLUU.toAlgebraHom (TwistEnd.val T ((p1SuccHom R true).toAlgebraHom v.1) j₁ i₁) =
              iLUU.toAlgebraHom (TwistEnd.val T ((p1SuccHom R true).toAlgebraHom v.1) j₁ i₁) * T_R.f j₂ := by
            have h := @shuffleInclL2_comm_R2 R _ 8 8 (QU' R) (QU' R) (p1DrinUData R) (p1DrinUData R)
              (p1DrinUIsPin R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (p1DrinU_pinFree R) _ _ _ _
              ((p1SuccHom R true).map_grading m v.1 v.2 j₁ i₁) (T.f_mem j₂) (Or.inr ((p1SuccDataU_pinFree R).1 j₂))
            rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h; exact h
          rw [mul_assoc, hcomm_f, ← mul_assoc,
            show T₁.f j₁ * iLUU.toAlgebraHom (TwistEnd.val T ((p1SuccHom R true).toAlgebraHom v.1) j₁ i₁) =
              iLUU.toAlgebraHom (TwistEnd.val T ((p1SuccHom R true).toAlgebraHom v.1) j₁ i₁) by
              change iLUU.toAlgebraHom (T.f j₁) * _ = _; rw [← map_mul, ((p1SuccHom R true).toAlgebraHom v.1).cut j₁ i₁ |>.1],
            smul_smul]
          congr 1; simp only [← smc_sgn_add]
          exact smc_sgn_eq_of_even_sub ⟨T.deg j₂ * T.deg j₁, by ring⟩
        · rw [if_neg h2, if_neg h2, map_zero, smc_val_zero, smul_zero]
    · refine smc_dgaHom_ext (AlgHom.ext fun v ↦ ?_)
      induction v using DirectSum.Decomposition.inductionOn (p1LocV R true).grading with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | @homogeneous n v =>
        refine TwistEnd.ext Tp fun ⟨j₁, j₂⟩ ⟨i₁, i₂⟩ ↦ ?_
        change TwistEnd.val Tp (ρ_comp.toAlgebraHom (iRVV.toAlgebraHom v.1)) (j₁, j₂) (i₁, i₂) =
          TwistEnd.val Tp (ρ_prod.toAlgebraHom (iRVV.toAlgebraHom v.1)) (j₁, j₂) (i₁, i₂)
        rw [compTwistEndHom_val, hprod_val]
        have h2R : TwistEnd.val T₂ ((psSuccHom2 R).toAlgebraHom (iRVV.toAlgebraHom v.1)) j₂ i₂ =
            iRVU.toAlgebraHom (TwistEnd.val T ((p1SuccHom R true).toAlgebraHom v.1) j₂ i₂) := by
          change sUV.toAlgebraHom (TwistEnd.val _ ((@shuffleSuccHom1 R _ 8 (QV' R) _ _ _).toAlgebraHom
            (sVV.toAlgebraHom (iRVV.toAlgebraHom v.1))) j₂ i₂) = _
          rw [hsVV_R, @shuffleSuccHom1_val_inclL R _ 8 (QV' R) _ _ _, hsUV_L]
        have hpR : TwistEnd.val Tpush (ρ_push.toAlgebraHom (iRVV.toAlgebraHom v.1)) (j₁, j₂) (i₁, i₂) =
            if j₁ = i₁ then ((T.deg i₁ * n).negOnePow : ℤ) •
              (iLUU.toAlgebraHom (T.f i₁) * iRUU.toAlgebraHom (TwistEnd.val T ((p1SuccHom R true).toAlgebraHom v.1) j₂ i₂)) else 0 := by
          change fromDiagU.toAlgebraHom (TwistEnd.val Tdiag ((psSuccHom R).toAlgebraHom (toDiagV.toAlgebraHom (iRVV.toAlgebraHom v.1))) (j₁, j₂) (i₁, i₂)) = _
          rw [htoV_R, show (psSuccHom R).toAlgebraHom ((psShuffleVInclR R).toAlgebraHom v.1) = _ from
            congrArg (fun g ↦ g.toAlgebraHom v.1) (psSuccHom_comp_inclR R)]
          dsimp only [shuffleCommProdRightHom]
          erw [TwistEnd.commProdRightHom_apply_homog _ _ _ _ _ _ v.2, TwistEnd.val_commProdRightMat]
          split_ifs
          · rw [map_zsmul, map_mul]; erw [hfU_L, hfU_R]; rfl
          · exact map_zero _
        rw [h2R, hpR, hρ₁_R ((p1SuccHom R true).map_grading n v.1 v.2 j₂ i₂)]
        by_cases h1 : j₁ = i₁
        · subst h1; rw [ite_eq_left rfl, ite_eq_left rfl, smul_smul]
          exact congrArg (fun c : ℤ ↦ c • (iLUU.toAlgebraHom (T.f j₁) * iRUU.toAlgebraHom (TwistEnd.val T ((p1SuccHom R true).toAlgebraHom v.1) j₂ i₂))) (by
            simp only [← smc_sgn_add]
            exact smc_sgn_eq_of_even_sub ⟨T.deg j₁ * T.deg i₂, by
              change T.deg j₁ * T.deg j₂ + T.deg j₁ * T.deg i₂ + (T.deg j₁ * (n + T.deg i₂ - T.deg j₂)) - T.deg j₁ * n =
                T.deg j₁ * T.deg i₂ + T.deg j₁ * T.deg i₂; ring⟩)
        · rw [if_neg h1, if_neg h1, smul_zero]
  have hleft : ∀ a j₁ i₁ j₂ i₂,
      TwistEnd.val T₁ ((psSuccHom1 R).toAlgebraHom (TwistEnd.val T₂ ((psSuccHom2 R).toAlgebraHom a) j₂ i₂)) j₁ i₁ =
        (((T₁.deg j₁ * T₂.deg j₂ + T₁.deg i₁ * T₂.deg i₂).negOnePow : ℤ)) •
          TwistEnd.val Tp (ρ_prod.toAlgebraHom a) (j₁, j₂) (i₁, i₂) := fun a j₁ i₁ j₂ i₂ ↦ by
    have h := congrArg (fun g : (psS_VV R).Hom (TwistEnd.dga Tp) ↦ TwistEnd.val Tp (g.toAlgebraHom a) (j₁, j₂) (i₁, i₂)) hρ_eq
    rw [compTwistEndHom_val] at h
    rw [← h, smul_smul, ← smc_sgn_add, ← smc_sgn_add,
      show T₁.deg j₁ * T₂.deg j₂ + T₁.deg i₁ * T₂.deg i₂ + (T₁.deg j₁ * T₂.deg j₂ + T₁.deg i₁ * T₂.deg i₂) =
        2 * (T₁.deg j₁ * T₂.deg j₂ + T₁.deg i₁ * T₂.deg i₂) by ring,
      Int.negOnePow_even _ ⟨T₁.deg j₁ * T₂.deg j₂ + T₁.deg i₁ * T₂.deg i₂, by ring⟩, Units.val_one, one_zsmul]
  let eComp : compTensor (psSuccBim2 R) (psSuccBim1 R) ≅ TwistEnd.bimodule Tp ρ_prod :=
    compTwistColCommProdIso T₁ T_R hc T₂ (fun _ ↦ rfl) (psSuccHom1 R) (psSuccHom2 R) ρ_prod hρ₁_f hρ₁_δ hleft
  have hBim1 := psSuccBim1_equiv R hEquiv1 hFF0
  have hBim2 := psSuccBim2_equiv R hEquiv1 hFF0
  haveI : (derivedTensorFunctor (psSuccBim1 R)).IsEquivalence := isEquiv_left_of_adj (adjD (psSuccBim1 R)) hBim1
  haveI : (derivedTensorFunctor (psSuccBim2 R)).IsEquivalence := isEquiv_left_of_adj (adjD (psSuccBim2 R)) hBim2
  have hP2_kProj : kProj (psS_VU R) (psSuccBim2 R).rightModule :=
    TwistCol.leftOrthogonal T₂ SuccIdx.wt fun j i h ↦ p1SuccDataU_wt R true j i fun h0 ↦ h (by
      rw [hT2_δ, h0, map_zero])
  have hpush_eq : (derivedTensorFunctor (TwistEnd.bimodule Tpush ρ_push)).IsEquivalence := by
    rw [← twistEnd_bimodule_cast hTp_eq ρ_push]
    exact Functor.isEquivalence_of_iso
      ((projectiveCompIso (psSuccBim2 R) (psSuccBim1 R) hP2_kProj).symm ≪≫ derivedTensorFunctorIso eComp)
  have htoU : fromDiagU.comp toDiagU = (psS_UU R).idHom :=
    @shuffleDiagToDGA2_comp_toDiag R _ 8 (QU' R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)
  have hfrU : toDiagU.comp fromDiagU = (psShuffleU R).idHom :=
    @shuffleDGA2ToDiag_comp_diagTo R _ 8 (QU' R) (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)
  have htoV : fromDiagV.comp toDiagV = (psS_VV R).idHom :=
    @shuffleDiagToDGA2_comp_toDiag R _ 8 (QV' R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)
  have hfrV : toDiagV.comp fromDiagV = (psShuffleV R).idHom :=
    @shuffleDGA2ToDiag_comp_diagTo R _ 8 (QV' R) (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)
  haveI : (derivedTensorFunctor (psSuccBim R)).IsEquivalence :=
    derivedTensor_isEquiv_of_push_comp_inv fromDiagU toDiagU hfrU htoU toDiagV fromDiagV htoV hfrV Tdiag (psSuccHom R) hpush_eq
  exact isIso_adj_of_isEquiv_left (adjD (psSuccBim R))

/-- `psSuccHom R` is a quasi-isomorphism (induces bijections on cohomology in all degrees)
whenever the one-coordinate Proposition 3.9 hypotheses `hEquiv1` and `hFF0` hold. -/
theorem psSuccHom_bijective_cohomology
    (hEquiv1 : IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit)
    (hFF0 : ∀ (X Z : derivedCategory' (p1LocU R true)),
      Function.Bijective (fun f : (derivedRestriction (p1LocForgetU R)).obj X ⟶
          (derivedRestriction (p1LocForgetU R)).obj Z ↦ (rHomD (p1SuccBim R false)).map f))
    (m : ℤ) : Function.Bijective ((psSuccHom R).cohomologyMap m) := by
  have hu : IsIso ((adjD (TwistEnd.bimodule (psSuccDataU R) (psSuccHom R))).unit.app
      ((quasiIsomorphisms' (psShuffleV R)).Q.obj (regK (psShuffleV R)))) := by
    haveI : IsIso (adjD (psSuccBim R)).unit := (psSuccBim_isIso_counit_and_unit R hEquiv1 hFF0).2
    exact NatIso.isIso_app_of_isIso (adjD (psSuccBim R)).unit _
  exact bijective_cohomologyMap_of_quasiIso_dgaHom (psSuccHom R)
    ((twistEnd_unit_regular_iff_quasiIso (psSuccDataU R) psSuccWeight (psSuccDataU_weight_lt R)
      (psSuccHom R)).mp hu) m

end MainLift

end IntegralARC.PuncturedSquare
