/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.ShuffleDGA
public import IntegralARC.ProjectiveLine.SuccPin
public import IntegralARC.PuncturedSquare.Universal

/-! # Shuffle DG algebras for the localized projective-line models `𝒰` and `𝒱`

Specializes `IntegralARC.Kernel.shuffleDGA` to the Drinfeld DG localizations `p1LocU R true` and
`p1LocV R true` with the pin arrow `η` marked by `isPin`:

* `psShuffleU R`, `psShuffleV R`: the quotient-free amalgamated free products for `𝒰` and `𝒱`.
* `psShuffleUInclL R`, `psShuffleUInclR R`, `psShuffleVInclL R`, `psShuffleVInclR R`: left and
  right inclusions of `p1LocU R true` and `p1LocV R true`.
* `psShuffleUHom R`, `psShuffleVHom R`: strict DG algebra maps from `C = puncturedSquareFD R`
  into `psShuffleU R` and `psShuffleV R` constructed via `psLiftPair`.
* `psShuffleUVHom R`: strict DG algebra map `psShuffleU R → psShuffleV R` induced by `p1LocUVHom`,
  satisfying `psShuffleUVHom_comp : (psShuffleUVHom R).comp (psShuffleUHom R) = psShuffleVHom R`.
* `psShuffleUHom_idem`, `psShuffleVHom_idem`, `psShuffleUHom_incl1_tmul`,
  `psShuffleUHom_incl2_tmul`, `psShuffleVHom_incl1_tmul`, `psShuffleVHom_incl2_tmul`.
-/

@[expose] public noncomputable section

namespace IntegralARC.PuncturedSquare

open TauCeti TauCeti.PathAlgebra DifferentialGraded DifferentialGradedAlgebra
  IntegralARC.Lift IntegralARC.Kernel IntegralARC.ProjectiveLine
open scoped TensorProduct GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

local instance (priority := high) psShufAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

/-! ## Section 1: Drinfeld presentations and pin-freeness of boundaries -/

section Setup

variable (R : Type) [CommRing R]

/-- The quiver DG presentation of `p1LocU R true`. -/
abbrev p1DrinUData :
    @QuiverDGData R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) :=
  @drinData R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)

/-- The quiver DG presentation of `p1LocV R true`. -/
abbrev p1DrinVData :
    @QuiverDGData R _ 8
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) :=
  @drinData R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)

/-- Pin predicate on a Drinfeld-extended quiver of `p1DiagQuiver true`: only `Sum.inl e` with
`e.1.isPin = true` (i.e. `η`) is a pin arrow. -/
def p1DrinIsPin {ι : Type} (T : ι → @DrinfeldTest R _ 8 (p1DiagQuiver true) (p1QD R true))
    {i j : Fin 8} :
    @Quiver.Hom (Fin 8) (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) i j → Bool
  | .inl e => e.1.isPin
  | .inr _ => false

/-- Pin predicate on the `𝒰`-localized quiver. -/
abbrev p1DrinUIsPin {i j : Fin 8} :
    @Quiver.Hom (Fin 8)
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) i j → Bool :=
  p1DrinIsPin R (p1TestsU R true)

/-- Pin predicate on the `𝒱`-localized quiver. -/
abbrev p1DrinVIsPin {i j : Fin 8} :
    @Quiver.Hom (Fin 8)
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true))
      i j → Bool :=
  p1DrinIsPin R (p1TestsV R true)

private lemma drinInclAlg_p1Forget_isPinFree {ι : Type}
    (T : ι → @DrinfeldTest R _ 8 (p1DiagQuiver true) (p1QD R true))
    (x : pathAlgebra R (P1V false)) :
    letI : Quiver.{0} (Fin 8) := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
    IsPinFree (p1DrinIsPin R T)
      (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) ι T (p1ForgetAlgHom R x)) := by
  letI Qp : Quiver.{0} (Fin 8) := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
  have hpath : ∀ {i j : P1V false} (p : Quiver.Path i j),
      IsPinFree (Q := Qp) (p1DrinIsPin R T)
        (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
          (p1ForgetAlgHom R (ofPath ⟨i, j, p⟩))) := by
    intro i j p
    induction p with
    | nil =>
      rw [← vertexIdempotent_eq_ofPath, p1ForgetAlgHom_vertexIdempotent,
        @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) ι T]
      exact HasPinCount.vertexIdempotent (Q := Qp) (p1DrinIsPin R T) _
    | @cons j k p e ih =>
      have hsplit : (ofPath ⟨i, k, p.cons e⟩ : pathAlgebra R (P1V false)) =
          ofArrow (k := R) e * ofPath ⟨i, j, p⟩ := by
        rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl
      have he : e.1.isPin = false := e.2.1.resolve_left (by decide)
      rw [hsplit, map_mul, map_mul, p1ForgetAlgHom_ofArrow,
        @drinInclAlg_ofArrow R _ 8 (p1DiagQuiver true) (p1QD R true) ι T]
      have ha : IsPinFree (Q := Qp) (p1DrinIsPin R T)
          (@ofArrow R (Fin 8) _ Qp _ _ (Sum.inl (p1ForgetArrow e))) :=
        HasPinCount.ofArrow_false (Q := Qp) (isPin := p1DrinIsPin R T) _ he
      simpa using ha.mul ih
  have hx := pathAlgebra_eq_sum (Q := p1DiagQuiver false) x
  rw [hx, map_sum, map_sum]
  exact HasPinCount.sum fun ⟨i, j, p⟩ _ ↦ by
    rw [map_smul, map_smul]
    exact (hpath p).smul _

private lemma p1DiagBoundary_in_forget_range {i j : P1V true} (e : i ⟶ j) :
    ∃ y : pathAlgebra R (P1V false), p1ForgetAlgHom R y = p1DiagBoundary R e := by
  cases he : e.1.isPin
  · let e0 : P1V.of false i.toFin ⟶ P1V.of false j.toFin :=
      ⟨e.1, Or.inr he, e.2.2.1, e.2.2.2⟩
    refine ⟨p1DiagBoundary R e0, ?_⟩
    have hd := (p1ForgetHom R).map_d (ofArrow (k := R) (Q := P1V false) e0)
    change p1ForgetAlgHom R
        (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R) (ofArrow e0)) =
      liftDerivation R (p1DiagDeg (withPin := true)) (p1DiagBoundary R)
        (p1ForgetAlgHom R (ofArrow e0)) at hd
    rw [liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R) e0,
      p1ForgetAlgHom_ofArrow,
      liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R) (p1ForgetArrow e0)] at hd
    exact hd
  · have heta : e.1 = .eta := by
      cases h : e.1 <;> simp [h, P1Label.isPin] at he ⊢
    refine ⟨ag (withPin := false) R - at_ (withPin := false) R, ?_⟩
    rw [map_sub, show ag (withPin := false) R = pA R .g rfl from rfl,
      show at_ (withPin := false) R = pA R .t rfl from rfl, p1ForgetAlgHom_pA, p1ForgetAlgHom_pA]
    change ag (withPin := true) R - at_ (withPin := true) R = p1LabelBoundary R e.1
    rw [heta]; rfl

private lemma p1Drin_pinFree_of_delta_range {ι : Type}
    (T : ι → @DrinfeldTest R _ 8 (p1DiagQuiver true) (p1QD R true))
    (hδ : ∀ (k : ι) (a b : Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (T k))),
      ∃ y : pathAlgebra R (P1V false),
        p1ForgetAlgHom R y = @DrinfeldTest.δ R _ 8 (p1DiagQuiver true) (p1QD R true) (T k) a b)
    {i j : Fin 8}
    (e : @Quiver.Hom (Fin 8) (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) i j) :
    letI : Quiver.{0} (Fin 8) := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
    IsPinFree (p1DrinIsPin R T)
      ((@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T).boundary e) := by
  let Qp : Quiver.{0} (Fin 8) := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
  rcases e with α | ⟨k, a, b, rfl, rfl⟩
  · obtain ⟨y, hy⟩ := p1DiagBoundary_in_forget_range R α
    change IsPinFree (Q := Qp) (p1DrinIsPin R T)
      (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) ι T (p1DiagBoundary R α))
    rw [← hy]
    exact drinInclAlg_p1Forget_isPinFree R T y
  · change IsPinFree (Q := Qp) (p1DrinIsPin R T)
      (@drinGenBoundary R _ 8 (p1DiagQuiver true) (p1QD R true) ι T k a b)
    unfold drinGenBoundary
    have hgen : ∀ x y, IsPinFree (Q := Qp) (p1DrinIsPin R T)
        (@drinGen R _ 8 (p1DiagQuiver true) (p1QD R true) ι T k x y) := fun x y ↦
      HasPinCount.ofArrow_false (Q := Qp) (isPin := p1DrinIsPin R T)
        (@drinArrow R _ 8 (p1DiagQuiver true) (p1QD R true) ι T k x y) rfl
    have hdel : ∀ x y, IsPinFree (Q := Qp) (p1DrinIsPin R T)
        (@drinDelta R _ 8 (p1DiagQuiver true) (p1QD R true) ι T k x y) := fun x y ↦ by
      obtain ⟨u, hu⟩ := hδ k x y
      change IsPinFree (Q := Qp) (p1DrinIsPin R T)
        (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
          (@DrinfeldTest.δ R _ 8 (p1DiagQuiver true) (p1QD R true) (T k) x y))
      rw [← hu]
      exact drinInclAlg_p1Forget_isPinFree R T u
    refine ((?_ : IsPinFree (Q := Qp) _ _).sub ?_).sub ?_
    · split_ifs
      · exact (HasPinCount.vertexIdempotent (Q := Qp) (p1DrinIsPin R T) _).zsmul _
      · exact HasPinCount.zero _ _
    · exact (HasPinCount.sum fun c _ ↦ by simpa using (hdel a c).mul (hgen c b)).zsmul _
    · exact (HasPinCount.sum fun c _ ↦ by simpa using (hgen a c).mul (hdel c b)).zsmul _

/-- Every arrow boundary in `p1DrinUData R` is pin-free. -/
lemma p1DrinU_pinFree {i j : Fin 8}
    (e : @Quiver.Hom (Fin 8)
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) i j) :
    letI : Quiver.{0} (Fin 8) :=
      @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    IsPinFree (p1DrinUIsPin R) ((p1DrinUData R).boundary e) :=
  p1Drin_pinFree_of_delta_range R (p1TestsU R true) (fun k a b ↦ by
    refine ⟨@DrinfeldTest.δ R _ 8 (p1DiagQuiver false) (p1QD R false) (p1TestsU R false k)
      (cast (congrArg Fin (p1TestsU_size R k).symm) a)
      (cast (congrArg Fin (p1TestsU_size R k).symm) b), ?_⟩
    simpa [cast_cast] using p1ForgetAlgHom_p1TestsU_delta R k
      (cast (congrArg Fin (p1TestsU_size R k).symm) a)
      (cast (congrArg Fin (p1TestsU_size R k).symm) b)) e

/-- Every arrow boundary in `p1DrinVData R` is pin-free. -/
lemma p1DrinV_pinFree {i j : Fin 8}
    (e : @Quiver.Hom (Fin 8)
      (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) i j) :
    letI : Quiver.{0} (Fin 8) :=
      @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    IsPinFree (p1DrinVIsPin R) ((p1DrinVData R).boundary e) :=
  p1Drin_pinFree_of_delta_range R (p1TestsV R true) (fun k a b ↦ by
    refine ⟨@DrinfeldTest.δ R _ 8 (p1DiagQuiver false) (p1QD R false) (p1TestsV R false k)
      (cast (congrArg Fin (p1TestsV_size R k).symm) a)
      (cast (congrArg Fin (p1TestsV_size R k).symm) b), ?_⟩
    simpa [cast_cast] using p1ForgetAlgHom_p1TestsV_delta R k
      (cast (congrArg Fin (p1TestsV_size R k).symm) a)
      (cast (congrArg Fin (p1TestsV_size R k).symm) b)) e

end Setup

/-! ## Section 2: `psShuffleU`, `psShuffleV`, inclusions, and comparison maps -/

section ShuffleObjs

variable (R : Type) [CommRing R]

/-- The shuffle DG algebra `(𝒰 ⊗ 𝒰₀) *_{𝒰₀ ⊗ 𝒰₀} (𝒰₀ ⊗ 𝒰)`. -/
def psShuffleU : DifferentialGradedAlgebra.{0, 0} R :=
  @shuffleDGA R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
    (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)

/-- The shuffle DG algebra `(𝒱 ⊗ 𝒱₀) *_{𝒱₀ ⊗ 𝒱₀} (𝒱₀ ⊗ 𝒱)`. -/
def psShuffleV : DifferentialGradedAlgebra.{0, 0} R :=
  @shuffleDGA R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true))
    (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)

/-- Left inclusion `p1LocU R true → psShuffleU R`. -/
def psShuffleUInclL : (p1LocU R true).Hom (psShuffleU R) :=
  @shuffleInclL R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
    (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)

/-- Right inclusion `p1LocU R true → psShuffleU R`. -/
def psShuffleUInclR : (p1LocU R true).Hom (psShuffleU R) :=
  @shuffleInclR R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
    (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R)

/-- Left inclusion `p1LocV R true → psShuffleV R`. -/
def psShuffleVInclL : (p1LocV R true).Hom (psShuffleV R) :=
  @shuffleInclL R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true))
    (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)

/-- Right inclusion `p1LocV R true → psShuffleV R`. -/
def psShuffleVInclR : (p1LocV R true).Hom (psShuffleV R) :=
  @shuffleInclR R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true))
    (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)

lemma psLiftPair_of_drinShuffle {ι : Type}
    (T : ι → @DrinfeldTest R _ 8 (p1DiagQuiver true) (p1QD R true))
    (hpf : ∀ {i j : Fin 8}
      (e : @Quiver.Hom (Fin 8) (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T) i j),
      letI : Quiver.{0} (Fin 8) := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
      IsPinFree (p1DrinIsPin R T)
        ((@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T).boundary e)) :
    letI Qp : Quiver.{0} (Fin 8) := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
    let f₁ : (p1PinFD R).toDGA.Hom (shuffleDGA (@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
        (p1DrinIsPin R T) hpf) :=
      (shuffleInclL (@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
        (p1DrinIsPin R T) hpf).comp
        (@drinHom R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
    let f₂ : (p1PinFD R).toDGA.Hom (shuffleDGA (@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
        (p1DrinIsPin R T) hpf) :=
      (shuffleInclR (@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
        (p1DrinIsPin R T) hpf).comp
        (@drinHom R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
    (∀ (n m : ℤ) (a : (p1DiagFD R).toDGA.A) (b : (p1PinFD R).toDGA.A),
      a ∈ (p1DiagFD R).toDGA.grading n → b ∈ (p1PinFD R).toDGA.grading m →
      f₂.toAlgebraHom b * f₁.toAlgebraHom ((p1ForgetHom R).toAlgebraHom a) =
        ((n * m).negOnePow : ℤ) •
          (f₁.toAlgebraHom ((p1ForgetHom R).toAlgebraHom a) * f₂.toAlgebraHom b)) ∧
    (∀ (n m : ℤ) (a : (p1PinFD R).toDGA.A) (b : (p1DiagFD R).toDGA.A),
      a ∈ (p1PinFD R).toDGA.grading n → b ∈ (p1DiagFD R).toDGA.grading m →
      f₂.toAlgebraHom ((p1ForgetHom R).toAlgebraHom b) * f₁.toAlgebraHom a =
        ((n * m).negOnePow : ℤ) •
          (f₁.toAlgebraHom a * f₂.toAlgebraHom ((p1ForgetHom R).toAlgebraHom b))) := by
  letI Qp : Quiver.{0} (Fin 8) := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) ι T
  constructor
  · intro n m a b ha hb
    exact @shuffleInclL_comm_R R _ 8 Qp (@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
      (p1DrinIsPin R T) hpf n m _ _
      ((@drinHom R _ 8 (p1DiagQuiver true) (p1QD R true) ι T).map_grading n _
        ((p1ForgetHom R).map_grading n a ha))
      ((@drinHom R _ 8 (p1DiagQuiver true) (p1QD R true) ι T).map_grading m b hb)
      (Or.inl (drinInclAlg_p1Forget_isPinFree R T a))
  · intro n m a b ha hb
    exact @shuffleInclL_comm_R R _ 8 Qp (@drinData R _ 8 (p1DiagQuiver true) (p1QD R true) ι T)
      (p1DrinIsPin R T) hpf n m _ _
      ((@drinHom R _ 8 (p1DiagQuiver true) (p1QD R true) ι T).map_grading n a ha)
      ((@drinHom R _ 8 (p1DiagQuiver true) (p1QD R true) ι T).map_grading m _
        ((p1ForgetHom R).map_grading m b hb))
      (Or.inr (drinInclAlg_p1Forget_isPinFree R T b))

/-- Canonical strict DG algebra map `puncturedSquareFD R → psShuffleU R`. -/
def psShuffleUHom : (puncturedSquareFD R).toDGA.Hom (psShuffleU R) :=
  psLiftPair
    ((psShuffleUInclL R).comp (p1LocUHom R true))
    ((psShuffleUInclR R).comp (p1LocUHom R true))
    (psLiftPair_of_drinShuffle R (p1TestsU R true) (p1DrinU_pinFree R)).1
    (psLiftPair_of_drinShuffle R (p1TestsU R true) (p1DrinU_pinFree R)).2

/-- Canonical strict DG algebra map `puncturedSquareFD R → psShuffleV R`. -/
def psShuffleVHom : (puncturedSquareFD R).toDGA.Hom (psShuffleV R) :=
  psLiftPair
    ((psShuffleVInclL R).comp (p1LocVHom R true))
    ((psShuffleVInclR R).comp (p1LocVHom R true))
    (psLiftPair_of_drinShuffle R (p1TestsV R true) (p1DrinV_pinFree R)).1
    (psLiftPair_of_drinShuffle R (p1TestsV R true) (p1DrinV_pinFree R)).2

private lemma p1LocUVHom_apply_incl (x : (p1Alg R true).A) :
    (p1LocUVHom R true).toAlgebraHom ((p1LocUHom R true).toAlgebraHom x) =
      (p1LocVHom R true).toAlgebraHom x :=
  @DrinSolution.incl R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10)
    (p1TestsU R true) (p1LocV R true) (p1LocVHom R true) _ x

private lemma p1LocUVHom_apply_gen (k : Fin 10)
    (a b : Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsU R true k))) :
    (p1LocUVHom R true).toAlgebraHom
      (@drinGen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) k a b) =
      @drinGen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
        (.inl k) a b :=
  @DrinSolution.gen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10)
    (p1TestsU R true) (p1LocV R true) (p1LocVHom R true) _ k a b

private lemma p1LocUVHom_ofPath_isPinFree :
    letI Qu : Quiver.{0} (Fin 8) :=
      @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    letI Qv : Quiver.{0} (Fin 8) :=
      @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
    ∀ {i j : Fin 8} (p : @Quiver.Path (Fin 8) Qu i j),
      pinCount (Q := Qu) (p1DrinUIsPin R) p = 0 →
      IsPinFree (Q := Qv) (p1DrinVIsPin R)
        ((p1LocUVHom R true).toAlgebraHom (@ofPath R (Fin 8) _ Qu ⟨i, j, p⟩)) := by
  let Qv : Quiver.{0} (Fin 8) :=
    @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  let Qu : Quiver.{0} (Fin 8) :=
    @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  intro i j p hp
  induction p with
  | nil =>
    rw [← @vertexIdempotent_eq_ofPath R (Fin 8) _ Qu i,
      ← @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) i]
    change IsPinFree (Q := Qv) (p1DrinVIsPin R)
      ((p1LocUVHom R true).toAlgebraHom ((p1LocUHom R true).toAlgebraHom
        (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver true) i)))
    rw [p1LocUVHom_apply_incl]
    change IsPinFree (Q := Qv) (p1DrinVIsPin R)
      (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
        (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver true) i))
    rw [@drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)]
    exact HasPinCount.vertexIdempotent (Q := Qv) (p1DrinVIsPin R) i
  | @cons j k p e ih =>
    have he : p1DrinUIsPin R e = false := by
      cases h : p1DrinUIsPin R e <;> simp [h] at hp ⊢
    have hp' : pinCount (Q := Qu) (p1DrinUIsPin R) p = 0 := by simp [he] at hp; exact hp
    have hsplit : (@ofPath R (Fin 8) _ Qu ⟨i, k, @Quiver.Path.cons (Fin 8) Qu i j k p e⟩) =
        @ofArrow R (Fin 8) _ Qu _ _ e * @ofPath R (Fin 8) _ Qu ⟨i, j, p⟩ := by
      rw [@ofArrow_eq_ofPath R (Fin 8) _ Qu, @ofPath_mul_ofPath_of_comp R (Fin 8) _ Qu]; rfl
    rw [hsplit, map_mul]
    have ha : IsPinFree (Q := Qv) (p1DrinVIsPin R)
        ((p1LocUVHom R true).toAlgebraHom (@ofArrow R (Fin 8) _ Qu _ _ e)) := by
      rcases e with α | ⟨idx, a, b, rfl, rfl⟩
      · rw [← @drinInclAlg_ofArrow R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)]
        change IsPinFree (Q := Qv) (p1DrinVIsPin R)
          ((p1LocUVHom R true).toAlgebraHom ((p1LocUHom R true).toAlgebraHom
            (@ofArrow R (Fin 8) _ (p1DiagQuiver true) _ _ α)))
        rw [p1LocUVHom_apply_incl]
        change IsPinFree (Q := Qv) (p1DrinVIsPin R)
          (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
            (@ofArrow R (Fin 8) _ (p1DiagQuiver true) _ _ α))
        rw [@drinInclAlg_ofArrow R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)]
        exact HasPinCount.ofArrow_false (Q := Qv) (isPin := p1DrinVIsPin R) (Sum.inl α) he
      · change IsPinFree (Q := Qv) (p1DrinVIsPin R)
          ((p1LocUVHom R true).toAlgebraHom
            (@drinGen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) idx a b))
        rw [p1LocUVHom_apply_gen]
        exact HasPinCount.ofArrow_false (Q := Qv) (isPin := p1DrinVIsPin R)
          (@drinArrow R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
            (.inl idx) a b) rfl
    simpa using HasPinCount.mul (Q := Qv) ha (ih hp')

lemma psShuffleUVHom_comm :
    letI Qu : Quiver.{0} (Fin 8) :=
      @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
    ∀ (p q : @TauCeti.Quiver.TotalPath (Fin 8) Qu),
      pinCount (Q := Qu) (p1DrinUIsPin R) p.2.2 = 0 ∨
        pinCount (Q := Qu) (p1DrinUIsPin R) q.2.2 = 0 →
      ((psShuffleVInclR R).comp (p1LocUVHom R true)).toAlgebraHom
          (@ofPath R (Fin 8) _ Qu q) *
        ((psShuffleVInclL R).comp (p1LocUVHom R true)).toAlgebraHom
          (@ofPath R (Fin 8) _ Qu p) =
      ((@Quiver.Path.addWeight (Fin 8) Qu ℤ _ (p1DrinUData R).degree p.1 p.2.1 p.2.2 *
          @Quiver.Path.addWeight (Fin 8) Qu ℤ _ (p1DrinUData R).degree q.1 q.2.1 q.2.2).negOnePow : ℤ) •
        (((psShuffleVInclL R).comp (p1LocUVHom R true)).toAlgebraHom
            (@ofPath R (Fin 8) _ Qu p) *
          ((psShuffleVInclR R).comp (p1LocUVHom R true)).toAlgebraHom
            (@ofPath R (Fin 8) _ Qu q)) := by
  let Qv : Quiver.{0} (Fin 8) :=
    @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  let Qu : Quiver.{0} (Fin 8) :=
    @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  intro p q hpq
  exact @shuffleInclL_comm_R R _ 8 Qv (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R)
    (@Quiver.Path.addWeight (Fin 8) Qu ℤ _ (p1DrinUData R).degree p.1 p.2.1 p.2.2)
    (@Quiver.Path.addWeight (Fin 8) Qu ℤ _ (p1DrinUData R).degree q.1 q.2.1 q.2.2)
    ((p1LocUVHom R true).toAlgebraHom (@ofPath R (Fin 8) _ Qu p))
    ((p1LocUVHom R true).toAlgebraHom (@ofPath R (Fin 8) _ Qu q))
    ((p1LocUVHom R true).map_grading _ _ (@ofPath_mem_gradeBy R _ (Fin 8) Qu ℤ _ (p1DrinUData R).degree p))
    ((p1LocUVHom R true).map_grading _ _ (@ofPath_mem_gradeBy R _ (Fin 8) Qu ℤ _ (p1DrinUData R).degree q))
    (hpq.imp (p1LocUVHom_ofPath_isPinFree R p.2.2) (p1LocUVHom_ofPath_isPinFree R q.2.2))

/-- Canonical strict DG algebra map `psShuffleU R → psShuffleV R` induced by `p1LocUVHom`. -/
def psShuffleUVHom : (psShuffleU R).Hom (psShuffleV R) :=
  @shuffleLiftPair R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
    (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (psShuffleV R)
    ((psShuffleVInclL R).comp (p1LocUVHom R true))
    ((psShuffleVInclR R).comp (p1LocUVHom R true))
    (psShuffleUVHom_comm R)

lemma psShuffleUVHom_comp_inclL :
    (psShuffleUVHom R).comp (psShuffleUInclL R) = (psShuffleVInclL R).comp (p1LocUVHom R true) :=
  @shuffleLiftPair_comp_inclL R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
    (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (psShuffleV R) _ _ _

lemma psShuffleUVHom_comp_inclR :
    (psShuffleUVHom R).comp (psShuffleUInclR R) = (psShuffleVInclR R).comp (p1LocUVHom R true) :=
  @shuffleLiftPair_comp_inclR R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
    (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) (psShuffleV R) _ _ _

lemma psShuffleUVHom_comp :
    (psShuffleUVHom R).comp (psShuffleUHom R) = psShuffleVHom R := by
  have hL : ∀ a : (p1PinFD R).toDGA.A,
      (psShuffleUVHom R).toAlgebraHom
        ((psShuffleUInclL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom a)) =
      (psShuffleVInclL R).toAlgebraHom ((p1LocVHom R true).toAlgebraHom a) := fun a ↦ by
    have h := congrArg (fun f ↦ f.toAlgebraHom ((p1LocUHom R true).toAlgebraHom a))
      (psShuffleUVHom_comp_inclL R)
    exact h.trans (congrArg (psShuffleVInclL R).toAlgebraHom (p1LocUVHom_apply_incl R a))
  have hR : ∀ b : (p1PinFD R).toDGA.A,
      (psShuffleUVHom R).toAlgebraHom
        ((psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom b)) =
      (psShuffleVInclR R).toAlgebraHom ((p1LocVHom R true).toAlgebraHom b) := fun b ↦ by
    have h := congrArg (fun f ↦ f.toAlgebraHom ((p1LocUHom R true).toAlgebraHom b))
      (psShuffleUVHom_comp_inclR R)
    exact h.trans (congrArg (psShuffleVInclR R).toAlgebraHom (p1LocUVHom_apply_incl R b))
  have hm12 : ∀ z : (p1AA R).A,
      (psShuffleUVHom R).toAlgebraHom
        (psMul12 ((psShuffleUInclL R).comp (p1LocUHom R true))
          ((psShuffleUInclR R).comp (p1LocUHom R true)) z) =
      psMul12 ((psShuffleVInclL R).comp (p1LocVHom R true))
        ((psShuffleVInclR R).comp (p1LocVHom R true)) z := by
    intro z
    obtain ⟨t, rfl⟩ := (aaOf R).surjective z
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      simp only [psMul12_tmul, map_mul]
      exact congrArg₂ (· * ·) (hL a) (hR b)
  have hm21 : ∀ z : (p1AA R).A,
      (psShuffleUVHom R).toAlgebraHom
        (psMul21 ((psShuffleUInclL R).comp (p1LocUHom R true))
          ((psShuffleUInclR R).comp (p1LocUHom R true)) z) =
      psMul21 ((psShuffleVInclL R).comp (p1LocVHom R true))
        ((psShuffleVInclR R).comp (p1LocVHom R true)) z := by
    have hlin : (psShuffleUVHom R).toAlgebraHom.toLinearMap.comp
          (psMul21 ((psShuffleUInclL R).comp (p1LocUHom R true))
            ((psShuffleUInclR R).comp (p1LocUHom R true))) =
        psMul21 ((psShuffleVInclL R).comp (p1LocVHom R true))
          ((psShuffleVInclR R).comp (p1LocVHom R true)) := by
      apply (aaPathBasis R).ext
      intro pq
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, psMul21, Module.Basis.constr_basis,
        map_zsmul, map_mul]
      congr 1
      exact congrArg₂ (· * ·) (hR (pinOfPath R pq.2)) (hL (pinOfPath R pq.1))
    exact fun z ↦ congrArg (fun f ↦ f z) hlin
  have hext : ∀ {A B : DifferentialGradedAlgebra.{0, 0} R} {f g : A.Hom B},
      f.toAlgebraHom = g.toAlgebraHom → f = g := by
    rintro _ _ ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl
  apply hext
  apply AlgHom.ext
  intro x
  change (psShuffleUVHom R).toAlgebraHom ((psShuffleUHom R).toAlgebraHom x) =
    (psShuffleVHom R).toAlgebraHom x
  dsimp only [psShuffleUHom, psShuffleVHom]
  rw [psLiftPair_apply, psLiftPair_apply, map_add, hm12, hm21]

/-- Image of the vertex idempotent `e_{(i, j)}` in `psShuffleU R`. -/
lemma psShuffleUHom_idem (i j : Fin 8) :
    (psShuffleUHom R).toAlgebraHom (psIdem R (finProdFinEquiv (i, j))) =
      Finsupp.single (@shuffleNil 8
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
        (p1DrinUIsPin R) i j) 1 := by
  dsimp only [psShuffleUHom]
  rw [psLiftPair_apply]
  change psMul12 ((psShuffleUInclL R).comp (p1LocUHom R true))
      ((psShuffleUInclR R).comp (p1LocUHom R true))
      (aaOf R ((p1PinFD R).idem (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 ⊗ₜ[R]
        (p1PinFD R).idem (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) + 0 + 0 + 0) +
    psMul21 _ _ 0 = _
  rw [add_zero, add_zero, add_zero, map_zero, add_zero, Equiv.symm_apply_apply, psMul12_tmul]
  change (psShuffleUInclL R).toAlgebraHom
      (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
        (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver true) i)) *
    (psShuffleUInclR R).toAlgebraHom
      (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
        (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver true) j)) = _
  rw [@drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true),
    @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)]
  exact @shuffleInclL_idem_mul_inclR_idem R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
    (p1DrinUData R) (p1DrinUIsPin R) (p1DrinU_pinFree R) i j

/-- Image of the vertex idempotent `e_{(i, j)}` in `psShuffleV R`. -/
lemma psShuffleVHom_idem (i j : Fin 8) :
    (psShuffleVHom R).toAlgebraHom (psIdem R (finProdFinEquiv (i, j))) =
      Finsupp.single (@shuffleNil 8
        (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true))
        (p1DrinVIsPin R) i j) 1 := by
  dsimp only [psShuffleVHom]
  rw [psLiftPair_apply]
  change psMul12 ((psShuffleVInclL R).comp (p1LocVHom R true))
      ((psShuffleVInclR R).comp (p1LocVHom R true))
      (aaOf R ((p1PinFD R).idem (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 ⊗ₜ[R]
        (p1PinFD R).idem (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) + 0 + 0 + 0) +
    psMul21 _ _ 0 = _
  rw [add_zero, add_zero, add_zero, map_zero, add_zero, Equiv.symm_apply_apply, psMul12_tmul]
  change (psShuffleVInclL R).toAlgebraHom
      (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
        (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver true) i)) *
    (psShuffleVInclR R).toAlgebraHom
      (@drinInclAlg R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
        (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver true) j)) = _
  rw [@drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true),
    @drinInclAlg_vertexIdempotent R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)]
  exact @shuffleInclL_idem_mul_inclR_idem R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true))
    (p1DrinVData R) (p1DrinVIsPin R) (p1DrinV_pinFree R) i j

lemma psShuffleUHom_incl1_tmul (a : (p1PinFD R).toDGA.A) (b : (p1DiagFD R).toDGA.A) :
    (psShuffleUHom R).toAlgebraHom
        ((psIncl1 R).toAlgebraHom
          (a ᵍ⊗ₜ[R] b : (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) =
      (psShuffleUInclL R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom a) *
        (psShuffleUInclR R).toAlgebraHom
          ((p1LocUHom R true).toAlgebraHom ((p1ForgetHom R).toAlgebraHom b)) :=
  psLiftPair_incl1_tmul _ _ _ _ a b

lemma psShuffleUHom_incl2_tmul (a : (p1DiagFD R).toDGA.A) (b : (p1PinFD R).toDGA.A) :
    (psShuffleUHom R).toAlgebraHom
        ((psIncl2 R).toAlgebraHom
          (a ᵍ⊗ₜ[R] b : (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading)) =
      (psShuffleUInclL R).toAlgebraHom
          ((p1LocUHom R true).toAlgebraHom ((p1ForgetHom R).toAlgebraHom a)) *
        (psShuffleUInclR R).toAlgebraHom ((p1LocUHom R true).toAlgebraHom b) :=
  psLiftPair_incl2_tmul _ _ _ _ a b

lemma psShuffleVHom_incl1_tmul (a : (p1PinFD R).toDGA.A) (b : (p1DiagFD R).toDGA.A) :
    (psShuffleVHom R).toAlgebraHom
        ((psIncl1 R).toAlgebraHom
          (a ᵍ⊗ₜ[R] b : (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) =
      (psShuffleVInclL R).toAlgebraHom ((p1LocVHom R true).toAlgebraHom a) *
        (psShuffleVInclR R).toAlgebraHom
          ((p1LocVHom R true).toAlgebraHom ((p1ForgetHom R).toAlgebraHom b)) :=
  psLiftPair_incl1_tmul _ _ _ _ a b

lemma psShuffleVHom_incl2_tmul (a : (p1DiagFD R).toDGA.A) (b : (p1PinFD R).toDGA.A) :
    (psShuffleVHom R).toAlgebraHom
        ((psIncl2 R).toAlgebraHom
          (a ᵍ⊗ₜ[R] b : (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading)) =
      (psShuffleVInclL R).toAlgebraHom
          ((p1LocVHom R true).toAlgebraHom ((p1ForgetHom R).toAlgebraHom a)) *
        (psShuffleVInclR R).toAlgebraHom ((p1LocVHom R true).toAlgebraHom b) :=
  psLiftPair_incl2_tmul _ _ _ _ a b

end ShuffleObjs

end IntegralARC.PuncturedSquare
