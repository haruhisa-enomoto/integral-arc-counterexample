/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.PuncturedSquare.Pushout
public import IntegralARC.ProjectiveLine.GraphHom
public import IntegralARC.Kernel.ExtKunneth
public import IntegralARC.Lift.FieldFiberConservativity
public import IntegralARC.Lift.FiniteDirectedResolution
public import IntegralARC.Lift.NonposResolution
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedEquivalenceQuasiIso
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorHomAdjunction
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorLeftPropertyP
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorAdmissible
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorPureSpan
public import StacksFrontier.Algebra.DifferentialGraded.Module.HomTotal
public import StacksFrontier.Algebra.DifferentialGraded.Module.HomComplexExtGeneral
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleFlip
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorRegularRight
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorAssocIso
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorBimoduleVariable
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionShift

/-! # One-arrow extension `C⟨θ⟩`, Künneth helpers, and K-flatness for `C → C⟨θ⟩`

Supporting module for `IntegralARC.PuncturedSquare.JoinHom` (Lemma 4.2):
1. Pin splitting of `A = A₀ ⊕ J` and `aaSub` summands.
2. The 1-arrow cone extension `C⟨θ⟩` (`PSTheta`) with `|θ| = -3`, `dθ = psOmega`, and its
   quasi-isomorphism `psThetaProj : PSTheta.toDGA R ⟶ (A ⊗ A).toDGA`.
3. Exterior-product derived Hom Künneth helpers over a field `k`.
4. Left K-flatness machinery and `tensorPreservesQuasiIso_psThetaIncl`.
-/

@[expose] public noncomputable section

namespace IntegralARC.PuncturedSquare

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open TauCeti TauCeti.PathAlgebra MulOpposite
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule DifferentialGraded.Bimodule
open IntegralARC.Lift IntegralARC.ProjectiveLine IntegralARC.Kernel
open scoped TensorProduct DirectSum GradedTensorProduct BigOperators

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

local instance (priority := high) jhModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) jhAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) :
    Module R A.A := A.isAlg.toModule

/-! ## Section 1: Pin splitting of `A = A₀ ⊕ J` and `aaSub` summands -/

section PinFactorization

variable (R : Type) [CommRing R]

lemma path_eta_unique_arrow {u v : P1V true} (e : u ⟶ v) (he : e.1.isPin = true) :
    e.1 = .eta ∧ u.toFin = 5 ∧ v.toFin = 4 := by
  have heta : e.1 = .eta := by
    cases h : e.1 <;> simp [h, P1Label.isPin] at he ⊢
  refine ⟨heta, ?_, ?_⟩
  · have := e.2.2.1; rw [heta] at this; exact this.symm
  · have := e.2.2.2; rw [heta] at this; exact this.symm

/-- The pin arrow `η` as an element of `pathAlgebra R (P1V true)`. -/
abbrev p1EtaPA : pathAlgebra R (P1V true) := ofArrow (k := R) (Q := P1V true) p1EtaArrow

/-- Split a pin-containing path `p : i ⟶ j` in `P1V true` uniquely at its single `η : 5 ⟶ 4` arrow
into `(pR, pL)` with `pR : i ⟶ 5` and `pL : 4 ⟶ j`. -/
def splitPinPath {i : P1V true} : ∀ {j : P1V true} (p : Quiver.Path i j),
    pathHasPin p = true →
    Quiver.Path i (P1V.of true 5) × Quiver.Path (P1V.of true 4) j
  | _, .nil, hp => absurd hp (by simp [pathHasPin])
  | j, .cons (b := mid) q e, hp =>
    if hq : pathHasPin q = true then
      let s := splitPinPath q hq
      (s.1, s.2.cons e)
    else
      have hqf : pathHasPin q = false := Bool.eq_false_iff.mpr hq
      have he : e.1.isPin = true := by
        simp only [pathHasPin_cons, hqf, Bool.false_or] at hp; exact hp
      have huniq := path_eta_unique_arrow e he
      have hmid : mid = P1V.of true 5 := huniq.2.1
      have hj : j = P1V.of true 4 := huniq.2.2
      (hmid ▸ q, hj ▸ .nil)

lemma splitPinPath_spec {i : P1V true} : ∀ {j : P1V true} (p : Quiver.Path i j)
    (hp : pathHasPin p = true),
    pathHasPin (splitPinPath p hp).1 = false ∧
    pathHasPin (splitPinPath p hp).2 = false ∧
    ((splitPinPath p hp).1.cons p1EtaArrow).comp (splitPinPath p hp).2 = p
  | _, .nil, hp => absurd hp (by simp [pathHasPin])
  | j, .cons (b := mid) q e, hp => by
    dsimp only [splitPinPath]
    split_ifs with hq
    · have he_false : e.1.isPin = false := by
        by_contra he
        simp only [Bool.not_eq_false] at he
        have hm5 : (5 : ℕ) = mid.toFin.val := congrArg Fin.val (path_eta_unique_arrow e he).2.1.symm
        have hm4 : mid.toFin.val ≤ 4 := (pin_bounds hq).2
        omega
      obtain ⟨h1, h2, h3⟩ := splitPinPath_spec q hq
      exact ⟨h1, by simp [h2, he_false], by rw [Quiver.Path.comp_cons, h3]⟩
    · have hqf : pathHasPin q = false := Bool.eq_false_iff.mpr hq
      have he : e.1.isPin = true := by
        simp only [pathHasPin_cons, hqf, Bool.false_or] at hp; exact hp
      have huniq := path_eta_unique_arrow e he
      have hmid : mid = P1V.of true 5 := huniq.2.1
      have hj : j = P1V.of true 4 := huniq.2.2
      subst hmid; subst hj
      refine ⟨hqf, rfl, ?_⟩
      rw [Quiver.Path.comp_nil]
      congr 1
      rcases e with ⟨lbl, h1, h2, h3⟩
      have hlbl : lbl = .eta := huniq.1
      subst hlbl; rfl

/-- Uniqueness of the split `pR : i ⟶ 5`, `pL : 4 ⟶ j` for `pR.cons η |>.comp pL`. -/
lemma pathHasPin_comp_eta {i j : P1V true}
    (pR : Quiver.Path i (P1V.of true 5)) (pL : Quiver.Path (P1V.of true 4) j) :
    pathHasPin ((pR.cons p1EtaArrow).comp pL) = true := by
  rw [pathHasPin_comp, pathHasPin_cons]; simp [p1EtaArrow, P1Label.isPin]

lemma splitPinPath_comp_eta {i j : P1V true}
    (pR : Quiver.Path i (P1V.of true 5)) (pL : Quiver.Path (P1V.of true 4) j)
    (hpR : pathHasPin pR = false) (hpL : pathHasPin pL = false) :
    have hp : pathHasPin ((pR.cons p1EtaArrow).comp pL) = true := by
      rw [pathHasPin_comp, pathHasPin_cons]; simp [p1EtaArrow, P1Label.isPin]
    splitPinPath ((pR.cons p1EtaArrow).comp pL) hp = (pR, pL) := by
  induction pL with
  | nil =>
    change splitPinPath (pR.cons p1EtaArrow) _ = (pR, .nil)
    dsimp only [splitPinPath]
    split_ifs with h
    · exact absurd (hpR.symm.trans h) Bool.false_ne_true
    · rfl
  | @cons mid k q e ih =>
    have hqf : pathHasPin q = false := (Bool.or_eq_false_iff.mp hpL).1
    have hcomp_true : pathHasPin ((pR.cons p1EtaArrow).comp q) = true := by
      rw [pathHasPin_comp, pathHasPin_cons]; simp [p1EtaArrow, P1Label.isPin]
    change splitPinPath (((pR.cons p1EtaArrow).comp q).cons e) _ = (pR, q.cons e)
    dsimp only [splitPinPath]
    split_ifs with h
    · rw [ih hqf]

lemma p1ForgetAlgHom_ofPath_lift {a b : P1V false} (r : Quiver.Path a b) :
    ∃ (r' : Quiver.Path (P1V.of true a.toFin) (P1V.of true b.toFin))
      (hr' : pathHasPin r' = false),
      p1ForgetAlgHom R (ofPath (k := R) (Q := P1V false) ⟨a, b, r⟩) =
        ofPath (k := R) (Q := P1V true) ⟨_, _, r'⟩ ∧
      liftPinFreePath r' hr' = r := by
  induction r with
  | nil =>
    refine ⟨.nil, rfl, ?_, rfl⟩
    rw [← vertexIdempotent_eq_ofPath, p1ForgetAlgHom_vertexIdempotent, vertexIdempotent_eq_ofPath]
  | @cons c d r f ihr =>
    obtain ⟨r', hr', hfr, hlr⟩ := ihr
    have hf : f.1.isPin = false := f.2.1.resolve_left (by decide)
    refine ⟨r'.cons (p1ForgetArrow f), by simp [hr', p1ForgetArrow, hf], ?_, ?_⟩
    · have h1 : (ofPath (k := R) (Q := P1V false) ⟨a, d, r.cons f⟩) =
          ofArrow (k := R) (Q := P1V false) f * ofPath (k := R) (Q := P1V false) ⟨a, c, r⟩ := by
        rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl
      have h2 : (ofPath (k := R) (Q := P1V true) ⟨P1V.of true a.toFin, P1V.of true d.toFin,
          r'.cons (p1ForgetArrow f)⟩) =
          ofArrow (k := R) (Q := P1V true) (p1ForgetArrow f) *
            ofPath (k := R) (Q := P1V true) ⟨_, _, r'⟩ := by
        rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl
      rw [h1, map_mul, hfr, p1ForgetAlgHom_ofArrow, h2]
    · simp only [liftPinFreePath, hlr]; rfl

lemma p1ForgetAlgHom_injective : Function.Injective (p1ForgetAlgHom R) := by
  let retFn : TauCeti.Quiver.TotalPath (P1V true) → pathAlgebra R (P1V false) := fun p ↦
    if hp : pathHasPin p.2.2 = false then
      ofPath (k := R) (Q := P1V false)
        ⟨P1V.of false p.1.toFin, P1V.of false p.2.1.toFin, liftPinFreePath p.2.2 hp⟩
    else 0
  let ret : pathAlgebra R (P1V true) →ₗ[R] pathAlgebra R (P1V false) :=
    (pathAlgebraBasis R (P1V true)).constr R retFn
  have hcomp : ret.comp (p1ForgetAlgHom R).toLinearMap = LinearMap.id := by
    apply (pathAlgebraBasis R (P1V false)).ext
    intro ⟨i, j, q⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply, coe_pathAlgebraBasis]
    obtain ⟨r', hr', hfr, hlr⟩ := p1ForgetAlgHom_ofPath_lift R q
    rw [hfr]
    have hret := (pathAlgebraBasis R (P1V true)).constr_basis R retFn
      ⟨P1V.of true i.toFin, P1V.of true j.toFin, r'⟩
    rw [coe_pathAlgebraBasis] at hret
    rw [show ret _ = retFn _ from hret]
    simp only [retFn, dite_eq_left hr', hlr]
    rfl
  exact Function.LeftInverse.injective (g := ret) fun x ↦ LinearMap.congr_fun hcomp x

lemma pinProj_false_eq_range :
    ∀ x : (p1PinFD R).toDGA.A, pinProj R false x = x →
      ∃ y : (p1DiagFD R).toDGA.A, (p1ForgetHom R).toAlgebraHom y = x := by
  intro x hx
  rw [← hx]
  have hspan : x ∈ Submodule.span R (Set.range (pathAlgebraBasis R (P1V true))) := by
    rw [(pathAlgebraBasis R (P1V true)).span_eq]; trivial
  refine Submodule.span_induction
    (p := fun u _ ↦ ∃ y : (p1DiagFD R).toDGA.A, (p1ForgetHom R).toAlgebraHom y = pinProj R false u)
    ?_ ⟨0, by simp⟩
    (fun u v _ _ ⟨yu, hu⟩ ⟨yv, hv⟩ ↦ ⟨yu + yv, by simp [hu, hv]⟩)
    (fun r u _ ⟨yu, hu⟩ ↦ ⟨r • yu, by
      change (p1ForgetHom R).toAlgebraHom (r • yu) = pinProj R false (r • u)
      rw [map_smul, map_smul, hu]⟩) hspan
  rintro _ ⟨⟨i, j, p⟩, rfl⟩
  rw [coe_pathAlgebraBasis]
  change ∃ y : pathAlgebra R (P1V false), p1ForgetAlgHom R y = pathPinProj R false (ofPath ⟨i, j, p⟩)
  have hp_eq : pathPinProj R false (ofPath ⟨i, j, p⟩) =
      if pathHasPin p = false then ofPath ⟨i, j, p⟩ else 0 := by
    simpa [pathPinProj, coe_pathAlgebraBasis] using
      (pathAlgebraBasis R (P1V true)).constr_basis R
        (fun q : TauCeti.Quiver.TotalPath (P1V true) ↦
          if pathHasPin q.2.2 = false then pathAlgebraBasis R (P1V true) q else 0) ⟨i, j, p⟩
  rw [hp_eq]
  split_ifs with hp
  · exact ⟨ofPath (k := R) (Q := P1V false)
      ⟨P1V.of false i.toFin, P1V.of false j.toFin, liftPinFreePath p hp⟩,
      p1ForgetAlgHom_liftPinFreePath R p hp⟩
  · exact ⟨0, map_zero _⟩

/-- `p1ForgetAlgHom R` as a linear equivalence onto the pin-free summand of `A`. -/
def p1ForgetEquiv : (p1DiagFD R).toDGA.A ≃ₗ[R] LinearMap.range (pinProj R false) :=
  LinearEquiv.ofBijective
    ((p1ForgetHom R).toAlgebraHom.toLinearMap.codRestrict (LinearMap.range (pinProj R false))
      fun y ↦ ⟨(p1ForgetHom R).toAlgebraHom y, pinProj_false_p1ForgetHom R y⟩)
    ⟨fun x y h ↦ p1ForgetAlgHom_injective R (congrArg Subtype.val h),
     fun ⟨x, w, hw⟩ ↦ by
      have hfix : pinProj R false x = x := by
        rw [← hw, pinProj_comp]; simp
      obtain ⟨y, hy⟩ := pinProj_false_eq_range R x hfix
      exact ⟨y, Subtype.ext hy⟩⟩

lemma p1_pinProj_true_mul_e4 (x : (p1PinFD R).toDGA.A) :
    pinProj R true x * (p1PinFD R).idem (4 : Fin 8) = 0 := by
  have h : (LinearMap.mulRight R ((p1PinFD R).idem (4 : Fin 8))).comp (pinProj R true) = 0 := by
    apply (pathAlgebraBasis R (P1V true)).ext
    intro ⟨i, j, p⟩
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.zero_apply,
      coe_pathAlgebraBasis]
    have hp_eq : pathPinProj R true (ofPath ⟨i, j, p⟩) =
        if pathHasPin p = true then ofPath ⟨i, j, p⟩ else 0 := by
      simpa [pathPinProj, coe_pathAlgebraBasis] using
        (pathAlgebraBasis R (P1V true)).constr_basis R
          (fun q : TauCeti.Quiver.TotalPath (P1V true) ↦
            if pathHasPin q.2.2 = true then pathAlgebraBasis R (P1V true) q else 0) ⟨i, j, p⟩
    change pathPinProj R true (ofPath ⟨i, j, p⟩) * vertexIdempotent R (P1V.of true 4) = 0
    rw [hp_eq]
    split_ifs with hp
    · have hne : P1V.of true 4 ≠ i := by
        intro heq
        have hb : (5 : ℕ) ≤ i.toFin.val := (pin_bounds hp).1
        rw [← heq] at hb; simp [P1V.toFin, P1V.of] at hb
      exact ofPath_mul_vertexIdempotent_of_ne ⟨i, j, p⟩ hne
    · exact zero_mul _
  exact LinearMap.congr_fun h x

lemma p1_e5_mul_pinProj_true (x : (p1PinFD R).toDGA.A) :
    (p1PinFD R).idem (5 : Fin 8) * pinProj R true x = 0 := by
  have h : (LinearMap.mulLeft R ((p1PinFD R).idem (5 : Fin 8))).comp (pinProj R true) = 0 := by
    apply (pathAlgebraBasis R (P1V true)).ext
    intro ⟨i, j, p⟩
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply,
      coe_pathAlgebraBasis]
    have hp_eq : pathPinProj R true (ofPath ⟨i, j, p⟩) =
        if pathHasPin p = true then ofPath ⟨i, j, p⟩ else 0 := by
      simpa [pathPinProj, coe_pathAlgebraBasis] using
        (pathAlgebraBasis R (P1V true)).constr_basis R
          (fun q : TauCeti.Quiver.TotalPath (P1V true) ↦
            if pathHasPin q.2.2 = true then pathAlgebraBasis R (P1V true) q else 0) ⟨i, j, p⟩
    change vertexIdempotent R (P1V.of true 5) * pathPinProj R true (ofPath ⟨i, j, p⟩) = 0
    rw [hp_eq]
    split_ifs with hp
    · have hne : P1V.of true 5 ≠ j := by
        intro heq
        have hb : j.toFin.val ≤ 4 := (pin_bounds hp).2
        rw [← heq] at hb; simp [P1V.toFin, P1V.of] at hb
      exact vertexIdempotent_mul_ofPath_of_ne ⟨i, j, p⟩ hne
    · exact mul_zero _
  exact LinearMap.congr_fun h x

/-- The left ideal `A e = { a | a * e = a }` as an `R`-submodule. -/
def leftIdemSub {A : DifferentialGradedAlgebra.{0, 0} R} (e : A.A) : Submodule R A.A :=
  LinearMap.ker (LinearMap.mulRight R e - LinearMap.id)

/-- The right ideal `e A = { a | e * a = a }` as an `R`-submodule. -/
def rightIdemSub {A : DifferentialGradedAlgebra.{0, 0} R} (e : A.A) : Submodule R A.A :=
  LinearMap.ker (LinearMap.mulLeft R e - LinearMap.id)

lemma mem_leftIdemSub {A : DifferentialGradedAlgebra.{0, 0} R} {e a : A.A} :
    a ∈ leftIdemSub R e ↔ a * e = a := by
  simp [leftIdemSub, sub_eq_zero]

lemma mem_rightIdemSub {A : DifferentialGradedAlgebra.{0, 0} R} {e a : A.A} :
    a ∈ rightIdemSub R e ↔ e * a = a := by
  simp [rightIdemSub, sub_eq_zero]

/-- Explicit isomorphism `(A₀ e_4) ⊗_R (e_5 A₀) ≃ₗ[R] range (pinProj R true)` sending
`a ⊗ b ↦ a * η * b`. -/
def pinSplitEquiv :
    (leftIdemSub R ((p1DiagFD R).idem (4 : Fin 8)) ⊗[R]
      rightIdemSub R ((p1DiagFD R).idem (5 : Fin 8))) ≃ₗ[R]
      LinearMap.range (pinProj R true) := by
  let L4 := leftIdemSub R ((p1DiagFD R).idem (4 : Fin 8))
  let R5 := rightIdemSub R ((p1DiagFD R).idem (5 : Fin 8))
  let ι : (p1DiagFD R).toDGA.A →ₐ[R] (p1PinFD R).toDGA.A := (p1ForgetHom R).toAlgebraHom
  let toFunRaw : L4 ⊗[R] R5 →ₗ[R] (p1PinFD R).toDGA.A :=
    TensorProduct.lift
      { toFun := fun a ↦
          { toFun := fun b ↦ ι a.1 * p1Eta R * ι b.1
            map_add' := fun _ _ ↦ by simp [map_add, mul_add]
            map_smul' := fun r _ ↦ by simp [map_smul, mul_smul_comm] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, add_mul]
        map_smul' := fun r _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul, smul_mul_assoc] }
  have hmem : ∀ z : L4 ⊗[R] R5, toFunRaw z ∈ LinearMap.range (pinProj R true) := by
    intro z
    refine ⟨toFunRaw z, ?_⟩
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b =>
      change pinProj R true (ι a.1 * p1Eta R * ι b.1) = ι a.1 * p1Eta R * ι b.1
      have ha : pinProj R false (ι a.1) = ι a.1 := pinProj_false_p1ForgetHom R a.1
      have hb : pinProj R false (ι b.1) = ι b.1 := pinProj_false_p1ForgetHom R b.1
      have he : pinProj R true (p1Eta R) = p1Eta R := p1Eta_pinProj R true
      have h1 : pinProj R true (ι a.1 * p1Eta R) = ι a.1 * p1Eta R := by
        conv_lhs => rw [← ha, ← he]
        exact (pinProj_mul_eq R false true (by simp) (ι a.1) (p1Eta R)).trans (by rw [ha, he])
      conv_lhs => rw [← h1, ← hb]
      exact (pinProj_mul_eq R true false (by simp) _ _).trans (by rw [h1, hb])
  let fwd : L4 ⊗[R] R5 →ₗ[R] LinearMap.range (pinProj R true) := toFunRaw.codRestrict _ hmem
  let invFn : TauCeti.Quiver.TotalPath (P1V true) → L4 ⊗[R] R5 := fun p ↦
    if hp : pathHasPin p.2.2 = true then
      let s := splitPinPath p.2.2 hp
      let hs := splitPinPath_spec p.2.2 hp
      let aL : L4 := ⟨ofPath (k := R) (Q := P1V false)
          ⟨P1V.of false 4, P1V.of false p.2.1.toFin, liftPinFreePath s.2 hs.2.1⟩,
        (mem_leftIdemSub R).mpr (ofPath_mul_vertexIdempotent (k := R) (Q := P1V false) _)⟩
      let bR : R5 := ⟨ofPath (k := R) (Q := P1V false)
          ⟨P1V.of false p.1.toFin, P1V.of false 5, liftPinFreePath s.1 hs.1⟩,
        (mem_rightIdemSub R).mpr (vertexIdempotent_mul_ofPath (k := R) (Q := P1V false) _)⟩
      aL ⊗ₜ[R] bR
    else 0
  let invRaw : pathAlgebra R (P1V true) →ₗ[R] L4 ⊗[R] R5 :=
    (pathAlgebraBasis R (P1V true)).constr R invFn
  let inv : LinearMap.range (pinProj R true) →ₗ[R] L4 ⊗[R] R5 := invRaw.comp (Submodule.subtype _)
  refine LinearEquiv.ofLinear fwd inv ?_ ?_
  · apply LinearMap.ext; rintro ⟨x, w, hw⟩
    apply Subtype.ext
    have hfix : pinProj R true x = x := by rw [← hw, pinProj_comp]; simp
    change toFunRaw (invRaw x) = x
    rw [← hfix]
    have hcomp : (toFunRaw.comp invRaw).comp (pinProj R true) = pinProj R true := by
      apply (pathAlgebraBasis R (P1V true)).ext
      intro ⟨i, j, p⟩
      simp only [LinearMap.comp_apply, coe_pathAlgebraBasis]
      have hp_eq : pathPinProj R true (ofPath (k := R) (Q := P1V true) ⟨i, j, p⟩) =
          if pathHasPin p = true then ofPath (k := R) (Q := P1V true) ⟨i, j, p⟩ else 0 := by
        simpa only [pathPinProj, coe_pathAlgebraBasis] using
          (pathAlgebraBasis R (P1V true)).constr_basis R
            (fun q : TauCeti.Quiver.TotalPath (P1V true) ↦
              if pathHasPin q.2.2 = true then pathAlgebraBasis R (P1V true) q else 0) ⟨i, j, p⟩
      change toFunRaw (invRaw (pathPinProj R true (ofPath (k := R) (Q := P1V true) ⟨i, j, p⟩))) =
        pathPinProj R true (ofPath (k := R) (Q := P1V true) ⟨i, j, p⟩)
      rw [hp_eq]
      split_ifs with hp
      · have hinv := (pathAlgebraBasis R (P1V true)).constr_basis R invFn ⟨i, j, p⟩
        rw [coe_pathAlgebraBasis] at hinv
        rw [show invRaw _ = invFn _ from hinv]
        simp only [invFn, dite_eq_left hp]
        have hs := splitPinPath_spec p hp
        have hL := p1ForgetAlgHom_liftPinFreePath R (splitPinPath p hp).2 hs.2.1
        have hR := p1ForgetAlgHom_liftPinFreePath R (splitPinPath p hp).1 hs.1
        exact (show p1ForgetAlgHom R (ofPath (k := R) (Q := P1V false)
              ⟨P1V.of false 4, P1V.of false j.toFin, liftPinFreePath (splitPinPath p hp).2 hs.2.1⟩) *
            p1EtaPA R *
            p1ForgetAlgHom R (ofPath (k := R) (Q := P1V false)
              ⟨P1V.of false i.toFin, P1V.of false 5, liftPinFreePath (splitPinPath p hp).1 hs.1⟩) =
            ofPath (k := R) (Q := P1V true) ⟨i, j, p⟩ from by
          rw [show p1ForgetAlgHom R (ofPath (k := R) (Q := P1V false)
                ⟨P1V.of false 4, P1V.of false j.toFin, liftPinFreePath (splitPinPath p hp).2 hs.2.1⟩) =
              ofPath (k := R) (Q := P1V true) ⟨P1V.of true 4, j, (splitPinPath p hp).2⟩ from hL,
            show p1ForgetAlgHom R (ofPath (k := R) (Q := P1V false)
                ⟨P1V.of false i.toFin, P1V.of false 5, liftPinFreePath (splitPinPath p hp).1 hs.1⟩) =
              ofPath (k := R) (Q := P1V true) ⟨i, P1V.of true 5, (splitPinPath p hp).1⟩ from hR,
            mul_assoc, p1EtaPA, ofArrow_eq_ofPath]
          have hc1 : (ofPath (k := R) (Q := P1V true) ⟨P1V.of true 5, P1V.of true 4,
                p1EtaArrow.toPath⟩) *
              ofPath (k := R) (Q := P1V true) ⟨i, P1V.of true 5, (splitPinPath p hp).1⟩ =
              ofPath (k := R) (Q := P1V true) ⟨i, P1V.of true 4, (splitPinPath p hp).1.cons p1EtaArrow⟩ := by
            rw [ofPath_mul_ofPath_of_comp]; rfl
          rw [hc1]
          exact (ofPath_mul_ofPath_of_comp (splitPinPath p hp).2
            ((splitPinPath p hp).1.cons p1EtaArrow)).trans (by rw [hs.2.2]))
      · exact (congrArg (fun u ↦ toFunRaw u) (map_zero invRaw)).trans (map_zero toFunRaw)
    exact LinearMap.congr_fun hcomp x
  · refine TensorProduct.ext' fun a b ↦ ?_
    have ha := (mem_leftIdemSub R).mp a.2
    have hb := (mem_rightIdemSub R).mp b.2
    change invRaw (ι a.1 * p1Eta R * ι b.1) = a ⊗ₜ[R] b
    have hspan (u : pathAlgebra R (P1V false)) :
        u ∈ Submodule.span R (Set.range (pathAlgebraBasis R (P1V false))) := by
      rw [(pathAlgebraBasis R (P1V false)).span_eq]; trivial
    -- Helper on arbitrary pin-free basis paths
    have hpath : ∀ (u v : pathAlgebra R (P1V false))
        (hu : u * vertexIdempotent R (P1V.of false 4) = u)
        (hv : vertexIdempotent R (P1V.of false 5) * v = v),
        invRaw (p1ForgetAlgHom R u * p1EtaPA R * p1ForgetAlgHom R v) =
          (⟨u, (mem_leftIdemSub R).mpr hu⟩ : L4) ⊗ₜ[R] (⟨v, (mem_rightIdemSub R).mpr hv⟩ : R5) := by
      intro u v hu hv
      let e4 : pathAlgebra R (P1V false) := vertexIdempotent R (P1V.of false 4)
      let e5 : pathAlgebra R (P1V false) := vertexIdempotent R (P1V.of false 5)
      have he4_idem : ∀ x : pathAlgebra R (P1V false), x * e4 ∈ L4 := fun x ↦
        (mem_leftIdemSub R).mpr (by
          change (x * e4) * e4 = x * e4; rw [mul_assoc, vertexIdempotent_mul_self])
      have he5_idem : ∀ y : pathAlgebra R (P1V false), e5 * y ∈ R5 := fun y ↦
        (mem_rightIdemSub R).mpr (by
          change e5 * (e5 * y) = e5 * y; rw [← mul_assoc, vertexIdempotent_mul_self])
      suffices hall : ∀ x y : pathAlgebra R (P1V false),
          invRaw (p1ForgetAlgHom R (x * e4) * p1EtaPA R * p1ForgetAlgHom R (e5 * y)) =
            (⟨x * e4, he4_idem x⟩ : L4) ⊗ₜ[R] (⟨e5 * y, he5_idem y⟩ : R5) by
        have h := hall u v
        have hu' : (⟨u * e4, he4_idem u⟩ : L4) = ⟨u, (mem_leftIdemSub R).mpr hu⟩ := Subtype.ext hu
        have hv' : (⟨e5 * v, he5_idem v⟩ : R5) = ⟨v, (mem_rightIdemSub R).mpr hv⟩ := Subtype.ext hv
        rw [hu', hv'] at h
        rwa [hu, hv] at h
      intro x y
      refine Submodule.span_induction
        (p := fun x _ ↦ invRaw (p1ForgetAlgHom R (x * e4) * p1EtaPA R * p1ForgetAlgHom R (e5 * y)) =
          (⟨x * e4, he4_idem x⟩ : L4) ⊗ₜ[R] (⟨e5 * y, he5_idem y⟩ : R5))
        ?_ (by
          change invRaw (p1ForgetAlgHom R (0 * e4) * p1EtaPA R * p1ForgetAlgHom R (e5 * y)) = _
          have hz : (⟨(0 : pathAlgebra R (P1V false)) * e4, he4_idem 0⟩ : L4) = 0 :=
            Subtype.ext (zero_mul e4)
          rw [hz, TensorProduct.zero_tmul, zero_mul, map_zero, zero_mul, zero_mul, map_zero])
        (fun x₁ x₂ _ _ h1 h2 ↦ by
          have : (⟨(x₁ + x₂) * e4, he4_idem (x₁ + x₂)⟩ : L4) =
              ⟨x₁ * e4, he4_idem x₁⟩ + ⟨x₂ * e4, he4_idem x₂⟩ :=
            Subtype.ext (show (x₁ + x₂) * e4 = x₁ * e4 + x₂ * e4 from add_mul x₁ x₂ e4)
          rw [this, TensorProduct.add_tmul, ← h1, ← h2]
          rw [add_mul x₁ x₂ e4, map_add, add_mul, add_mul, map_add])
        (fun r x₁ _ h1 ↦ by
          have : (⟨(r • x₁) * e4, he4_idem (r • x₁)⟩ : L4) =
              r • ⟨x₁ * e4, he4_idem x₁⟩ :=
            Subtype.ext (show (r • x₁) * e4 = r • (x₁ * e4) from smul_mul_assoc r x₁ e4)
          rw [this, ← TensorProduct.smul_tmul', ← h1]
          rw [smul_mul_assoc r x₁ e4, map_smul, smul_mul_assoc, smul_mul_assoc, map_smul]) (hspan x)
      rintro _ ⟨⟨i₁, j₁, p₁⟩, rfl⟩
      refine Submodule.span_induction
        (p := fun y _ ↦ invRaw (p1ForgetAlgHom R ((pathAlgebraBasis R (P1V false) ⟨i₁, j₁, p₁⟩) * e4) *
            p1EtaPA R * p1ForgetAlgHom R (e5 * y)) =
          (⟨(pathAlgebraBasis R (P1V false) ⟨i₁, j₁, p₁⟩) * e4, he4_idem _⟩ : L4) ⊗ₜ[R]
            (⟨e5 * y, he5_idem y⟩ : R5))
        ?_ (by
          have hz : (⟨e5 * (0 : pathAlgebra R (P1V false)), he5_idem 0⟩ : R5) = 0 :=
            Subtype.ext (show e5 * (0 : pathAlgebra R (P1V false)) = 0 from mul_zero e5)
          rw [hz, TensorProduct.tmul_zero, mul_zero, map_zero, mul_zero, map_zero])
        (fun y₁ y₂ _ _ h1 h2 ↦ by
          have : (⟨e5 * (y₁ + y₂), he5_idem (y₁ + y₂)⟩ : R5) =
              ⟨e5 * y₁, he5_idem y₁⟩ + ⟨e5 * y₂, he5_idem y₂⟩ :=
            Subtype.ext (show e5 * (y₁ + y₂) = e5 * y₁ + e5 * y₂ from mul_add e5 y₁ y₂)
          rw [this, TensorProduct.tmul_add, ← h1, ← h2]
          rw [mul_add e5 y₁ y₂, map_add, mul_add, map_add])
        (fun r y₁ _ h1 ↦ by
          have : (⟨e5 * (r • y₁), he5_idem (r • y₁)⟩ : R5) =
              r • ⟨e5 * y₁, he5_idem y₁⟩ :=
            Subtype.ext (show e5 * (r • y₁) = r • (e5 * y₁) from mul_smul_comm r e5 y₁)
          rw [this, TensorProduct.tmul_smul, ← h1]
          rw [mul_smul_comm r e5 y₁, map_smul, mul_smul_comm, map_smul])
        (hspan y)
      rintro _ ⟨⟨i₂, j₂, p₂⟩, rfl⟩
      rw [coe_pathAlgebraBasis]
      by_cases hi₁ : i₁ = P1V.of false 4
      · subst hi₁
        by_cases hj₂ : j₂ = P1V.of false 5
        · subst hj₂
          have hm1 : (ofPath ⟨P1V.of false 4, j₁, p₁⟩ : pathAlgebra R (P1V false)) * e4 =
              ofPath ⟨P1V.of false 4, j₁, p₁⟩ := ofPath_mul_vertexIdempotent p₁
          have hm2 : e5 * (ofPath ⟨i₂, P1V.of false 5, p₂⟩ : pathAlgebra R (P1V false)) =
              ofPath ⟨i₂, P1V.of false 5, p₂⟩ := vertexIdempotent_mul_ofPath p₂
          obtain ⟨q₁, hq₁, hf₁, hl₁⟩ := p1ForgetAlgHom_ofPath_lift R p₁
          obtain ⟨q₂, hq₂, hf₂, hl₂⟩ := p1ForgetAlgHom_ofPath_lift R p₂
          have hmul_path : (ofPath (k := R) (Q := P1V true)
                ⟨P1V.of true (P1V.of false 4).toFin, P1V.of true j₁.toFin, q₁⟩) *
              p1EtaPA R *
              ofPath (k := R) (Q := P1V true)
                ⟨P1V.of true i₂.toFin, P1V.of true (P1V.of false 5).toFin, q₂⟩ =
              ofPath (k := R) (Q := P1V true) ⟨P1V.of true i₂.toFin, P1V.of true j₁.toFin,
                (q₂.cons p1EtaArrow).comp q₁⟩ := by
            rw [mul_assoc, p1EtaPA, ofArrow_eq_ofPath]
            have hstep1 : ofPath (k := R) (Q := P1V true) ⟨P1V.of true 5, P1V.of true 4, p1EtaArrow.toPath⟩ *
                ofPath (k := R) (Q := P1V true) ⟨P1V.of true i₂.toFin, P1V.of true 5, q₂⟩ =
                ofPath (k := R) (Q := P1V true) ⟨P1V.of true i₂.toFin, P1V.of true 4, q₂.cons p1EtaArrow⟩ := by
              rw [ofPath_mul_ofPath_of_comp (k := R) (Q := P1V true) (p := p1EtaArrow.toPath) (q := q₂)]
              rfl
            exact (congrArg (ofPath (k := R) (Q := P1V true) ⟨P1V.of true 4, P1V.of true j₁.toFin, q₁⟩ * ·) hstep1).trans
              (ofPath_mul_ofPath_of_comp (k := R) (Q := P1V true) (p := q₁) (q := q₂.cons p1EtaArrow))
          have hpin_comp : pathHasPin ((q₂.cons p1EtaArrow).comp q₁) = true :=
            pathHasPin_comp_eta (pR := q₂) (pL := q₁)
          have hsp := splitPinPath_comp_eta (pR := q₂) (pL := q₁) hq₂ hq₁
          change invRaw (p1ForgetAlgHom R _ * p1EtaPA R * p1ForgetAlgHom R _) = _
          simp only [hm1, hm2, hf₁, hf₂, hmul_path]
          have hinv := (pathAlgebraBasis R (P1V true)).constr_basis R invFn
            ⟨P1V.of true i₂.toFin, P1V.of true j₁.toFin, (q₂.cons p1EtaArrow).comp q₁⟩
          rw [coe_pathAlgebraBasis] at hinv
          rw [show invRaw (ofPath ⟨P1V.of true i₂.toFin, P1V.of true j₁.toFin,
              (q₂.cons p1EtaArrow).comp q₁⟩) = invFn _ from hinv]
          simp only [invFn, dite_eq_left hpin_comp]
          have hsp1 : (splitPinPath ((q₂.cons p1EtaArrow).comp q₁) hpin_comp).1 = q₂ :=
            congrArg Prod.fst hsp
          have hsp2 : (splitPinPath ((q₂.cons p1EtaArrow).comp q₁) hpin_comp).2 = q₁ :=
            congrArg Prod.snd hsp
          congr 1 <;> apply Subtype.ext
          · have h2 : ofPath (k := R) (Q := P1V false)
                ⟨P1V.of false 4, P1V.of false j₁.toFin,
                  liftPinFreePath (splitPinPath ((q₂.cons p1EtaArrow).comp q₁) hpin_comp).2
                    (splitPinPath_spec _ hpin_comp).2.1⟩ =
              ofPath (k := R) (Q := P1V false) ⟨P1V.of false 4, P1V.of false j₁.toFin,
                liftPinFreePath q₁ hq₁⟩ := by
              have hlift : ∀ (r₁ r₂ : Quiver.Path (P1V.of true 4) (P1V.of true j₁.toFin))
                  (hr₁ : pathHasPin r₁ = false) (hr₂ : pathHasPin r₂ = false),
                  r₁ = r₂ → liftPinFreePath r₁ hr₁ = liftPinFreePath r₂ hr₂ := by
                rintro r _ hr₁ hr₂ rfl; rfl
              exact congrArg (fun r ↦ ofPath (k := R) (Q := P1V false)
                ⟨P1V.of false 4, P1V.of false j₁.toFin, r⟩)
                (hlift _ _ _ _ hsp2)
            exact h2.trans (by
              have hj : P1V.of false j₁.toFin = j₁ := by cases j₁; rfl
              exact congrArg (fun r ↦ ofPath (k := R) (Q := P1V false)
                ⟨P1V.of false 4, P1V.of false j₁.toFin, r⟩) hl₁ |>.trans (by
                  cases j₁; rfl))
          · have h2 : ofPath (k := R) (Q := P1V false)
                ⟨P1V.of false i₂.toFin, P1V.of false 5,
                  liftPinFreePath (splitPinPath ((q₂.cons p1EtaArrow).comp q₁) hpin_comp).1
                    (splitPinPath_spec _ hpin_comp).1⟩ =
              ofPath (k := R) (Q := P1V false) ⟨P1V.of false i₂.toFin, P1V.of false 5,
                liftPinFreePath q₂ hq₂⟩ := by
              have hlift : ∀ (r₁ r₂ : Quiver.Path (P1V.of true i₂.toFin) (P1V.of true 5))
                  (hr₁ : pathHasPin r₁ = false) (hr₂ : pathHasPin r₂ = false),
                  r₁ = r₂ → liftPinFreePath r₁ hr₁ = liftPinFreePath r₂ hr₂ := by
                rintro r _ hr₁ hr₂ rfl; rfl
              exact congrArg (fun r ↦ ofPath (k := R) (Q := P1V false)
                ⟨P1V.of false i₂.toFin, P1V.of false 5, r⟩)
                (hlift _ _ _ _ hsp1)
            exact h2.trans (by
              exact congrArg (fun r ↦ ofPath (k := R) (Q := P1V false)
                ⟨P1V.of false i₂.toFin, P1V.of false 5, r⟩) hl₂ |>.trans (by
                  cases i₂; rfl))
        · have hm2 : e5 * (ofPath ⟨i₂, j₂, p₂⟩ : pathAlgebra R (P1V false)) = 0 :=
            vertexIdempotent_mul_ofPath_of_ne ⟨i₂, j₂, p₂⟩ (Ne.symm hj₂)
          simp only [hm2, map_zero, mul_zero]
          change 0 = _ ⊗ₜ[R] (0 : R5)
          simp
      · have hm1 : (ofPath ⟨i₁, j₁, p₁⟩ : pathAlgebra R (P1V false)) * e4 = 0 :=
          ofPath_mul_vertexIdempotent_of_ne ⟨i₁, j₁, p₁⟩ (Ne.symm hi₁)
        simp only [hm1, map_zero, zero_mul]
        change 0 = (0 : L4) ⊗ₜ[R] _
        simp
    exact hpath a.1 b.1 ha hb

end PinFactorization

/-! ## Section 2: The 1-arrow cone extension `C⟨θ⟩` (`PSTheta`) -/

section PSThetaDef

variable (R : Type) [CommRing R]

/-- The Koszul sign automorphism `κ` on `(p1AA R).A`, multiplying degree `p` by `(-1)^p`. -/
def aaKoszul : (p1AA R).A →ₗ[R] (p1AA R).A :=
  DirectSum.toModule R ℤ (p1AA R).A
    (fun p ↦ (p.negOnePow : ℤ) • ((p1AA R).grading p).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv (p1AA R).grading).toLinearMap

lemma aaKoszul_of_mem {p : ℤ} {x : (p1AA R).A} (hx : x ∈ (p1AA R).grading p) :
    aaKoszul R x = (p.negOnePow : ℤ) • x := by
  simp only [aaKoszul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply]
  rw [DirectSum.decompose_of_mem (p1AA R).grading hx, ← DirectSum.lof_eq_of R,
    DirectSum.toModule_lof]
  rfl

lemma aaKoszul_one : aaKoszul R 1 = 1 := by
  rw [aaKoszul_of_mem R SetLike.GradedOne.one_mem]; simp

lemma aaKoszul_mem_grading {p : ℤ} {x : (p1AA R).A} (hx : x ∈ (p1AA R).grading p) :
    aaKoszul R x ∈ (p1AA R).grading p := by
  rw [aaKoszul_of_mem R hx]; exact Submodule.smul_of_tower_mem _ _ hx

lemma aaKoszul_mem_aaSub {a b : Bool} {x : (p1AA R).A} (hx : x ∈ aaSub R a b) :
    aaKoszul R x ∈ aaSub R a b := by
  have hcomm : ∀ z : (p1AA R).A, aaProj R a b (aaKoszul R z) = aaKoszul R (aaProj R a b z) := by
    intro z
    induction z using DirectSum.Decomposition.inductionOn (p1AA R).grading with
    | zero => simp
    | add u v hu hv => simp [map_add, hu, hv]
    | @homogeneous p u =>
      rw [aaKoszul_of_mem R u.2, map_zsmul,
        aaKoszul_of_mem R (aaProj_mem_grading R a b p u.1 u.2)]
  rw [mem_aaSub_iff] at hx ⊢
  rw [hcomm, hx]

lemma aaKoszul_mul (x y : (p1AA R).A) : aaKoszul R (x * y) = aaKoszul R x * aaKoszul R y := by
  induction x using DirectSum.Decomposition.inductionOn (p1AA R).grading with
  | zero => simp
  | add u v hu hv => simp [add_mul, map_add, hu, hv]
  | @homogeneous p u =>
    induction y using DirectSum.Decomposition.inductionOn (p1AA R).grading with
    | zero => simp
    | add v w hv hw => simp [mul_add, map_add, hv, hw]
    | @homogeneous q v =>
      rw [aaKoszul_of_mem R (SetLike.GradedMul.mul_mem u.2 v.2), aaKoszul_of_mem R u.2,
        aaKoszul_of_mem R v.2, smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul,
        ← Int.negOnePow_add]

lemma aaKoszul_invol (x : (p1AA R).A) : aaKoszul R (aaKoszul R x) = x := by
  induction x using DirectSum.Decomposition.inductionOn (p1AA R).grading with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | @homogeneous p u =>
    rw [aaKoszul_of_mem R u.2, map_zsmul, aaKoszul_of_mem R u.2, smul_smul, ← Units.val_mul,
      ← Int.negOnePow_add, Int.negOnePow_even _ ⟨p, rfl⟩, Units.val_one, one_smul]

/-- Embed `z ∈ aaSub R true true` into `ker(psProjAA R)` as `(0, 0, 0, z, -z)`. -/
def omegaEmb (z : aaSub R true true) : PSAlg R := ⟨0, 0, 0, z, -z⟩

lemma omegaEmb_mem_grading {n : ℤ} {z : aaSub R true true} (hz : z.1 ∈ (p1AA R).grading n) :
    omegaEmb R z ∈ PSAlg.grading R n :=
  ⟨zero_mem _, zero_mem _, zero_mem _, hz, neg_mem hz⟩

lemma omegaEmb_d (z : aaSub R true true) :
    PSAlg.diff R (omegaEmb R z) = omegaEmb R (PSAlg.aaSubMk R true true ((p1AA R).d z.1)) := by
  apply PSAlg.ext_val
  · simp [PSAlg.diff, omegaEmb]
  · simp [PSAlg.diff, omegaEmb]
  · simp [PSAlg.diff, omegaEmb]
  · simp [PSAlg.diff, omegaEmb]
  · simp [PSAlg.diff, omegaEmb]

lemma not_and_true_left : ¬ (false = true ∧ true = true) := fun h ↦ Bool.false_ne_true h.1
lemma not_and_true_right : ¬ (true = true ∧ false = true) := fun h ↦ Bool.false_ne_true h.2

lemma mul_omegaEmb (c : PSAlg R) (z : aaSub R true true) :
    c * omegaEmb R z = omegaEmb R ⟨c.d0.1 * z.1,
      show c.d0.1 * z.1 ∈ aaSub R (false || true) (false || true) from
        aaSub_mul_mem R c.d0.2 z.2 not_and_true_left not_and_true_left⟩ := by
  apply PSAlg.ext_val <;> simp [omegaEmb]

lemma omegaEmb_mul (z : aaSub R true true) (c : PSAlg R) :
    omegaEmb R z * c = omegaEmb R ⟨z.1 * c.d0.1,
      show z.1 * c.d0.1 ∈ aaSub R (true || false) (true || false) from
        aaSub_mul_mem R z.2 c.d0.2 not_and_true_right not_and_true_right⟩ := by
  apply PSAlg.ext_val <;> simp [omegaEmb]

/-- Underlying carrier of `C⟨θ⟩`, obtained from `C = PSAlg R` by adjoining `θ : (5, 5) ⟶ (4, 4)`
of degree `-3` with `dθ = ω`. The `t` component represents `(aaSub R true true)[1]`. -/
@[ext]
structure PSTheta where
  c : PSAlg R
  t : aaSub R true true

namespace PSTheta

variable {R}

lemma ext_val {x y : PSTheta R} (hc : x.c = y.c) (ht : x.t.1 = y.t.1) : x = y :=
  PSTheta.ext hc (Subtype.ext ht)

instance : Zero (PSTheta R) := ⟨⟨0, 0⟩⟩
instance : Add (PSTheta R) := ⟨fun x y ↦ ⟨x.c + y.c, x.t + y.t⟩⟩
instance : Neg (PSTheta R) := ⟨fun x ↦ ⟨-x.c, -x.t⟩⟩
instance : Sub (PSTheta R) := ⟨fun x y ↦ ⟨x.c - y.c, x.t - y.t⟩⟩
instance : SMul ℕ (PSTheta R) := ⟨fun n x ↦ ⟨n • x.c, n • x.t⟩⟩
instance : SMul ℤ (PSTheta R) := ⟨fun n x ↦ ⟨n • x.c, n • x.t⟩⟩
instance : SMul R (PSTheta R) := ⟨fun r x ↦ ⟨r • x.c, r • x.t⟩⟩

@[simp] lemma zero_c : (0 : PSTheta R).c = 0 := rfl
@[simp] lemma zero_t : (0 : PSTheta R).t = 0 := rfl
@[simp] lemma add_c (x y : PSTheta R) : (x + y).c = x.c + y.c := rfl
@[simp] lemma add_t (x y : PSTheta R) : (x + y).t = x.t + y.t := rfl
@[simp] lemma neg_c (x : PSTheta R) : (-x).c = -x.c := rfl
@[simp] lemma neg_t (x : PSTheta R) : (-x).t = -x.t := rfl
@[simp] lemma smul_c (r : R) (x : PSTheta R) : (r • x).c = r • x.c := rfl
@[simp] lemma smul_t (r : R) (x : PSTheta R) : (r • x).t = r • x.t := rfl
@[simp] lemma zsmul_c (n : ℤ) (x : PSTheta R) : (n • x).c = n • x.c := rfl
@[simp] lemma zsmul_t (n : ℤ) (x : PSTheta R) : (n • x).t = n • x.t := rfl

instance : AddCommGroup (PSTheta R) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> rfl
  nsmul := (· • ·)
  nsmul_zero _ := ext_val (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n _ := ext_val (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul := (· • ·)
  zsmul_zero' _ := ext_val (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n _ := ext_val (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := ext_val (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)

instance : Module R (PSTheta R) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add]
  add_smul _ _ _ := by ext <;> simp [add_smul]
  zero_smul _ := by ext <;> simp

instance : One (PSTheta R) := ⟨⟨1, 0⟩⟩

instance : Mul (PSTheta R) := ⟨fun x y ↦
  ⟨x.c * y.c, ⟨aaKoszul R x.c.d0.1 * y.t.1 + x.t.1 * y.c.d0.1,
    add_mem
      (show aaKoszul R x.c.d0.1 * y.t.1 ∈ aaSub R (false || true) (false || true) from
        aaSub_mul_mem R (aaKoszul_mem_aaSub R x.c.d0.2) y.t.2 not_and_true_left not_and_true_left)
      (show x.t.1 * y.c.d0.1 ∈ aaSub R (true || false) (true || false) from
        aaSub_mul_mem R x.t.2 y.c.d0.2 not_and_true_right not_and_true_right)⟩⟩⟩

@[simp] lemma one_c : (1 : PSTheta R).c = 1 := rfl
@[simp] lemma one_t : (1 : PSTheta R).t = 0 := rfl
@[simp] lemma mul_c (x y : PSTheta R) : (x * y).c = x.c * y.c := rfl
@[simp] lemma mul_t_val (x y : PSTheta R) :
    (x * y).t.1 = aaKoszul R x.c.d0.1 * y.t.1 + x.t.1 * y.c.d0.1 := rfl

instance : Ring (PSTheta R) where
  mul_assoc x y z := ext_val (mul_assoc _ _ _) (by
    simp only [mul_t_val, mul_c, PSAlg.mul_d0_val, aaKoszul_mul]
    noncomm_ring)
  one_mul x := ext_val (one_mul _) (by simp [aaKoszul_one])
  mul_one x := ext_val (mul_one _) (by simp)
  zero_mul x := ext_val (zero_mul _) (by simp)
  mul_zero x := ext_val (mul_zero _) (by simp)
  left_distrib x y z := ext_val (left_distrib _ _ _) (by
    simp only [mul_t_val, add_c, add_t, PSAlg.add_d0, Submodule.coe_add, map_add]
    noncomm_ring)
  right_distrib x y z := ext_val (right_distrib _ _ _) (by
    simp only [mul_t_val, add_c, add_t, PSAlg.add_d0, Submodule.coe_add, map_add]
    noncomm_ring)

instance : Algebra R (PSTheta R) :=
  Algebra.ofModule
    (fun r x y ↦ ext_val (Algebra.smul_mul_assoc r x.c y.c) (by
      simp only [mul_t_val, smul_c, smul_t, PSAlg.smul_d0, Submodule.coe_smul_of_tower,
        map_smul, smul_mul_assoc, smul_add]))
    (fun r x y ↦ ext_val (Algebra.mul_smul_comm r x.c y.c) (by
      simp only [mul_t_val, smul_c, smul_t, PSAlg.smul_d0, Submodule.coe_smul_of_tower,
        mul_smul_comm, smul_add]))

variable (R)

/-- Grading on `PSTheta R`: `(c, t)` has degree `n` iff `c ∈ C^n` and `t ∈ (A ⊗ A)^{n + 1}`. -/
def grading (n : ℤ) : Submodule R (PSTheta R) where
  carrier := {x | x.c ∈ PSAlg.grading R n ∧ x.t.1 ∈ (p1AA R).grading (n + 1)}
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  smul_mem' r _ hx := ⟨Submodule.smul_mem _ r hx.1, Submodule.smul_mem _ r hx.2⟩

def mkC (n : ℤ) : PSAlg.grading R n →ₗ[R] grading R n where
  toFun u := ⟨⟨u.1, 0⟩, ⟨u.2, zero_mem _⟩⟩
  map_add' _ _ := Subtype.ext (ext_val rfl (by simp))
  map_smul' _ _ := Subtype.ext (ext_val rfl (by simp))

def mkT (m : ℤ) : (p1AA R).grading m →ₗ[R] grading R (m - 1) where
  toFun u := ⟨⟨0, PSAlg.aaSubMk R true true u.1⟩, ⟨zero_mem _, by
    rw [sub_add_cancel]; exact aaProj_mem_grading R true true m u.1 u.2⟩⟩
  map_add' _ _ := Subtype.ext (ext_val (by simp) (by simp))
  map_smul' _ _ := Subtype.ext (ext_val (by simp) (by simp))

def decomposeFun : PSTheta R →ₗ[R] ⨁ n : ℤ, grading R n where
  toFun x :=
    DirectSum.toModule R ℤ (⨁ n : ℤ, grading R n)
      (fun n ↦ (DirectSum.lof R ℤ (fun i ↦ grading R i) n).comp (mkC R n))
      (DirectSum.decompose (PSAlg.grading R) x.c) +
    DirectSum.toModule R ℤ (⨁ n : ℤ, grading R n)
      (fun m ↦ (DirectSum.lof R ℤ (fun i ↦ grading R i) (m - 1)).comp (mkT R m))
      (DirectSum.decompose (p1AA R).grading x.t.1)
  map_add' x y := by
    simp only [add_c, add_t, Submodule.coe_add, DirectSum.decompose_add, map_add]; abel
  map_smul' r x := by
    simp only [smul_c, smul_t, Submodule.coe_smul_of_tower, DirectSum.decompose_smul, map_smul,
      RingHom.id_apply, smul_add]

instance instGradedAlgebra : GradedAlgebra (grading R) where
  one_mem := ⟨SetLike.GradedOne.one_mem, zero_mem _⟩
  mul_mem i j x y hx hy := ⟨SetLike.GradedMul.mul_mem hx.1 hy.1, add_mem
    (by
      have h := SetLike.GradedMul.mul_mem (aaKoszul_mem_grading R hx.1.1) hy.2
      rwa [show i + (j + 1) = i + j + 1 by omega] at h)
    (by
      have h := SetLike.GradedMul.mul_mem hx.2 hy.1.1
      rwa [show i + 1 + j = i + j + 1 by omega] at h)⟩
  decompose' := decomposeFun R
  left_inv x := by
    simp only [decomposeFun, LinearMap.coe_mk, AddHom.coe_mk, map_add]
    have h1 : ∀ g : ⨁ n : ℤ, PSAlg.grading R n,
        DirectSum.coeAddMonoidHom (grading R)
          (DirectSum.toModule R ℤ _ (fun n ↦ (DirectSum.lof R ℤ _ n).comp (mkC R n)) g) =
          ⟨DirectSum.coeAddMonoidHom (PSAlg.grading R) g, 0⟩ := fun g ↦ by
      induction g using DirectSum.induction_on with
      | zero => rfl
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; exact ext_val rfl (by simp)
      | of n u =>
        rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof, LinearMap.comp_apply,
          DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of,
          DirectSum.coeAddMonoidHom_of]; rfl
    have h2 : ∀ g : ⨁ m : ℤ, (p1AA R).grading m,
        DirectSum.coeAddMonoidHom (grading R)
          (DirectSum.toModule R ℤ _ (fun m ↦ (DirectSum.lof R ℤ _ (m - 1)).comp (mkT R m)) g) =
          ⟨0, PSAlg.aaSubMk R true true (DirectSum.coeAddMonoidHom (p1AA R).grading g)⟩ := fun g ↦ by
      induction g using DirectSum.induction_on with
      | zero => exact ext_val rfl (by simp)
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; exact ext_val (by simp) (by simp)
      | of m u =>
        rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof, LinearMap.comp_apply,
          DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of,
          DirectSum.coeAddMonoidHom_of]; rfl
    rw [h1, h2]
    change (⟨(DirectSum.coeAddMonoidHom (PSAlg.grading R)) (DirectSum.decompose (PSAlg.grading R) x.c), 0⟩ : PSTheta R) +
      ⟨0, PSAlg.aaSubMk R true true ((DirectSum.coeAddMonoidHom (p1AA R).grading) (DirectSum.decompose (p1AA R).grading x.t.1))⟩ = x
    have hl1 : DirectSum.coeAddMonoidHom (PSAlg.grading R) (DirectSum.decompose (PSAlg.grading R) x.c) = x.c :=
      DirectSum.Decomposition.left_inv x.c
    have hl2 : DirectSum.coeAddMonoidHom (p1AA R).grading (DirectSum.decompose (p1AA R).grading x.t.1) = x.t.1 :=
      DirectSum.Decomposition.left_inv x.t.1
    rw [hl1, hl2]
    exact ext_val (add_zero _) (by
      change (0 : (p1AA R).A) + aaProj R true true x.t.1 = x.t.1
      rw [zero_add, aaProj_eq_self_of_mem R x.t.2])
  right_inv g := by
    induction g using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | of n u =>
      simp only [DirectSum.coeAddMonoidHom_of, decomposeFun, LinearMap.coe_mk, AddHom.coe_mk]
      rw [DirectSum.decompose_of_mem (PSAlg.grading R) u.2.1,
        DirectSum.decompose_of_mem (p1AA R).grading u.2.2,
        ← DirectSum.lof_eq_of R, DirectSum.toModule_lof, LinearMap.comp_apply,
        ← DirectSum.lof_eq_of R, DirectSum.toModule_lof, LinearMap.comp_apply,
        DirectSum.lof_eq_of, DirectSum.lof_eq_of]
      have hof : DirectSum.of (fun i ↦ grading R i) (n + 1 - 1) (mkT R (n + 1) ⟨u.1.t.1, u.2.2⟩) =
          DirectSum.of (fun i ↦ grading R i) n ⟨⟨0, u.1.t⟩, ⟨zero_mem _, u.2.2⟩⟩ := by
        have hidx : ∀ (k : ℤ) (hk : n + 1 - 1 = k) (a : grading R (n + 1 - 1)) (b : grading R k),
            a.1 = b.1 → DirectSum.of (fun i ↦ grading R i) (n + 1 - 1) a =
              DirectSum.of (fun i ↦ grading R i) k b := by
          rintro _ rfl a b hab; exact congrArg _ (Subtype.ext hab)
        exact hidx n (by omega) _ _ (ext_val rfl (aaProj_eq_self_of_mem R u.1.t.2))
      rw [hof, ← map_add]
      congr 1; apply Subtype.ext; exact ext_val (add_zero _) (zero_add _)

/-- Differential on `PSTheta R`: `d(c, t) = (d_C c + ω_emb t, -aaProj true true (d_{AA} t))`. -/
def diff : PSTheta R →ₗ[R] PSTheta R where
  toFun x := ⟨PSAlg.diff R x.c + omegaEmb R x.t,
    -(PSAlg.aaSubMk R true true ((p1AA R).d x.t.1))⟩
  map_add' _ _ := ext_val (by simp [map_add, omegaEmb]; apply PSAlg.ext_val <;> simp <;> abel)
    (by simp [map_add]; abel)
  map_smul' r x := ext_val (by simp [map_smul, omegaEmb]; apply PSAlg.ext_val <;> simp)
    (by simp [map_smul])

private lemma aaProj_tt_d_d (z : aaSub R true true) :
    aaProj R true true ((p1AA R).d (aaProj R true true ((p1AA R).d z.1))) = 0 := by
  have hsum := aaProj_sum R ((p1AA R).d z.1)
  have h00 : aaProj R false false ((p1AA R).d z.1) = 0 :=
    aaProj_d_eq_zero R (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) z.2
  have hdd : (p1AA R).d ((p1AA R).d z.1) = 0 := LinearMap.congr_fun (p1AA R).d_comp_d z.1
  have h1 := congrArg (fun u ↦ aaProj R true true ((p1AA R).d u)) hsum
  simp only [h00, zero_add, map_add, hdd, map_zero,
    aaProj_d_eq_zero R (Or.inr (Or.inl ⟨rfl, rfl⟩)) ⟨_, rfl⟩,
    aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) ⟨_, rfl⟩] at h1
  exact h1

lemma diff_sq (x : PSTheta R) : diff R (diff R x) = 0 := by
  apply ext_val
  · change PSAlg.diff R (PSAlg.diff R x.c + omegaEmb R x.t) +
      omegaEmb R (-(PSAlg.aaSubMk R true true ((p1AA R).d x.t.1))) = 0
    rw [map_add, PSAlg.diff_sq, zero_add, omegaEmb_d]
    apply PSAlg.ext_val <;> simp [omegaEmb]
  · change -(aaProj R true true ((p1AA R).d (-(aaProj R true true ((p1AA R).d x.t.1))))) = 0
    rw [map_neg, map_neg, neg_neg, aaProj_tt_d_d]

lemma diff_mem {n : ℤ} {x : PSTheta R} (hx : x ∈ grading R n) :
    diff R x ∈ grading R (n + 1) :=
  ⟨add_mem ((PSAlg.toDGA R).d_mem n x.c hx.1) (omegaEmb_mem_grading R hx.2),
   neg_mem (aaProj_mem_grading R true true ((n + 1) + 1) _
     ((p1AA R).d_mem (n + 1) x.t.1 hx.2))⟩

private lemma aaProj_tt_mul_ff_left {a z : (p1AA R).A} (ha : a ∈ aaSub R false false) :
    aaProj R true true (a * z) = a * aaProj R true true z := by
  conv_lhs => rw [← aaProj_sum R z]
  simp only [mul_add, map_add]
  have h1 : a * aaProj R false false z ∈ aaSub R false false :=
    @aaSub_mul_mem R _ false false false false _ _ ha ⟨_, rfl⟩
      (fun h ↦ Bool.false_ne_true h.1) (fun h ↦ Bool.false_ne_true h.1)
  have h2 : a * aaProj R true false z ∈ aaSub R true false :=
    @aaSub_mul_mem R _ false false true false _ _ ha ⟨_, rfl⟩
      (fun h ↦ Bool.false_ne_true h.1) (fun h ↦ Bool.false_ne_true h.1)
  have h3 : a * aaProj R false true z ∈ aaSub R false true :=
    @aaSub_mul_mem R _ false false false true _ _ ha ⟨_, rfl⟩
      (fun h ↦ Bool.false_ne_true h.1) (fun h ↦ Bool.false_ne_true h.1)
  have h4 : a * aaProj R true true z ∈ aaSub R true true :=
    @aaSub_mul_mem R _ false false true true _ _ ha ⟨_, rfl⟩
      (fun h ↦ Bool.false_ne_true h.1) (fun h ↦ Bool.false_ne_true h.1)
  have z1 := @aaProj_eq_zero_of_ne R _ true true false false (by decide) _ h1
  have z2 := @aaProj_eq_zero_of_ne R _ true true true false (by decide) _ h2
  have z3 := @aaProj_eq_zero_of_ne R _ true true false true (by decide) _ h3
  have z4 := @aaProj_eq_self_of_mem R _ true true _ h4
  rw [z1, z2, z3, z4, zero_add, zero_add, zero_add]

private lemma aaProj_tt_mul_ff_right {z a : (p1AA R).A} (ha : a ∈ aaSub R false false) :
    aaProj R true true (z * a) = aaProj R true true z * a := by
  conv_lhs => rw [← aaProj_sum R z]
  simp only [add_mul, map_add]
  have h1 : aaProj R false false z * a ∈ aaSub R false false :=
    @aaSub_mul_mem R _ false false false false _ _ ⟨_, rfl⟩ ha
      (fun h ↦ Bool.false_ne_true h.2) (fun h ↦ Bool.false_ne_true h.2)
  have h2 : aaProj R true false z * a ∈ aaSub R true false :=
    @aaSub_mul_mem R _ true false false false _ _ ⟨_, rfl⟩ ha
      (fun h ↦ Bool.false_ne_true h.2) (fun h ↦ Bool.false_ne_true h.2)
  have h3 : aaProj R false true z * a ∈ aaSub R false true :=
    @aaSub_mul_mem R _ false true false false _ _ ⟨_, rfl⟩ ha
      (fun h ↦ Bool.false_ne_true h.2) (fun h ↦ Bool.false_ne_true h.2)
  have h4 : aaProj R true true z * a ∈ aaSub R true true :=
    @aaSub_mul_mem R _ true true false false _ _ ⟨_, rfl⟩ ha
      (fun h ↦ Bool.false_ne_true h.2) (fun h ↦ Bool.false_ne_true h.2)
  have z1 := @aaProj_eq_zero_of_ne R _ true true false false (by decide) _ h1
  have z2 := @aaProj_eq_zero_of_ne R _ true true true false (by decide) _ h2
  have z3 := @aaProj_eq_zero_of_ne R _ true true false true (by decide) _ h3
  have z4 := @aaProj_eq_self_of_mem R _ true true _ h4
  rw [z1, z2, z3, z4, zero_add, zero_add, zero_add]

private lemma d_c_d0_mul_tt (c : PSAlg R) (z : aaSub R true true) :
    (PSAlg.diff R c).d0.1 * z.1 = aaProj R false false ((p1AA R).d c.d0.1) * z.1 := by
  change aaProj R false false ((p1AA R).d c.d0.1 + (p1AA R).d c.j1.1 + (p1AA R).d c.j2.1) * z.1 = _
  simp only [map_add, add_mul, aaProj_d_mul_eq_zero_left R c.j1.2 z.2,
    aaProj_d_mul_eq_zero_right R c.j2.2 z.2, add_zero]

private lemma tt_mul_d_c_d0 (z : aaSub R true true) (c : PSAlg R) :
    z.1 * (PSAlg.diff R c).d0.1 = z.1 * aaProj R false false ((p1AA R).d c.d0.1) := by
  change z.1 * aaProj R false false ((p1AA R).d c.d0.1 + (p1AA R).d c.j1.1 + (p1AA R).d c.j2.1) = _
  simp only [map_add, mul_add, aaProj_mul_d_eq_zero_left R z.2 c.j1.2,
    aaProj_mul_d_eq_zero_right R z.2 c.j2.2, add_zero]

private lemma d_ff_mem_ff {a : (p1AA R).A} (ha : a ∈ aaSub R false false) :
    (p1AA R).d a ∈ aaSub R false false := by
  rw [mem_aaSub_iff]
  have h := aaProj_sum R ((p1AA R).d a)
  rw [aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) ha,
    aaProj_d_eq_zero R (Or.inr (Or.inl ⟨rfl, rfl⟩)) ha,
    aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) ha] at h
  simpa using h

lemma diff_leibniz (m n : ℤ) (x y : PSTheta R) (hx : x ∈ grading R m) (hy : y ∈ grading R n) :
    diff R (x * y) = diff R x * y + (m.negOnePow : ℤ) • (x * diff R y) := by
  apply ext_val
  · change PSAlg.diff R (x.c * y.c) + omegaEmb R (x * y).t =
      (PSAlg.diff R x.c + omegaEmb R x.t) * y.c +
        (m.negOnePow : ℤ) • (x.c * (PSAlg.diff R y.c + omegaEmb R y.t))
    rw [(PSAlg.toDGA R).leibniz m n x.c y.c hx.1 hy.1, add_mul, mul_add, smul_add,
      mul_omegaEmb, omegaEmb_mul]
    have hkx : aaKoszul R x.c.d0.1 = (m.negOnePow : ℤ) • x.c.d0.1 := aaKoszul_of_mem R hx.1.1
    have hsmul_omega : omegaEmb R (x * y).t =
        (m.negOnePow : ℤ) • omegaEmb R ⟨x.c.d0.1 * y.t.1,
          show x.c.d0.1 * y.t.1 ∈ aaSub R (false || true) (false || true) from
            aaSub_mul_mem R x.c.d0.2 y.t.2 not_and_true_left not_and_true_left⟩ +
        omegaEmb R ⟨x.t.1 * y.c.d0.1,
          show x.t.1 * y.c.d0.1 ∈ aaSub R (true || false) (true || false) from
            aaSub_mul_mem R x.t.2 y.c.d0.2 not_and_true_right not_and_true_right⟩ := by
      apply PSAlg.ext_val <;> simp only [omegaEmb, mul_t_val, hkx, smul_mul_assoc, PSAlg.add_d0,
        PSAlg.add_j1, PSAlg.add_j2, PSAlg.add_u12, PSAlg.add_u21, PSAlg.zsmul_d0, PSAlg.zsmul_j1,
        PSAlg.zsmul_j2, PSAlg.zsmul_u12, PSAlg.zsmul_u21, Submodule.coe_add, Submodule.coe_neg,
        AddSubgroupClass.coe_zsmul, ZeroMemClass.coe_zero, zsmul_zero, add_zero, neg_add, smul_neg]
    rw [hsmul_omega]; abel
  · change -(aaProj R true true ((p1AA R).d (aaKoszul R x.c.d0.1 * y.t.1 + x.t.1 * y.c.d0.1))) =
      (aaKoszul R (PSAlg.diff R x.c + omegaEmb R x.t).d0.1 * y.t.1 +
        (-(aaProj R true true ((p1AA R).d x.t.1))) * y.c.d0.1) +
      (m.negOnePow : ℤ) •
        (aaKoszul R x.c.d0.1 * (-(aaProj R true true ((p1AA R).d y.t.1))) +
          x.t.1 * (PSAlg.diff R y.c + omegaEmb R y.t).d0.1)
    have hkx : aaKoszul R x.c.d0.1 = (m.negOnePow : ℤ) • x.c.d0.1 := aaKoszul_of_mem R hx.1.1
    have hdx_d0 : (PSAlg.diff R x.c).d0.1 ∈ (p1AA R).grading (m + 1) :=
      ((PSAlg.toDGA R).d_mem m x.c hx.1).1
    have hkdx : aaKoszul R (PSAlg.diff R x.c).d0.1 = ((m + 1).negOnePow : ℤ) • (PSAlg.diff R x.c).d0.1 :=
      aaKoszul_of_mem R hdx_d0
    have hl1 := (p1AA R).leibniz m (n + 1) x.c.d0.1 y.t.1 hx.1.1 hy.2
    have hl2 := (p1AA R).leibniz (m + 1) n x.t.1 y.c.d0.1 hx.2 hy.1.1
    have hdfx := aaProj_eq_self_of_mem R (d_ff_mem_ff R x.c.d0.2)
    have hdfy := aaProj_eq_self_of_mem R (d_ff_mem_ff R y.c.d0.2)
    simp only [PSAlg.add_d0, omegaEmb, Submodule.coe_add, ZeroMemClass.coe_zero, add_zero,
      hkx, hkdx, smul_mul_assoc, map_add, map_zsmul, hl1, hl2,
      aaProj_tt_mul_ff_left R (d_ff_mem_ff R x.c.d0.2),
      aaProj_tt_mul_ff_left R x.c.d0.2,
      aaProj_tt_mul_ff_right R y.c.d0.2,
      aaProj_tt_mul_ff_right R (d_ff_mem_ff R y.c.d0.2),
      aaProj_eq_self_of_mem R y.t.2, aaProj_eq_self_of_mem R x.t.2,
      d_c_d0_mul_tt, tt_mul_d_c_d0, hdfx, hdfy, mul_neg, neg_mul, smul_neg, smul_add, smul_smul,
      Int.negOnePow_succ, Units.val_neg, neg_smul, neg_add, neg_neg]
    have hsq : ((m.negOnePow : ℤ) * (m.negOnePow : ℤ)) = 1 := by
      rcases Int.units_eq_one_or m.negOnePow with h | h <;> simp [h]
    simp only [hsq, one_smul, map_neg, map_zsmul,
      aaProj_tt_mul_ff_right R (d_ff_mem_ff R y.c.d0.2), aaProj_eq_self_of_mem R x.t.2, neg_neg]
    abel

/-- `C⟨θ⟩` as a `DifferentialGradedAlgebra.{0, 0} R`. -/
abbrev toDGA : DifferentialGradedAlgebra.{0, 0} R where
  A := PSTheta R
  grading := grading R
  d := diff R
  d_comp_d := LinearMap.ext fun x ↦ diff_sq R x
  d_mem _ _ hx := diff_mem R hx
  leibniz n m a b ha hb := diff_leibniz R n m a b ha hb

end PSTheta

/-- The canonical DG algebra inclusion `C ⟶ C⟨θ⟩`. -/
def psThetaIncl : (puncturedSquareFD R).toDGA.Hom (PSTheta.toDGA R) where
  toAlgebraHom :=
    { toFun := fun c ↦ ⟨c, 0⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ PSTheta.ext_val rfl (by simp)
      map_zero' := rfl
      map_add' := fun _ _ ↦ PSTheta.ext_val rfl (by simp)
      commutes' := fun r ↦ PSTheta.ext_val rfl (by simp [Algebra.algebraMap_eq_smul_one]) }
  map_grading _ _ hc := ⟨hc, zero_mem _⟩
  map_d c := PSTheta.ext_val (by
    change PSAlg.diff R c = PSAlg.diff R c + omegaEmb R 0
    apply PSAlg.ext_val <;> simp only [omegaEmb, PSAlg.add_d0, PSAlg.add_j1, PSAlg.add_j2,
      PSAlg.add_u12, PSAlg.add_u21, ZeroMemClass.coe_zero, Submodule.coe_add, Submodule.coe_neg,
      neg_zero, add_zero])
    (by
      change (0 : (p1AA R).A) = -(aaProj R true true ((p1AA R).d 0))
      rw [map_zero, map_zero, neg_zero])

/-- The canonical DG algebra projection `C⟨θ⟩ ⟶ A ⊗ A`. -/
def psThetaProj : (PSTheta.toDGA R).Hom ((p1PinFD R).tensorFD (p1PinFD R)).toDGA where
  toAlgebraHom :=
    { toFun := fun x ↦ (psProjAA R).toAlgebraHom x.c
      map_one' := map_one _
      map_mul' := fun x y ↦ map_mul _ x.c y.c
      map_zero' := map_zero _
      map_add' := fun x y ↦ map_add _ x.c y.c
      commutes' := fun r ↦ by
        change (psProjAA R).toAlgebraHom (algebraMap R (PSAlg R) r) = _
        exact AlgHom.commutes _ r }
  map_grading n _ hx := (psProjAA R).map_grading n _ hx.1
  map_d x := by
    let p := psProjAAAux R
    change p.toAlgebraHom (PSAlg.diff R x.c + omegaEmb R x.t) =
      (p1AA R).d (p.toAlgebraHom x.c)
    rw [map_add, p.map_d]
    have h0 : p.toAlgebraHom (omegaEmb R x.t) = 0 := by
      change (0 : (p1AA R).A) + 0 + 0 + x.t.1 + -x.t.1 = 0; simp
    rw [h0, add_zero]

lemma psThetaProj_comp_incl : (psThetaProj R).comp (psThetaIncl R) = psProjAA R := rfl

/-- `psThetaProj R : C⟨θ⟩ ⟶ A ⊗ A` induces a bijection on cohomology in every degree! -/
theorem psThetaProj_cohomologyMap_bijective (n : ℤ) :
    Function.Bijective ((psThetaProj R).cohomologyMap n) := by
  let T := PSTheta.toDGA R
  let AA := ((p1PinFD R).tensorFD (p1PinFD R)).toDGA
  constructor
  · intro a b hab
    refine Quotient.inductionOn₂ a b (fun ⟨⟨x, hx_deg⟩, hx_d⟩ ⟨⟨y, hy_deg⟩, hy_d⟩ hab ↦ ?_) hab
    rw [DifferentialGradedAlgebra.Hom.cohomologyMap_mk,
      DifferentialGradedAlgebra.Hom.cohomologyMap_mk] at hab
    rw [Quotient.eq] at hab ⊢
    obtain ⟨⟨z, hz_deg⟩, hz_d⟩ := hab
    -- Lift z ∈ AA^{n-1} to c_z ∈ C^{n-1}
    let cz : PSAlg R := ⟨PSAlg.aaSubMk R false false z, PSAlg.aaSubMk R true false z,
      PSAlg.aaSubMk R false true z, PSAlg.aaSubMk R true true z, 0⟩
    have hcz_deg : cz ∈ PSAlg.grading R (n - 1) :=
      ⟨aaProj_mem_grading R _ _ _ z hz_deg, aaProj_mem_grading R _ _ _ z hz_deg,
       aaProj_mem_grading R _ _ _ z hz_deg, aaProj_mem_grading R _ _ _ z hz_deg, zero_mem _⟩
    have hcz_proj : (psProjAA R).toAlgebraHom cz = z :=
      (add_zero _).trans (aaProj_sum R z)
    -- Set w = (x - y) - d(cz, 0); then psProjAA w.c = 0 and d w = 0
    let w : PSTheta R := (x - y) - PSTheta.diff R ⟨cz, 0⟩
    have hw_deg : w ∈ PSTheta.grading R n := by
      refine sub_mem (sub_mem hx_deg hy_deg) ?_
      have h : PSTheta.diff R ⟨cz, 0⟩ ∈ PSTheta.grading R (n - 1 + 1) :=
        PSTheta.diff_mem R (x := ⟨cz, 0⟩) ⟨hcz_deg, zero_mem _⟩
      rwa [sub_add_cancel] at h
    have hw_d : PSTheta.diff R w = 0 := by
      change PSTheta.diff R ((x - y) - PSTheta.diff R ⟨cz, 0⟩) = 0
      rw [map_sub, map_sub, show PSTheta.diff R x = 0 from hx_d,
        show PSTheta.diff R y = 0 from hy_d, PSTheta.diff_sq]; simp
    have hw_proj : (psProjAA R).toAlgebraHom w.c = 0 := by
      let p := psProjAAAux R
      change p.toAlgebraHom ((x.c - y.c) - (PSAlg.diff R cz + omegaEmb R 0)) = 0
      rw [map_sub, map_sub, map_add, p.map_d]
      have hcz_p : p.toAlgebraHom cz = z := (add_zero _).trans (aaProj_sum R z)
      have h0 : p.toAlgebraHom (omegaEmb R 0) = 0 := by
        change (0 : (p1AA R).A) + 0 + 0 + 0 + -0 = 0; simp
      have hz' : p.toAlgebraHom x.c - p.toAlgebraHom y.c = (p1AA R).d z := hz_d
      rw [hcz_p, h0, add_zero, hz', sub_self]
    have hw_c0 : w.c.d0.1 = 0 ∧ w.c.j1.1 = 0 ∧ w.c.j2.1 = 0 ∧ w.c.u12.1 + w.c.u21.1 = 0 := by
      have hp : w.c.d0.1 + w.c.j1.1 + w.c.j2.1 + w.c.u12.1 + w.c.u21.1 = 0 := hw_proj
      have h (a b : Bool) := congrArg (aaProj R a b) hp
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h0 := h false false
        simp only [map_add, map_zero,
          @aaProj_eq_self_of_mem R _ false false _ w.c.d0.2,
          @aaProj_eq_zero_of_ne R _ false false true false (by decide) _ w.c.j1.2,
          @aaProj_eq_zero_of_ne R _ false false false true (by decide) _ w.c.j2.2,
          @aaProj_eq_zero_of_ne R _ false false true true (by decide) _ w.c.u12.2,
          @aaProj_eq_zero_of_ne R _ false false true true (by decide) _ w.c.u21.2,
          add_zero] at h0
        exact h0
      · have h0 := h true false
        simp only [map_add, map_zero,
          @aaProj_eq_zero_of_ne R _ true false false false (by decide) _ w.c.d0.2,
          @aaProj_eq_self_of_mem R _ true false _ w.c.j1.2,
          @aaProj_eq_zero_of_ne R _ true false false true (by decide) _ w.c.j2.2,
          @aaProj_eq_zero_of_ne R _ true false true true (by decide) _ w.c.u12.2,
          @aaProj_eq_zero_of_ne R _ true false true true (by decide) _ w.c.u21.2,
          zero_add, add_zero] at h0
        exact h0
      · have h0 := h false true
        simp only [map_add, map_zero,
          @aaProj_eq_zero_of_ne R _ false true false false (by decide) _ w.c.d0.2,
          @aaProj_eq_zero_of_ne R _ false true true false (by decide) _ w.c.j1.2,
          @aaProj_eq_self_of_mem R _ false true _ w.c.j2.2,
          @aaProj_eq_zero_of_ne R _ false true true true (by decide) _ w.c.u12.2,
          @aaProj_eq_zero_of_ne R _ false true true true (by decide) _ w.c.u21.2,
          zero_add, add_zero] at h0
        exact h0
      · have h0 := h true true
        simp only [map_add, map_zero,
          @aaProj_eq_zero_of_ne R _ true true false false (by decide) _ w.c.d0.2,
          @aaProj_eq_zero_of_ne R _ true true true false (by decide) _ w.c.j1.2,
          @aaProj_eq_zero_of_ne R _ true true false true (by decide) _ w.c.j2.2,
          @aaProj_eq_self_of_mem R _ true true _ w.c.u12.2,
          @aaProj_eq_self_of_mem R _ true true _ w.c.u21.2,
          zero_add] at h0
        exact h0
    have hwc_eq : w.c = omegaEmb R w.c.u12 :=
      PSAlg.ext_val hw_c0.1 hw_c0.2.1 hw_c0.2.2.1 rfl
        (eq_neg_of_add_eq_zero_right hw_c0.2.2.2)
    have hwt_eq : w.t.1 = -(aaProj R true true ((p1AA R).d w.c.u12.1)) := by
      have hc := congrArg (fun u : PSTheta R ↦ u.c.u12.1) hw_d
      change aaProj R true true ((p1AA R).d w.c.u12.1) + w.t.1 = 0 at hc
      exact eq_neg_of_add_eq_zero_right hc
    refine ⟨⟨⟨cz, w.c.u12⟩, ⟨hcz_deg, by
      change w.c.u12.1 ∈ (p1AA R).grading (n - 1 + 1)
      rw [sub_add_cancel]; exact hw_deg.1.2.2.2.1⟩⟩, ?_⟩
    have hsplit : (⟨cz, w.c.u12⟩ : PSTheta R) = ⟨cz, 0⟩ + ⟨0, w.c.u12⟩ :=
      PSTheta.ext_val (add_zero _).symm (zero_add _).symm
    change x - y = PSTheta.diff R ⟨cz, w.c.u12⟩
    rw [hsplit, map_add]
    have hdw : PSTheta.diff R ⟨0, w.c.u12⟩ = w :=
      PSTheta.ext_val (by
        change PSAlg.diff R 0 + omegaEmb R w.c.u12 = w.c
        rw [map_zero, zero_add, hwc_eq]; rfl)
        (by
          change -(aaProj R true true ((p1AA R).d w.c.u12.1)) = w.t.1
          exact hwt_eq.symm)
    rw [hdw]; dsimp only [w]; abel
  · intro b
    refine Quotient.inductionOn b (fun ⟨⟨z, hz_deg⟩, hz_d⟩ ↦ ?_)
    let z' : (p1AA R).A := z
    have hdz : (p1AA R).d z' = 0 := hz_d
    have hz_deg' : z' ∈ (p1AA R).grading n := hz_deg
    let cz : PSAlg R := ⟨PSAlg.aaSubMk R false false z', PSAlg.aaSubMk R true false z',
      PSAlg.aaSubMk R false true z', PSAlg.aaSubMk R true true z', 0⟩
    have hcz_deg : cz ∈ PSAlg.grading R n :=
      ⟨aaProj_mem_grading R _ _ _ z' hz_deg', aaProj_mem_grading R _ _ _ z' hz_deg',
       aaProj_mem_grading R _ _ _ z' hz_deg', aaProj_mem_grading R _ _ _ z' hz_deg', zero_mem _⟩
    have hcz_d : PSAlg.diff R cz = 0 := by
      have hsum : aaProj R false false z' + aaProj R true false z' +
          aaProj R false true z' + aaProj R true true z' = z' := aaProj_sum R z'
      apply PSAlg.ext_val
      · change aaProj R false false ((p1AA R).d (aaProj R false false z') +
          (p1AA R).d (aaProj R true false z') + (p1AA R).d (aaProj R false true z')) = 0
        have := congrArg (fun u ↦ aaProj R false false ((p1AA R).d u)) hsum
        rw [map_add, map_add, map_add, map_add, map_add, map_add, hdz, map_zero,
          aaProj_d_eq_zero R (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) ⟨_, rfl⟩, add_zero] at this
        simpa [map_add] using this
      · change aaProj R true false ((p1AA R).d (aaProj R true false z') +
          (p1AA R).d (aaProj R true true z') + (p1AA R).d 0) = 0
        have := congrArg (fun u ↦ aaProj R true false ((p1AA R).d u)) hsum
        rw [map_add, map_add, map_add, map_add, map_add, map_add, hdz, map_zero,
          aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) ⟨_, rfl⟩,
          aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) ⟨_, rfl⟩, zero_add, add_zero] at this
        simpa [map_add] using this
      · change aaProj R false true ((p1AA R).d (aaProj R false true z') +
          (p1AA R).d (aaProj R true true z') + (p1AA R).d 0) = 0
        have := congrArg (fun u ↦ aaProj R false true ((p1AA R).d u)) hsum
        rw [map_add, map_add, map_add, map_add, map_add, map_add, hdz, map_zero,
          aaProj_d_eq_zero R (Or.inr (Or.inl ⟨rfl, rfl⟩)) ⟨_, rfl⟩,
          aaProj_d_eq_zero R (Or.inr (Or.inl ⟨rfl, rfl⟩)) ⟨_, rfl⟩, zero_add, zero_add] at this
        simpa [map_add] using this
      · change aaProj R true true ((p1AA R).d (aaProj R true true z')) = 0
        have := congrArg (fun u ↦ aaProj R true true ((p1AA R).d u)) hsum
        rw [map_add, map_add, map_add, map_add, map_add, map_add, hdz, map_zero,
          aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) ⟨_, rfl⟩,
          aaProj_d_eq_zero R (Or.inr (Or.inl ⟨rfl, rfl⟩)) ⟨_, rfl⟩,
          aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) ⟨_, rfl⟩, zero_add, zero_add, zero_add] at this
        exact this
      · change aaProj R true true ((p1AA R).d 0) = 0
        rw [map_zero, map_zero]
    refine ⟨Quotient.mk _ ⟨⟨⟨cz, 0⟩, ⟨hcz_deg, zero_mem _⟩⟩, ?_⟩, ?_⟩
    · change PSTheta.diff R ⟨cz, 0⟩ = 0
      refine PSTheta.ext_val ?_ (by change -(aaProj R true true ((p1AA R).d 0)) = 0; rw [map_zero, map_zero, neg_zero])
      change PSAlg.diff R cz + omegaEmb R 0 = 0
      rw [hcz_d]
      apply PSAlg.ext_val <;> simp only [omegaEmb, PSAlg.add_d0, PSAlg.add_j1, PSAlg.add_j2,
        PSAlg.add_u12, PSAlg.add_u21, ZeroMemClass.coe_zero, Submodule.coe_add, Submodule.coe_neg,
        neg_zero, add_zero]
    · rw [DifferentialGradedAlgebra.Hom.cohomologyMap_mk]
      congr 1; apply Subtype.ext; apply Subtype.ext
      exact (add_zero _).trans (aaProj_sum R z')

end PSThetaDef

/-! ## Section 3: Exterior-product derived Hom Künneth over a field -/

section ExtHomKunneth

variable (k : Type) [Field k]

/-- Shift a bounded finite-dimensional DG module over a nonpositively graded `FiniteDirectedDGA k`
to obtain a finite vertex-cell resolution. -/
theorem exists_finiteVertexCell_qiso_of_bdd (B : FiniteDirectedDGA k)
    (hB : ∀ q : ℤ, 0 < q → B.toDGA.grading q = ⊥)
    (M : DifferentialGradedModule.{0, 0, 0} B.toDGA) [Module.Finite k M.M]
    (lo hi : ℤ) (hbd : ∀ q : ℤ, q < lo ∨ hi < q → M.grading q = ⊥) :
    ∃ (P : DifferentialGradedModule.{0, 0, 0} B.toDGA) (q : P ⟶ M),
      B.HasFiniteVertexCell P ∧ QuasiIso ((forgetToCochainComplex B.toDGA).map q) := by
  let Mh := DifferentialGradedModule.shift M hi
  have hMh_nonpos : B.IsNonposMod Mh := fun q hq ↦ hbd (q + hi) (Or.inr (by omega))
  have hMh_fg : B.HasBoundedFGCohomology Mh := by
    let _ := Mh.rmodule
    refine ⟨⟨lo - hi, 0, fun i n hn ↦ ⟨fun a b ↦ ?_⟩⟩, fun i n ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      congr 1; apply Subtype.ext
      have hbot : Mh.grading n = ⊥ := hbd (n + hi) (by omega)
      have hx := x.2.1; rw [hbot] at hx
      have hy := y.2.1; rw [hbot] at hy
      exact hx.trans hy.symm
    · have : Module.Finite k Mh.M := inferInstanceAs (Module.Finite k M.M)
      have : IsNoetherian k Mh.M := isNoetherian_of_isNoetherianRing_of_finite k Mh.M
      have : Module.Finite k (B.vertexCocycles Mh i n) :=
        Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (B.vertexCocycles Mh i n))
      exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.Quotient.mk_surjective _)
  obtain ⟨Y, f, hYcell, _, hYq⟩ := B.exists_nonpos_finiteVertexCell_qiso hB Mh hMh_fg
    hMh_nonpos.noPosCohom
  let P := DifferentialGradedModule.shift Y (-hi)
  have hsign : (((-hi).negOnePow : ℤ) * (hi.negOnePow : ℤ)) = 1 := by
    rw [Int.negOnePow_neg]
    rcases Int.units_eq_one_or hi.negOnePow with h | h <;> simp [h]
  let e : DifferentialGradedModule.shift Mh (-hi) ≅ M :=
    { hom :=
        { toFun := LinearMap.id
          map_smul := fun _ _ ↦ rfl
          map_grading := fun q x hx ↦ by
            have hx' : x ∈ M.grading (q + -hi + hi) := hx
            rwa [show q + -hi + hi = q by omega] at hx'
          map_d := LinearMap.ext fun x ↦ by
            change ((-hi).negOnePow : ℤ) • (hi.negOnePow : ℤ) • M.d x = M.d x
            rw [smul_smul, hsign, one_smul] }
      inv :=
        { toFun := LinearMap.id
          map_smul := fun _ _ ↦ rfl
          map_grading := fun q x hx ↦ by
            change x ∈ M.grading (q + -hi + hi)
            rwa [show q + -hi + hi = q by omega]
          map_d := LinearMap.ext fun x ↦ by
            change M.d x = ((-hi).negOnePow : ℤ) • (hi.negOnePow : ℤ) • M.d x
            rw [smul_smul, hsign, one_smul] }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  refine ⟨P, DifferentialGradedModule.shiftMap f (-hi) ≫ e.hom, hYcell.shift (-hi), ?_⟩
  rw [Functor.map_comp]
  have hq1 : QuasiIso ((forgetToCochainComplex B.toDGA).map
      (DifferentialGradedModule.shiftMap f (-hi))) := by
    rw [← isIso_q_map_toHomotopyCategory_map_iff]
    change IsIso ((toDerivedCategory' B.toDGA).map (DifferentialGradedModule.shiftMap f (-hi)))
    have : IsIso ((toDerivedCategory' B.toDGA).map f) :=
      (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr hYq
    have hnat := ((toDerivedCategory' B.toDGA).commShiftIso (-hi)).hom.naturality f
    have heq : (toDerivedCategory' B.toDGA).map (DifferentialGradedModule.shiftMap f (-hi)) =
        ((toDerivedCategory' B.toDGA).commShiftIso (-hi)).hom.app Y ≫
          (CategoryTheory.shiftFunctor (derivedCategory' B.toDGA) (-hi)).map
            ((toDerivedCategory' B.toDGA).map f) ≫
          ((toDerivedCategory' B.toDGA).commShiftIso (-hi)).inv.app Mh := by
      have hnat' : (toDerivedCategory' B.toDGA).map (DifferentialGradedModule.shiftMap f (-hi)) ≫
          ((toDerivedCategory' B.toDGA).commShiftIso (-hi)).hom.app Mh =
          ((toDerivedCategory' B.toDGA).commShiftIso (-hi)).hom.app Y ≫
            (CategoryTheory.shiftFunctor (derivedCategory' B.toDGA) (-hi)).map
              ((toDerivedCategory' B.toDGA).map f) := hnat
      rw [← Category.assoc, ← hnat', Category.assoc, Iso.hom_inv_id_app]; exact (Category.comp_id _).symm
    rw [heq]
    have : IsIso ((CategoryTheory.shiftFunctor (derivedCategory' B.toDGA) (-hi)).map
        ((toDerivedCategory' B.toDGA).map f)) := Functor.map_isIso _ _
    infer_instance
  have hq2 : QuasiIso ((forgetToCochainComplex B.toDGA).map e.hom) := by
    have : IsIso ((forgetToCochainComplex B.toDGA).map e.hom) :=
      inferInstanceAs (IsIso ((forgetToCochainComplex B.toDGA).mapIso e).hom)
    infer_instance
  exact quasiIso_comp _ _

/-- A DG module is bounded if its grading vanishes outside some interval `[lo, hi]`. -/
def IsBoundedDG {A : DifferentialGradedAlgebra.{0, 0} k}
    (M : DifferentialGradedModule.{0, 0, 0} A) : Prop :=
  ∃ lo hi : ℤ, ∀ q : ℤ, q < lo ∨ hi < q → M.grading q = ⊥

lemma hasFiniteVertexCell_bounded (B : FiniteDirectedDGA k)
    {P : DifferentialGradedModule.{0, 0, 0} B.toDGA} (hP : B.HasFiniteVertexCell P) :
    IsBoundedDG k P := by
  induction hP with
  | of_subsingleton h =>
    exact ⟨0, 0, fun q _ ↦ (Submodule.eq_bot_iff _).mpr fun x _ ↦ h.elim x 0⟩
  | vertexProj i =>
    refine ⟨B.minDeg, B.maxDeg, fun q hq ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ Subtype.ext ?_⟩
    rcases hq with hq | hq
    · exact B.eq_zero_of_mem_grading_of_lt_minDeg hq hx
    · exact B.eq_zero_of_mem_grading_of_maxDeg_lt hq hx
  | shift _ n ih =>
    obtain ⟨lo, hi, h⟩ := ih
    exact ⟨lo - n, hi - n, fun q hq ↦ h (q + n) (by omega)⟩
  | @directSumFin m F _ ih =>
    choose lo hi h using ih
    refine ⟨Finset.univ.fold min 0 lo, Finset.univ.fold max 0 hi, fun q hq ↦
      (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_⟩
    change (x : ⨁ s : Fin m, (F s).M) = 0
    refine DFinsupp.ext fun s ↦ ?_
    have hlo : Finset.univ.fold min 0 lo ≤ lo s := by
      have : ∀ (S : Finset (Fin m)), s ∈ S → S.fold min 0 lo ≤ lo s := fun S hs ↦ by
        classical
        induction S using Finset.induction_on with
        | empty => exact absurd hs (Finset.notMem_empty _)
        | insert a t ha iht =>
          rw [Finset.fold_insert ha]
          rcases Finset.mem_insert.mp hs with rfl | hst
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (iht hst)
      exact this Finset.univ (Finset.mem_univ s)
    have hhi : hi s ≤ Finset.univ.fold max 0 hi := by
      have : ∀ (S : Finset (Fin m)), s ∈ S → hi s ≤ S.fold max 0 hi := fun S hs ↦ by
        classical
        induction S using Finset.induction_on with
        | empty => exact absurd hs (Finset.notMem_empty _)
        | insert a t ha iht =>
          rw [Finset.fold_insert ha]
          rcases Finset.mem_insert.mp hs with rfl | hst
          · exact le_max_left _ _
          · exact (iht hst).trans (le_max_right _ _)
      exact this Finset.univ (Finset.mem_univ s)
    have hxs : (show ⨁ s : Fin m, (F s).M from x) s ∈ (F s).grading q := hx s
    rw [h s q (by omega)] at hxs; exact hxs
  | @cone K L f _ _ ihK ihL =>
    obtain ⟨lK, hK, hKb⟩ := ihK
    obtain ⟨lL, hL, hLb⟩ := ihL
    refine ⟨min (lK - 1) lL, max (hK - 1) hL, fun q hq ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_⟩
    apply (cone f).coordinates.injective
    rw [map_zero]
    have ⟨h1, h2⟩ := ((cone f).grading_iff q x).mp hx
    rw [hLb q (by omega)] at h1
    rw [hKb (q + 1) (by omega)] at h2
    exact Prod.ext h1 h2
  | iso e _ ih =>
    obtain ⟨lo, hi, h⟩ := ih
    refine ⟨lo, hi, fun q hq ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_⟩
    have h1 := e.inv.map_grading q x hx
    rw [h q hq, Submodule.mem_bot] at h1
    have h2 := congrArg e.hom.toFun h1
    rw [map_zero] at h2
    have h3 : (e.inv ≫ e.hom).toFun x = x := by rw [e.inv_hom_id]; rfl
    exact h3.symm.trans h2

/-- Turn a `k`-module with `ℤ`-grading and differential into a right DG module over
`degreeZero k k`. -/
abbrev mkDegZeroMod (M : Type) [AddCommGroup M] [Module k M]
    (gr : ℤ → Submodule k M) [DirectSum.Decomposition gr]
    (d : M →ₗ[k] M) (hd2 : d ∘ₗ d = 0)
    (hd_mem : ∀ n x, x ∈ gr n → d x ∈ gr (n + 1)) :
    DifferentialGradedModule.{0, 0, 0} (degreeZero k k) :=
  letI rmod : Module (MulOpposite (degreeZero k k).A) M :=
    { smul := fun r x ↦ (r.unop : k) • x
      one_smul := one_smul k
      mul_smul := fun r s x ↦ by
        change ((s.unop : k) * (r.unop : k)) • x = (r.unop : k) • (s.unop : k) • x
        rw [mul_comm, mul_smul]
      smul_zero := fun r ↦ smul_zero (r.unop : k)
      smul_add := fun r ↦ smul_add (r.unop : k)
      add_smul := fun r s ↦ add_smul (r.unop : k) (s.unop : k)
      zero_smul := zero_smul k }
  { M := M
    module := inferInstance
    rmodule := rmod
    isScalarTower := ⟨fun r a x ↦ by
      change (r * (a.unop : k)) • x = r • (a.unop : k) • x; rw [mul_smul]⟩
    grading := gr
    decomposition := inferInstance
    smul_mem := fun n m x a hx ha ↦ by
      by_cases hm : m = 0
      · subst hm; rw [add_zero]; exact (gr n).smul_mem (a : k) hx
      · have ha0 : a = 0 := by
          change a ∈ degreeZeroGrading k k m at ha
          rwa [degreeZeroGrading_eq_bot k k hm, Submodule.mem_bot] at ha
        change (a : k) • x ∈ gr (n + m); rw [show (a : k) = 0 from ha0, zero_smul]; exact zero_mem _
    d := d
    d_comp_d := hd2
    d_mem := hd_mem
    leibniz := fun n m x a hx ha ↦ by
      by_cases hm : m = 0
      · subst hm
        change d ((a : k) • x) = (a : k) • d x + (n.negOnePow : ℤ) • ((0 : k) • x)
        rw [map_smul, zero_smul, smul_zero, add_zero]
      · have ha0 : a = 0 := by
          change a ∈ degreeZeroGrading k k m at ha
          rwa [degreeZeroGrading_eq_bot k k hm, Submodule.mem_bot] at ha
        change d ((a : k) • x) = (a : k) • d x + (n.negOnePow : ℤ) • ((0 : k) • x)
        rw [show (a : k) = 0 from ha0, zero_smul, zero_smul, map_zero, smul_zero, add_zero] }

/-- The total Hom complex `Hom^•_A(L, M)` as a DG module over `degreeZero k k`. -/
abbrev homTotalMod {A : DifferentialGradedAlgebra.{0, 0} k}
    (L M : DifferentialGradedModule.{0, 0, 0} A) :
    DifferentialGradedModule.{0, 0, 0} (degreeZero k k) :=
  letI := DirectSum.rangeGradingDecomposition k (fun n ↦ HomogeneousMap A L M n)
  mkDegZeroMod k (HomTotal A L M)
    (DirectSum.rangeGrading k (fun n ↦ HomogeneousMap A L M n))
    (homTotalDifferential L M)
    (homTotalDifferential_comp_self L M)
    (fun n x hx ↦ homTotalDifferential_mem n x hx)

/-- The submodule `{ x : M.M | x · e = x }` for a right DG `A`-module `M`. -/
def modIdemSub {R : Type 0} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (e : A.A) : Submodule R M.M where
  carrier := { x | letI := M.rmodule; op e • x = x }
  add_mem' {x y} hx hy := by letI := M.rmodule; change op e • (x + y) = x + y; rw [smul_add, hx, hy]
  zero_mem' := by letI := M.rmodule; exact smul_zero (op e)
  smul_mem' r x hx := by
    letI := M.rmodule; letI := M.isScalarTower
    change op e • (r • x) = r • x
    rw [smul_comm, hx]

/-- The canonical evaluation `HomogeneousMap B (B.vertexProj i) M n ≃ₗ[k] M^n ∩ M e_i`. -/
def vertexProjHomEquiv (B : FiniteDirectedDGA k) (i : Fin B.numVertices)
    (M : DifferentialGradedModule.{0, 0, 0} B.toDGA) (n : ℤ) :
    HomogeneousMap B.toDGA (B.vertexProj i) M n ≃ₗ[k]
      ↥(M.grading n ⊓ modIdemSub M (B.idem i)) where
  toFun f :=
    ⟨f.val ⟨B.idem i, B.idem_self i⟩,
     by simpa using f.2.1 0 ⟨B.idem i, B.idem_self i⟩ (B.idem_deg0 i),
     by
      let _ := M.rmodule
      have h := f.2.2 (B.idem i) ⟨B.idem i, B.idem_self i⟩
      have heq : (letI := (B.vertexProj i).rmodule
          op (B.idem i) • (show (B.vertexProj i).M from ⟨B.idem i, B.idem_self i⟩)) =
          ⟨B.idem i, B.idem_self i⟩ := Subtype.ext (B.idem_self i)
      change op (B.idem i) • f.val ⟨B.idem i, B.idem_self i⟩ = f.val ⟨B.idem i, B.idem_self i⟩
      rw [← h, heq]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x :=
    ⟨letI := M.rmodule; letI := M.isScalarTower
     { toFun := fun a ↦ op a.1 • x.1
       map_add' := fun a b ↦ by change op (a.1 + b.1) • x.1 = _; rw [MulOpposite.op_add, add_smul]
       map_smul' := fun r a ↦ by
         change op (r • a.1) • x.1 = _
         rw [MulOpposite.op_smul, smul_assoc, RingHom.id_apply] },
     fun m a ha ↦ by
      have h := M.smul_mem n m x.1 a.1 x.2.1 ha
      rwa [add_comm] at h,
     fun b a ↦ by
      let _ := M.rmodule
      change op (a.1 * b) • x.1 = op b • (op a.1 • x.1)
      rw [MulOpposite.op_mul, mul_smul]⟩
  left_inv f := by
    refine Subtype.ext (LinearMap.ext fun a ↦ ?_)
    let _ := M.rmodule
    have ha : (letI := (B.vertexProj i).rmodule
        op a.1 • (show (B.vertexProj i).M from ⟨B.idem i, B.idem_self i⟩)) = a := Subtype.ext a.2
    change op a.1 • f.val ⟨B.idem i, B.idem_self i⟩ = f.val a
    rw [← f.2.2 a.1 ⟨B.idem i, B.idem_self i⟩, ha]
  right_inv x := Subtype.ext x.2.2

/-- Homogeneity check for `HomTotal A L M`. -/
lemma mem_homTotalMod_grading_iff {A : DifferentialGradedAlgebra.{0, 0} k}
    (L M : DifferentialGradedModule.{0, 0, 0} A) (n : ℤ) (z : HomTotal A L M) :
    z ∈ (homTotalMod k L M).grading n ↔ ∃ f : HomogeneousMap A L M n,
      DirectSum.of (fun m ↦ HomogeneousMap A L M m) n f = z :=
  Iff.rfl

lemma homTotalMod_bounded (B : FiniteDirectedDGA k)
    {P : DifferentialGradedModule.{0, 0, 0} B.toDGA} (hP : B.HasFiniteVertexCell P)
    (M : DifferentialGradedModule.{0, 0, 0} B.toDGA) (hM : IsBoundedDG k M) :
    IsBoundedDG k (homTotalMod k P M) := by
  induction hP with
  | of_subsingleton h =>
    refine ⟨0, 0, fun q _ ↦ (Submodule.eq_bot_iff _).mpr fun z hz ↦ ?_⟩
    obtain ⟨f, rfl⟩ := hz
    have hf0 : f = 0 := Subtype.ext (LinearMap.ext fun x ↦ by rw [h.elim x 0, map_zero]; rfl)
    rw [hf0, map_zero]
  | vertexProj i =>
    obtain ⟨lo, hi, hMb⟩ := hM
    refine ⟨lo, hi, fun q hq ↦ (Submodule.eq_bot_iff _).mpr fun z hz ↦ ?_⟩
    obtain ⟨f, rfl⟩ := hz
    have hf0 : f = 0 := (vertexProjHomEquiv k B i M q).injective (by
      rw [map_zero]; apply Subtype.ext
      have hm := (vertexProjHomEquiv k B i M q f).2.1
      have hbot := hMb q hq
      rw [Submodule.eq_bot_iff] at hbot; exact hbot _ hm)
    rw [hf0, map_zero]
  | @shift K _ n ih =>
    obtain ⟨lo, hi, h⟩ := ih
    refine ⟨lo + n, hi + n, fun q hq ↦ (Submodule.eq_bot_iff _).mpr fun z hz ↦ ?_⟩
    obtain ⟨f, rfl⟩ := hz
    have hq' : q - n < lo ∨ hi < q - n := by omega
    let g : HomogeneousMap B.toDGA K M (q - n) :=
      ⟨f.val, fun m x hx ↦ by
        have h1 := f.2.1 (m - n) x (by change x ∈ K.grading (m - n + n); rwa [sub_add_cancel])
        rwa [show m - n + q = m + (q - n) by omega] at h1, f.2.2⟩
    have hg0 : DirectSum.of (fun r ↦ HomogeneousMap B.toDGA K M r) (q - n) g = 0 := by
      have hm : DirectSum.of (fun r ↦ HomogeneousMap B.toDGA K M r) (q - n) g ∈
          (homTotalMod k K M).grading (q - n) := ⟨g, rfl⟩
      rwa [h (q - n) hq', Submodule.mem_bot] at hm
    have hg_eq : g = 0 := DirectSum.of_injective (q - n) (hg0.trans (map_zero _).symm)
    have hf0 : f = 0 := Subtype.ext (show f.val = 0 from congrArg Subtype.val hg_eq)
    rw [hf0, map_zero]
  | @directSumFin m F _ ih =>
    choose lo hi h using ih
    refine ⟨Finset.univ.fold min 0 lo, Finset.univ.fold max 0 hi, fun q hq ↦
      (Submodule.eq_bot_iff _).mpr fun z hz ↦ ?_⟩
    obtain ⟨f, rfl⟩ := hz
    have hf0 : f = 0 := Subtype.ext (DirectSum.linearMap_ext k fun s ↦ LinearMap.ext fun x ↦ by
      have hlo : Finset.univ.fold min 0 lo ≤ lo s := by
        have : ∀ (S : Finset (Fin m)), s ∈ S → S.fold min 0 lo ≤ lo s := fun S hs ↦ by
          classical
          induction S using Finset.induction_on with
          | empty => exact absurd hs (Finset.notMem_empty _)
          | insert a t ha iht =>
            rw [Finset.fold_insert ha]
            rcases Finset.mem_insert.mp hs with rfl | hst
            · exact min_le_left _ _
            · exact (min_le_right _ _).trans (iht hst)
        exact this Finset.univ (Finset.mem_univ s)
      have hhi : hi s ≤ Finset.univ.fold max 0 hi := by
        have : ∀ (S : Finset (Fin m)), s ∈ S → hi s ≤ S.fold max 0 hi := fun S hs ↦ by
          classical
          induction S using Finset.induction_on with
          | empty => exact absurd hs (Finset.notMem_empty _)
          | insert a t ha iht =>
            rw [Finset.fold_insert ha]
            rcases Finset.mem_insert.mp hs with rfl | hst
            · exact le_max_left _ _
            · exact (iht hst).trans (le_max_right _ _)
        exact this Finset.univ (Finset.mem_univ s)
      let g : HomogeneousMap B.toDGA (F s) M q :=
        ⟨f.val.comp (DirectSum.lof k (Fin m) (fun r ↦ (F r).M) s),
         fun r y hy ↦ f.2.1 r _ (fun t ↦ by
          classical
          change DirectSum.of (fun r ↦ (F r).M) s y t ∈ (F t).grading r
          by_cases hts : t = s
          · subst hts; simpa using hy
          · simp [DirectSum.of_eq_of_ne (β := fun r ↦ (F r).M) s t y hts]),
         fun a y ↦ by
          change f.val (DirectSum.of (fun r ↦ (F r).M) s _) = op a • f.val _
          rw [← f.2.2 a]
          congr 1; apply DFinsupp.ext; intro t; classical
          by_cases hts : t = s
          · subst hts
            change (DirectSum.of (fun r ↦ (F r).M) t (letI := (F t).rmodule; op a • y)) t =
              (letI := (F t).rmodule; op a • (DirectSum.of (fun r ↦ (F r).M) t y) t)
            rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
          · change (DirectSum.of (fun r ↦ (F r).M) s _) t = _
            simp only [DirectSum.of_eq_of_ne (β := fun r ↦ (F r).M) s t _ hts]
            change 0 = (letI := (F t).rmodule; op a • (DirectSum.of (fun r ↦ (F r).M) s y) t)
            rw [DirectSum.of_eq_of_ne (β := fun r ↦ (F r).M) s t y hts, smul_zero]⟩
      have hg0 : g = 0 := DirectSum.of_injective q
        (((Submodule.eq_bot_iff _).mp (h s q (by omega)) _ ⟨g, rfl⟩).trans (map_zero _).symm)
      change f.val (DirectSum.of (fun r ↦ (F r).M) s x) = 0
      exact LinearMap.congr_fun (congrArg Subtype.val hg0) x)
    rw [hf0, map_zero]
  | @cone K L f _ _ ihK ihL =>
    obtain ⟨lK, hK, hKb⟩ := ihK
    obtain ⟨lL, hL, hLb⟩ := ihL
    refine ⟨min (lK + 1) lL, max (hK + 1) hL, fun q hq ↦ (Submodule.eq_bot_iff _).mpr fun z hz ↦ ?_⟩
    obtain ⟨φ, rfl⟩ := hz
    have hφ0 : φ = 0 := Subtype.ext (LinearMap.ext fun x ↦ by
      obtain ⟨⟨l, r⟩, rfl⟩ := (cone f).coordinates.symm.surjective x
      have hcoord : (cone f).coordinates ((cone f).coordinates.symm (l, r)) = (l, r) :=
        (cone f).coordinates.apply_symm_apply _
      have hsplit : (cone f).coordinates.symm (l, r) =
          (cone f).coordinates.symm (l, 0) + (cone f).coordinates.symm (0, r) := by
        rw [← map_add]; congr 1; simp
      rw [hsplit, map_add]
      let gL : HomogeneousMap B.toDGA L M q :=
        ⟨φ.val.comp (cone f).coordinates.symm.toLinearMap ∘ₗ LinearMap.inl k L.M K.M,
         fun m a ha ↦ φ.2.1 m _ (((cone f).grading_iff m _).mpr (by
          change ((cone f).coordinates ((cone f).coordinates.symm (a, 0))).1 ∈ _ ∧ _
          rw [(cone f).coordinates.apply_symm_apply]; exact ⟨ha, zero_mem _⟩)),
         fun a b ↦ by
          have : (letI := (coneModule f).rmodule
              op a • (cone f).coordinates.symm (b, 0)) = (cone f).coordinates.symm (op a • b, 0) := by
            apply (cone f).coordinates.injective
            rw [(cone f).coordinates.apply_symm_apply]
            have hcs : ∀ u, (cone f).coordinates (letI := (coneModule f).rmodule; op a • u) =
                (letI := L.rmodule; op a • ((cone f).coordinates u).1,
                 letI := K.rmodule; op a • ((cone f).coordinates u).2) := fun _ ↦ rfl
            rw [hcs, (cone f).coordinates.apply_symm_apply]; simp
          change φ.val ((cone f).coordinates.symm (op a • b, 0)) =
            op a • φ.val ((cone f).coordinates.symm (b, 0))
          exact (congrArg φ.val this.symm).trans (φ.2.2 a _)⟩
      let gK : HomogeneousMap B.toDGA K M (q - 1) :=
        ⟨φ.val.comp (cone f).coordinates.symm.toLinearMap ∘ₗ LinearMap.inr k L.M K.M,
         fun m a ha ↦ by
          have h1 := φ.2.1 (m - 1) _ (((cone f).grading_iff (m - 1) _).mpr (by
            change ((cone f).coordinates ((cone f).coordinates.symm (0, a))).1 ∈ _ ∧ _
            rw [(cone f).coordinates.apply_symm_apply]
            exact ⟨zero_mem _, by rwa [sub_add_cancel]⟩))
          rwa [show m - 1 + q = m + (q - 1) by omega] at h1,
         fun a b ↦ by
          have : (letI := (coneModule f).rmodule
              op a • (cone f).coordinates.symm (0, b)) = (cone f).coordinates.symm (0, op a • b) := by
            apply (cone f).coordinates.injective
            rw [(cone f).coordinates.apply_symm_apply]
            have hcs : ∀ u, (cone f).coordinates (letI := (coneModule f).rmodule; op a • u) =
                (letI := L.rmodule; op a • ((cone f).coordinates u).1,
                 letI := K.rmodule; op a • ((cone f).coordinates u).2) := fun _ ↦ rfl
            rw [hcs, (cone f).coordinates.apply_symm_apply]; simp
          change φ.val ((cone f).coordinates.symm (0, op a • b)) =
            op a • φ.val ((cone f).coordinates.symm (0, b))
          exact (congrArg φ.val this.symm).trans (φ.2.2 a _)⟩
      have hgL0 : gL = 0 := DirectSum.of_injective q
        (((Submodule.eq_bot_iff _).mp (hLb q (by omega)) _ ⟨gL, rfl⟩).trans (map_zero _).symm)
      have hgK0 : gK = 0 := DirectSum.of_injective (q - 1)
        (((Submodule.eq_bot_iff _).mp (hKb (q - 1) (by omega)) _ ⟨gK, rfl⟩).trans (map_zero _).symm)
      have h1 : φ.val ((cone f).coordinates.symm (l, 0)) = 0 :=
        LinearMap.congr_fun (congrArg Subtype.val hgL0) l
      have h2 : φ.val ((cone f).coordinates.symm (0, r)) = 0 :=
        LinearMap.congr_fun (congrArg Subtype.val hgK0) r
      rw [h1, h2, add_zero]; rfl)
    rw [hφ0, map_zero]
  | @iso K L e _ ih =>
    obtain ⟨lo, hi, h⟩ := ih
    refine ⟨lo, hi, fun q hq ↦ (Submodule.eq_bot_iff _).mpr fun z hz ↦ ?_⟩
    obtain ⟨φ, rfl⟩ := hz
    let g : HomogeneousMap B.toDGA K M q :=
      ⟨φ.val.comp e.hom.toFun, fun m a ha ↦ φ.2.1 m _ (e.hom.map_grading m a ha),
       fun a b ↦ by
        change φ.val (e.hom.toFun (letI := K.rmodule; op a • b)) = op a • φ.val (e.hom.toFun b)
        rw [e.hom.map_smul, φ.2.2]⟩
    have hg0 : g = 0 := DirectSum.of_injective q
      (((Submodule.eq_bot_iff _).mp (h q hq) _ ⟨g, rfl⟩).trans (map_zero _).symm)
    have hφ0 : φ = 0 := Subtype.ext (LinearMap.ext fun x ↦ by
      have h1 := LinearMap.congr_fun (congrArg Subtype.val hg0) (e.inv.toFun x)
      have h2 : e.hom.toFun (e.inv.toFun x) = x := by
        have := LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun e.inv_hom_id) x
        exact this
      change φ.val (e.hom.toFun (e.inv.toFun x)) = 0 at h1
      rwa [h2] at h1)
    rw [hφ0, map_zero]

lemma dgIso_inv_hom_apply {A : DifferentialGradedAlgebra.{0, 0} k}
    {X Y : DifferentialGradedModule.{0, 0, 0} A} (e : X ≅ Y) (y : Y.M) :
    e.hom.toFun (e.inv.toFun y) = y := by
  have h := congrArg (fun f : Y ⟶ Y ↦ f.toFun y) e.inv_hom_id
  exact h

lemma dgIso_hom_inv_apply {A : DifferentialGradedAlgebra.{0, 0} k}
    {X Y : DifferentialGradedModule.{0, 0, 0} A} (e : X ≅ Y) (x : X.M) :
    e.inv.toFun (e.hom.toFun x) = x := by
  have h := congrArg (fun f : X ⟶ X ↦ f.toFun x) e.hom_inv_id
  exact h

private lemma zsmul_eq_cast_k {M : Type*} [AddCommGroup M] [Module k M] (n : ℤ) (x : M) :
    n • x = (n : k) • x :=
  (Int.cast_smul_eq_zsmul k n x).symm

private lemma directSum_zsmul_of {ι : Type*} [DecidableEq ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] (n : ℤ) (i : ι) (x : M i) :
    n • DirectSum.of M i x = (n : k) • DirectSum.of M i x := by
  have h1 : n • DirectSum.of M i x = DirectSum.of M i (n • x) := (map_zsmul (DirectSum.of M i) n x).symm
  have h2 : (n : k) • DirectSum.of M i x = DirectSum.of M i ((n : k) • x) :=
    (map_smul (DirectSum.lof k ι M i) (n : k) x).symm
  rw [h1, h2, Int.cast_smul_eq_zsmul k]

private lemma zsmul_tmul' {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module k M] [Module k N] (n : ℤ) (x : M) (y : N) :
    (n • x) ⊗ₜ[k] y = n • (x ⊗ₜ[k] y) := by
  rw [← Int.cast_smul_eq_zsmul k, ← Int.cast_smul_eq_zsmul k, ← TensorProduct.smul_tmul']

private lemma tmul_zsmul' {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module k M] [Module k N] (n : ℤ) (x : M) (y : N) :
    x ⊗ₜ[k] (n • y) = n • (x ⊗ₜ[k] y) := by
  rw [← Int.cast_smul_eq_zsmul k, ← Int.cast_smul_eq_zsmul k, TensorProduct.tmul_smul]

private lemma of_homog_congr {A : DifferentialGradedAlgebra.{0, 0} k}
    {X Y : DifferentialGradedModule.{0, 0, 0} A} {m n : ℤ} (h : m = n)
    (f : HomogeneousMap A X Y m) (g : HomogeneousMap A X Y n) (hval : f.val = g.val) :
    DirectSum.of (fun r ↦ HomogeneousMap A X Y r) m f =
      DirectSum.of (fun r ↦ HomogeneousMap A X Y r) n g := by
  subst h; congr 1; exact Subtype.ext hval

private lemma koszulPower_homTotal_zero {A : DifferentialGradedAlgebra.{0, 0} k}
    (P M : DifferentialGradedModule.{0, 0, 0} A) :
    koszulPower (homTotalMod k P M) 0 = LinearMap.id := by
  apply DirectSum.linearMap_ext k; intro q; apply LinearMap.ext; intro g
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  have h := koszulPower_apply_coe (homTotalMod k P M) 0 q
    ⟨DirectSum.lof k ℤ (fun n ↦ HomogeneousMap A P M n) q g, ⟨g, rfl⟩⟩
  simpa only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] using h

/-- Exterior product of two homogeneous maps `f ∈ Hom^p(P₁, M₁)` and `g ∈ Hom^q(P₂, M₂)`:
sends `x ⊗ₜ y` to `(-1)^{q |x|} f(x) ⊗ₜ g(y)`. -/
def extHomPair {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} k}
    {P₁ M₁ : DifferentialGradedModule.{0, 0, 0} A₁}
    {P₂ M₂ : DifferentialGradedModule.{0, 0, 0} A₂}
    {p q : ℤ} (f : HomogeneousMap A₁ P₁ M₁ p) (g : HomogeneousMap A₂ P₂ M₂ q) :
    HomogeneousMap (tensorProduct A₁ A₂) (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) (p + q) :=
  ⟨TensorProduct.map (f.val ∘ₗ koszulPower P₁ q) g.val,
   fun n z hz ↦ by
    refine Submodule.span_induction
      (p := fun u _ ↦ TensorProduct.map (f.val ∘ₗ koszulPower P₁ q) g.val u ∈
        dgExtGrading M₁ M₂ (n + (p + q)))
      ?_ (by rw [map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
      (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hz
    rintro _ ⟨a, b, x, y, hx, hy, hab, rfl⟩
    rw [TensorProduct.map_tmul, LinearMap.comp_apply,
      show x = ((⟨x, hx⟩ : P₁.grading a) : P₁.M) from rfl, koszulPower_apply_coe P₁ q a ⟨x, hx⟩,
      map_zsmul, ← Int.cast_smul_eq_zsmul k, ← TensorProduct.smul_tmul']
    refine Submodule.smul_mem _ _ ?_
    have hmem := dgExtTmul_mem M₁ M₂ (f.2.1 a x hx) (g.2.1 b y hy)
    rwa [show a + p + (b + q) = n + (p + q) by omega] at hmem,
   fun c z ↦ by
    change TensorProduct.map (f.val ∘ₗ koszulPower P₁ q) g.val (dgExtAct P₁ P₂ c z) =
      dgExtAct M₁ M₂ c (TensorProduct.map (f.val ∘ₗ koszulPower P₁ q) g.val z)
    induction c using dgaTensor_induction A₁ A₂ generalizing z with
    | hzero =>
      rw [map_zero, map_zero]
      change TensorProduct.map (f.val ∘ₗ koszulPower P₁ q) g.val 0 = 0
      exact map_zero _
    | hadd u v hu hv =>
      rw [map_add, map_add]
      change TensorProduct.map (f.val ∘ₗ koszulPower P₁ q) g.val
          (dgExtAct P₁ P₂ u z + dgExtAct P₁ P₂ v z) =
        dgExtAct M₁ M₂ u (TensorProduct.map (f.val ∘ₗ koszulPower P₁ q) g.val z) +
          dgExtAct M₁ M₂ v (TensorProduct.map (f.val ∘ₗ koszulPower P₁ q) g.val z)
      rw [map_add, hu z, hv z]
    | htmul t s c₁ c₂ =>
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul x y =>
      induction x using DirectSum.Decomposition.inductionOn P₁.grading with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
      | @homogeneous a x =>
        induction y using DirectSum.Decomposition.inductionOn P₂.grading with
        | zero => simp only [TensorProduct.tmul_zero, map_zero]
        | add y₁ y₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
        | @homogeneous b y =>
          have hxc : (letI := P₁.rmodule; op c₁.1 • x.1) ∈ P₁.grading (a + t) :=
            P₁.smul_mem a t x.1 c₁.1 x.2 c₁.2
          rw [dgExtAct_tmul P₁ P₂ c₁ c₂.1 x.1 y, map_zsmul,
            TensorProduct.map_tmul, LinearMap.comp_apply,
            show (letI := P₁.rmodule; op c₁.1 • x.1) = ((⟨_, hxc⟩ : P₁.grading (a + t)) : P₁.M)
              from rfl,
            koszulPower_apply_coe P₁ q (a + t) ⟨_, hxc⟩, map_zsmul, f.2.2, g.2.2,
            TensorProduct.map_tmul, LinearMap.comp_apply, koszulPower_apply_coe P₁ q a x,
            map_zsmul,
            zsmul_tmul' k,
            dgExtAct_tmul M₁ M₂ c₁ c₂.1 _ ⟨g.val y.1, g.2.1 b y.1 y.2⟩,
            smul_comm (op c₁.1) ((q * a).negOnePow : ℤ),
            zsmul_tmul' k,
            smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
            ← Int.negOnePow_add, ← Int.negOnePow_add]
          congr 1; apply congrArg (fun u : ℤˣ ↦ (u : ℤ))
          exact (Int.negOnePow_eq_iff _ _).mpr ⟨0, by ring⟩⟩

/-- The canonical Künneth map `Hom^•(P₁, M₁) ⊗ Hom^•(P₂, M₂) ⟶ Hom^•(P₁ ⊠ P₂, M₁ ⊠ M₂)`. -/
def extHomMap {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} k}
    (P₁ M₁ : DifferentialGradedModule.{0, 0, 0} A₁)
    (P₂ M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    HomTotal A₁ P₁ M₁ ⊗[k] HomTotal A₂ P₂ M₂ →ₗ[k]
      HomTotal (tensorProduct A₁ A₂) (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) :=
  TensorProduct.lift
    (DirectSum.toModule k ℤ _ fun p ↦
      { toFun := fun f ↦
          DirectSum.toModule k ℤ _ fun q ↦
            (DirectSum.lof k ℤ (fun n ↦ HomogeneousMap (tensorProduct A₁ A₂)
              (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) n) (p + q)).comp
              ({ toFun := fun g ↦ extHomPair k f g
                 map_add' := fun g₁ g₂ ↦ Subtype.ext (TensorProduct.map_add_right _ _ _)
                 map_smul' := fun r g ↦ Subtype.ext (TensorProduct.map_smul_right _ _ _) } :
                HomogeneousMap A₂ P₂ M₂ q →ₗ[k] HomogeneousMap (tensorProduct A₁ A₂)
                  (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) (p + q))
        map_add' := fun f₁ f₂ ↦ DirectSum.linearMap_ext k fun q ↦ LinearMap.ext fun g ↦ by
          simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.add_apply, ← map_add]
          congr 1; apply Subtype.ext
          change TensorProduct.map ((f₁.val + f₂.val) ∘ₗ koszulPower P₁ q) g.val =
            TensorProduct.map (f₁.val ∘ₗ koszulPower P₁ q) g.val +
              TensorProduct.map (f₂.val ∘ₗ koszulPower P₁ q) g.val
          rw [LinearMap.add_comp, TensorProduct.map_add_left]
        map_smul' := fun r f ↦ by
          apply DirectSum.linearMap_ext k; intro q; apply LinearMap.ext; intro g
          simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.smul_apply,
            RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, ← map_smul]
          congr 1; apply Subtype.ext
          change TensorProduct.map ((r • f.val) ∘ₗ koszulPower P₁ q) g.val =
            r • TensorProduct.map (f.val ∘ₗ koszulPower P₁ q) g.val
          rw [LinearMap.smul_comp, TensorProduct.map_smul_left] })

lemma extHomMap_of_tmul_of {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} k}
    (P₁ M₁ : DifferentialGradedModule.{0, 0, 0} A₁)
    (P₂ M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    {p q : ℤ} (f : HomogeneousMap A₁ P₁ M₁ p) (g : HomogeneousMap A₂ P₂ M₂ q) :
    extHomMap k P₁ M₁ P₂ M₂
      (DirectSum.of (fun r ↦ HomogeneousMap A₁ P₁ M₁ r) p f ⊗ₜ[k]
        DirectSum.of (fun r ↦ HomogeneousMap A₂ P₂ M₂ r) q g) =
      DirectSum.of (fun r ↦ HomogeneousMap (tensorProduct A₁ A₂)
        (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) r) (p + q) (extHomPair k f g) := by
  simp only [extHomMap, TensorProduct.lift.tmul, ← DirectSum.lof_eq_of k,
    DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]

lemma extHomMap_mem_grading {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} k}
    (P₁ M₁ : DifferentialGradedModule.{0, 0, 0} A₁)
    (P₂ M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    {n : ℤ} {z : HomTotal A₁ P₁ M₁ ⊗[k] HomTotal A₂ P₂ M₂}
    (hz : z ∈ (dgExtModule (homTotalMod k P₁ M₁) (homTotalMod k P₂ M₂)).grading n) :
    extHomMap k P₁ M₁ P₂ M₂ z ∈
      (homTotalMod k (dgExtModule P₁ P₂) (dgExtModule M₁ M₂)).grading n := by
  refine Submodule.span_induction
    (p := fun u _ ↦ extHomMap k P₁ M₁ P₂ M₂ u ∈
      (homTotalMod k (dgExtModule P₁ P₂) (dgExtModule M₁ M₂)).grading n)
    ?_ (by rw [map_zero]; exact zero_mem _)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hz
  rintro _ ⟨p, q, u, v, hu, hv, rfl, rfl⟩
  obtain ⟨f, rfl⟩ := hu
  obtain ⟨g, rfl⟩ := hv
  rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, extHomMap_of_tmul_of]
  exact ⟨extHomPair k f g, rfl⟩

lemma extHomMap_map_d {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} k}
    (P₁ M₁ : DifferentialGradedModule.{0, 0, 0} A₁)
    (P₂ M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (z : HomTotal A₁ P₁ M₁ ⊗[k] HomTotal A₂ P₂ M₂) :
    homTotalDifferential (dgExtModule P₁ P₂) (dgExtModule M₁ M₂)
      (extHomMap k P₁ M₁ P₂ M₂ z) =
      extHomMap k P₁ M₁ P₂ M₂
        ((dgExtModule (homTotalMod k P₁ M₁) (homTotalMod k P₂ M₂)).d z) := by
  change homTotalDifferential (dgExtModule P₁ P₂) (dgExtModule M₁ M₂)
      (extHomMap k P₁ M₁ P₂ M₂ z) =
    extHomMap k P₁ M₁ P₂ M₂
      (dgExtDifferential (homTotalMod k P₁ M₁) (homTotalMod k P₂ M₂) z)
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul u v =>
    induction u using DirectSum.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    | of p f =>
      induction v using DirectSum.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add v₁ v₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
      | of q g =>
        rw [extHomMap_of_tmul_of, homTotalDifferential_of]
        change DirectSum.of _ (p + q + 1) _ =
          extHomMap k P₁ M₁ P₂ M₂
            (homTotalDifferential P₁ M₁ (DirectSum.of _ p f) ⊗ₜ[k] DirectSum.of _ q g +
              koszulPower (homTotalMod k P₁ M₁) 1 (DirectSum.of _ p f) ⊗ₜ[k]
                homTotalDifferential P₂ M₂ (DirectSum.of _ q g))
        rw [homTotalDifferential_of, homTotalDifferential_of]
        have hf_mem : DirectSum.of (fun r ↦ HomogeneousMap A₁ P₁ M₁ r) p f ∈
            (homTotalMod k P₁ M₁).grading p := ⟨f, rfl⟩
        have hkf : koszulPower (homTotalMod k P₁ M₁) 1
              (DirectSum.of (fun r ↦ HomogeneousMap A₁ P₁ M₁ r) p f) =
            ((p.negOnePow : ℤ)) • DirectSum.of (fun r ↦ HomogeneousMap A₁ P₁ M₁ r) p f := by
          simpa [one_mul] using koszulPower_apply_coe (homTotalMod k P₁ M₁) 1 p ⟨_, hf_mem⟩
        have hkf' : koszulPower (homTotalMod k P₁ M₁) 1
              (DirectSum.of (fun r ↦ HomogeneousMap A₁ P₁ M₁ r) p f) =
            ((p.negOnePow : ℤ) : k) • DirectSum.of (fun r ↦ HomogeneousMap A₁ P₁ M₁ r) p f :=
          hkf.trans (directSum_zsmul_of k (fun r ↦ HomogeneousMap A₁ P₁ M₁ r) _ p f)
        rw [hkf', ← TensorProduct.smul_tmul', map_add, map_smul,
          extHomMap_of_tmul_of, extHomMap_of_tmul_of,
          ← directSum_zsmul_of k (fun r ↦ HomogeneousMap (tensorProduct A₁ A₂)
            (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) r) _ (p + (q + 1))]
        have hcast : DirectSum.of (fun r ↦ HomogeneousMap (tensorProduct A₁ A₂)
              (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) r) (p + (q + 1))
              (extHomPair k f (homogeneousMapDifferential A₂ g)) =
            DirectSum.of _ (p + 1 + q)
              (homogeneousMapCongr (by omega)
                (extHomPair k f (homogeneousMapDifferential A₂ g))) :=
          of_homog_congr k (by omega) _ _ rfl
        have hlhs : DirectSum.of (fun r ↦ HomogeneousMap (tensorProduct A₁ A₂)
              (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) r) (p + q + 1)
              (homogeneousMapDifferential (tensorProduct A₁ A₂) (extHomPair k f g)) =
            DirectSum.of _ (p + 1 + q)
              (homogeneousMapCongr (by omega)
                (homogeneousMapDifferential (tensorProduct A₁ A₂) (extHomPair k f g))) :=
          of_homog_congr k (by omega) _ _ rfl
        rw [hcast, hlhs, ← map_zsmul, ← map_add]
        congr 1; apply Subtype.ext; apply TensorProduct.ext'
        intro x y
        induction x using DirectSum.Decomposition.inductionOn P₁.grading with
        | zero =>
          rw [TensorProduct.zero_tmul]
          exact (map_zero _).trans (map_zero _).symm
        | add x₁ x₂ h₁ h₂ =>
          rw [TensorProduct.add_tmul]
          exact (map_add _ _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans (map_add _ _ _).symm)
        | @homogeneous a x =>
          have hdx : P₁.d x.1 ∈ P₁.grading (a + 1) := P₁.d_mem a x.1 x.2
          have hfx : f.val x.1 ∈ M₁.grading (a + p) := f.2.1 a x.1 x.2
          simp only [homogeneousMapCongr, LinearMap.add_apply, LinearMap.smul_apply,
            homogeneousMapDifferential_val, LinearMap.sub_apply, LinearMap.comp_apply, extHomPair,
            TensorProduct.map_tmul]
          change (M₁.d (f.val (koszulPower P₁ q x.1)) ⊗ₜ[k] g.val y +
                koszulPower M₁ 1 (f.val (koszulPower P₁ q x.1)) ⊗ₜ[k] M₂.d (g.val y)) -
              gradedSign (R := k) (p + q) •
                (f.val (koszulPower P₁ q (P₁.d x.1)) ⊗ₜ[k] g.val y +
                  f.val (koszulPower P₁ q (koszulPower P₁ 1 x.1)) ⊗ₜ[k] g.val (P₂.d y)) =
            (M₁.d (f.val (koszulPower P₁ q x.1)) -
                gradedSign (R := k) p • f.val (P₁.d (koszulPower P₁ q x.1))) ⊗ₜ[k] g.val y +
              (p.negOnePow : ℤ) • (f.val (koszulPower P₁ (q + 1) x.1) ⊗ₜ[k]
                (M₂.d (g.val y) - gradedSign (R := k) q • g.val (P₂.d y)))
          have hkp_x : koszulPower P₁ q x.1 = ((q * a).negOnePow : ℤ) • x.1 :=
            koszulPower_apply_coe P₁ q a x
          have hkp_dx : koszulPower P₁ q (P₁.d x.1) = ((q * (a + 1)).negOnePow : ℤ) • P₁.d x.1 :=
            koszulPower_apply_coe P₁ q (a + 1) ⟨_, hdx⟩
          have hkp_1x : koszulPower P₁ 1 x.1 = (a.negOnePow : ℤ) • x.1 := by
            simpa [one_mul] using koszulPower_apply_coe P₁ 1 a x
          have hkp_q1x : koszulPower P₁ (q + 1) x.1 = (((q + 1) * a).negOnePow : ℤ) • x.1 :=
            koszulPower_apply_coe P₁ (q + 1) a x
          have hkp_fx : koszulPower M₁ 1 (f.val x.1) = ((a + p).negOnePow : ℤ) • f.val x.1 := by
            simpa [one_mul] using koszulPower_apply_coe M₁ 1 (a + p) ⟨_, hfx⟩
          rw [hkp_x, hkp_dx, hkp_1x, hkp_q1x, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
            map_zsmul, map_zsmul, map_zsmul, map_zsmul, hkp_x, map_zsmul, map_zsmul, hkp_fx]
          have hgs (r : ℤ) : gradedSign (R := k) r = ((r.negOnePow : ℤ) : k) := by
            simp [gradedSign]
          simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul k, TensorProduct.smul_tmul',
            TensorProduct.tmul_smul, TensorProduct.sub_tmul, TensorProduct.tmul_sub, smul_add,
            smul_sub, smul_smul, hgs, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add,
            show q * a + (a + p) = p + (q + 1) * a by ring,
            show p + q + (a + q * a) = p + ((q + 1) * a + q) by ring,
            show (p + q + q * (a + 1)).negOnePow = (p + q * a).negOnePow from by
              rw [show p + q + q * (a + 1) = (p + q * a) + (q + q) by ring, Int.negOnePow_add,
                Int.negOnePow_even _ ⟨q, rfl⟩, mul_one]]
          abel

/-- Composition of homogeneous maps `f ∈ Hom^p(K, M)` and `φ ∈ Hom^d(L, K)`. -/
def homogComp {A : DifferentialGradedAlgebra.{0, 0} k}
    {L K M : DifferentialGradedModule.{0, 0, 0} A} {p d : ℤ}
    (f : HomogeneousMap A K M p) (φ : HomogeneousMap A L K d) :
    HomogeneousMap A L M (d + p) :=
  ⟨f.val.comp φ.val,
   fun n x hx ↦ by
    have h := f.2.1 (n + d) (φ.val x) (φ.2.1 n x hx)
    rwa [show n + d + p = n + (d + p) by omega] at h,
   fun a x ↦ by
    letI := L.rmodule; letI := K.rmodule; letI := M.rmodule
    change f.val (φ.val (op a • x)) = op a • f.val (φ.val x)
    rw [φ.2.2 a x, f.2.2 a (φ.val x)]⟩

/-- Precomposition `HomTotal A K M →ₗ[k] HomTotal A L M` induced by `φ ∈ Hom^d(L, K)`. -/
def homTotalPrecomp {A : DifferentialGradedAlgebra.{0, 0} k}
    {L K M : DifferentialGradedModule.{0, 0, 0} A} {d : ℤ}
    (φ : HomogeneousMap A L K d) :
    HomTotal A K M →ₗ[k] HomTotal A L M :=
  DirectSum.toModule k ℤ _ fun p ↦
    (DirectSum.lof k ℤ (fun r ↦ HomogeneousMap A L M r) (d + p)).comp
      ({ toFun := fun f ↦ homogComp k f φ
         map_add' := fun _ _ ↦ Subtype.ext (LinearMap.add_comp _ _ _)
         map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.smul_comp _ _ _) } :
        HomogeneousMap A K M p →ₗ[k] HomogeneousMap A L M (d + p))

lemma homTotalPrecomp_of {A : DifferentialGradedAlgebra.{0, 0} k}
    {L K M : DifferentialGradedModule.{0, 0, 0} A} {d p : ℤ}
    (φ : HomogeneousMap A L K d) (f : HomogeneousMap A K M p) :
    homTotalPrecomp k (M := M) φ (DirectSum.of _ p f) =
      DirectSum.of _ (d + p) (homogComp k f φ) := by
  dsimp only [homTotalPrecomp]
  rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.comp_apply]
  rfl

/-- Extend `φ ∈ Hom^d(L₁, K₁)` on the left to `φ ⊗ id ∈ Hom^d(L₁ ⊠ P₂, K₁ ⊠ P₂)`. -/
def homogExtLeft {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} k}
    {L₁ K₁ : DifferentialGradedModule.{0, 0, 0} A₁}
    (P₂ : DifferentialGradedModule.{0, 0, 0} A₂) {d : ℤ}
    (φ : HomogeneousMap A₁ L₁ K₁ d) :
    HomogeneousMap (tensorProduct A₁ A₂) (dgExtModule L₁ P₂) (dgExtModule K₁ P₂) d :=
  ⟨TensorProduct.map φ.val LinearMap.id,
   fun n z hz ↦ by
    refine Submodule.span_induction
      (p := fun u _ ↦ TensorProduct.map φ.val LinearMap.id u ∈ dgExtGrading K₁ P₂ (n + d))
      ?_ (by rw [map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
      (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hz
    rintro _ ⟨a, b, x, y, hx, hy, rfl, rfl⟩
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    have hm := dgExtTmul_mem K₁ P₂ (φ.2.1 a x hx) hy
    rwa [show a + d + b = a + b + d by omega] at hm,
   fun c z ↦ by
    change TensorProduct.map φ.val LinearMap.id (dgExtAct L₁ P₂ c z) =
      dgExtAct K₁ P₂ c (TensorProduct.map φ.val LinearMap.id z)
    induction c using dgaTensor_induction A₁ A₂ generalizing z with
    | hzero =>
      rw [map_zero, map_zero]
      change TensorProduct.map φ.val LinearMap.id 0 = 0
      exact map_zero _
    | hadd u v hu hv =>
      rw [map_add, map_add]
      change TensorProduct.map φ.val LinearMap.id (dgExtAct L₁ P₂ u z + dgExtAct L₁ P₂ v z) =
        dgExtAct K₁ P₂ u (TensorProduct.map φ.val LinearMap.id z) +
          dgExtAct K₁ P₂ v (TensorProduct.map φ.val LinearMap.id z)
      rw [map_add, hu z, hv z]
    | htmul t s c₁ c₂ =>
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul x y =>
        induction y using DirectSum.Decomposition.inductionOn P₂.grading with
        | zero => simp only [TensorProduct.tmul_zero, map_zero]
        | add y₁ y₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
        | @homogeneous b y =>
          rw [dgExtAct_tmul L₁ P₂ c₁ c₂.1 x y, map_zsmul, TensorProduct.map_tmul,
            LinearMap.id_apply, φ.2.2, TensorProduct.map_tmul, LinearMap.id_apply,
            dgExtAct_tmul K₁ P₂ c₁ c₂.1 (φ.val x) y]⟩

lemma extHomMap_precomp_left {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} k}
    {L₁ K₁ M₁ : DifferentialGradedModule.{0, 0, 0} A₁}
    (P₂ M₂ : DifferentialGradedModule.{0, 0, 0} A₂) {d : ℤ}
    (φ : HomogeneousMap A₁ L₁ K₁ d) (z : HomTotal A₁ K₁ M₁ ⊗[k] HomTotal A₂ P₂ M₂) :
    homTotalPrecomp k (M := dgExtModule M₁ M₂) (homogExtLeft k P₂ φ)
        (extHomMap k K₁ M₁ P₂ M₂ z) =
      extHomMap k L₁ M₁ P₂ M₂
        (TensorProduct.map (homTotalPrecomp k (M := M₁) φ)
          (koszulPower (homTotalMod k P₂ M₂) d) z) := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul u v =>
    induction u using DirectSum.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    | of p f =>
      induction v using DirectSum.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add v₁ v₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
      | of q g =>
        have hg_mem : DirectSum.of (fun r ↦ HomogeneousMap A₂ P₂ M₂ r) q g ∈
            (homTotalMod k P₂ M₂).grading q := ⟨g, rfl⟩
        have hkg := koszulPower_apply_coe (homTotalMod k P₂ M₂) d q ⟨_, hg_mem⟩
        have hkg' : koszulPower (homTotalMod k P₂ M₂) d
              (DirectSum.of (fun r ↦ HomogeneousMap A₂ P₂ M₂ r) q g) =
            ((d * q).negOnePow : ℤ) • DirectSum.of (fun r ↦ HomogeneousMap A₂ P₂ M₂ r) q g := hkg
        have hkg'' : koszulPower (homTotalMod k P₂ M₂) d
              (DirectSum.of (fun r ↦ HomogeneousMap A₂ P₂ M₂ r) q g) =
            (((d * q).negOnePow : ℤ) : k) • DirectSum.of (fun r ↦ HomogeneousMap A₂ P₂ M₂ r) q g :=
          hkg'.trans (directSum_zsmul_of k (fun r ↦ HomogeneousMap A₂ P₂ M₂ r) _ q g)
        rw [extHomMap_of_tmul_of, homTotalPrecomp_of, TensorProduct.map_tmul,
          homTotalPrecomp_of, hkg'', TensorProduct.tmul_smul, map_smul,
          extHomMap_of_tmul_of,
          ← directSum_zsmul_of k (fun r ↦ HomogeneousMap (tensorProduct A₁ A₂)
            (dgExtModule L₁ P₂) (dgExtModule M₁ M₂) r) _ (d + p + q), ← map_zsmul]
        refine of_homog_congr k (by omega) _ _ (TensorProduct.ext' fun x y ↦ ?_)
        induction x using DirectSum.Decomposition.inductionOn L₁.grading with
        | zero => rw [TensorProduct.zero_tmul]; exact (map_zero _).trans (map_zero _).symm
        | add x₁ x₂ h₁ h₂ =>
          rw [TensorProduct.add_tmul]
          exact (map_add _ _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans (map_add _ _ _).symm)
        | @homogeneous a x =>
          have hφx : φ.val x.1 ∈ K₁.grading (a + d) := φ.2.1 a x.1 x.2
          change (f.val (koszulPower K₁ q (φ.val x.1))) ⊗ₜ[k] g.val y =
            ((d * q).negOnePow : ℤ) • (f.val (φ.val (koszulPower L₁ q x.1)) ⊗ₜ[k] g.val y)
          rw [show φ.val x.1 = ((⟨_, hφx⟩ : K₁.grading (a + d)) : K₁.M) from rfl,
            koszulPower_apply_coe K₁ q (a + d) ⟨_, hφx⟩, map_zsmul,
            koszulPower_apply_coe L₁ q a x, map_zsmul, map_zsmul,
            zsmul_tmul' k, zsmul_tmul' k,
            smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
          congr 1; apply congrArg (fun u : ℤˣ ↦ (u : ℤ))
          exact (Int.negOnePow_eq_iff _ _).mpr ⟨0, by ring⟩

/-- Projection `M.M →ₗ[k] modIdemSub M e` for an idempotent `e * e = e`. -/
def modIdemProj {R : Type 0} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (e : A.A) (he : e * e = e) :
    M.M →ₗ[R] modIdemSub M e :=
  letI := M.rmodule; letI := M.isScalarTower
  { toFun := fun x ↦ ⟨op e • x, by
      change op e • (op e • x) = op e • x
      rw [← mul_smul, ← MulOpposite.op_mul, he]⟩
    map_add' := fun x y ↦ Subtype.ext (smul_add (op e) x y)
    map_smul' := fun r x ↦ Subtype.ext (by
      change op e • (r • x) = r • (op e • x); rw [smul_comm]) }

/-- For degree-`0` idempotents `e₁, e₂`, `(M₁ e₁) ⊗ (M₂ e₂) ≃ₗ[k] (M₁ ⊠ M₂)(e₁ ⊗ e₂)`. -/
def modIdemSplitEquiv {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} k}
    (M₁ : DifferentialGradedModule.{0, 0, 0} A₁)
    (M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (e₁ : A₁.A) (e₂ : A₂.A) (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂)
    (hd₁ : e₁ ∈ A₁.grading 0) :
    modIdemSub M₁ e₁ ⊗[k] modIdemSub M₂ e₂ ≃ₗ[k]
      modIdemSub (dgExtModule M₁ M₂)
        (GradedTensorProduct.of k A₁.grading A₂.grading (e₁ ⊗ₜ[k] e₂)) := by
  let e12 := GradedTensorProduct.of k A₁.grading A₂.grading (e₁ ⊗ₜ[k] e₂)
  have hact_tmul : ∀ (x : M₁.M) (y : M₂.M),
      dgExtAct M₁ M₂ e12 (x ⊗ₜ[k] y) =
        (letI := M₁.rmodule; op e₁ • x) ⊗ₜ[k] (letI := M₂.rmodule; op e₂ • y) := by
    intro x y
    induction y using DirectSum.Decomposition.inductionOn M₂.grading with
    | zero => simp only [TensorProduct.tmul_zero, map_zero, smul_zero]
    | add y₁ y₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂, smul_add]
    | @homogeneous q y =>
      rw [dgExtAct_tmul M₁ M₂ (⟨e₁, hd₁⟩ : A₁.grading 0) e₂ x y, zero_mul,
        Int.negOnePow_zero, Units.val_one, one_zsmul]
  let fwd := TensorProduct.map (modIdemSub M₁ e₁).subtype (modIdemSub M₂ e₂).subtype
  refine
    { toFun := fun z ↦ ⟨fwd z, by
        induction z using TensorProduct.inductionOn with
        | add z₁ z₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
        | tmul x y =>
          change dgExtAct M₁ M₂ e12 (x.1 ⊗ₜ[k] y.1) = x.1 ⊗ₜ[k] y.1
          rw [hact_tmul, x.2, y.2]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add fwd _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul fwd _ _)
      invFun := fun z ↦ TensorProduct.map (modIdemProj M₁ e₁ he₁) (modIdemProj M₂ e₂ he₂) z.1
      left_inv := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | tmul x y =>
          change modIdemProj M₁ e₁ he₁ x.1 ⊗ₜ[k] modIdemProj M₂ e₂ he₂ y.1 = x ⊗ₜ[k] y
          congr 1 <;> apply Subtype.ext
          · exact x.2
          · exact y.2
      right_inv := fun z ↦ by
        apply Subtype.ext
        change fwd (TensorProduct.map (modIdemProj M₁ e₁ he₁) (modIdemProj M₂ e₂ he₂) z.1) = z.1
        have heq : ∀ u : M₁.M ⊗[k] M₂.M,
            fwd (TensorProduct.map (modIdemProj M₁ e₁ he₁) (modIdemProj M₂ e₂ he₂) u) =
              dgExtAct M₁ M₂ e12 u := fun u ↦ by
          induction u using TensorProduct.inductionOn with
          | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
          | tmul x y => exact (hact_tmul x y).symm
        exact (heq z.1).trans z.2 }

/-- `HomTotal B (B.vertexProj i) M ≃ₗ[k] M e_i`. -/
def homTotalVertexProjEquiv (B : FiniteDirectedDGA k) (i : Fin B.numVertices)
    (M : DifferentialGradedModule.{0, 0, 0} B.toDGA) :
    HomTotal B.toDGA (B.vertexProj i) M ≃ₗ[k] modIdemSub M (B.idem i) := by
  let fwd : HomTotal B.toDGA (B.vertexProj i) M →ₗ[k] modIdemSub M (B.idem i) :=
    DirectSum.toModule k ℤ _ fun n ↦
      (Submodule.inclusion inf_le_right).comp (vertexProjHomEquiv k B i M n).toLinearMap
  let bwd : modIdemSub M (B.idem i) →ₗ[k] HomTotal B.toDGA (B.vertexProj i) M :=
    (DirectSum.toModule k ℤ (HomTotal B.toDGA (B.vertexProj i) M) fun n ↦
      (DirectSum.lof k ℤ (fun r ↦ HomogeneousMap B.toDGA (B.vertexProj i) M r) n).comp
        ({ toFun := fun y : M.grading n ↦
            (vertexProjHomEquiv k B i M n).symm
              ⟨letI := M.rmodule; op (B.idem i) • y.1,
               by simpa using M.smul_mem n 0 y.1 (B.idem i) y.2 (B.idem_deg0 i),
               by
                letI := M.rmodule
                change op (B.idem i) • (op (B.idem i) • y.1) = op (B.idem i) • y.1
                rw [← mul_smul, ← MulOpposite.op_mul, B.idem_self i]⟩
           map_add' := fun _ _ ↦ by
            rw [← map_add]; congr 1; apply Subtype.ext; exact smul_add _ _ _
           map_smul' := fun r y ↦ by
            rw [← map_smul]; congr 1; apply Subtype.ext
            letI := M.rmodule; letI := M.isScalarTower
            change op (B.idem i) • (r • y.1) = r • (op (B.idem i) • y.1); rw [smul_comm] } :
          M.grading n →ₗ[k] HomogeneousMap B.toDGA (B.vertexProj i) M n)).comp
      ((DirectSum.decomposeLinearEquiv M.grading).toLinearMap.comp (modIdemSub M (B.idem i)).subtype)
  refine LinearEquiv.ofLinear fwd bwd ?_ ?_
  · apply LinearMap.ext; intro x
    apply Subtype.ext
    change (fwd (bwd x)).1 = x.1
    let bwd_ds : (⨁ n : ℤ, M.grading n) →ₗ[k] HomTotal B.toDGA (B.vertexProj i) M :=
      DirectSum.toModule k ℤ (HomTotal B.toDGA (B.vertexProj i) M) fun n ↦
        (DirectSum.lof k ℤ (fun r ↦ HomogeneousMap B.toDGA (B.vertexProj i) M r) n).comp
          ({ toFun := fun y : M.grading n ↦
              (vertexProjHomEquiv k B i M n).symm
                ⟨letI := M.rmodule; op (B.idem i) • y.1,
                 by simpa using M.smul_mem n 0 y.1 (B.idem i) y.2 (B.idem_deg0 i),
                 by
                  letI := M.rmodule
                  change op (B.idem i) • (op (B.idem i) • y.1) = op (B.idem i) • y.1
                  rw [← mul_smul, ← MulOpposite.op_mul, B.idem_self i]⟩
             map_add' := fun _ _ ↦ by
              rw [← map_add]; congr 1; apply Subtype.ext; exact smul_add _ _ _
             map_smul' := fun r y ↦ by
              rw [← map_smul]; congr 1; apply Subtype.ext
              letI := M.rmodule; letI := M.isScalarTower
              change op (B.idem i) • (r • y.1) = r • (op (B.idem i) • y.1); rw [smul_comm] } :
            M.grading n →ₗ[k] HomogeneousMap B.toDGA (B.vertexProj i) M n)
    have hcomp : ∀ u : M.M,
        (fwd (bwd_ds (DirectSum.decompose M.grading u))).1 =
          (letI := M.rmodule; op (B.idem i) • u) := by
      intro u
      letI := M.rmodule
      induction u using DirectSum.Decomposition.inductionOn M.grading with
      | zero =>
        rw [show DirectSum.decompose M.grading (0 : M.M) = 0 from
          map_zero (DirectSum.decomposeLinearEquiv M.grading), map_zero, map_zero, smul_zero]; rfl
      | add u₁ u₂ h₁ h₂ =>
        rw [show DirectSum.decompose M.grading (u₁ + u₂) =
          DirectSum.decompose M.grading u₁ + DirectSum.decompose M.grading u₂ from
          map_add (DirectSum.decomposeLinearEquiv M.grading) u₁ u₂, map_add, map_add, smul_add]
        exact congrArg₂ (· + ·) h₁ h₂
      | @homogeneous n u =>
        rw [show DirectSum.decompose M.grading u.1 = DirectSum.of (fun r ↦ M.grading r) n u from
          DirectSum.decompose_coe M.grading u, ← DirectSum.lof_eq_of k]
        simp only [bwd_ds, fwd, DirectSum.toModule_lof, LinearMap.comp_apply, LinearMap.coe_mk,
          AddHom.coe_mk, Submodule.coe_inclusion, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply]
    exact (hcomp x.1).trans x.2
  · apply DirectSum.linearMap_ext k; intro n; apply LinearMap.ext; intro f
    simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lof_eq_of]
    have hfval : fwd (DirectSum.of _ n f) =
        ⟨f.val ⟨B.idem i, B.idem_self i⟩, (vertexProjHomEquiv k B i M n f).2.2⟩ := by
      simp only [fwd, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.comp_apply]
      rfl
    have hfdeg : f.val ⟨B.idem i, B.idem_self i⟩ ∈ M.grading n :=
      (vertexProjHomEquiv k B i M n f).2.1
    change bwd (fwd (DirectSum.of _ n f)) = DirectSum.of _ n f
    rw [hfval]
    dsimp only [bwd, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
      DirectSum.decomposeLinearEquiv_apply]
    rw [DirectSum.decompose_of_mem M.grading hfdeg, ← DirectSum.lof_eq_of k,
      DirectSum.toModule_lof]
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.lof_eq_of]
    congr 1
    apply (vertexProjHomEquiv k B i M n).injective
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.ext (vertexProjHomEquiv k B i M n f).2.2

/-- `HomogeneousMap (B₁ ⊗ B₂) (vertexProj u ⊠ vertexProj v) N n ≃ₗ[k] N^n ∩ N(e_u ⊗ e_v)`. -/
def vertexProjPairHomEquiv (B₁ B₂ : FiniteDirectedDGA k)
    (u : Fin B₁.numVertices) (v : Fin B₂.numVertices)
    (N : DifferentialGradedModule.{0, 0, 0} (tensorProduct B₁.toDGA B₂.toDGA)) (n : ℤ) :
    HomogeneousMap (tensorProduct B₁.toDGA B₂.toDGA)
      (dgExtModule (B₁.vertexProj u) (B₂.vertexProj v)) N n ≃ₗ[k]
      ↥(N.grading n ⊓ modIdemSub N
        (GradedTensorProduct.of k B₁.toDGA.grading B₂.toDGA.grading
          (B₁.idem u ⊗ₜ[k] B₂.idem v))) := by
  let eu : (B₁.vertexProj u).M := ⟨B₁.idem u, B₁.idem_self u⟩
  letI : Module (MulOpposite (B₁.toDGA.grading ᵍ⊗[k] B₂.toDGA.grading)) N.M := N.rmodule
  letI : IsScalarTower k (MulOpposite (B₁.toDGA.grading ᵍ⊗[k] B₂.toDGA.grading)) N.M :=
    N.isScalarTower
  let ev : (B₂.vertexProj v).M := ⟨B₂.idem v, B₂.idem_self v⟩
  let euv := GradedTensorProduct.of k B₁.toDGA.grading B₂.toDGA.grading (B₁.idem u ⊗ₜ[k] B₂.idem v)
  letI : Module (MulOpposite (B₁.toDGA.grading ᵍ⊗[k] B₂.toDGA.grading)) N.M := N.rmodule
  letI : IsScalarTower k (MulOpposite (B₁.toDGA.grading ᵍ⊗[k] B₂.toDGA.grading)) N.M :=
    N.isScalarTower
  have heu0 : eu ∈ (B₁.vertexProj u).grading 0 := B₁.idem_deg0 u
  have hev0 : ev ∈ (B₂.vertexProj v).grading 0 := B₂.idem_deg0 v
  have hact : ∀ (a : (B₁.vertexProj u).M) (b : (B₂.vertexProj v).M),
      dgExtAct (B₁.vertexProj u) (B₂.vertexProj v)
          (GradedTensorProduct.of k B₁.toDGA.grading B₂.toDGA.grading (a.1 ⊗ₜ[k] b.1))
          (eu ⊗ₜ[k] ev) = a ⊗ₜ[k] b := by
    intro a b
    induction a using DirectSum.Decomposition.inductionOn (B₁.vertexProj u).grading with
    | zero =>
      change dgExtAct _ _ (GradedTensorProduct.of _ _ _ (0 ⊗ₜ[k] b.1)) _ = 0 ⊗ₜ[k] b
      simp only [TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply]
    | add a₁ a₂ h₁ h₂ =>
      change dgExtAct _ _ (GradedTensorProduct.of _ _ _ ((a₁.1 + a₂.1) ⊗ₜ[k] b.1)) _ =
        (a₁ + a₂) ⊗ₜ[k] b
      rw [TensorProduct.add_tmul, map_add, map_add, LinearMap.add_apply, h₁, h₂,
        TensorProduct.add_tmul]
    | @homogeneous r a =>
      have har : a.1.1 ∈ B₁.toDGA.grading r := a.2
      rw [dgExtAct_tmul (B₁.vertexProj u) (B₂.vertexProj v) ⟨a.1.1, har⟩ b.1 eu ⟨ev, hev0⟩,
        mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul]
      congr 1
      · exact Subtype.ext a.1.2
      · exact Subtype.ext b.2
  have hmul : ∀ (a₁ : B₁.toDGA.A) {s : ℤ} (b₁ : B₂.toDGA.grading s) {r : ℤ}
      (a₂ : B₁.toDGA.grading r) (b₂ : B₂.toDGA.A),
      GradedTensorProduct.of k B₁.toDGA.grading B₂.toDGA.grading (a₁ ⊗ₜ[k] b₁.1) *
        GradedTensorProduct.of k B₁.toDGA.grading B₂.toDGA.grading (a₂.1 ⊗ₜ[k] b₂) =
        ((s * r).negOnePow : ℤ) • GradedTensorProduct.of k B₁.toDGA.grading B₂.toDGA.grading
          ((a₁ * a₂.1) ⊗ₜ[k] (b₁.1 * b₂)) := by
    intro a₁ s b₁ r a₂ b₂
    have h := GradedTensorProduct.tmul_coe_mul_coe_tmul B₁.toDGA.grading B₂.toDGA.grading
      a₁ (⟨b₁.1, b₁.2⟩ : B₂.toDGA.grading s) (⟨a₂.1, a₂.2⟩ : B₁.toDGA.grading r) b₂
    exact h.trans (by simp [GradedTensorProduct.tmul, Units.smul_def, Int.negOnePow_def])
  refine
    { toFun := fun f ↦
        ⟨f.val (eu ⊗ₜ[k] ev),
         by
          have hm : (eu ⊗ₜ[k] ev : (dgExtModule (B₁.vertexProj u) (B₂.vertexProj v)).M) ∈
              (dgExtModule (B₁.vertexProj u) (B₂.vertexProj v)).grading 0 :=
            dgExtTmul_mem (B₁.vertexProj u) (B₂.vertexProj v) heu0 hev0
          have h := f.2.1 0 (eu ⊗ₜ[k] ev) hm
          rwa [zero_add] at h,
         by
          letI := N.rmodule
          change op euv • f.val (eu ⊗ₜ[k] ev) = f.val (eu ⊗ₜ[k] ev)
          rw [← f.2.2 euv (eu ⊗ₜ[k] ev)]
          exact congrArg f.val (hact eu ev)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun x ↦
        let liftMap : (B₁.vertexProj u).M ⊗[k] (B₂.vertexProj v).M →ₗ[k] N.M :=
          TensorProduct.lift
            { toFun := fun a ↦
                { toFun := fun b ↦ op (GradedTensorProduct.of k B₁.toDGA.grading B₂.toDGA.grading
                    (a.1 ⊗ₜ[k] b.1)) • x.1
                  map_add' := fun b₁ b₂ ↦ by
                    change op (GradedTensorProduct.of k B₁.toDGA.grading B₂.toDGA.grading
                      (a.1 ⊗ₜ[k] (b₁.1 + b₂.1))) • x.1 = _
                    rw [TensorProduct.tmul_add, map_add, MulOpposite.op_add, add_smul]
                  map_smul' := fun r b ↦ by
                    change op (GradedTensorProduct.of k B₁.toDGA.grading B₂.toDGA.grading
                      (a.1 ⊗ₜ[k] (r • b.1))) • x.1 = _
                    rw [TensorProduct.tmul_smul, map_smul, MulOpposite.op_smul, smul_assoc,
                      RingHom.id_apply] }
              map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ by
                change op (GradedTensorProduct.of k B₁.toDGA.grading B₂.toDGA.grading
                  ((a₁.1 + a₂.1) ⊗ₜ[k] b.1)) • x.1 = _
                rw [TensorProduct.add_tmul, map_add, MulOpposite.op_add, add_smul]
                rfl
              map_smul' := fun r a ↦ LinearMap.ext fun b ↦ by
                change op (GradedTensorProduct.of k B₁.toDGA.grading B₂.toDGA.grading
                  ((r • a.1) ⊗ₜ[k] b.1)) • x.1 = _
                rw [← TensorProduct.smul_tmul', map_smul, MulOpposite.op_smul, smul_assoc]
                rfl }
        ⟨liftMap,
         fun m z hz ↦ by
          refine Submodule.span_induction
            (p := fun w _ ↦ liftMap w ∈ N.grading (m + n))
            ?_ (by rw [map_zero]; exact zero_mem _)
            (fun w₁ w₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
            (fun r w _ hw ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hw) hz
          rintro _ ⟨r, s, a, b, ha, hb, rfl, rfl⟩
          rw [show liftMap (a ⊗ₜ[k] b) = op (GradedTensorProduct.of k B₁.toDGA.grading B₂.toDGA.grading
              (a.1 ⊗ₜ[k] b.1)) • x.1 from TensorProduct.lift.tmul _ _]
          have hab : GradedTensorProduct.of k B₁.toDGA.grading B₂.toDGA.grading (a.1 ⊗ₜ[k] b.1) ∈
              (tensorProduct B₁.toDGA B₂.toDGA).grading (r + s) :=
            DifferentialGradedAlgebra.tmul_mem_grading B₁.toDGA B₂.toDGA r s a.1 b.1 ha hb
          have h := N.smul_mem n (r + s) x.1 _ x.2.1 hab
          rwa [add_comm] at h,
         fun c z ↦ by
          induction z using TensorProduct.inductionOn with
          | add z₁ z₂ h₁ h₂ =>
            change liftMap (dgExtAct _ _ c (z₁ + z₂)) = op c • liftMap (z₁ + z₂)
            rw [map_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) h₁ h₂
          | tmul a b =>
            induction c using dgaTensor_induction B₁.toDGA B₂.toDGA with
            | hzero =>
              change liftMap (dgExtAct _ _ 0 (a ⊗ₜ[k] b)) = op 0 • liftMap (a ⊗ₜ[k] b)
              rw [map_zero, LinearMap.zero_apply, map_zero, MulOpposite.op_zero, zero_smul]
            | hadd c₁ c₂ h₁ h₂ =>
              change liftMap (dgExtAct _ _ (c₁ + c₂) (a ⊗ₜ[k] b)) =
                op (c₁ + c₂) • liftMap (a ⊗ₜ[k] b)
              rw [map_add, LinearMap.add_apply, map_add, MulOpposite.op_add, add_smul]
              exact congrArg₂ (· + ·) h₁ h₂
            | htmul r s c₁ c₂ =>
              induction b using DirectSum.Decomposition.inductionOn (B₂.vertexProj v).grading with
              | zero =>
                change liftMap (dgExtAct _ _ _ (a ⊗ₜ[k] 0)) = op _ • liftMap (a ⊗ₜ[k] 0)
                simp only [TensorProduct.tmul_zero, map_zero, smul_zero]
              | add b₁ b₂ h₁ h₂ =>
                change liftMap (dgExtAct _ _ _ (a ⊗ₜ[k] (b₁ + b₂))) =
                  op _ • liftMap (a ⊗ₜ[k] (b₁ + b₂))
                simp only [TensorProduct.tmul_add, map_add, smul_add]
                exact congrArg₂ (· + ·) h₁ h₂
              | @homogeneous q b =>
                change liftMap (dgExtAct (B₁.vertexProj u) (B₂.vertexProj v)
                    (GradedTensorProduct.of k B₁.toDGA.grading B₂.toDGA.grading (c₁.1 ⊗ₜ[k] c₂.1))
                    (a ⊗ₜ[k] b.1)) =
                  op _ • liftMap (a ⊗ₜ[k] b.1)
                have hdge : dgExtAct (B₁.vertexProj u) (B₂.vertexProj v)
                    (GradedTensorProduct.of k B₁.toDGA.grading B₂.toDGA.grading (c₁.1 ⊗ₜ[k] c₂.1))
                    (a ⊗ₜ[k] b.1) = (((r * q).negOnePow : ℤ) : k) •
                      ((letI := (B₁.vertexProj u).rmodule; op c₁.1 • a) ⊗ₜ[k]
                        (letI := (B₂.vertexProj v).rmodule; op c₂.1 • b.1)) := by
                  rw [Int.cast_smul_eq_zsmul]
                  exact dgExtAct_tmul (B₁.vertexProj u) (B₂.vertexProj v) c₁ c₂.1 a b
                rw [hdge, map_smul]
                change (((r * q).negOnePow : ℤ) : k) • op (GradedTensorProduct.of k B₁.toDGA.grading
                    B₂.toDGA.grading ((a.1 * c₁.1) ⊗ₜ[k] (b.1.1 * c₂.1))) • x.1 =
                  op (GradedTensorProduct.of k B₁.toDGA.grading B₂.toDGA.grading (c₁.1 ⊗ₜ[k] c₂.1)) •
                    (op (GradedTensorProduct.of k B₁.toDGA.grading B₂.toDGA.grading (a.1 ⊗ₜ[k] b.1.1)) • x.1)
                rw [← mul_smul, ← MulOpposite.op_mul, hmul a.1 ⟨b.1.1, b.2⟩ c₁ c₂.1, mul_comm q r,
                  ← Int.cast_smul_eq_zsmul k, MulOpposite.op_smul, smul_assoc]⟩
      left_inv := fun f ↦ Subtype.ext (TensorProduct.ext' fun a b ↦ by
        let := N.rmodule
        change op (GradedTensorProduct.of k B₁.toDGA.grading B₂.toDGA.grading (a.1 ⊗ₜ[k] b.1)) •
          f.val (eu ⊗ₜ[k] ev) = f.val (a ⊗ₜ[k] b)
        rw [← f.2.2 _ (eu ⊗ₜ[k] ev)]
        exact congrArg f.val (hact a b))
      right_inv := fun x ↦ by
        apply Subtype.ext
        change op euv • x.1 = x.1
        exact x.2.2 }

/-- `HomTotal (B₁ ⊗ B₂) (vertexProj u ⊠ vertexProj v) N ≃ₗ[k] N (e_u ⊗ e_v)`. -/
def homTotalVertexProjPairEquiv (B₁ B₂ : FiniteDirectedDGA k)
    (u : Fin B₁.numVertices) (v : Fin B₂.numVertices)
    (N : DifferentialGradedModule.{0, 0, 0} (tensorProduct B₁.toDGA B₂.toDGA)) :
    HomTotal (tensorProduct B₁.toDGA B₂.toDGA)
      (dgExtModule (B₁.vertexProj u) (B₂.vertexProj v)) N ≃ₗ[k]
      modIdemSub N (GradedTensorProduct.of k B₁.toDGA.grading B₂.toDGA.grading
        (B₁.idem u ⊗ₜ[k] B₂.idem v)) := by
  let euv := GradedTensorProduct.of k B₁.toDGA.grading B₂.toDGA.grading (B₁.idem u ⊗ₜ[k] B₂.idem v)
  letI : Module (MulOpposite (B₁.toDGA.grading ᵍ⊗[k] B₂.toDGA.grading)) N.M := N.rmodule
  letI : IsScalarTower k (MulOpposite (B₁.toDGA.grading ᵍ⊗[k] B₂.toDGA.grading)) N.M :=
    N.isScalarTower
  have heuv_deg : euv ∈ (tensorProduct B₁.toDGA B₂.toDGA).grading 0 :=
    DifferentialGradedAlgebra.tmul_mem_grading B₁.toDGA B₂.toDGA 0 0 _ _
      (B₁.idem_deg0 u) (B₂.idem_deg0 v)
  have heuv_sq : euv * euv = euv := by
    have h := GradedTensorProduct.tmul_coe_mul_coe_tmul B₁.toDGA.grading B₂.toDGA.grading
      (B₁.idem u) ⟨B₂.idem v, B₂.idem_deg0 v⟩ ⟨B₁.idem u, B₁.idem_deg0 u⟩ (B₂.idem v)
    simpa [GradedTensorProduct.tmul, B₁.idem_self u, B₂.idem_self v, euv] using h
  let fwd : HomTotal _ (dgExtModule (B₁.vertexProj u) (B₂.vertexProj v)) N →ₗ[k]
      modIdemSub N euv :=
    DirectSum.toModule k ℤ _ fun n ↦
      (Submodule.inclusion inf_le_right).comp (vertexProjPairHomEquiv k B₁ B₂ u v N n).toLinearMap
  let bwd : modIdemSub N euv →ₗ[k]
      HomTotal _ (dgExtModule (B₁.vertexProj u) (B₂.vertexProj v)) N :=
    (DirectSum.toModule k ℤ (HomTotal (tensorProduct B₁.toDGA B₂.toDGA)
        (dgExtModule (B₁.vertexProj u) (B₂.vertexProj v)) N) fun n ↦
      (DirectSum.lof k ℤ (fun r ↦ HomogeneousMap (tensorProduct B₁.toDGA B₂.toDGA)
        (dgExtModule (B₁.vertexProj u) (B₂.vertexProj v)) N r) n).comp
        ({ toFun := fun y : N.grading n ↦
            (vertexProjPairHomEquiv k B₁ B₂ u v N n).symm
              ⟨letI := N.rmodule; op euv • y.1,
               by simpa using N.smul_mem n 0 y.1 euv y.2 heuv_deg,
               by
                letI := N.rmodule
                change op euv • (op euv • y.1) = op euv • y.1
                rw [← mul_smul, ← MulOpposite.op_mul, heuv_sq]⟩
           map_add' := fun _ _ ↦ by rw [← map_add]; congr 1; apply Subtype.ext; exact smul_add _ _ _
           map_smul' := fun r y ↦ by
            rw [← map_smul]; congr 1; apply Subtype.ext
            letI := N.rmodule; letI := N.isScalarTower
            change op euv • (r • y.1) = r • (op euv • y.1); rw [smul_comm] } :
          N.grading n →ₗ[k] HomogeneousMap (tensorProduct B₁.toDGA B₂.toDGA)
            (dgExtModule (B₁.vertexProj u) (B₂.vertexProj v)) N n)).comp
      ((DirectSum.decomposeLinearEquiv N.grading).toLinearMap.comp (modIdemSub N euv).subtype)
  refine LinearEquiv.ofLinear fwd bwd ?_ ?_
  · apply LinearMap.ext; intro x; apply Subtype.ext
    have hcomp : ∀ w : N.M,
        (fwd ((DirectSum.toModule k ℤ (HomTotal (tensorProduct B₁.toDGA B₂.toDGA)
            (dgExtModule (B₁.vertexProj u) (B₂.vertexProj v)) N) fun n ↦
          (DirectSum.lof k ℤ (fun r ↦ HomogeneousMap (tensorProduct B₁.toDGA B₂.toDGA)
            (dgExtModule (B₁.vertexProj u) (B₂.vertexProj v)) N r) n).comp
            ({ toFun := fun y : N.grading n ↦
                (vertexProjPairHomEquiv k B₁ B₂ u v N n).symm
                  ⟨op euv • y.1,
                   by simpa using N.smul_mem n 0 y.1 euv y.2 heuv_deg,
                   by
                    change op euv • (op euv • y.1) = op euv • y.1
                    rw [← mul_smul, ← MulOpposite.op_mul, heuv_sq]⟩
               map_add' := fun _ _ ↦ by rw [← map_add]; congr 1; apply Subtype.ext; exact smul_add _ _ _
               map_smul' := fun r y ↦ by
                rw [← map_smul]; congr 1; apply Subtype.ext
                change op euv • (r • y.1) = r • (op euv • y.1); rw [smul_comm] } :
              N.grading n →ₗ[k] HomogeneousMap (tensorProduct B₁.toDGA B₂.toDGA)
                (dgExtModule (B₁.vertexProj u) (B₂.vertexProj v)) N n))
          (DirectSum.decompose N.grading w))).1 = op euv • w := by
      intro w
      induction w using DirectSum.Decomposition.inductionOn N.grading with
      | zero =>
        rw [show DirectSum.decompose N.grading (0 : N.M) = 0 from
          map_zero (DirectSum.decomposeLinearEquiv N.grading), map_zero, map_zero, smul_zero]; rfl
      | add w₁ w₂ h₁ h₂ =>
        rw [show DirectSum.decompose N.grading (w₁ + w₂) =
          DirectSum.decompose N.grading w₁ + DirectSum.decompose N.grading w₂ from
          map_add (DirectSum.decomposeLinearEquiv N.grading) w₁ w₂, map_add, map_add, smul_add]
        exact congrArg₂ (· + ·) h₁ h₂
      | @homogeneous n w =>
        rw [show DirectSum.decompose N.grading w.1 = DirectSum.of (fun r ↦ N.grading r) n w from
          DirectSum.decompose_coe N.grading w, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
        simp only [fwd, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          DirectSum.toModule_lof, Submodule.coe_inclusion, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply]
    exact (hcomp x.1).trans x.2
  · apply DirectSum.linearMap_ext k; intro n; apply LinearMap.ext; intro f
    simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lof_eq_of]
    have hfdeg := (vertexProjPairHomEquiv k B₁ B₂ u v N n f).2.1
    change bwd (fwd (DirectSum.of _ n f)) = DirectSum.of _ n f
    have hfval : fwd (DirectSum.of _ n f) =
        ⟨(vertexProjPairHomEquiv k B₁ B₂ u v N n f).1,
         (vertexProjPairHomEquiv k B₁ B₂ u v N n f).2.2⟩ := by
      simp only [fwd, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.comp_apply]; rfl
    rw [hfval]
    dsimp only [bwd, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
      DirectSum.decomposeLinearEquiv_apply]
    rw [DirectSum.decompose_of_mem N.grading hfdeg, ← DirectSum.lof_eq_of k,
      DirectSum.toModule_lof]
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.lof_eq_of]
    congr 1; apply (vertexProjPairHomEquiv k B₁ B₂ u v N n).injective
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.ext (vertexProjPairHomEquiv k B₁ B₂ u v N n f).2.2

lemma extHomMap_bijective_vertexProj (B₁ B₂ : FiniteDirectedDGA k)
    (u : Fin B₁.numVertices) (v : Fin B₂.numVertices)
    (M₁ : DifferentialGradedModule.{0, 0, 0} B₁.toDGA)
    (M₂ : DifferentialGradedModule.{0, 0, 0} B₂.toDGA) :
    Function.Bijective (extHomMap k (B₁.vertexProj u) M₁ (B₂.vertexProj v) M₂) := by
  let eL := TensorProduct.congr
    (homTotalVertexProjEquiv k B₁ u M₁) (homTotalVertexProjEquiv k B₂ v M₂)
  let eM := modIdemSplitEquiv k M₁ M₂ (B₁.idem u) (B₂.idem v)
    (B₁.idem_self u) (B₂.idem_self v) (B₁.idem_deg0 u)
  let eR := homTotalVertexProjPairEquiv k B₁ B₂ u v (dgExtModule M₁ M₂)
  have hcomm : eR.toLinearMap.comp (extHomMap k (B₁.vertexProj u) M₁ (B₂.vertexProj v) M₂) =
      eM.toLinearMap.comp eL.toLinearMap := by
    apply TensorProduct.ext'; intro a b
    induction a using DirectSum.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add a₁ a₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    | of p f =>
      induction b using DirectSum.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add b₁ b₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
      | of q g =>
        apply Subtype.ext
        simp only [LinearMap.comp_apply, extHomMap_of_tmul_of, LinearEquiv.coe_toLinearMap]
        dsimp only [eR, eM, eL, homTotalVertexProjPairEquiv, homTotalVertexProjEquiv,
          modIdemSplitEquiv, TensorProduct.congr_tmul, LinearEquiv.ofLinear_apply]
        rw [← DirectSum.lof_eq_of k, ← DirectSum.lof_eq_of k, ← DirectSum.lof_eq_of k,
          DirectSum.toModule_lof, DirectSum.toModule_lof, DirectSum.toModule_lof]
        dsimp only [LinearMap.comp_apply, Submodule.coe_inclusion, LinearEquiv.coe_toLinearMap,
          vertexProjPairHomEquiv, vertexProjHomEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, TensorProduct.map_tmul, Submodule.coe_subtype]
        change f.val (koszulPower (B₁.vertexProj u) q ⟨B₁.idem u, B₁.idem_self u⟩) ⊗ₜ[k]
            g.val ⟨B₂.idem v, B₂.idem_self v⟩ =
          f.val ⟨B₁.idem u, B₁.idem_self u⟩ ⊗ₜ[k] g.val ⟨B₂.idem v, B₂.idem_self v⟩
        have hku : koszulPower (B₁.vertexProj u) q ⟨B₁.idem u, B₁.idem_self u⟩ =
            ⟨B₁.idem u, B₁.idem_self u⟩ := by
          have h := koszulPower_apply_coe (B₁.vertexProj u) q 0
            ⟨⟨B₁.idem u, B₁.idem_self u⟩, B₁.idem_deg0 u⟩
          rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
          exact h
        rw [hku]
  have hcomp_bij : Function.Bijective (eM.toLinearMap.comp eL.toLinearMap) :=
    eM.bijective.comp eL.bijective
  rw [← hcomm] at hcomp_bij
  exact ⟨fun x y hxy ↦ hcomp_bij.1 (by simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]; exact congrArg eR hxy),
    fun y ↦ by obtain ⟨x, hx⟩ := hcomp_bij.2 (eR y); exact ⟨x, eR.injective hx⟩⟩

/-- Swap map `HomTotal (A₁ ⊗ A₂) (P₁ ⊠ P₂) (M₁ ⊠ M₂) →ₗ[k] HomTotal (A₂ ⊗ A₁) (P₂ ⊠ P₁) (M₂ ⊠ M₁)`. -/
def homTotalSwap {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} k}
    (P₁ M₁ : DifferentialGradedModule.{0, 0, 0} A₁)
    (P₂ M₂ : DifferentialGradedModule.{0, 0, 0} A₂) :
    HomTotal (tensorProduct A₁ A₂) (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) →ₗ[k]
      HomTotal (tensorProduct A₂ A₁) (dgExtModule P₂ P₁) (dgExtModule M₂ M₁) :=
  let sP := dgExtModule_swap_iso P₂ P₁
  let sM := dgExtModule_swap_iso M₂ M₁
  DirectSum.toModule k ℤ _ fun n ↦
    (DirectSum.lof k ℤ (fun r ↦ HomogeneousMap (tensorProduct A₂ A₁)
      (dgExtModule P₂ P₁) (dgExtModule M₂ M₁) r) n).comp
      ({ toFun := fun φ ↦
          ⟨sM.inv.toFun.comp (φ.val.comp sP.hom.toFun),
           fun m x hx ↦ sM.inv.map_grading (m + n) _ (φ.2.1 m _ (sP.hom.map_grading m x hx)),
           fun c x ↦ by
            change sM.inv.toFun (φ.val (sP.hom.toFun _)) = _
            have h1 := sP.hom.map_smul x c
            have h2 := φ.2.2 ((tensorSwap A₂ A₁).toAlgebraHom c) (sP.hom.toFun x)
            have h3 := sM.inv.map_smul (φ.val (sP.hom.toFun x)) c
            exact (congrArg (fun u ↦ sM.inv.toFun (φ.val u)) h1).trans
              ((congrArg sM.inv.toFun h2).trans h3)⟩
         map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun x ↦ by
          change sM.inv.toFun (_ + _) = _; exact map_add sM.inv.toFun _ _)
         map_smul' := fun r _ ↦ Subtype.ext (LinearMap.ext fun x ↦ by
          change sM.inv.toFun (r • _) = r • _; exact map_smul sM.inv.toFun r _) } :
        HomogeneousMap (tensorProduct A₁ A₂) (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) n →ₗ[k]
          HomogeneousMap (tensorProduct A₂ A₁) (dgExtModule P₂ P₁) (dgExtModule M₂ M₁) n)

lemma homTotalSwap_comp_self {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} k}
    (P₁ M₁ : DifferentialGradedModule.{0, 0, 0} A₁)
    (P₂ M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (z : HomTotal (tensorProduct A₁ A₂) (dgExtModule P₁ P₂) (dgExtModule M₁ M₂)) :
    homTotalSwap k P₂ M₂ P₁ M₁ (homTotalSwap k P₁ M₁ P₂ M₂ z) = z := by
  have hsw_inv : ∀ {B₁ B₂ : DifferentialGradedAlgebra.{0, 0} k}
      (X : DifferentialGradedModule.{0, 0, 0} B₁)
      (Y : DifferentialGradedModule.{0, 0, 0} B₂) (w : X.M ⊗[k] Y.M),
      (dgExtModule_swap_iso Y X).inv.toFun w = (dgExtModule_swap_iso X Y).hom.toFun w := by
    intro B₁ B₂ X Y w
    have hcomp : (dgExtModule_swap_iso Y X).hom.toFun ((dgExtModule_swap_iso X Y).hom.toFun w) = w := by
      let f₁ : X.M ⊗[k] Y.M →ₗ[k] Y.M ⊗[k] X.M := (dgExtModule_swap_iso X Y).hom.toFun
      let f₂ : Y.M ⊗[k] X.M →ₗ[k] X.M ⊗[k] Y.M := (dgExtModule_swap_iso Y X).hom.toFun
      change f₂ (f₁ w) = w
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul x y =>
        induction x using DirectSum.Decomposition.inductionOn X.grading with
        | zero => simp only [TensorProduct.zero_tmul, map_zero]
        | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
        | @homogeneous p x =>
          induction y using DirectSum.Decomposition.inductionOn Y.grading with
          | zero => simp only [TensorProduct.tmul_zero, map_zero]
          | add y₁ y₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
          | @homogeneous q y =>
            rw [show f₁ (x.1 ⊗ₜ[k] y.1) = _ from swap_hom_tmul X Y x y, map_zsmul,
              show f₂ (y.1 ⊗ₜ[k] x.1) = _ from swap_hom_tmul Y X y x, smul_smul,
              ← Units.val_mul, ← Int.negOnePow_add,
              show p * q + q * p = 2 * (p * q) by ring,
              Int.negOnePow_even _ ⟨p * q, by ring⟩, Units.val_one, one_zsmul]
    have h := congrArg (dgExtModule_swap_iso Y X).inv.toFun hcomp.symm
    exact h.trans (dgIso_hom_inv_apply k (dgExtModule_swap_iso Y X) _)
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | of n φ =>
    dsimp only [homTotalSwap]
    rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
    dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [DirectSum.toModule_lof]
    dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [DirectSum.lof_eq_of]
    refine congrArg (DirectSum.of (fun i ↦ HomogeneousMap (tensorProduct A₁ A₂)
      (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) i) n) ?_
    apply Subtype.ext; apply LinearMap.ext; intro w
    change (dgExtModule_swap_iso M₁ M₂).inv.toFun
        ((dgExtModule_swap_iso M₂ M₁).inv.toFun
          (φ.val ((dgExtModule_swap_iso P₂ P₁).hom.toFun
            ((dgExtModule_swap_iso P₁ P₂).hom.toFun w)))) = φ.val w
    rw [← hsw_inv P₁ P₂ w, dgIso_inv_hom_apply k (dgExtModule_swap_iso P₂ P₁) w]
    exact (hsw_inv M₂ M₁ ((dgExtModule_swap_iso M₂ M₁).inv.toFun (φ.val w))).trans
      (dgIso_inv_hom_apply k (dgExtModule_swap_iso M₂ M₁) (φ.val w))

lemma extHomMap_bijective_swap {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} k}
    (P₁ M₁ : DifferentialGradedModule.{0, 0, 0} A₁)
    (P₂ M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (h : Function.Bijective (extHomMap k P₁ M₁ P₂ M₂)) :
    Function.Bijective (extHomMap k P₂ M₂ P₁ M₁) := by
  let eL := dgExtModule_swap_iso (homTotalMod k P₂ M₂) (homTotalMod k P₁ M₁)
  let eR := homTotalSwap k P₁ M₁ P₂ M₂
  let eL_lin : HomTotal A₂ P₂ M₂ ⊗[k] HomTotal A₁ P₁ M₁ →ₗ[k]
      HomTotal A₁ P₁ M₁ ⊗[k] HomTotal A₂ P₂ M₂ := eL.hom.toFun
  have hcomm : ∀ z : HomTotal A₂ P₂ M₂ ⊗[k] HomTotal A₁ P₁ M₁,
      eR (extHomMap k P₁ M₁ P₂ M₂ (eL_lin z)) = extHomMap k P₂ M₂ P₁ M₁ z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul v u =>
      induction v using DirectSum.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add v₁ v₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
      | of q g =>
        induction u using DirectSum.induction_on with
        | zero => simp only [TensorProduct.tmul_zero, map_zero]
        | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
        | of p f =>
          have hL : eL_lin (DirectSum.of _ q g ⊗ₜ[k] DirectSum.of _ p f) =
              (((q * p).negOnePow : ℤ) : k) • (DirectSum.of _ p f ⊗ₜ[k] DirectSum.of _ q g) := by
            have h := swap_hom_tmul (homTotalMod k P₂ M₂) (homTotalMod k P₁ M₁)
              ⟨DirectSum.of _ q g, ⟨g, rfl⟩⟩ ⟨DirectSum.of _ p f, ⟨f, rfl⟩⟩
            exact h.trans (by
              rw [← zsmul_tmul' k, directSum_zsmul_of k, ← TensorProduct.smul_tmul'])
          rw [hL, map_smul, extHomMap_of_tmul_of, map_smul, extHomMap_of_tmul_of]
          have heR_of : eR (DirectSum.of (fun r ↦ HomogeneousMap (tensorProduct A₁ A₂)
              (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) r) (p + q) (extHomPair k f g)) =
              DirectSum.of _ (p + q)
                ⟨(dgExtModule_swap_iso M₂ M₁).inv.toFun.comp
                  ((extHomPair k f g).val.comp (dgExtModule_swap_iso P₂ P₁).hom.toFun),
                 fun m x hx ↦ (dgExtModule_swap_iso M₂ M₁).inv.map_grading (m + (p + q)) _
                  ((extHomPair k f g).2.1 m _ ((dgExtModule_swap_iso P₂ P₁).hom.map_grading m x hx)),
                 fun c x ↦ by
                  have h1 := (dgExtModule_swap_iso P₂ P₁).hom.map_smul x c
                  have h2 := (extHomPair k f g).2.2 ((tensorSwap A₂ A₁).toAlgebraHom c)
                    ((dgExtModule_swap_iso P₂ P₁).hom.toFun x)
                  have h3 := (dgExtModule_swap_iso M₂ M₁).inv.map_smul
                    ((extHomPair k f g).val ((dgExtModule_swap_iso P₂ P₁).hom.toFun x)) c
                  exact (congrArg (fun u ↦ (dgExtModule_swap_iso M₂ M₁).inv.toFun
                    ((extHomPair k f g).val u)) h1).trans
                    ((congrArg (dgExtModule_swap_iso M₂ M₁).inv.toFun h2).trans h3)⟩ := by
            dsimp only [eR, homTotalSwap]
            rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.comp_apply]; rfl
          rw [heR_of, ← directSum_zsmul_of k (fun r ↦ HomogeneousMap (tensorProduct A₂ A₁)
            (dgExtModule P₂ P₁) (dgExtModule M₂ M₁) r) _ (p + q), ← map_zsmul]
          refine of_homog_congr k (by omega) _ _ (TensorProduct.ext' fun y x ↦ ?_)
          induction y using DirectSum.Decomposition.inductionOn P₂.grading with
          | zero => rw [TensorProduct.zero_tmul]; exact (map_zero _).trans (map_zero _).symm
          | add y₁ y₂ h₁ h₂ =>
            rw [TensorProduct.add_tmul]
            exact (map_add _ _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans (map_add _ _ _).symm)
          | @homogeneous b y =>
            induction x using DirectSum.Decomposition.inductionOn P₁.grading with
            | zero => rw [TensorProduct.tmul_zero]; exact (map_zero _).trans (map_zero _).symm
            | add x₁ x₂ h₁ h₂ =>
              rw [TensorProduct.tmul_add]
              exact (map_add _ _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans (map_add _ _ _).symm)
            | @homogeneous a x =>
              apply (show Function.Injective (dgExtModule_swap_iso M₂ M₁).hom.toFun from fun u v huv ↦ by
                have := congrArg (dgExtModule_swap_iso M₂ M₁).inv.toFun huv
                have hi1 : (dgExtModule_swap_iso M₂ M₁).inv.toFun
                    ((dgExtModule_swap_iso M₂ M₁).hom.toFun u) = u :=
                  congrArg (fun f ↦ DifferentialGradedModule.Hom.toFun f u)
                    (dgExtModule_swap_iso M₂ M₁).hom_inv_id
                have hi2 : (dgExtModule_swap_iso M₂ M₁).inv.toFun
                    ((dgExtModule_swap_iso M₂ M₁).hom.toFun v) = v :=
                  congrArg (fun f ↦ DifferentialGradedModule.Hom.toFun f v)
                    (dgExtModule_swap_iso M₂ M₁).hom_inv_id
                exact hi1.symm.trans (this.trans hi2))
              change (dgExtModule_swap_iso M₂ M₁).hom.toFun
                  (((q * p).negOnePow : ℤ) • (dgExtModule_swap_iso M₂ M₁).inv.toFun
                    ((extHomPair k f g).val ((dgExtModule_swap_iso P₂ P₁).hom.toFun (y.1 ⊗ₜ[k] x.1)))) =
                (dgExtModule_swap_iso M₂ M₁).hom.toFun ((extHomPair k g f).val (y.1 ⊗ₜ[k] x.1))
              have hMi : ∀ w, (dgExtModule_swap_iso M₂ M₁).hom.toFun
                  ((dgExtModule_swap_iso M₂ M₁).inv.toFun w) = w := fun w ↦
                congrArg (fun f ↦ DifferentialGradedModule.Hom.toFun f w)
                  (dgExtModule_swap_iso M₂ M₁).inv_hom_id
              rw [map_zsmul, hMi, swap_hom_tmul P₂ P₁ y x]
              rw [show (extHomPair k f g).val (((b * a).negOnePow : ℤ) • (x.1 ⊗ₜ[k] y.1)) =
                  ((b * a).negOnePow : ℤ) • (extHomPair k f g).val (x.1 ⊗ₜ[k] y.1) from
                map_zsmul (extHomPair k f g).val _ _]
              change ((q * p).negOnePow : ℤ) • ((b * a).negOnePow : ℤ) •
                  (f.val (koszulPower P₁ q x.1) ⊗ₜ[k] g.val y.1) =
                (dgExtModule_swap_iso M₂ M₁).hom.toFun
                  (g.val (koszulPower P₂ p y.1) ⊗ₜ[k] f.val x.1)
              rw [koszulPower_apply_coe P₁ q a x, map_zsmul,
                koszulPower_apply_coe P₂ p b y, map_zsmul,
                ← Int.cast_smul_eq_zsmul k, ← TensorProduct.smul_tmul', Int.cast_smul_eq_zsmul k,
                ← Int.cast_smul_eq_zsmul k, ← TensorProduct.smul_tmul', Int.cast_smul_eq_zsmul k,
                show (dgExtModule_swap_iso M₂ M₁).hom.toFun
                    (((p * b).negOnePow : ℤ) • (g.val y.1 ⊗ₜ[k] f.val x.1)) =
                    ((p * b).negOnePow : ℤ) • (dgExtModule_swap_iso M₂ M₁).hom.toFun
                      (g.val y.1 ⊗ₜ[k] f.val x.1) from
                  map_zsmul (dgExtModule_swap_iso M₂ M₁).hom.toFun _ _]
              have hfg_swap : (dgExtModule_swap_iso M₂ M₁).hom.toFun (g.val y.1 ⊗ₜ[k] f.val x.1) =
                  (((b + q) * (a + p)).negOnePow : ℤ) • (f.val x.1 ⊗ₜ[k] g.val y.1) :=
                swap_hom_tmul M₂ M₁ ⟨g.val y.1, g.2.1 b y.1 y.2⟩ ⟨f.val x.1, f.2.1 a x.1 x.2⟩
              change (((q * p).negOnePow : ℤ) • ((b * a).negOnePow : ℤ) •
                  ((q * a).negOnePow : ℤ) • (f.val x.1 ⊗ₜ[k] g.val y.1)) =
                ((p * b).negOnePow : ℤ) • (dgExtModule_swap_iso M₂ M₁).hom.toFun (g.val y.1 ⊗ₜ[k] f.val x.1)
              rw [hfg_swap]
              change (((q * p).negOnePow : ℤ) • ((b * a).negOnePow : ℤ) •
                  ((q * a).negOnePow : ℤ) • (f.val x.1 ⊗ₜ[k] g.val y.1 : M₁.M ⊗[k] M₂.M)) =
                ((p * b).negOnePow : ℤ) • (((b + q) * (a + p)).negOnePow : ℤ) •
                  (f.val x.1 ⊗ₜ[k] g.val y.1 : M₁.M ⊗[k] M₂.M)
              rw [smul_smul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
                ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add]
              congr 1; apply congrArg (fun u : ℤˣ ↦ (u : ℤ))
              rw [show q * p + b * a + q * a = p * b + (b + q) * (a + p) - (p * b + p * b) by ring,
                Int.negOnePow_sub, Int.negOnePow_even _ ⟨p * b, rfl⟩, mul_one]
  have heL_bij : Function.Bijective eL.hom.toFun := by
    refine Function.bijective_iff_has_inverse.mpr ⟨eL.inv.toFun, fun w ↦
      congrArg (fun f ↦ DifferentialGradedModule.Hom.toFun f w) eL.hom_inv_id, fun w ↦
      congrArg (fun f ↦ DifferentialGradedModule.Hom.toFun f w) eL.inv_hom_id⟩
  have heR_bij : Function.Bijective eR :=
    Function.bijective_iff_has_inverse.mpr
      ⟨homTotalSwap k P₂ M₂ P₁ M₁, homTotalSwap_comp_self k P₁ M₁ P₂ M₂,
       homTotalSwap_comp_self k P₂ M₂ P₁ M₁⟩
  have hcomp_bij : Function.Bijective (eR.comp ((extHomMap k P₁ M₁ P₂ M₂).comp eL_lin)) :=
    heR_bij.comp (h.comp heL_bij)
  have heq : (eR.comp ((extHomMap k P₁ M₁ P₂ M₂).comp eL_lin) :
      HomTotal A₂ P₂ M₂ ⊗[k] HomTotal A₁ P₁ M₁ → _) = extHomMap k P₂ M₂ P₁ M₁ :=
    funext hcomm
  rwa [← heq]

private lemma extHomMap_bijective_shift {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} k}
    (K M₁ : DifferentialGradedModule.{0, 0, 0} A₁)
    (P₂ M₂ : DifferentialGradedModule.{0, 0, 0} A₂) (n : ℤ)
    (ih : Function.Bijective (extHomMap k K M₁ P₂ M₂)) :
    Function.Bijective (extHomMap k (DifferentialGradedModule.shift K n) M₁ P₂ M₂) := by
  let φ : HomogeneousMap A₁ (DifferentialGradedModule.shift K n) K n :=
    ⟨LinearMap.id, fun m x hx ↦ hx, fun _ _ ↦ rfl⟩
  let ψ : HomogeneousMap A₁ K (DifferentialGradedModule.shift K n) (-n) :=
    ⟨LinearMap.id, fun m x hx ↦ by change x ∈ K.grading (m + -n + n); rwa [neg_add_cancel_right],
     fun _ _ ↦ rfl⟩
  have hpre_inv : ∀ (A : DifferentialGradedAlgebra.{0, 0} k)
      (X Y Z : DifferentialGradedModule.{0, 0, 0} A) (d₁ d₂ : ℤ) (hd : d₂ + d₁ = 0)
      (f₁ : HomogeneousMap A Y X d₁) (f₂ : HomogeneousMap A X Y d₂)
      (hcomp : f₁.val.comp f₂.val = LinearMap.id) (w : HomTotal A X Z),
      homTotalPrecomp k f₂ (homTotalPrecomp k f₁ w) = w := by
    intro A X Y Z d₁ d₂ hd f₁ f₂ hcomp w
    induction w using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | of p f =>
      rw [homTotalPrecomp_of, homTotalPrecomp_of]
      refine of_homog_congr k (by omega) _ _ (by
        change (f.val.comp f₁.val).comp f₂.val = f.val
        rw [LinearMap.comp_assoc, hcomp, LinearMap.comp_id])
  have hL1 : Function.Bijective (homTotalPrecomp k (M := M₁) φ) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨homTotalPrecomp k ψ, hpre_inv _ _ _ _ _ _ (neg_add_cancel n) φ ψ rfl,
       hpre_inv _ _ _ _ _ _ (add_neg_cancel n) ψ φ rfl⟩
  have hL2 : Function.Bijective (koszulPower (homTotalMod k P₂ M₂) n) := by
    have hkp : ∀ (a b : ℤ) (w : HomTotal A₂ P₂ M₂), a + b = 0 →
        koszulPower (homTotalMod k P₂ M₂) a (koszulPower (homTotalMod k P₂ M₂) b w) = w := by
      intro a b w hab
      let kp := fun r ↦ (koszulPower (homTotalMod k P₂ M₂) r : HomTotal A₂ P₂ M₂ →ₗ[k] HomTotal A₂ P₂ M₂)
      change kp a (kp b w) = w
      induction w using DirectSum.induction_on with
      | zero => simp only [map_zero]
      | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | of q g =>
        rw [show kp b (DirectSum.of _ q g) = ((b * q).negOnePow : ℤ) • DirectSum.of _ q g from
              koszulPower_apply_coe (homTotalMod k P₂ M₂) b q ⟨_, ⟨g, rfl⟩⟩,
          map_zsmul,
          show kp a (DirectSum.of _ q g) = ((a * q).negOnePow : ℤ) • DirectSum.of _ q g from
              koszulPower_apply_coe (homTotalMod k P₂ M₂) a q ⟨_, ⟨g, rfl⟩⟩,
          smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
          show b * q + a * q = 0 by rw [← add_mul, add_comm b a, hab, zero_mul], Int.negOnePow_zero,
          Units.val_one, directSum_zsmul_of k (fun r ↦ HomogeneousMap A₂ P₂ M₂ r) 1 q g,
          Int.cast_one, one_smul]
    exact Function.bijective_iff_has_inverse.mpr
      ⟨koszulPower (homTotalMod k P₂ M₂) (-n), fun w ↦ hkp (-n) n w (neg_add_cancel n),
       fun w ↦ hkp n (-n) w (add_neg_cancel n)⟩
  have hL : Function.Bijective
      (TensorProduct.map (homTotalPrecomp k (M := M₁) φ) (koszulPower (homTotalMod k P₂ M₂) n)) :=
    (TensorProduct.congr (LinearEquiv.ofBijective _ hL1) (LinearEquiv.ofBijective _ hL2)).bijective
  have hR : Function.Bijective (homTotalPrecomp k (M := dgExtModule M₁ M₂) (homogExtLeft k P₂ φ)) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨homTotalPrecomp k (homogExtLeft k P₂ ψ),
       hpre_inv _ _ _ _ _ _ (neg_add_cancel n) _ _ (by
        change TensorProduct.map LinearMap.id LinearMap.id ∘ₗ
          TensorProduct.map LinearMap.id LinearMap.id = LinearMap.id
        rw [TensorProduct.map_id, LinearMap.comp_id]),
       hpre_inv _ _ _ _ _ _ (add_neg_cancel n) _ _ (by
        change TensorProduct.map LinearMap.id LinearMap.id ∘ₗ
          TensorProduct.map LinearMap.id LinearMap.id = LinearMap.id
        rw [TensorProduct.map_id, LinearMap.comp_id])⟩
  have hcomp := hR.comp ih
  change Function.Bijective _ at hcomp
  have heq : (⇑(homTotalPrecomp k (M := dgExtModule M₁ M₂) (homogExtLeft k P₂ φ)) ∘
        ⇑(extHomMap k K M₁ P₂ M₂)) =
      (⇑(extHomMap k (DifferentialGradedModule.shift K n) M₁ P₂ M₂) ∘
        ⇑(TensorProduct.map (homTotalPrecomp k (M := M₁) φ)
          (koszulPower (homTotalMod k P₂ M₂) n))) :=
    funext (extHomMap_precomp_left k P₂ M₂ φ)
  rw [heq] at hcomp
  exact ⟨fun x y hxy ↦ by
    obtain ⟨x', rfl⟩ := hL.2 x; obtain ⟨y', rfl⟩ := hL.2 y
    exact congrArg _ (hcomp.1 hxy),
   fun w ↦ by obtain ⟨z, hz⟩ := hcomp.2 w; exact ⟨_, hz⟩⟩

set_option maxHeartbeats 400000 in
lemma extHomMap_bijective_of_left (B₁ : FiniteDirectedDGA k)
    {A₂ : DifferentialGradedAlgebra.{0, 0} k}
    {P₁ : DifferentialGradedModule.{0, 0, 0} B₁.toDGA} (hP₁ : B₁.HasFiniteVertexCell P₁)
    (M₁ : DifferentialGradedModule.{0, 0, 0} B₁.toDGA)
    (P₂ M₂ : DifferentialGradedModule.{0, 0, 0} A₂)
    (hbase : ∀ u : Fin B₁.numVertices,
      Function.Bijective (extHomMap k (B₁.vertexProj u) M₁ P₂ M₂)) :
    Function.Bijective (extHomMap k P₁ M₁ P₂ M₂) := by
  induction hP₁ with
  | of_subsingleton h =>
    haveI h1 : Subsingleton (HomTotal B₁.toDGA _ M₁) :=
      ⟨fun a b ↦ DFinsupp.ext fun n ↦ Subtype.ext (LinearMap.ext fun x ↦ by
        rw [h.elim x 0]
        change (a n).val (0 : _) = (b n).val (0 : _)
        rw [map_zero, map_zero])⟩
    haveI h2 : Subsingleton (HomTotal (tensorProduct B₁.toDGA A₂) (dgExtModule _ P₂)
        (dgExtModule M₁ M₂)) :=
      ⟨fun a b ↦ DFinsupp.ext fun n ↦ Subtype.ext (TensorProduct.ext' fun x y ↦ by
        rw [h.elim x 0, TensorProduct.zero_tmul]
        change (a n).val (0 : _) = (b n).val (0 : _)
        rw [map_zero, map_zero])⟩
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | vertexProj u => exact hbase u
  | @shift K _ n ih => exact extHomMap_bijective_shift k K M₁ P₂ M₂ n ih
  | @directSumFin m F _ ih =>
    classical
    let inl (s : Fin m) : HomogeneousMap B₁.toDGA (F s) (directSumObj F) 0 :=
      ⟨DirectSum.lof k (Fin m) (fun r ↦ (F r).M) s,
       fun q x hx t ↦ by
        change DirectSum.of (fun r ↦ (F r).M) s x t ∈ (F t).grading (q + 0)
        rw [add_zero]
        by_cases hts : t = s
        · subst hts; simpa using hx
        · simp [DirectSum.of_eq_of_ne (β := fun r ↦ (F r).M) s t x hts],
       fun a x ↦ DFinsupp.ext fun t ↦ by
        by_cases hts : t = s
        · subst hts
          change (DirectSum.of (fun r ↦ (F r).M) t (letI := (F t).rmodule; op a • x)) t =
            (letI := (F t).rmodule; op a • (DirectSum.of (fun r ↦ (F r).M) t x) t)
          rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
        · change (DirectSum.of (fun r ↦ (F r).M) s _) t =
            (letI := (F t).rmodule; op a • (DirectSum.of (fun r ↦ (F r).M) s x) t)
          rw [DirectSum.of_eq_of_ne (β := fun r ↦ (F r).M) s t _ hts,
            DirectSum.of_eq_of_ne (β := fun r ↦ (F r).M) s t x hts, smul_zero]⟩
    let pr (s : Fin m) : HomogeneousMap B₁.toDGA (directSumObj F) (F s) 0 :=
      ⟨DirectSum.component k (Fin m) (fun r ↦ (F r).M) s,
       fun q x hx ↦ by rw [add_zero]; exact hx s,
       fun _ _ ↦ rfl⟩
    have hkp0 : ∀ (X : DifferentialGradedModule.{0, 0, 0} A₂),
        koszulPower (homTotalMod k X M₂) 0 = LinearMap.id := fun X ↦
      koszulPower_homTotal_zero k X M₂
    have hpi_bij : ∀ (A : DifferentialGradedAlgebra.{0, 0} k)
        (S : DifferentialGradedModule.{0, 0, 0} A)
        (G : Fin m → DifferentialGradedModule.{0, 0, 0} A)
        (Z : DifferentialGradedModule.{0, 0, 0} A)
        (ι : ∀ s, HomogeneousMap A (G s) S 0) (π : ∀ s, HomogeneousMap A S (G s) 0)
        (hsum : ∑ s : Fin m, (ι s).val.comp (π s).val = LinearMap.id)
        (hdiag : ∀ s t (x : (G t).M), (π s).val ((ι t).val x) =
          if h : t = s then h ▸ x else 0),
        Function.Bijective (fun w : HomTotal A S Z ↦ fun s ↦ homTotalPrecomp k (ι s) w) := by
      intro A S G Z ι π hsum hdiag
      refine Function.bijective_iff_has_inverse.mpr
        ⟨fun v ↦ ∑ s : Fin m, homTotalPrecomp k (π s) (v s), fun w ↦ ?_, fun v ↦ ?_⟩
      · induction w using DirectSum.induction_on with
        | zero => simp only [map_zero, Finset.sum_const_zero]
        | add w₁ w₂ h₁ h₂ => simp only [map_add, Finset.sum_add_distrib, h₁, h₂]
        | of p f =>
          simp only [homTotalPrecomp_of]
          have h1 : ∀ s : Fin m, DirectSum.of _ (0 + (0 + p))
              (homogComp k (homogComp k f (ι s)) (π s)) =
              DirectSum.of _ p ((show 0 + (0 + p) = p by omega) ▸
                homogComp k (homogComp k f (ι s)) (π s)) := fun s ↦
            of_homog_congr k (by omega) _ _ (by
              have hrec : ∀ {m₁ m₂ : ℤ} (hm : m₁ = m₂) (g : HomogeneousMap A S Z m₁),
                  (hm ▸ g).val = g.val := by rintro r _ rfl _; rfl
              exact (hrec _ _).symm)
          simp_rw [h1, ← map_sum]
          congr 1; apply Subtype.ext; apply LinearMap.ext; intro x
          have hrec : ∀ {m₁ m₂ : ℤ} (hm : m₁ = m₂) (g : HomogeneousMap A S Z m₁),
              (hm ▸ g).val = g.val := by rintro r _ rfl _; rfl
          have hcoe : (∑ s : Fin m, (show 0 + (0 + p) = p by omega) ▸
              homogComp k (homogComp k f (ι s)) (π s)).val =
              ∑ s : Fin m, ((show 0 + (0 + p) = p by omega) ▸
                homogComp k (homogComp k f (ι s)) (π s)).val :=
            map_sum (HomogeneousMap A S Z p).subtype _ Finset.univ
          rw [hcoe]
          simp only [LinearMap.sum_apply, hrec]
          change ∑ s : Fin m, f.val ((ι s).val ((π s).val x)) = f.val x
          rw [← map_sum]
          have hx := LinearMap.congr_fun hsum x
          simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] at hx
          rw [hx]
      · funext t; simp only [map_sum]
        rw [Finset.sum_eq_single t]
        · generalize v t = u
          induction u using DirectSum.induction_on with
          | zero => simp only [map_zero]
          | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
          | of p f =>
            rw [homTotalPrecomp_of, homTotalPrecomp_of]
            refine of_homog_congr k (by omega) _ _ (LinearMap.ext fun x ↦ by
              change f.val ((π t).val ((ι t).val x)) = f.val x
              rw [hdiag t t x, dite_eq_left rfl])
        · intro s _ hst; generalize v s = u
          induction u using DirectSum.induction_on with
          | zero => simp only [map_zero]
          | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
          | of p f =>
            rw [homTotalPrecomp_of, homTotalPrecomp_of]
            refine (of_homog_congr k (by omega) _ (0 : HomogeneousMap A (G t) Z p)
              (LinearMap.ext fun x ↦ by
                change f.val ((π s).val ((ι t).val x)) = 0
                rw [hdiag s t x, dite_eq_right (Ne.symm hst), map_zero])).trans (map_zero _)
        · intro ht; exact absurd (Finset.mem_univ t) ht
    let hL1_eq : HomTotal B₁.toDGA (directSumObj F) M₁ ≃ₗ[k]
        ∀ s : Fin m, HomTotal B₁.toDGA (F s) M₁ :=
      LinearEquiv.ofBijective
        (LinearMap.pi fun s ↦ homTotalPrecomp k (M := M₁) (inl s))
        (hpi_bij _ _ _ _ inl pr
          (LinearMap.ext fun x ↦ DFinsupp.ext fun t ↦ by
            simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply,
              DirectSum.component.of, DirectSum.lof_eq_of]
            change (DirectSum.component k (Fin m) (fun r ↦ (F r).M) t)
              (∑ s : Fin m, (DirectSum.of (fun r ↦ (F r).M) s
                ((show ⨁ r : Fin m, (F r).M from x) s))) =
              (show ⨁ r : Fin m, (F r).M from x) t
            rw [map_sum (DirectSum.component k (Fin m) (fun r ↦ (F r).M) t) _ Finset.univ]
            rw [Finset.sum_eq_single t]
            · exact DirectSum.of_eq_same t _
            · intro s _ hst; exact DirectSum.of_eq_of_ne s t _ (Ne.symm hst)
            · intro ht; exact absurd (Finset.mem_univ t) ht)
          (fun s t x ↦ by
            change (DirectSum.of (fun r ↦ (F r).M) t x) s = _
            by_cases hts : t = s
            · subst hts; simp
            · rw [DirectSum.of_eq_of_ne (β := fun r ↦ (F r).M) t s x (Ne.symm hts), dite_eq_right hts]))
    let eL : HomTotal B₁.toDGA (directSumObj F) M₁ ⊗[k] HomTotal A₂ P₂ M₂ →ₗ[k]
        ∀ s : Fin m, HomTotal B₁.toDGA (F s) M₁ ⊗[k] HomTotal A₂ P₂ M₂ :=
      LinearMap.pi fun s ↦ TensorProduct.map (homTotalPrecomp k (M := M₁) (inl s)) LinearMap.id
    have heL_bij : Function.Bijective eL := by
      let bwd : (∀ s : Fin m, HomTotal B₁.toDGA (F s) M₁ ⊗[k] HomTotal A₂ P₂ M₂) →ₗ[k]
          HomTotal B₁.toDGA (directSumObj F) M₁ ⊗[k] HomTotal A₂ P₂ M₂ :=
        ∑ s : Fin m, (TensorProduct.map (homTotalPrecomp k (M := M₁) (pr s)) LinearMap.id).comp
          (LinearMap.proj s)
      refine Function.bijective_iff_has_inverse.mpr ⟨bwd, fun z ↦ ?_, fun v ↦ ?_⟩
      · induction z using TensorProduct.inductionOn with
        | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | tmul u y =>
          simp only [bwd, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
            eL, LinearMap.pi_apply, TensorProduct.map_tmul, LinearMap.id_apply,
            ← TensorProduct.sum_tmul]
          congr 1
          have := hL1_eq.symm_apply_apply u
          exact (hL1_eq.injective (funext fun t ↦ by
            simp only [map_sum]
            rw [Finset.sum_apply, Finset.sum_eq_single t]
            · exact LinearMap.congr_fun (show homTotalPrecomp k (inl t) ∘ₗ homTotalPrecomp k (pr t) =
                LinearMap.id from DirectSum.linearMap_ext k fun p ↦ LinearMap.ext fun f ↦ by
                  simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lof_eq_of,
                    homTotalPrecomp_of]
                  refine of_homog_congr k (by omega) _ _ (LinearMap.ext fun x ↦ by
                    change f.val ((DirectSum.of (fun r ↦ (F r).M) t x) t) = f.val x; simp)) _
            · intro s _ hst
              exact LinearMap.congr_fun (show homTotalPrecomp k (inl t) ∘ₗ homTotalPrecomp k (pr s) =
                0 from DirectSum.linearMap_ext k fun p ↦ LinearMap.ext fun f ↦ by
                  simp only [LinearMap.comp_apply, LinearMap.zero_apply, DirectSum.lof_eq_of,
                    homTotalPrecomp_of]
                  refine (congrArg (DirectSum.of (fun r ↦ HomogeneousMap B₁.toDGA (F t) M₁ r) (0 + (0 + p)))
                    (Subtype.ext (LinearMap.ext fun x ↦ by
                      change f.val ((DirectSum.of (fun r ↦ (F r).M) t x) s) = 0
                      rw [DirectSum.of_eq_of_ne (β := fun r ↦ (F r).M) t s x hst, map_zero]))).trans (map_zero _)) _
            · intro ht; exact absurd (Finset.mem_univ t) ht))
      · funext t; simp only [eL, bwd, LinearMap.pi_apply, LinearMap.sum_apply,
          LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
        rw [Finset.sum_eq_single t]
        · generalize v t = z
          induction z using TensorProduct.inductionOn with
          | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
          | tmul u y =>
            simp only [TensorProduct.map_tmul, LinearMap.id_apply]; congr 1
            induction u using DirectSum.induction_on with
            | zero => simp only [map_zero]
            | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
            | of p f =>
              rw [homTotalPrecomp_of, homTotalPrecomp_of]
              refine of_homog_congr k (by omega) _ _ (LinearMap.ext fun x ↦ by
                change f.val ((DirectSum.of (fun r ↦ (F r).M) t x) t) = f.val x; simp)
        · intro s _ hst; generalize v s = z
          induction z using TensorProduct.inductionOn with
          | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
          | tmul u y =>
            simp only [TensorProduct.map_tmul, LinearMap.id_apply]
            have hu0 : homTotalPrecomp k (M := M₁) (inl t)
                (homTotalPrecomp k (M := M₁) (pr s) u) = 0 := by
              induction u using DirectSum.induction_on with
              | zero => simp only [map_zero]
              | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
              | of p f =>
                rw [homTotalPrecomp_of, homTotalPrecomp_of]
                refine (congrArg (DirectSum.of (fun r ↦ HomogeneousMap B₁.toDGA (F t) M₁ r) (0 + (0 + p)))
                  (Subtype.ext (LinearMap.ext fun x ↦ by
                    change f.val ((DirectSum.of (fun r ↦ (F r).M) t x) s) = 0
                    rw [DirectSum.of_eq_of_ne (β := fun r ↦ (F r).M) t s x hst, map_zero]))).trans (map_zero _)
            rw [hu0, TensorProduct.zero_tmul]
        · intro ht; exact absurd (Finset.mem_univ t) ht
    have hR_bij := hpi_bij (tensorProduct B₁.toDGA A₂) (dgExtModule (directSumObj F) P₂)
      (fun s ↦ dgExtModule (F s) P₂) (dgExtModule M₁ M₂)
      (fun s ↦ homogExtLeft k P₂ (inl s)) (fun s ↦ homogExtLeft k P₂ (pr s))
      (TensorProduct.ext' fun x y ↦ by
        refine (LinearMap.sum_apply (t := Finset.univ)
          (f := fun s ↦ (homogExtLeft k P₂ (inl s)).val.comp (homogExtLeft k P₂ (pr s)).val)
          (b := (show (dgExtModule (directSumObj F) P₂).M from x ⊗ₜ[k] y))).trans ?_
        change ∑ s : Fin m, DirectSum.of (fun r ↦ (F r).M) s
          ((show ⨁ r : Fin m, (F r).M from x) s) ⊗ₜ[k] y = x ⊗ₜ[k] y
        rw [← TensorProduct.sum_tmul]; congr 1
        exact DFinsupp.ext fun t ↦ by
          change (DirectSum.component k (Fin m) (fun r ↦ (F r).M) t)
            (∑ s : Fin m, DirectSum.of (fun r ↦ (F r).M) s
              ((show ⨁ r : Fin m, (F r).M from x) s)) = _
          rw [map_sum, Finset.sum_eq_single t]
          · exact DirectSum.of_eq_same t _
          · intro s _ hst; exact DirectSum.of_eq_of_ne s t _ (Ne.symm hst)
          · intro ht; exact absurd (Finset.mem_univ t) ht)
      (fun s t z ↦ by
        induction z using TensorProduct.inductionOn with
        | add a b ha hb =>
          refine ((congrArg (homogExtLeft k P₂ (pr s)).val
            (map_add (homogExtLeft k P₂ (inl t)).val _ _)).trans
            (map_add (homogExtLeft k P₂ (pr s)).val _ _)).trans ?_
          rw [ha, hb]
          by_cases h : t = s
          · subst h; rw [dite_eq_left rfl, dite_eq_left rfl, dite_eq_left rfl]; rfl
          · simp only [dite_eq_right h, add_zero]
        | tmul x y =>
          change (DirectSum.of (fun r ↦ (F r).M) t x) s ⊗ₜ[k] y = _
          by_cases hts : t = s
          · subst hts; simp
          · rw [DirectSum.of_eq_of_ne (β := fun r ↦ (F r).M) t s x (Ne.symm hts), TensorProduct.zero_tmul,
              dite_eq_right hts]; rfl)
    have hcomm : ∀ z s, homTotalPrecomp k (M := dgExtModule M₁ M₂) (homogExtLeft k P₂ (inl s))
        (extHomMap k (directSumObj F) M₁ P₂ M₂ z) =
        extHomMap k (F s) M₁ P₂ M₂ (eL z s) := fun z s ↦ by
      have h := extHomMap_precomp_left k P₂ M₂ (inl s) z
      rwa [hkp0 P₂] at h
    have hmid : Function.Bijective (fun v : ∀ s, HomTotal B₁.toDGA (F s) M₁ ⊗[k] HomTotal A₂ P₂ M₂ ↦
        fun s ↦ extHomMap k (F s) M₁ P₂ M₂ (v s)) :=
      ⟨fun v₁ v₂ hv ↦ funext fun s ↦ (ih s).1 (congrFun hv s),
       fun w ↦ ⟨fun s ↦ ((ih s).2 (w s)).choose, funext fun s ↦ ((ih s).2 (w s)).choose_spec⟩⟩
    have hcomp := hmid.comp heL_bij
    have heq : (fun v s ↦ extHomMap k (F s) M₁ P₂ M₂ (v s)) ∘ ⇑eL =
        fun z s ↦ homTotalPrecomp k (M := dgExtModule M₁ M₂) (homogExtLeft k P₂ (inl s))
          (extHomMap k (directSumObj F) M₁ P₂ M₂ z) :=
      funext fun z ↦ funext fun s ↦ (hcomm z s).symm
    rw [heq] at hcomp
    exact ⟨fun x y hxy ↦ hcomp.1 (by dsimp only; rw [hxy]), fun w ↦ by
      obtain ⟨z, hz⟩ := hcomp.2 (fun s ↦ homTotalPrecomp k (homogExtLeft k P₂ (inl s)) w)
      exact ⟨z, hR_bij.1 hz⟩⟩
  | @cone K L f _ _ ihK ihL =>
    have hK1 : Function.Bijective (extHomMap k (DifferentialGradedModule.shift K 1) M₁ P₂ M₂) :=
      extHomMap_bijective_shift k K M₁ P₂ M₂ 1 ihK
    let cF := DifferentialGradedModule.cone f
    have hcs : ∀ (a : B₁.toDGA.A) (u : (coneModule f).M),
        cF.coordinates (letI := (coneModule f).rmodule; op a • u) =
          (letI := L.rmodule; op a • (cF.coordinates u).1,
           letI := K.rmodule; op a • (cF.coordinates u).2) := fun _ _ ↦ rfl
    let ιL : HomogeneousMap B₁.toDGA L (coneModule f) 0 :=
      ⟨cF.coordinates.symm.toLinearMap.comp (LinearMap.inl k L.M K.M),
       fun q x hx ↦ (cF.grading_iff (q + 0) _).mpr (by
        rw [add_zero]; change (cF.coordinates (cF.coordinates.symm (x, 0))).1 ∈ _ ∧ _
        rw [cF.coordinates.apply_symm_apply]; exact ⟨hx, zero_mem _⟩),
       fun a x ↦ cF.coordinates.injective (by
        change cF.coordinates (cF.coordinates.symm (op a • x, 0)) = _
        have h1 : cF.coordinates (cF.coordinates.symm (op a • x, (0 : K.M))) = (op a • x, 0) :=
          cF.coordinates.apply_symm_apply _
        have h2 : cF.coordinates (cF.coordinates.symm (x, (0 : K.M))) = (x, 0) :=
          cF.coordinates.apply_symm_apply _
        rw [h1, hcs]; erw [h2]; simp)⟩
    let ιK : HomogeneousMap B₁.toDGA (DifferentialGradedModule.shift K 1) (coneModule f) 0 :=
      ⟨cF.coordinates.symm.toLinearMap.comp (LinearMap.inr k L.M K.M),
       fun q x hx ↦ (cF.grading_iff (q + 0) _).mpr (by
        rw [add_zero]; change (cF.coordinates (cF.coordinates.symm (0, x))).1 ∈ _ ∧ _
        rw [cF.coordinates.apply_symm_apply]; exact ⟨zero_mem _, hx⟩),
       fun a x ↦ cF.coordinates.injective (by
        change cF.coordinates (cF.coordinates.symm (0, op a • x)) = _
        have h1 : cF.coordinates (cF.coordinates.symm ((0 : L.M), op a • x)) = (0, op a • x) :=
          cF.coordinates.apply_symm_apply _
        have h2 : cF.coordinates (cF.coordinates.symm ((0 : L.M), x)) = (0, x) :=
          cF.coordinates.apply_symm_apply _
        rw [h1, hcs]; erw [h2]; simp)⟩
    let πL : HomogeneousMap B₁.toDGA (coneModule f) L 0 :=
      ⟨(LinearMap.fst k L.M K.M).comp cF.coordinates.toLinearMap,
       fun q x hx ↦ by rw [add_zero]; exact ((cF.grading_iff q x).mp hx).1,
       fun a x ↦ congrArg Prod.fst (hcs a x)⟩
    let πK : HomogeneousMap B₁.toDGA (coneModule f) (DifferentialGradedModule.shift K 1) 0 :=
      ⟨(LinearMap.snd k L.M K.M).comp cF.coordinates.toLinearMap,
       fun q x hx ↦ by rw [add_zero]; exact ((cF.grading_iff q x).mp hx).2,
       fun a x ↦ congrArg Prod.snd (hcs a x)⟩
    have hsplit_bij : ∀ (A : DifferentialGradedAlgebra.{0, 0} k)
        (S X Y Z : DifferentialGradedModule.{0, 0, 0} A)
        (i₁ : HomogeneousMap A X S 0) (i₂ : HomogeneousMap A Y S 0)
        (p₁ : HomogeneousMap A S X 0) (p₂ : HomogeneousMap A S Y 0),
        i₁.val.comp p₁.val + i₂.val.comp p₂.val = LinearMap.id →
        p₁.val.comp i₁.val = LinearMap.id → p₂.val.comp i₂.val = LinearMap.id →
        p₁.val.comp i₂.val = 0 → p₂.val.comp i₁.val = 0 →
        Function.Bijective (fun w : HomTotal A S Z ↦
          (homTotalPrecomp k i₁ w, homTotalPrecomp k i₂ w)) := by
      intro A S X Y Z i₁ i₂ p₁ p₂ hsum h11 h22 h12 h21
      have hpc : ∀ {U V W : DifferentialGradedModule.{0, 0, 0} A}
          (a : HomogeneousMap A V W 0) (b : HomogeneousMap A U V 0) (c : HomogeneousMap A U W 0),
          a.val.comp b.val = c.val → ∀ w : HomTotal A W Z,
            homTotalPrecomp k b (homTotalPrecomp k a w) = homTotalPrecomp k c w := by
        intro U V W a b c hab w
        induction w using DirectSum.induction_on with
        | zero => simp only [map_zero]
        | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | of q g =>
          rw [homTotalPrecomp_of, homTotalPrecomp_of, homTotalPrecomp_of]
          refine of_homog_congr k (by omega) _ _ (by
            change (g.val.comp a.val).comp b.val = g.val.comp c.val
            rw [LinearMap.comp_assoc, hab])
      let idH (U : DifferentialGradedModule.{0, 0, 0} A) : HomogeneousMap A U U 0 :=
        ⟨LinearMap.id, fun q x hx ↦ by rwa [add_zero], fun _ _ ↦ rfl⟩
      have hid : ∀ {U : DifferentialGradedModule.{0, 0, 0} A} (w : HomTotal A U Z),
          homTotalPrecomp k (idH U) w = w := fun w ↦ by
        induction w using DirectSum.induction_on with
        | zero => simp only [map_zero]
        | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | of q g =>
          rw [homTotalPrecomp_of]
          refine of_homog_congr k (by omega) _ _ (LinearMap.comp_id g.val)
      have hzero : ∀ {U V : DifferentialGradedModule.{0, 0, 0} A} (w : HomTotal A V Z),
          homTotalPrecomp k (0 : HomogeneousMap A U V 0) w = 0 := fun w ↦ by
        induction w using DirectSum.induction_on with
        | zero => simp only [map_zero]
        | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
        | of q g =>
          rw [homTotalPrecomp_of]
          refine (of_homog_congr k (zero_add q) _ (0 : HomogeneousMap A _ Z q)
            (LinearMap.comp_zero g.val)).trans (map_zero _)
      refine Function.bijective_iff_has_inverse.mpr
        ⟨fun pq ↦ homTotalPrecomp k p₁ pq.1 + homTotalPrecomp k p₂ pq.2, fun w ↦ ?_, fun pq ↦ ?_⟩
      · induction w using DirectSum.induction_on with
        | zero => simp only [map_zero, add_zero]
        | add w₁ w₂ h₁ h₂ =>
          dsimp only at h₁ h₂ ⊢
          simp only [map_add]
          calc (homTotalPrecomp k p₁ (homTotalPrecomp k i₁ w₁) +
                homTotalPrecomp k p₁ (homTotalPrecomp k i₁ w₂)) +
               (homTotalPrecomp k p₂ (homTotalPrecomp k i₂ w₁) +
                homTotalPrecomp k p₂ (homTotalPrecomp k i₂ w₂))
              = (homTotalPrecomp k p₁ (homTotalPrecomp k i₁ w₁) +
                 homTotalPrecomp k p₂ (homTotalPrecomp k i₂ w₁)) +
                (homTotalPrecomp k p₁ (homTotalPrecomp k i₁ w₂) +
                 homTotalPrecomp k p₂ (homTotalPrecomp k i₂ w₂)) := by abel
            _ = w₁ + w₂ := by rw [h₁, h₂]
        | of q g =>
          dsimp only
          rw [homTotalPrecomp_of, homTotalPrecomp_of, homTotalPrecomp_of, homTotalPrecomp_of,
            ← map_add]
          refine of_homog_congr k (by omega) _ _ (by
            change (g.val.comp i₁.val).comp p₁.val + (g.val.comp i₂.val).comp p₂.val = g.val
            rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.comp_add, hsum,
              LinearMap.comp_id])
      · apply Prod.ext
        · dsimp only
          rw [map_add, hpc p₁ i₁ (idH X) h11, hpc p₂ i₁ 0 h21, hid, hzero, add_zero]
        · dsimp only
          rw [map_add, hpc p₁ i₂ 0 h12, hpc p₂ i₂ (idH Y) h22, hid, hzero, zero_add]
    have hc_sum : ιL.val.comp πL.val + ιK.val.comp πK.val = LinearMap.id :=
      LinearMap.ext fun x ↦ by
        change cF.coordinates.symm ((cF.coordinates x).1, 0) +
            cF.coordinates.symm (0, (cF.coordinates x).2) = x
        rw [← map_add, show ((cF.coordinates x).1, (0 : K.M)) + (0, (cF.coordinates x).2) =
          cF.coordinates x from Prod.ext (add_zero _) (zero_add _)]
        exact cF.coordinates.symm_apply_apply x
    have hc_11 : πL.val.comp ιL.val = LinearMap.id :=
      LinearMap.ext fun x ↦ congrArg Prod.fst (cF.coordinates.apply_symm_apply (x, 0))
    have hc_22 : πK.val.comp ιK.val = LinearMap.id :=
      LinearMap.ext fun x ↦ congrArg Prod.snd (cF.coordinates.apply_symm_apply (0, x))
    have hc_12 : πL.val.comp ιK.val = 0 :=
      LinearMap.ext fun x ↦ congrArg Prod.fst (cF.coordinates.apply_symm_apply (0, x))
    have hc_21 : πK.val.comp ιL.val = 0 :=
      LinearMap.ext fun x ↦ congrArg Prod.snd (cF.coordinates.apply_symm_apply (x, 0))
    let eL1 : HomTotal B₁.toDGA (coneModule f) M₁ ≃ₗ[k]
        HomTotal B₁.toDGA L M₁ × HomTotal B₁.toDGA (DifferentialGradedModule.shift K 1) M₁ :=
      LinearEquiv.ofBijective
        ((homTotalPrecomp k ιL).prod (homTotalPrecomp k ιK))
        (hsplit_bij _ _ _ _ _ ιL ιK πL πK hc_sum hc_11 hc_22 hc_12 hc_21)
    let eL := (TensorProduct.congr eL1 (LinearEquiv.refl k (HomTotal A₂ P₂ M₂))).trans
      (TensorProduct.prodLeft k k _ _ _)
    have hR_bij := hsplit_bij (tensorProduct B₁.toDGA A₂) (dgExtModule (coneModule f) P₂)
      (dgExtModule L P₂) (dgExtModule (DifferentialGradedModule.shift K 1) P₂) (dgExtModule M₁ M₂)
      (homogExtLeft k P₂ ιL) (homogExtLeft k P₂ ιK) (homogExtLeft k P₂ πL) (homogExtLeft k P₂ πK)
      (TensorProduct.ext' fun x y ↦ by
        change ιL.val (πL.val x) ⊗ₜ[k] y + ιK.val (πK.val x) ⊗ₜ[k] y = x ⊗ₜ[k] y
        rw [← TensorProduct.add_tmul]
        exact congrArg (· ⊗ₜ[k] y) (LinearMap.congr_fun hc_sum x))
      (TensorProduct.ext' fun x y ↦ by
        change πL.val (ιL.val x) ⊗ₜ[k] y = x ⊗ₜ[k] y
        exact congrArg (· ⊗ₜ[k] y) (LinearMap.congr_fun hc_11 x))
      (TensorProduct.ext' fun x y ↦ by
        change πK.val (ιK.val x) ⊗ₜ[k] y = x ⊗ₜ[k] y
        exact congrArg (· ⊗ₜ[k] y) (LinearMap.congr_fun hc_22 x))
      (TensorProduct.ext' fun x y ↦ by
        change πL.val (ιK.val x) ⊗ₜ[k] y = 0
        have hx : πL.val (ιK.val x) = 0 := LinearMap.congr_fun hc_12 x
        rw [hx, TensorProduct.zero_tmul])
      (TensorProduct.ext' fun x y ↦ by
        change πK.val (ιL.val x) ⊗ₜ[k] y = 0
        have hx : πK.val (ιL.val x) = 0 := LinearMap.congr_fun hc_21 x
        rw [hx, TensorProduct.zero_tmul])
    have hkp0 : koszulPower (homTotalMod k P₂ M₂) 0 = LinearMap.id :=
      koszulPower_homTotal_zero k P₂ M₂
    have hcomm : ∀ z,
        (homTotalPrecomp k (M := dgExtModule M₁ M₂) (homogExtLeft k P₂ ιL)
            (extHomMap k (coneModule f) M₁ P₂ M₂ z),
         homTotalPrecomp k (M := dgExtModule M₁ M₂) (homogExtLeft k P₂ ιK)
            (extHomMap k (coneModule f) M₁ P₂ M₂ z)) =
        (extHomMap k L M₁ P₂ M₂ (eL z).1,
         extHomMap k (DifferentialGradedModule.shift K 1) M₁ P₂ M₂ (eL z).2) := fun z ↦ by
      have h1 := extHomMap_precomp_left k P₂ M₂ ιL z
      have h2 := extHomMap_precomp_left k P₂ M₂ ιK z
      rw [hkp0] at h1 h2
      have he1 : ∀ w, (eL w).1 = TensorProduct.map (homTotalPrecomp k ιL) LinearMap.id w := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | add a b ha hb => rw [map_add, Prod.fst_add, map_add, ha, hb]
        | tmul a b => rfl
      have he2 : ∀ w, (eL w).2 = TensorProduct.map (homTotalPrecomp k ιK) LinearMap.id w := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | add a b ha hb => rw [map_add, Prod.snd_add, map_add, ha, hb]
        | tmul a b => rfl
      exact Prod.ext (h1.trans (congrArg _ (he1 z).symm)) (h2.trans (congrArg _ (he2 z).symm))
    have hmid : Function.Bijective (fun p : _ × _ ↦
        (extHomMap k L M₁ P₂ M₂ p.1,
         extHomMap k (DifferentialGradedModule.shift K 1) M₁ P₂ M₂ p.2)) :=
      ⟨fun a b hab ↦ Prod.ext (ihL.1 (congrArg Prod.fst hab)) (hK1.1 (congrArg Prod.snd hab)),
       fun p ↦ ⟨((ihL.2 p.1).choose, (hK1.2 p.2).choose),
        Prod.ext (ihL.2 p.1).choose_spec (hK1.2 p.2).choose_spec⟩⟩
    have hcomp := hmid.comp eL.bijective
    have heq_fn : ((fun p : _ × _ ↦ (extHomMap k L M₁ P₂ M₂ p.1,
          extHomMap k (DifferentialGradedModule.shift K 1) M₁ P₂ M₂ p.2)) ∘ ⇑eL) =
        fun z ↦ (homTotalPrecomp k (M := dgExtModule M₁ M₂) (homogExtLeft k P₂ ιL)
            (extHomMap k (coneModule f) M₁ P₂ M₂ z),
         homTotalPrecomp k (M := dgExtModule M₁ M₂) (homogExtLeft k P₂ ιK)
            (extHomMap k (coneModule f) M₁ P₂ M₂ z)) :=
      funext fun z ↦ (hcomm z).symm
    rw [heq_fn] at hcomp
    exact ⟨fun x y hxy ↦ hcomp.1 (by dsimp only; rw [hxy]), fun w ↦ by
      obtain ⟨z, hz⟩ := hcomp.2 (homTotalPrecomp k (homogExtLeft k P₂ ιL) w,
        homTotalPrecomp k (homogExtLeft k P₂ ιK) w)
      exact ⟨z, hR_bij.1 hz⟩⟩
  | @iso K L e _ ih =>
    let φ : HomogeneousMap B₁.toDGA L K 0 :=
      ⟨e.inv.toFun, fun q x hx ↦ by rw [add_zero]; exact e.inv.map_grading q x hx,
       fun a x ↦ e.inv.map_smul x a⟩
    let ψ : HomogeneousMap B₁.toDGA K L 0 :=
      ⟨e.hom.toFun, fun q x hx ↦ by rw [add_zero]; exact e.hom.map_grading q x hx,
       fun a x ↦ e.hom.map_smul x a⟩
    have h12 : φ.val.comp ψ.val = LinearMap.id :=
      LinearMap.ext fun x ↦ congrArg (fun f ↦ DifferentialGradedModule.Hom.toFun f x) e.hom_inv_id
    have h21 : ψ.val.comp φ.val = LinearMap.id :=
      LinearMap.ext fun x ↦ congrArg (fun f ↦ DifferentialGradedModule.Hom.toFun f x) e.inv_hom_id
    have hpre_inv : ∀ (A : DifferentialGradedAlgebra.{0, 0} k)
        (X Y Z : DifferentialGradedModule.{0, 0, 0} A)
        (f₁ : HomogeneousMap A Y X 0) (f₂ : HomogeneousMap A X Y 0),
        f₁.val.comp f₂.val = LinearMap.id → ∀ w : HomTotal A X Z,
          homTotalPrecomp k f₂ (homTotalPrecomp k f₁ w) = w := by
      intro A X Y Z f₁ f₂ hc w
      induction w using DirectSum.induction_on with
      | zero => simp only [map_zero]
      | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | of p g =>
        rw [homTotalPrecomp_of, homTotalPrecomp_of]
        refine of_homog_congr k (by omega) _ _ (by
          change (g.val.comp f₁.val).comp f₂.val = g.val
          rw [LinearMap.comp_assoc, hc, LinearMap.comp_id])
    have hL1 : Function.Bijective (homTotalPrecomp k (M := M₁) φ) :=
      Function.bijective_iff_has_inverse.mpr
        ⟨homTotalPrecomp k (M := M₁) ψ, hpre_inv _ _ _ _ φ ψ h12, hpre_inv _ _ _ _ ψ φ h21⟩
    have hL := (TensorProduct.congr (LinearEquiv.ofBijective _ hL1)
      (LinearEquiv.refl k (HomTotal A₂ P₂ M₂))).bijective
    have hR : Function.Bijective (homTotalPrecomp k (M := dgExtModule M₁ M₂) (homogExtLeft k P₂ φ)) :=
      Function.bijective_iff_has_inverse.mpr
        ⟨homTotalPrecomp k (M := dgExtModule M₁ M₂) (homogExtLeft k P₂ ψ),
         hpre_inv _ _ _ _ _ _ (TensorProduct.ext' fun x y ↦ by
          change φ.val (ψ.val x) ⊗ₜ[k] y = x ⊗ₜ[k] y
          exact congrArg (· ⊗ₜ[k] y) (LinearMap.congr_fun h12 x)),
         hpre_inv _ _ _ _ _ _ (TensorProduct.ext' fun x y ↦ by
          change ψ.val (φ.val x) ⊗ₜ[k] y = x ⊗ₜ[k] y
          exact congrArg (· ⊗ₜ[k] y) (LinearMap.congr_fun h21 x))⟩
    have hkp0 : koszulPower (homTotalMod k P₂ M₂) 0 = LinearMap.id :=
      koszulPower_homTotal_zero k P₂ M₂
    have hcomp := hR.comp ih
    have heq : (⇑(homTotalPrecomp k (M := dgExtModule M₁ M₂) (homogExtLeft k P₂ φ)) ∘
          ⇑(extHomMap k K M₁ P₂ M₂)) =
        (⇑(extHomMap k L M₁ P₂ M₂) ∘ ⇑(TensorProduct.map (homTotalPrecomp k φ) LinearMap.id)) :=
      funext fun z ↦ by have h := extHomMap_precomp_left k P₂ M₂ φ z; rwa [hkp0] at h
    rw [heq] at hcomp
    exact ⟨fun x y hxy ↦ by
      obtain ⟨x', rfl⟩ := hL.2 x; obtain ⟨y', rfl⟩ := hL.2 y
      exact congrArg _ (hcomp.1 hxy),
     fun w ↦ by obtain ⟨z, hz⟩ := hcomp.2 w; exact ⟨_, hz⟩⟩

/-- **Exterior-product Hom Künneth isomorphism**: for finite vertex-cell modules `P₁, P₂`,
`extHomMap : Hom^•(P₁, M₁) ⊗_k Hom^•(P₂, M₂) → Hom^•(P₁ ⊠ P₂, M₁ ⊠ M₂)` is bijective. -/
theorem extHomMap_bijective (B₁ B₂ : FiniteDirectedDGA k)
    {P₁ : DifferentialGradedModule.{0, 0, 0} B₁.toDGA} (hP₁ : B₁.HasFiniteVertexCell P₁)
    {P₂ : DifferentialGradedModule.{0, 0, 0} B₂.toDGA} (hP₂ : B₂.HasFiniteVertexCell P₂)
    (M₁ : DifferentialGradedModule.{0, 0, 0} B₁.toDGA)
    (M₂ : DifferentialGradedModule.{0, 0, 0} B₂.toDGA) :
    Function.Bijective (extHomMap k P₁ M₁ P₂ M₂) :=
  extHomMap_bijective_of_left k B₁ hP₁ M₁ P₂ M₂ fun u ↦
    extHomMap_bijective_swap k P₂ M₂ (B₁.vertexProj u) M₁
      (extHomMap_bijective_of_left k B₂ hP₂ M₂ (B₁.vertexProj u) M₁ fun v ↦
        extHomMap_bijective_swap k (B₁.vertexProj u) M₁ (B₂.vertexProj v) M₂
          (extHomMap_bijective_vertexProj k B₁ B₂ u v M₁ M₂))

/-- Canonical isomorphism `(toDerivedCategory' A).obj (shift N l) ≅ ((toDerivedCategory' A).obj N)⟦l⟧`. -/
def toDerivedShiftIso {A : DifferentialGradedAlgebra.{0, 0} k}
    (N : DifferentialGradedModule.{0, 0, 0} A) (l : ℤ) :
    (toDerivedCategory' A).obj (DifferentialGradedModule.shift N l) ≅
      ((toDerivedCategory' A).obj N)⟦l⟧ :=
  ((quasiIsomorphisms' A).Q.mapIso
      (eqToIso (General.toHomotopyCategory_obj_shift A N l))) ≪≫
    ((quasiIsomorphisms' A).Q.commShiftIso (A := ℤ) l).app ((toHomotopyCategory A).obj N)

private lemma gradedSign_eq_negOnePow (l : ℤ) :
    (gradedSign (R := k) l : k) = ((l.negOnePow : ℤ) : k) := by
  simp only [gradedSign, Int.negOnePow_def]
  cases l with
  | ofNat n => simp [Int.negOnePow_def]
  | negSucc n => simp [Int.negOnePow_def]

/-- Bridge between cocycles/coboundaries of `homTotalMod k P N` and derived maps `P → N⟦l⟧`
when `P` is left-orthogonal to acyclic modules. -/
lemma homTotalMod_cocycle_subsingleton_iff {A : DifferentialGradedAlgebra.{0, 0} k}
    {P N : DifferentialGradedModule.{0, 0, 0} A}
    (hP : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P)) (l : ℤ) :
    (∀ f : HomogeneousMap A P N l, homogeneousMapDifferential A f = 0 →
      ∃ g : HomogeneousMap A P N (l - 1),
        (homogeneousMapDifferential A g).val = f.val) ↔
      Subsingleton ((toDerivedCategory' A).obj P ⟶ ((toDerivedCategory' A).obj N)⟦l⟧) := by
  letI := P.rmodule; letI := N.rmodule
  letI := P.isScalarTower; letI := N.isScalarTower
  have hsh := toDerivedShiftIso k N l
  have hsq : ∀ (m : ℤ) (x : N.M), m.negOnePow • (m.negOnePow • x) = x := fun m x ↦ by
    rw [smul_smul, ← Int.negOnePow_add, show m + m = 2 * m by ring,
      Int.negOnePow_even _ ⟨m, by ring⟩, one_smul]
  constructor
  · intro hex
    refine ⟨fun a b ↦ ?_⟩
    suffices h0 : ∀ u : (toDerivedCategory' A).obj P ⟶
        (toDerivedCategory' A).obj (DifferentialGradedModule.shift N l), u = 0 by
      have ha := h0 (a ≫ hsh.inv)
      have hb := h0 (b ≫ hsh.inv)
      exact (cancel_mono hsh.inv).mp (ha.trans hb.symm)
    intro u
    obtain ⟨φ, rfl⟩ := exists_map_eq hP u
    let f : HomogeneousMap A P N l :=
      ⟨φ.toFun, fun n x hx ↦ φ.map_grading n x hx, fun a x ↦ φ.map_smul x a⟩
    have hf0 : homogeneousMapDifferential A f = 0 := by
      apply Subtype.ext; apply LinearMap.ext; intro x
      rw [homogeneousMapDifferential_val]
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.zero_apply]
      have hd := LinearMap.congr_fun φ.map_d x
      change φ.toFun (P.d x) = l.negOnePow • N.d (φ.toFun x) at hd
      rw [hd, gradedSign_eq_negOnePow, Int.cast_smul_eq_zsmul, ← Units.smul_def, hsq, sub_self]; rfl
    obtain ⟨g, hg⟩ := hex f hf0
    have h0' : (0 : (toDerivedCategory' A).obj P ⟶
        (toDerivedCategory' A).obj (DifferentialGradedModule.shift N l)) =
        (toDerivedCategory' A).map 0 :=
      (Functor.map_zero _ _ _).symm
    rw [h0']
    apply map_eq_of_homotopic
    let gLin : P.M →ₗ[MulOpposite A.A] (DifferentialGradedModule.shift N l).M :=
      { toFun := fun x ↦ (show (DifferentialGradedModule.shift N l).M from l.negOnePow • g.val x)
        map_add' := fun x y ↦ by
          change l.negOnePow • g.val (x + y) = l.negOnePow • g.val x + l.negOnePow • g.val y
          rw [map_add, smul_add]
        map_smul' := fun a x ↦ MulOpposite.rec' (fun a' ↦ by
          change l.negOnePow • g.val (op a' • x) = op a' • (l.negOnePow • g.val x)
          rw [g.2.2 a' x, smul_comm]) a }
    refine ⟨⟨gLin, fun n x hx ↦ by
        have hm := g.2.1 n x hx
        change l.negOnePow • g.val x ∈ N.grading (n - 1 + l)
        rw [Units.smul_def, ← Int.cast_smul_eq_zsmul k]
        exact (N.grading _).smul_mem _ (by rwa [show n - 1 + l = n + (l - 1) by omega]), fun x ↦ by
      have hgx := LinearMap.congr_fun hg x
      rw [homogeneousMapDifferential_val] at hgx
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hgx
      change f.val x - 0 = l.negOnePow • N.d (l.negOnePow • g.val x) + l.negOnePow • g.val (P.d x)
      rw [sub_zero, ← hgx,
        show N.d (l.negOnePow • g.val x) = l.negOnePow • N.d (g.val x) from by
          rw [Units.smul_def, map_zsmul, ← Units.smul_def],
        hsq, gradedSign_eq_negOnePow, Int.cast_smul_eq_zsmul, ← Units.smul_def,
        show (l - 1).negOnePow = -l.negOnePow from by
          rw [show l - 1 = l + -1 by omega, Int.negOnePow_add, Int.negOnePow_neg,
            Int.negOnePow_one, mul_neg, mul_one],
        Units.neg_smul, sub_neg_eq_add]⟩⟩
  · intro hsub f hf0
    let φ : P ⟶ DifferentialGradedModule.shift N l :=
      { toFun := f.val
        map_smul := fun x a ↦ f.2.2 a x
        map_grading := fun n x hx ↦ f.2.1 n x hx
        map_d := LinearMap.ext fun x ↦ by
          have hfx := LinearMap.congr_fun (congrArg Subtype.val hf0) x
          rw [homogeneousMapDifferential_val] at hfx
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
            LinearMap.zero_apply] at hfx
          change f.val (P.d x) = l.negOnePow • N.d (f.val x)
          have heq := sub_eq_zero.mp hfx
          rw [heq, gradedSign_eq_negOnePow, Int.cast_smul_eq_zsmul, ← Units.smul_def, hsq] }
    have hmeq : (toDerivedCategory' A).map φ = (toDerivedCategory' A).map 0 :=
      (cancel_mono hsh.hom).mp (hsub.elim _ _)
    obtain ⟨htpy⟩ := homotopic_of_map_eq hP hmeq
    let hLin : P.M →ₗ[k] N.M :=
      { toFun := fun x ↦ l.negOnePow • htpy.toLinearMap x
        map_add' := fun x y ↦ by rw [map_add, smul_add]
        map_smul' := fun r x ↦ by
          change l.negOnePow • htpy.toLinearMap (r • x) = r • (l.negOnePow • htpy.toLinearMap x)
          rw [← algebraMap_smul (MulOpposite A.A) r x, htpy.toLinearMap.map_smul,
            algebraMap_smul, smul_comm] }
    refine ⟨⟨hLin, fun n x hx ↦ by
        have hm := htpy.map_grading n x hx
        change l.negOnePow • htpy.toLinearMap x ∈ N.grading (n + (l - 1))
        rw [Units.smul_def, ← Int.cast_smul_eq_zsmul k]
        exact (N.grading _).smul_mem _ (by rwa [show n + (l - 1) = n - 1 + l by omega]),
      fun a x ↦ by
        change l.negOnePow • htpy.toLinearMap (op a • x) = op a • (l.negOnePow • htpy.toLinearMap x)
        rw [htpy.toLinearMap.map_smul, smul_comm]⟩, LinearMap.ext fun x ↦ ?_⟩
    have hx := htpy.homotopy_eq x
    have hx' : f.val x = l.negOnePow • N.d (htpy.toLinearMap x) +
        (show N.M from htpy.toLinearMap (P.d x)) := by
      have : f.val x - 0 = l.negOnePow • N.d (htpy.toLinearMap x) +
          (show N.M from htpy.toLinearMap (P.d x)) := htpy.homotopy_eq x
      rwa [sub_zero] at this
    rw [homogeneousMapDifferential_val]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hLin,
      LinearMap.coe_mk, AddHom.coe_mk, map_smul]
    rw [hx', gradedSign_eq_negOnePow, Int.cast_smul_eq_zsmul, ← Units.smul_def, smul_smul,
      ← Int.negOnePow_add,
      (Int.negOnePow_eq_iff (l - 1 + l) 1).mpr ⟨l - 1, by ring⟩, Int.negOnePow_one,
      Units.neg_smul, one_smul, sub_neg_eq_add, Units.smul_def, map_zsmul, ← Units.smul_def]

/-- `homTotalMod k P N` is acyclic iff `Hom_{D(A)}(P, N⟦l⟧) = 0` for all `l : ℤ`
(when `P` is left-orthogonal to acyclics). -/
lemma homTotalMod_acyclic_iff {A : DifferentialGradedAlgebra.{0, 0} k}
    {P N : DifferentialGradedModule.{0, 0, 0} A}
    (hP : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P)) :
    (homTotalMod k P N).toCochainComplex.Acyclic ↔
      ∀ l : ℤ, Subsingleton ((toDerivedCategory' A).obj P ⟶ ((toDerivedCategory' A).obj N)⟦l⟧) := by
  rw [FiniteDirectedDGA.acyclic_iff_exists_d_eq]
  constructor
  · intro hac l
    refine (homTotalMod_cocycle_subsingleton_iff k hP l).mp fun f hf0 ↦ ?_
    obtain ⟨g, hg⟩ := hac (l - 1) (DirectSum.of _ l f)
      (by rw [show l - 1 + 1 = l by omega]; exact ⟨f, rfl⟩)
      (by change homTotalDifferential P N (DirectSum.of _ l f) = 0
          rw [homTotalDifferential_of, hf0, map_zero])
    obtain ⟨⟨g', rfl⟩, hdg⟩ := hg
    refine ⟨g', ?_⟩
    change homTotalDifferential P N (DirectSum.of _ (l - 1) g') = DirectSum.of _ l f at hdg
    rw [homTotalDifferential_of] at hdg
    have h1 := congrArg (fun u : HomTotal A P N ↦ u l) hdg
    rw [DirectSum.of_eq_same] at h1
    have heq : (DirectSum.of (fun r ↦ HomogeneousMap A P N r) (l - 1 + 1)
        (homogeneousMapDifferential A g')) =
        DirectSum.of _ l (homogeneousMapCongr (by omega) (homogeneousMapDifferential A g')) :=
      of_homog_congr k (by omega) _ _ rfl
    rw [heq, DirectSum.of_eq_same] at h1
    exact congrArg Subtype.val h1
  · intro hsub m z hz hdz
    obtain ⟨f, rfl⟩ := hz
    have hf0 : homogeneousMapDifferential A f = 0 := by
      change homTotalDifferential P N (DirectSum.of _ (m + 1) f) = 0 at hdz
      rw [homTotalDifferential_of] at hdz
      exact DirectSum.of_injective (m + 1 + 1) (hdz.trans (map_zero _).symm)
    obtain ⟨g, hg⟩ := (homTotalMod_cocycle_subsingleton_iff k hP (m + 1)).mpr (hsub (m + 1)) f hf0
    let g' : HomogeneousMap A P N m := homogeneousMapCongr (by omega) g
    refine ⟨DirectSum.of _ m g', ⟨g', rfl⟩, ?_⟩
    change homTotalDifferential P N (DirectSum.of _ m g') = DirectSum.of _ (m + 1) f
    rw [homTotalDifferential_of]
    congr 1; apply Subtype.ext
    rw [homogeneousMapDifferential_val]
    exact (show (homogeneousMapDifferential A g').val = (homogeneousMapDifferential A g).val by
      rw [homogeneousMapDifferential_val, homogeneousMapDifferential_val]
      simp [g', homogeneousMapCongr]).trans hg

/-- Degree-preserving bijective chain map preserves acyclicity. -/
private lemma acyclic_of_gradedChainEquiv {A B : DifferentialGradedAlgebra.{0, 0} k}
    {X : DifferentialGradedModule.{0, 0, 0} A} {Y : DifferentialGradedModule.{0, 0, 0} B}
    (φ : X.M →ₗ[k] Y.M) (hbij : Function.Bijective φ)
    (hgr : ∀ n x, x ∈ X.grading n → φ x ∈ Y.grading n)
    (hd : ∀ x, Y.d (φ x) = φ (X.d x))
    (hX : X.toCochainComplex.Acyclic) : Y.toCochainComplex.Acyclic := by
  classical
  have hinv_gr : ∀ n x, φ x ∈ Y.grading n → x ∈ X.grading n := by
    intro n x hfx
    have hdecomp : x = ∑ m ∈ (DirectSum.decompose X.grading x).support,
        (DirectSum.decompose X.grading x m : X.M) :=
      (DirectSum.sum_support_decompose X.grading x).symm
    have hzero : ∀ m ≠ n, (DirectSum.decompose X.grading x m : X.M) = 0 := by
      intro m hmn
      apply hbij.1; rw [map_zero]
      rw [hdecomp, map_sum] at hfx
      have h2 := congrArg (fun u ↦ (u m : Y.M))
        (DirectSum.decompose_of_mem Y.grading hfx)
      have h3 : ∀ s ∈ (DirectSum.decompose X.grading x).support,
          (DirectSum.decompose Y.grading (φ (DirectSum.decompose X.grading x s : X.M)) m : Y.M) =
            if s = m then φ (DirectSum.decompose X.grading x m : X.M) else 0 := by
        intro s _
        have hs := hgr s _ (DirectSum.decompose X.grading x s).2
        by_cases hsm : s = m
        · subst hsm; rw [ite_eq_left rfl]; exact DirectSum.decompose_of_mem_same Y.grading hs
        · rw [ite_eq_right hsm]; exact DirectSum.decompose_of_mem_ne Y.grading hs hsm
      have hsum : (DirectSum.decompose Y.grading
          (∑ s ∈ (DirectSum.decompose X.grading x).support,
            φ (DirectSum.decompose X.grading x s : X.M)) m : Y.M) =
          φ (DirectSum.decompose X.grading x m : X.M) := by
        rw [show (DirectSum.decompose Y.grading
            (∑ s ∈ (DirectSum.decompose X.grading x).support,
              φ (DirectSum.decompose X.grading x s : X.M)) m : Y.M) =
            ∑ s ∈ (DirectSum.decompose X.grading x).support,
              (DirectSum.decompose Y.grading (φ (DirectSum.decompose X.grading x s : X.M)) m : Y.M) from
          map_sum ((Y.grading m).subtype ∘ₗ DirectSum.component k ℤ (fun i ↦ Y.grading i) m ∘ₗ
            (DirectSum.decomposeLinearEquiv Y.grading).toLinearMap) _ _]
        by_cases hm : m ∈ (DirectSum.decompose X.grading x).support
        · rw [Finset.sum_eq_single m]
          · rw [h3 m hm, ite_eq_left rfl]
          · intro s hs hsm; rw [h3 s hs, ite_eq_right hsm]
          · intro hnm; exact absurd hm hnm
        · have hm' := DFinsupp.notMem_support_iff.mp hm
          rw [hm', ZeroMemClass.coe_zero, map_zero]
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          rw [h3 s hs, ite_eq_right (fun hsm : s = m ↦ hm (hsm ▸ hs))]
      rw [hsum, DirectSum.of_eq_of_ne (β := fun r ↦ Y.grading r) n m _ hmn,
        ZeroMemClass.coe_zero] at h2
      exact h2
    rw [hdecomp]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    by_cases hmn : m = n
    · subst hmn; exact (DirectSum.decompose X.grading x m).2
    · rw [hzero m hmn]; exact zero_mem _
  rw [FiniteDirectedDGA.acyclic_iff_exists_d_eq] at hX ⊢
  intro m y hy hdy
  obtain ⟨x, rfl⟩ := hbij.2 y
  have hx := hinv_gr (m + 1) x hy
  have hdx : X.d x = 0 := hbij.1 (by rw [← hd, hdy, map_zero])
  obtain ⟨u, hu, hdu⟩ := hX m x hx hdx
  exact ⟨φ u, hgr m u hu, by rw [hd, hdu]⟩

/-- **Künneth vanishing (left factor)**: if `M₁, M₂, N₂` are bounded and
`Hom_{D(B₁)}(M₁, N₁⟦l⟧) = 0` for all `l`, then `Hom_{D(B₁ ⊗ B₂)}(M₁ ⊠ M₂, (N₁ ⊠ N₂)⟦l⟧) = 0`. -/
theorem extHom_subsingleton_of_left (B₁ B₂ : FiniteDirectedDGA k)
    (hB₁ : ∀ q : ℤ, 0 < q → B₁.toDGA.grading q = ⊥)
    (hB₂ : ∀ q : ℤ, 0 < q → B₂.toDGA.grading q = ⊥)
    (M₁ N₁ : DifferentialGradedModule.{0, 0, 0} B₁.toDGA) [Module.Finite k M₁.M]
    (M₂ N₂ : DifferentialGradedModule.{0, 0, 0} B₂.toDGA) [Module.Finite k M₂.M]
    (hM₁ : IsBoundedDG k M₁) (hM₂ : IsBoundedDG k M₂) (hN₂ : IsBoundedDG k N₂)
    (hvan : ∀ l : ℤ, Subsingleton ((toDerivedCategory' B₁.toDGA).obj M₁ ⟶
      ((toDerivedCategory' B₁.toDGA).obj N₁)⟦l⟧)) (l : ℤ) :
    Subsingleton ((toDerivedCategory' (tensorProduct B₁.toDGA B₂.toDGA)).obj (dgExtModule M₁ M₂) ⟶
      ((toDerivedCategory' (tensorProduct B₁.toDGA B₂.toDGA)).obj (dgExtModule N₁ N₂))⟦l⟧) := by
  obtain ⟨loM₁, hiM₁, hbd₁⟩ := hM₁
  obtain ⟨loM, hiM, hM₂_bdd⟩ := hM₂
  obtain ⟨P₁, q₁, hP₁, hq₁'⟩ := exists_finiteVertexCell_qiso_of_bdd k B₁ hB₁ M₁ loM₁ hiM₁ hbd₁
  obtain ⟨P₂, q₂, hP₂, hq₂'⟩ := exists_finiteVertexCell_qiso_of_bdd k B₂ hB₂ M₂ loM hiM hM₂_bdd
  haveI hq₁ : IsIso ((toDerivedCategory' B₁.toDGA).map q₁) :=
    isIso_q_map_toHomotopyCategory_map q₁ hq₁'
  haveI hq₂ : IsIso ((toDerivedCategory' B₂.toDGA).map q₂) :=
    isIso_q_map_toHomotopyCategory_map q₂ hq₂'
  have hP₁_orth := hP₁.leftOrthogonal_acyclic
  have hP₂_orth := hP₂.leftOrthogonal_acyclic
  have hP12_orth := (hasFiniteVertexCell_dgExtModule B₁ B₂ hP₁ hP₂).leftOrthogonal_acyclic
  have hq₁_iso : IsIso ((toDerivedCategory' B₁.toDGA).map q₁) := hq₁
  have hP₁_van : ∀ s : ℤ, Subsingleton ((toDerivedCategory' B₁.toDGA).obj P₁ ⟶
      ((toDerivedCategory' B₁.toDGA).obj N₁)⟦s⟧) := fun s ↦
    ⟨fun a b ↦ (cancel_epi (asIso ((toDerivedCategory' B₁.toDGA).map q₁)).inv).mp
      ((hvan s).elim _ _)⟩
  have hac1 : (homTotalMod k P₁ N₁).toCochainComplex.Acyclic :=
    (homTotalMod_acyclic_iff k hP₁_orth).mpr hP₁_van
  obtain ⟨lo, hi, hbdd2⟩ := homTotalMod_bounded k B₂ hP₂ N₂ hN₂
  have hac_ext : (dgExtModule (homTotalMod k P₁ N₁) (homTotalMod k P₂ N₂)).toCochainComplex.Acyclic :=
    acyclic_dgExtModule_left (homTotalMod k P₁ N₁) (homTotalMod k P₂ N₂) hac1 lo hi hbdd2
  have hac12 : (homTotalMod k (dgExtModule P₁ P₂) (dgExtModule N₁ N₂)).toCochainComplex.Acyclic :=
    acyclic_of_gradedChainEquiv k (extHomMap k P₁ N₁ P₂ N₂)
      (extHomMap_bijective k B₁ B₂ hP₁ hP₂ N₁ N₂)
      (fun n z hz ↦ extHomMap_mem_grading k P₁ N₁ P₂ N₂ hz)
      (fun z ↦ extHomMap_map_d k P₁ N₁ P₂ N₂ z) hac_ext
  have hP12_sub := (homTotalMod_acyclic_iff k hP12_orth).mp hac12 l
  obtain ⟨loP, hiP, hP₁_bdd⟩ := hasFiniteVertexCell_bounded k B₁ hP₁
  have hqL : IsIso ((toDerivedCategory' (tensorProduct B₁.toDGA B₂.toDGA)).map
      (dgExtMap q₁ (𝟙 M₂))) :=
    isIso_Q_map_dgExtMap_left q₁ hq₁ M₂ loM hiM hM₂_bdd
  have hqR : IsIso ((toDerivedCategory' (tensorProduct B₁.toDGA B₂.toDGA)).map
      (dgExtMap (𝟙 P₁) q₂)) :=
    isIso_Q_map_dgExtMap_right P₁ loP hiP hP₁_bdd q₂ hq₂
  haveI : IsIso ((toDerivedCategory' (tensorProduct B₁.toDGA B₂.toDGA)).map (dgExtMap q₁ q₂)) := by
    have hcomp : dgExtMap q₁ q₂ = dgExtMap (𝟙 P₁) q₂ ≫ dgExtMap q₁ (𝟙 M₂) := by
      rw [← dgExtMap_comp, Category.id_comp, Category.comp_id]
    rw [hcomp, Functor.map_comp]
    exact IsIso.comp_isIso' hqR hqL
  exact ⟨fun a b ↦ (cancel_epi ((toDerivedCategory' _).map (dgExtMap q₁ q₂))).mp
    (hP12_sub.elim _ _)⟩

/-- **Künneth vanishing (right factor)**: if `M₁, M₂, N₁` are bounded and
`Hom_{D(B₂)}(M₂, N₂⟦l⟧) = 0` for all `l`, then `Hom_{D(B₁ ⊗ B₂)}(M₁ ⊠ M₂, (N₁ ⊠ N₂)⟦l⟧) = 0`. -/
theorem extHom_subsingleton_of_right (B₁ B₂ : FiniteDirectedDGA k)
    (hB₁ : ∀ q : ℤ, 0 < q → B₁.toDGA.grading q = ⊥)
    (hB₂ : ∀ q : ℤ, 0 < q → B₂.toDGA.grading q = ⊥)
    (M₁ N₁ : DifferentialGradedModule.{0, 0, 0} B₁.toDGA) [Module.Finite k M₁.M]
    (M₂ N₂ : DifferentialGradedModule.{0, 0, 0} B₂.toDGA) [Module.Finite k M₂.M]
    (hM₁ : IsBoundedDG k M₁) (hM₂ : IsBoundedDG k M₂) (hN₁ : IsBoundedDG k N₁)
    (hvan : ∀ l : ℤ, Subsingleton ((toDerivedCategory' B₂.toDGA).obj M₂ ⟶
      ((toDerivedCategory' B₂.toDGA).obj N₂)⟦l⟧)) (l : ℤ) :
    Subsingleton ((toDerivedCategory' (tensorProduct B₁.toDGA B₂.toDGA)).obj (dgExtModule M₁ M₂) ⟶
      ((toDerivedCategory' (tensorProduct B₁.toDGA B₂.toDGA)).obj (dgExtModule N₁ N₂))⟦l⟧) := by
  obtain ⟨loM₁, hiM₁, hbd₁⟩ := hM₁
  obtain ⟨loM, hiM, hM₂_bdd⟩ := hM₂
  obtain ⟨P₁, q₁, hP₁, hq₁'⟩ := exists_finiteVertexCell_qiso_of_bdd k B₁ hB₁ M₁ loM₁ hiM₁ hbd₁
  obtain ⟨P₂, q₂, hP₂, hq₂'⟩ := exists_finiteVertexCell_qiso_of_bdd k B₂ hB₂ M₂ loM hiM hM₂_bdd
  haveI hq₁ : IsIso ((toDerivedCategory' B₁.toDGA).map q₁) :=
    isIso_q_map_toHomotopyCategory_map q₁ hq₁'
  haveI hq₂ : IsIso ((toDerivedCategory' B₂.toDGA).map q₂) :=
    isIso_q_map_toHomotopyCategory_map q₂ hq₂'
  have hP₁_orth := hP₁.leftOrthogonal_acyclic
  have hP₂_orth := hP₂.leftOrthogonal_acyclic
  have hP12_orth := (hasFiniteVertexCell_dgExtModule B₁ B₂ hP₁ hP₂).leftOrthogonal_acyclic
  have hq₂_iso : IsIso ((toDerivedCategory' B₂.toDGA).map q₂) := hq₂
  have hP₂_van : ∀ s : ℤ, Subsingleton ((toDerivedCategory' B₂.toDGA).obj P₂ ⟶
      ((toDerivedCategory' B₂.toDGA).obj N₂)⟦s⟧) := fun s ↦
    ⟨fun a b ↦ (cancel_epi (asIso ((toDerivedCategory' B₂.toDGA).map q₂)).inv).mp
      ((hvan s).elim _ _)⟩
  have hac2 : (homTotalMod k P₂ N₂).toCochainComplex.Acyclic :=
    (homTotalMod_acyclic_iff k hP₂_orth).mpr hP₂_van
  obtain ⟨lo, hi, hbdd1⟩ := homTotalMod_bounded k B₁ hP₁ N₁ hN₁
  have hac_sw := acyclic_dgExtModule_left (homTotalMod k P₂ N₂) (homTotalMod k P₁ N₁)
    hac2 lo hi hbdd1
  have sIso := dgExtModule_swap_iso (homTotalMod k P₂ N₂) (homTotalMod k P₁ N₁)
  have hac_ext : (dgExtModule (homTotalMod k P₁ N₁) (homTotalMod k P₂ N₂)).toCochainComplex.Acyclic :=
    acyclic_of_gradedChainEquiv k sIso.hom.toFun
      (Function.bijective_iff_has_inverse.mpr ⟨sIso.inv.toFun,
        fun w ↦ dgIso_hom_inv_apply k sIso w,
        fun w ↦ dgIso_inv_hom_apply k sIso w⟩)
      (fun n x hx ↦ sIso.hom.map_grading n x hx)
      (fun x ↦ (LinearMap.congr_fun sIso.hom.map_d x).symm) hac_sw
  have hac12 : (homTotalMod k (dgExtModule P₁ P₂) (dgExtModule N₁ N₂)).toCochainComplex.Acyclic :=
    acyclic_of_gradedChainEquiv k (extHomMap k P₁ N₁ P₂ N₂)
    (extHomMap_bijective k B₁ B₂ hP₁ hP₂ N₁ N₂)
    (fun n z hz ↦ extHomMap_mem_grading k P₁ N₁ P₂ N₂ hz)
    (fun z ↦ extHomMap_map_d k P₁ N₁ P₂ N₂ z) hac_ext
  have hP12_sub := (homTotalMod_acyclic_iff k hP12_orth).mp hac12 l
  obtain ⟨loP, hiP, hP₁_bdd⟩ := hasFiniteVertexCell_bounded k B₁ hP₁
  have hqL := isIso_Q_map_dgExtMap_left q₁ hq₁ M₂ loM hiM hM₂_bdd
  have hqR := isIso_Q_map_dgExtMap_right P₁ loP hiP hP₁_bdd q₂ hq₂
  haveI : IsIso ((toDerivedCategory' (tensorProduct B₁.toDGA B₂.toDGA)).map (dgExtMap q₁ q₂)) := by
    have hcomp : dgExtMap q₁ q₂ = dgExtMap (𝟙 P₁) q₂ ≫ dgExtMap q₁ (𝟙 M₂) := by
      rw [← dgExtMap_comp, Category.id_comp, Category.comp_id]
    rw [hcomp, Functor.map_comp]
    exact IsIso.comp_isIso' hqR hqL
  exact ⟨fun a b ↦ (cancel_epi ((toDerivedCategory' _).map (dgExtMap q₁ q₂))).mp
    (hP12_sub.elim _ _)⟩

/-- The inclusion `regularModule (degreeZero k k) ⟶ homTotalMod k P M` sending `c ↦ c • q`
for a DG morphism `q : P ⟶ M`. -/
def scalarHomInclusion {A : DifferentialGradedAlgebra.{0, 0} k}
    {P M : DifferentialGradedModule.{0, 0, 0} A} (q : P ⟶ M) :
    regularModule (degreeZero k k) ⟶ homTotalMod k P M :=
  let qH : HomogeneousMap A P M 0 :=
    ⟨q.toFun, fun n x hx ↦ by rw [add_zero]; exact q.map_grading n x hx,
     fun a x ↦ q.map_smul x a⟩
  { toFun := (DirectSum.lof k ℤ (fun n ↦ HomogeneousMap A P M n) 0).comp
      (LinearMap.toSpanSingleton k (HomogeneousMap A P M 0) qH)
    map_smul := fun c a ↦ by
      change DirectSum.lof k ℤ (fun n ↦ HomogeneousMap A P M n) 0 (((c : k) * (a : k)) • qH) =
        (a : k) • DirectSum.lof k ℤ (fun n ↦ HomogeneousMap A P M n) 0 ((c : k) • qH)
      rw [mul_comm, mul_smul, map_smul]
    map_grading := fun n c hc ↦ by
      by_cases hn : n = 0
      · subst hn; exact ⟨(c : k) • qH, rfl⟩
      · have hc0 : (c : k) = 0 := by
          change c ∈ degreeZeroGrading k k n at hc
          rwa [degreeZeroGrading_eq_bot k k hn, Submodule.mem_bot] at hc
        change DirectSum.lof k ℤ (fun n ↦ HomogeneousMap A P M n) 0 ((c : k) • qH) ∈ _
        rw [hc0, zero_smul, map_zero]; exact zero_mem _
    map_d := LinearMap.ext fun c ↦ by
      change DirectSum.lof k ℤ (fun n ↦ HomogeneousMap A P M n) 0 ((0 : k) • qH) =
        homTotalDifferential P M (DirectSum.lof k ℤ (fun n ↦ HomogeneousMap A P M n) 0 ((c : k) • qH))
      rw [zero_smul, map_zero, map_smul, map_smul, DirectSum.lof_eq_of, homTotalDifferential_of]
      have hdq : homogeneousMapDifferential A qH = 0 := by
        apply Subtype.ext; rw [homogeneousMapDifferential_val]; apply LinearMap.ext; intro x
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, qH,
          gradedSign_eq_negOnePow, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]
        exact sub_eq_zero.mpr (LinearMap.congr_fun q.map_d x).symm
      rw [hdq, map_zero, smul_zero] }

set_option maxHeartbeats 600000 in
/-- **Künneth scalar endomorphisms**: if `M₁, M₂` are bounded and exceptional over `k`
(`Ext^l = 0` for `l ≠ 0`, `Ext^0 = k`), then so is `M₁ ⊠ M₂`. -/
theorem extHom_diag_of_scalar (B₁ B₂ : FiniteDirectedDGA k)
    (hB₁ : ∀ q : ℤ, 0 < q → B₁.toDGA.grading q = ⊥)
    (hB₂ : ∀ q : ℤ, 0 < q → B₂.toDGA.grading q = ⊥)
    (M₁ : DifferentialGradedModule.{0, 0, 0} B₁.toDGA) [Module.Finite k M₁.M]
    (M₂ : DifferentialGradedModule.{0, 0, 0} B₂.toDGA) [Module.Finite k M₂.M]
    (hM₁ : IsBoundedDG k M₁) (hM₂ : IsBoundedDG k M₂)
    (hvan₁ : ∀ l : ℤ, l ≠ 0 → Subsingleton ((toDerivedCategory' B₁.toDGA).obj M₁ ⟶
      ((toDerivedCategory' B₁.toDGA).obj M₁)⟦l⟧))
    (hvan₂ : ∀ l : ℤ, l ≠ 0 → Subsingleton ((toDerivedCategory' B₂.toDGA).obj M₂ ⟶
      ((toDerivedCategory' B₂.toDGA).obj M₂)⟦l⟧))
    (h0₁ : Function.Bijective (fun c : k ↦ (toDerivedCategory' B₁.toDGA).map (dgSmulR k c M₁)))
    (h0₂ : Function.Bijective (fun c : k ↦ (toDerivedCategory' B₂.toDGA).map (dgSmulR k c M₂))) :
    (∀ l : ℤ, l ≠ 0 → Subsingleton
      ((toDerivedCategory' (tensorProduct B₁.toDGA B₂.toDGA)).obj (dgExtModule M₁ M₂) ⟶
        ((toDerivedCategory' (tensorProduct B₁.toDGA B₂.toDGA)).obj (dgExtModule M₁ M₂))⟦l⟧)) ∧
    Function.Bijective (fun c : k ↦
      (toDerivedCategory' (tensorProduct B₁.toDGA B₂.toDGA)).map
        (dgSmulR k c (dgExtModule M₁ M₂))) := by
  classical
  let k0 := regularModule (degreeZero k k)
  obtain ⟨loM₁, hiM₁, hbd₁⟩ := hM₁
  obtain ⟨loM, hiM, hM₂_bdd⟩ := hM₂
  obtain ⟨P₁, q₁, hP₁, hq₁'⟩ := exists_finiteVertexCell_qiso_of_bdd k B₁ hB₁ M₁ loM₁ hiM₁ hbd₁
  obtain ⟨P₂, q₂, hP₂, hq₂'⟩ := exists_finiteVertexCell_qiso_of_bdd k B₂ hB₂ M₂ loM hiM hM₂_bdd
  haveI hq₁ : IsIso ((toDerivedCategory' B₁.toDGA).map q₁) :=
    isIso_q_map_toHomotopyCategory_map q₁ hq₁'
  haveI hq₂ : IsIso ((toDerivedCategory' B₂.toDGA).map q₂) :=
    isIso_q_map_toHomotopyCategory_map q₂ hq₂'
  have hcone_qiso : ∀ (B : FiniteDirectedDGA k)
      (P M : DifferentialGradedModule.{0, 0, 0} B.toDGA) (q : P ⟶ M),
      (acyclic' B.toDGA).leftOrthogonal ((toHomotopyCategory B.toDGA).obj P) →
      IsIso ((toDerivedCategory' B.toDGA).map q) →
      (∀ l : ℤ, l ≠ 0 → Subsingleton ((toDerivedCategory' B.toDGA).obj M ⟶
        ((toDerivedCategory' B.toDGA).obj M)⟦l⟧)) →
      Function.Bijective (fun c : k ↦ (toDerivedCategory' B.toDGA).map (dgSmulR k c M)) →
      IsIso ((quasiIsomorphisms' (degreeZero k k)).Q.map
        ((toHomotopyCategory (degreeZero k k)).map (scalarHomInclusion k q))) := by
    intro B P M q hP hq hvan h0
    rw [isIso_Q_map_iff_isZero_cone, isZero_dQ_iff, FiniteDirectedDGA.acyclic_iff_exists_d_eq]
    intro m z hz hdz
    let cF := DifferentialGradedModule.cone (scalarHomInclusion k q)
    obtain ⟨⟨w, c⟩, hzw'⟩ := cF.coordinates.symm.surjective z
    have hzw : z = cF.coordinates.symm (w, c) := hzw'.symm
    have ⟨hw, hc⟩ := (cF.grading_iff (m + 1) z).mp hz
    have hw' : w ∈ (homTotalMod k P M).grading (m + 1) := by
      rw [hzw, cF.coordinates.apply_symm_apply] at hw; exact hw
    have hc' : c ∈ (DifferentialGradedModule.shift (regularModule (degreeZero k k)) 1).grading (m + 1) := by
      rw [hzw, cF.coordinates.apply_symm_apply] at hc; exact hc
    have hdw_eq : homTotalDifferential P M w +
        (scalarHomInclusion k q).toFun c = 0 := by
      have hd1 := congrArg (fun u ↦ (cF.coordinates u).1) hdz
      rw [hzw] at hd1
      change homTotalDifferential P M (cF.coordinates (cF.coordinates.symm (w, c))).1 +
          (scalarHomInclusion k q).toFun (cF.coordinates (cF.coordinates.symm (w, c))).2 = 0 at hd1
      rwa [cF.coordinates.apply_symm_apply] at hd1
    have hc_mem : (c : k) ∈ degreeZeroGrading k k (m + 2) := by
      change c ∈ (degreeZero k k).grading (m + 1 + 1) at hc'; rwa [show m + 1 + 1 = m + 2 by omega] at hc'
    obtain ⟨f, hf_eq⟩ := hw'
    by_cases hm : m + 1 = 0
    · have hc0 : c = 0 := by
        rwa [degreeZeroGrading_eq_bot k k (by omega), Submodule.mem_bot] at hc_mem
      subst hc0
      rw [map_zero, add_zero, ← hf_eq, DirectSum.lof_eq_of, homTotalDifferential_of] at hdw_eq
      have hf0 : homogeneousMapDifferential B.toDGA f = 0 :=
        DirectSum.of_injective (β := fun r ↦ HomogeneousMap B.toDGA P M r) (m + 1 + 1)
          (hdw_eq.trans (map_zero _).symm)
      have hm1 : m + 1 = 0 := hm
      let f' : HomogeneousMap B.toDGA P M 0 := homogeneousMapCongr hm1 f
      let φ : P ⟶ M :=
        { toFun := f'.val
          map_smul := fun x a ↦ f'.2.2 a x
          map_grading := fun n x hx ↦ by simpa using f'.2.1 n x hx
          map_d := LinearMap.ext fun x ↦ by
            have hfx := LinearMap.congr_fun (congrArg Subtype.val hf0) x
            rw [homogeneousMapDifferential_val] at hfx
            simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
              LinearMap.zero_apply] at hfx
            change f.val (P.d x) = M.d (f.val x)
            have heq := sub_eq_zero.mp hfx
            have hgs1 : gradedSign (R := k) (m + 1) = 1 := by
              rw [hm1, gradedSign_eq_negOnePow]; simp
            rw [heq, hgs1, one_smul] }
      obtain ⟨r, hr⟩ := h0.2 (inv ((toDerivedCategory' B.toDGA).map q) ≫ (toDerivedCategory' B.toDGA).map φ)
      have hmeq : (toDerivedCategory' B.toDGA).map (q ≫ dgSmulR k r M) =
          (toDerivedCategory' B.toDGA).map φ := by
        have hr' : (toDerivedCategory' B.toDGA).map (dgSmulR k r M) =
            inv ((toDerivedCategory' B.toDGA).map q) ≫ (toDerivedCategory' B.toDGA).map φ := hr
        rw [Functor.map_comp, hr', IsIso.hom_inv_id_assoc]
      obtain ⟨htpy⟩ := homotopic_of_map_eq hP hmeq
      letI := P.rmodule; letI := M.rmodule; letI := P.isScalarTower; letI := M.isScalarTower
      let gLin : P.M →ₗ[k] M.M :=
        { toFun := fun x ↦ -(htpy.toLinearMap x)
          map_add' := fun x y ↦ by rw [map_add, neg_add]
          map_smul' := fun s x ↦ by
            change -(htpy.toLinearMap (s • x)) = s • -(htpy.toLinearMap x)
            rw [← algebraMap_smul (MulOpposite B.toDGA.A) s x, htpy.toLinearMap.map_smul,
              algebraMap_smul, smul_neg] }
      let g : HomogeneousMap B.toDGA P M m :=
        ⟨gLin, fun n x hx ↦ by
          have := (M.grading (n - 1)).neg_mem (htpy.map_grading n x hx)
          rwa [show n - 1 = n + m by omega] at this,
         fun a x ↦ by
          change -(htpy.toLinearMap (op a • x)) = op a • -(htpy.toLinearMap x)
          rw [htpy.toLinearMap.map_smul, smul_neg]⟩
      refine ⟨cF.coordinates.symm (DirectSum.of _ m g, r),
        (cF.grading_iff m _).mpr (by
          rw [cF.coordinates.apply_symm_apply]
          refine ⟨⟨g, rfl⟩, ?_⟩
          change r ∈ degreeZeroGrading k k (m + 1)
          rw [hm1]; exact trivial), ?_⟩
      apply cF.coordinates.injective
      rw [hzw, cF.coordinates.apply_symm_apply]; apply Prod.ext
      · change homTotalDifferential P M (DirectSum.of _ m g) +
            (scalarHomInclusion k q).toFun r = w
        rw [← hf_eq, DirectSum.lof_eq_of, homTotalDifferential_of]
        have h1 : (scalarHomInclusion k q).toFun r = DirectSum.of _ (m + 1)
            (homogeneousMapCongr hm1.symm (r • ⟨q.toFun, fun n x hx ↦ by
              rw [add_zero]; exact q.map_grading n x hx, fun a x ↦ q.map_smul x a⟩)) := by
          change DirectSum.of _ 0 _ = _
          exact of_homog_congr k (by omega) _ _ rfl
        rw [h1, ← map_add]
        refine congrArg (DirectSum.of (fun s ↦ HomogeneousMap B.toDGA P M s) (m + 1))
          (Subtype.ext (LinearMap.ext fun x ↦ ?_))
        change (homogeneousMapDifferential B.toDGA g).val x + r • q.toFun x = f.val x
        rw [homogeneousMapDifferential_val]
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          homogeneousMapCongr, g, gLin, LinearMap.coe_mk, AddHom.coe_mk, map_neg,
          show m = -1 by omega, gradedSign_eq_negOnePow, Int.negOnePow_neg, Int.negOnePow_one,
          Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul,
          neg_neg, sub_eq_add_neg]
        change M.d (-(htpy.toLinearMap x)) + -(htpy.toLinearMap (P.d x)) + r • q.toFun x = f.val x
        rw [map_neg]
        have hx := htpy.homotopy_eq x
        change r • q.toFun x - f.val x = M.d (htpy.toLinearMap x) + htpy.toLinearMap (P.d x) at hx
        rw [show -(M.d (htpy.toLinearMap x)) + -(htpy.toLinearMap (P.d x)) =
          -(M.d (htpy.toLinearMap x) + htpy.toLinearMap (P.d x)) by abel, ← hx]
        abel
      · change -((regularModule (degreeZero k k)).d
            (cF.coordinates (cF.coordinates.symm (DirectSum.of _ m g, r))).2) = 0
        rw [cF.coordinates.apply_symm_apply]
        change -(0 : k) = 0; simp
    · by_cases hm2 : m + 2 = 0
      · rw [← hf_eq, DirectSum.lof_eq_of, homTotalDifferential_of] at hdw_eq
        have h1 : (scalarHomInclusion k q).toFun c = DirectSum.of _ (m + 1 + 1)
            (homogeneousMapCongr (show (0 : ℤ) = m + 1 + 1 by omega) (c • ⟨q.toFun, fun n x hx ↦ by
              rw [add_zero]; exact q.map_grading n x hx, fun a x ↦ q.map_smul x a⟩)) := by
          change DirectSum.of _ 0 _ = _
          exact of_homog_congr k (by omega) _ _ rfl
        rw [h1, ← map_add] at hdw_eq
        have hsum0 := DirectSum.of_injective
          (β := fun r ↦ HomogeneousMap B.toDGA P M r) (m + 1 + 1) (hdw_eq.trans (map_zero _).symm)
        have hq_htpy : (toDerivedCategory' B.toDGA).map (q ≫ dgSmulR k c M) =
            (toDerivedCategory' B.toDGA).map 0 := by
          apply map_eq_of_homotopic
          letI := P.rmodule; letI := M.rmodule; letI := P.isScalarTower; letI := M.isScalarTower
          let fLin : P.M →ₗ[MulOpposite B.toDGA.A] M.M :=
            LinearMap.mk (AddMonoidHom.mk' (fun x ↦ -(f.val x)) (fun x y ↦ by rw [map_add, neg_add]))
              (fun a x ↦ MulOpposite.rec' (fun a' ↦ by
                change -(f.val (op a' • x)) = op a' • -(f.val x); rw [f.2.2 a' x, smul_neg]) a)
          refine ⟨⟨fLin, fun n x hx ↦ by
              have := (M.grading (n + (m + 1))).neg_mem (f.2.1 n x hx)
              rwa [show n + (m + 1) = n - 1 by omega] at this, fun x ↦ by
            have hx := LinearMap.congr_fun (congrArg Subtype.val hsum0) x
            change (homogeneousMapDifferential B.toDGA f).val x + c • q.toFun x = 0 at hx
            rw [homogeneousMapDifferential_val] at hx
            simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
              LinearMap.zero_apply, homogeneousMapCongr,
              show m + 1 = -1 by omega, gradedSign_eq_negOnePow, Int.negOnePow_neg,
              Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
              neg_one_smul, sub_neg_eq_add] at hx
            change M.d (f.val x) + f.val (P.d x) + c • q.toFun x = 0 at hx
            change c • q.toFun x - 0 = M.d (-(f.val x)) + -(f.val (P.d x))
            rw [sub_zero, map_neg, eq_neg_of_add_eq_zero_right hx, neg_add]⟩⟩
        have hc0 : c = 0 := by
          apply h0.1; dsimp only
          rw [show (toDerivedCategory' B.toDGA).map (dgSmulR k 0 M) = 0 from by
            rw [show dgSmulR k 0 M = 0 from DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦
              zero_smul k _)]; exact Functor.map_zero _ _ _]
          apply (cancel_epi ((toDerivedCategory' B.toDGA).map q)).mp
          rw [← Functor.map_comp, hq_htpy, Functor.map_zero, comp_zero]
        subst hc0
        rw [zero_smul, map_zero, add_zero] at hdw_eq
        have hf0 : homogeneousMapDifferential B.toDGA f = 0 :=
          DirectSum.of_injective (β := fun r ↦ HomogeneousMap B.toDGA P M r) (m + 1 + 1)
            (hdw_eq.trans (map_zero _).symm)
        have hPvan : Subsingleton ((toDerivedCategory' B.toDGA).obj P ⟶
            ((toDerivedCategory' B.toDGA).obj M)⟦m + 1⟧) :=
          ⟨fun a b ↦ (cancel_epi (asIso ((toDerivedCategory' B.toDGA).map q)).inv).mp
            ((hvan (m + 1) hm).elim _ _)⟩
        obtain ⟨g, hg⟩ := (homTotalMod_cocycle_subsingleton_iff k hP (m + 1)).mpr hPvan f hf0
        let g' : HomogeneousMap B.toDGA P M m := homogeneousMapCongr (by omega) g
        refine ⟨cF.coordinates.symm (DirectSum.of _ m g', 0),
          (cF.grading_iff m _).mpr (by
            rw [cF.coordinates.apply_symm_apply]; exact ⟨⟨g', rfl⟩, zero_mem _⟩), ?_⟩
        apply cF.coordinates.injective; rw [hzw, cF.coordinates.apply_symm_apply]; apply Prod.ext
        · change homTotalDifferential P M (DirectSum.of _ m g') +
              (scalarHomInclusion k q).toFun 0 = w
          rw [map_zero, add_zero, ← hf_eq, DirectSum.lof_eq_of, homTotalDifferential_of]
          congr 1; apply Subtype.ext
          exact (show (homogeneousMapDifferential B.toDGA g').val =
            (homogeneousMapDifferential B.toDGA g).val by
              rw [homogeneousMapDifferential_val, homogeneousMapDifferential_val]
              simp [g', homogeneousMapCongr]).trans hg
        · change -((regularModule (degreeZero k k)).d
              (cF.coordinates (cF.coordinates.symm (DirectSum.of _ m g', 0))).2) = 0
          rw [cF.coordinates.apply_symm_apply]; simp
      · have hc0 : c = 0 := by
          rwa [degreeZeroGrading_eq_bot k k hm2, Submodule.mem_bot] at hc_mem
        subst hc0
        rw [map_zero, add_zero, ← hf_eq, DirectSum.lof_eq_of, homTotalDifferential_of] at hdw_eq
        have hf0 : homogeneousMapDifferential B.toDGA f = 0 :=
          DirectSum.of_injective (β := fun r ↦ HomogeneousMap B.toDGA P M r) (m + 1 + 1)
            (hdw_eq.trans (map_zero _).symm)
        have hPvan : Subsingleton ((toDerivedCategory' B.toDGA).obj P ⟶
            ((toDerivedCategory' B.toDGA).obj M)⟦m + 1⟧) :=
          ⟨fun a b ↦ (cancel_epi (asIso ((toDerivedCategory' B.toDGA).map q)).inv).mp
            ((hvan (m + 1) hm).elim _ _)⟩
        obtain ⟨g, hg⟩ := (homTotalMod_cocycle_subsingleton_iff k hP (m + 1)).mpr hPvan f hf0
        let g' : HomogeneousMap B.toDGA P M m := homogeneousMapCongr (by omega) g
        refine ⟨cF.coordinates.symm (DirectSum.of _ m g', 0),
          (cF.grading_iff m _).mpr (by
            rw [cF.coordinates.apply_symm_apply]; exact ⟨⟨g', rfl⟩, zero_mem _⟩), ?_⟩
        apply cF.coordinates.injective; rw [hzw, cF.coordinates.apply_symm_apply]; apply Prod.ext
        · change homTotalDifferential P M (DirectSum.of _ m g') +
              (scalarHomInclusion k q).toFun 0 = w
          rw [map_zero, add_zero, ← hf_eq, DirectSum.lof_eq_of, homTotalDifferential_of]
          congr 1; apply Subtype.ext
          exact (show (homogeneousMapDifferential B.toDGA g').val =
            (homogeneousMapDifferential B.toDGA g).val by
              rw [homogeneousMapDifferential_val, homogeneousMapDifferential_val]
              simp [g', homogeneousMapCongr]).trans hg
        · change -((regularModule (degreeZero k k)).d
              (cF.coordinates (cF.coordinates.symm (DirectSum.of _ m g', 0))).2) = 0
          rw [cF.coordinates.apply_symm_apply]; simp
  have hu₁ := hcone_qiso B₁ P₁ M₁ q₁ hP₁.leftOrthogonal_acyclic hq₁ hvan₁ h0₁
  have hu₂ := hcone_qiso B₂ P₂ M₂ q₂ hP₂.leftOrthogonal_acyclic hq₂ hvan₂ h0₂
  have hk0_bdd : ∀ q : ℤ, q < 0 ∨ 0 < q → k0.grading q = ⊥ := fun q hq ↦
    degreeZeroGrading_eq_bot k k (by omega)
  obtain ⟨lo2, hi2, h2_bdd⟩ := homTotalMod_bounded k B₂ hP₂ M₂ ⟨loM, hiM, hM₂_bdd⟩
  have huL := isIso_Q_map_dgExtMap_left (scalarHomInclusion k q₁) hu₁ k0 0 0 hk0_bdd
  have huR := isIso_Q_map_dgExtMap_right (homTotalMod k P₁ M₁)
    (homTotalMod_bounded k B₁ hP₁ M₁ ⟨loM₁, hiM₁, hbd₁⟩).choose
    (homTotalMod_bounded k B₁ hP₁ M₁ ⟨loM₁, hiM₁, hbd₁⟩).choose_spec.choose
    (homTotalMod_bounded k B₁ hP₁ M₁ ⟨loM₁, hiM₁, hbd₁⟩).choose_spec.choose_spec
    (scalarHomInclusion k q₂) hu₂
  haveI hu12 : IsIso ((quasiIsomorphisms' (tensorProduct (degreeZero k k) (degreeZero k k))).Q.map
      ((toHomotopyCategory _).map
        (dgExtMap (scalarHomInclusion k q₁) (scalarHomInclusion k q₂)))) := by
    have hcomp : dgExtMap (scalarHomInclusion k q₁) (scalarHomInclusion k q₂) =
        dgExtMap (scalarHomInclusion k q₁) (𝟙 k0) ≫
          dgExtMap (𝟙 (homTotalMod k P₁ M₁)) (scalarHomInclusion k q₂) := by
      rw [← dgExtMap_comp, Category.comp_id, Category.id_comp]
    rw [hcomp, Functor.map_comp, Functor.map_comp]
    exact IsIso.comp_isIso' huL huR
  have hu12_cone : (coneModule (dgExtMap (scalarHomInclusion k q₁)
      (scalarHomInclusion k q₂))).toCochainComplex.Acyclic :=
    (isZero_dQ_iff _).mp ((isIso_Q_map_iff_isZero_cone _).mp hu12)
  have hext_q : extHomMap k P₁ M₁ P₂ M₂
      ((dgExtMap (scalarHomInclusion k q₁) (scalarHomInclusion k q₂)).toFun
        ((1 : k) ⊗ₜ[k] (1 : k))) =
      DirectSum.of _ 0 ⟨(dgExtMap q₁ q₂).toFun,
        fun n x hx ↦ by rw [add_zero]; exact (dgExtMap q₁ q₂).map_grading n x hx,
        fun a x ↦ (dgExtMap q₁ q₂).map_smul x a⟩ := by
    change extHomMap k P₁ M₁ P₂ M₂ (DirectSum.of _ 0 _ ⊗ₜ[k] DirectSum.of _ 0 _) = _
    rw [extHomMap_of_tmul_of]
    refine of_homog_congr k (by omega) _ _ (TensorProduct.ext' fun x y ↦ ?_)
    change ((1 : k) • q₁.toFun (koszulPower P₁ 0 x)) ⊗ₜ[k] ((1 : k) • q₂.toFun y) =
      q₁.toFun x ⊗ₜ[k] q₂.toFun y
    have hk0 : koszulPower P₁ 0 x = x := by
      induction x using DirectSum.Decomposition.inductionOn P₁.grading with
      | zero => simp only [map_zero]
      | add a b ha hb => simp only [map_add, ha, hb]
      | @homogeneous r a => simpa using koszulPower_apply_coe P₁ 0 r a
    rw [hk0, one_smul, one_smul]
  have hP12_orth := (hasFiniteVertexCell_dgExtModule B₁ B₂ hP₁ hP₂).leftOrthogonal_acyclic
  obtain ⟨loP, hiP, hP₁_bdd⟩ := hasFiniteVertexCell_bounded k B₁ hP₁
  haveI hq12_iso : IsIso ((toDerivedCategory' (tensorProduct B₁.toDGA B₂.toDGA)).map
      (dgExtMap q₁ q₂)) := by
    have hcomp : dgExtMap q₁ q₂ = dgExtMap (𝟙 P₁) q₂ ≫ dgExtMap q₁ (𝟙 M₂) := by
      rw [← dgExtMap_comp, Category.id_comp, Category.comp_id]
    rw [hcomp, Functor.map_comp]
    exact IsIso.comp_isIso' (isIso_Q_map_dgExtMap_right P₁ loP hiP hP₁_bdd q₂ hq₂)
      (isIso_Q_map_dgExtMap_left q₁ hq₁ M₂ loM hiM hM₂_bdd)
  have hext_bij := extHomMap_bijective k B₁ B₂ hP₁ hP₂ M₁ M₂
  have hext_gr := fun {n z} ↦ extHomMap_mem_grading k P₁ M₁ P₂ M₂ (n := n) (z := z)
  have hext_d := extHomMap_map_d k P₁ M₁ P₂ M₂
  have hinv_gr : ∀ n x, extHomMap k P₁ M₁ P₂ M₂ x ∈
      (homTotalMod k (dgExtModule P₁ P₂) (dgExtModule M₁ M₂)).grading n →
      x ∈ (dgExtModule (homTotalMod k P₁ M₁) (homTotalMod k P₂ M₂)).grading n := by
    let X := dgExtModule (homTotalMod k P₁ M₁) (homTotalMod k P₂ M₂)
    let Y := homTotalMod k (dgExtModule P₁ P₂) (dgExtModule M₁ M₂)
    letI : DirectSum.Decomposition X.grading := X.decomposition
    letI : DirectSum.Decomposition Y.grading := Y.decomposition
    intro n x hfx
    let x' : X.M := x
    change x' ∈ X.grading n
    rw [← DirectSum.sum_support_decompose X.grading x']
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    by_cases hmn : m = n
    · subst hmn; exact (DirectSum.decompose X.grading x' m).2
    · suffices (DirectSum.decompose X.grading x' m : X.M) = 0 by rw [this]; exact zero_mem _
      apply hext_bij.1
      refine Eq.trans ?_ (map_zero (extHomMap k P₁ M₁ P₂ M₂)).symm
      have hdecomp : x' = ∑ s ∈ (DirectSum.decompose X.grading x').support,
          (DirectSum.decompose X.grading x' s : X.M) :=
        (DirectSum.sum_support_decompose X.grading x').symm
      let fExt : X.M →ₗ[k] Y.M := extHomMap k P₁ M₁ P₂ M₂
      have hfx' : ∑ s ∈ (DirectSum.decompose X.grading x').support,
          fExt (DirectSum.decompose X.grading x' s : X.M) ∈ Y.grading n := by
        rw [← map_sum fExt]
        exact (congrArg (fun u ↦ fExt u ∈ Y.grading n) hdecomp).mp hfx
      have h2 := congrArg (fun u ↦ (u m : Y.M)) (DirectSum.decompose_of_mem Y.grading hfx')
      rw [show (DirectSum.decompose Y.grading
          (∑ s ∈ (DirectSum.decompose X.grading x').support,
            fExt (DirectSum.decompose X.grading x' s : X.M)) m : Y.M) =
          ∑ s ∈ (DirectSum.decompose X.grading x').support,
            (DirectSum.decompose Y.grading (extHomMap k P₁ M₁ P₂ M₂
              (DirectSum.decompose X.grading x' s : X.M)) m : Y.M) from
        map_sum ((Y.grading m).subtype ∘ₗ DirectSum.component k ℤ (fun i ↦ Y.grading i) m ∘ₗ
          (DirectSum.decomposeLinearEquiv Y.grading).toLinearMap) _ _] at h2
      have h3 : ∀ s ∈ (DirectSum.decompose X.grading x').support,
          (DirectSum.decompose Y.grading (extHomMap k P₁ M₁ P₂ M₂
            (DirectSum.decompose X.grading x' s : X.M)) m : Y.M) =
            if s = m then extHomMap k P₁ M₁ P₂ M₂ (DirectSum.decompose X.grading x' m : X.M)
            else 0 := by
        intro s _
        have hs := hext_gr (DirectSum.decompose X.grading x' s).2
        by_cases hsm : s = m
        · subst hsm; rw [ite_eq_left rfl]; exact DirectSum.decompose_of_mem_same Y.grading hs
        · rw [ite_eq_right hsm]; exact DirectSum.decompose_of_mem_ne Y.grading hs hsm
      rw [DirectSum.of_eq_of_ne (β := fun r ↦ Y.grading r) n m _ hmn, ZeroMemClass.coe_zero] at h2
      by_cases hm : m ∈ (DirectSum.decompose X.grading x').support
      · rw [Finset.sum_eq_single m (fun s hs hsm ↦ by rw [h3 s hs, ite_eq_right hsm])
          (fun hnm ↦ absurd hm hnm), h3 m hm, ite_eq_left rfl] at h2
        exact h2
      · rw [DFinsupp.notMem_support_iff] at hm
        rw [hm, ZeroMemClass.coe_zero]; exact map_zero fExt
  have hk00_deg0 : ∀ m : ℤ, m ≠ 0 → (dgExtModule k0 k0).grading m = ⊥ := fun m hm ↦ by
    refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
    refine Submodule.span_induction (p := fun u _ ↦ (u : k ⊗[k] k) = 0) ?_ rfl
      (fun u v _ _ hu hv ↦ by rw [hu, hv, add_zero])
      (fun r u _ hu ↦ by rw [hu, smul_zero]) hx
    rintro _ ⟨a, b, u, v, hu, hv, hab, rfl⟩
    by_cases ha : a = 0
    · subst ha
      have hv0 : (v : k) = 0 := by
        change v ∈ degreeZeroGrading k k b at hv
        rwa [degreeZeroGrading_eq_bot k k (by omega), Submodule.mem_bot] at hv
      exact (congrArg (u ⊗ₜ[k] ·) hv0).trans (TensorProduct.tmul_zero _ _)
    · have hu0 : (u : k) = 0 := by
        change u ∈ degreeZeroGrading k k a at hu
        rwa [degreeZeroGrading_eq_bot k k ha, Submodule.mem_bot] at hu
      exact (congrArg (· ⊗ₜ[k] v) hu0).trans (TensorProduct.zero_tmul _ _)
  have hk00_eq_smul : ∀ t : k ⊗[k] k, t = (TensorProduct.lid k k t) • ((1 : k) ⊗ₜ[k] (1 : k)) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, add_smul, ← ha, ← hb]
    | tmul a b =>
      rw [TensorProduct.lid_tmul, smul_eq_mul, mul_comm, mul_smul, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one, TensorProduct.smul_tmul', TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  let φ0 := dgExtMap (scalarHomInclusion k q₁) (scalarHomInclusion k q₂)
  let cF := DifferentialGradedModule.cone φ0
  have hq12_cone_ex := (FiniteDirectedDGA.acyclic_iff_exists_d_eq (coneModule φ0)).mp hu12_cone
  constructor
  · intro l hl
    suffices hPsub : Subsingleton ((toDerivedCategory' (tensorProduct B₁.toDGA B₂.toDGA)).obj
        (dgExtModule P₁ P₂) ⟶
        ((toDerivedCategory' (tensorProduct B₁.toDGA B₂.toDGA)).obj (dgExtModule M₁ M₂))⟦l⟧) from
      ⟨fun a b ↦ (cancel_epi ((toDerivedCategory' _).map (dgExtMap q₁ q₂))).mp
        (hPsub.elim _ _)⟩
    refine (homTotalMod_cocycle_subsingleton_iff k hP12_orth l).mp fun f hf0 ↦ ?_
    obtain ⟨x, hx_eq⟩ := hext_bij.2 (DirectSum.of _ l f)
    have hx_deg := hinv_gr l x (hx_eq ▸ ⟨f, rfl⟩)
    have hdx : (dgExtModule (homTotalMod k P₁ M₁) (homTotalMod k P₂ M₂)).d x = 0 :=
      hext_bij.1 (by
        have h0 : extHomMap k P₁ M₁ P₂ M₂ 0 = 0 := map_zero _
        refine (extHomMap_map_d k P₁ M₁ P₂ M₂ x).symm.trans ?_
        rw [hx_eq]
        let f' : HomogeneousMap (B₁.toDGA.tensorProduct B₂.toDGA)
            (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) l := f
        change homTotalDifferential (dgExtModule P₁ P₂) (dgExtModule M₁ M₂)
          (DirectSum.of _ l f') = extHomMap k P₁ M₁ P₂ M₂ 0
        rw [h0, homTotalDifferential_of, show homogeneousMapDifferential _ f' = 0 from hf0, map_zero])
    obtain ⟨y, hy_deg, hdy⟩ := hq12_cone_ex (l - 1) (cF.coordinates.symm (x, 0))
      ((cF.grading_iff (l - 1 + 1) _).mpr (by
        rw [cF.coordinates.apply_symm_apply, sub_add_cancel]; exact ⟨hx_deg, zero_mem _⟩))
      (cF.coordinates.injective (by
        rw [map_zero]; apply Prod.ext
        · change (dgExtModule (homTotalMod k P₁ M₁) (homTotalMod k P₂ M₂)).d x + φ0.toFun 0 = 0
          rw [hdx, map_zero, add_zero]
        · change -((dgExtModule k0 k0).d 0) = 0; simp))
    obtain ⟨⟨u, t⟩, hyu⟩ := cF.coordinates.symm.surjective y
    subst hyu
    have ⟨hu_deg, ht_deg⟩ := (cF.grading_iff (l - 1) _).mp hy_deg
    rw [cF.coordinates.apply_symm_apply] at hu_deg ht_deg
    have ht0 : t = 0 := by
      change t ∈ (dgExtModule k0 k0).grading (l - 1 + 1) at ht_deg
      rw [sub_add_cancel, hk00_deg0 l hl, Submodule.mem_bot] at ht_deg; exact ht_deg
    subst ht0
    have hdu : (dgExtModule (homTotalMod k P₁ M₁) (homTotalMod k P₂ M₂)).d u = x := by
      have h1 := congrArg (fun v ↦ (cF.coordinates v).1) hdy
      rw [cF.coordinates.apply_symm_apply] at h1
      change (dgExtModule (homTotalMod k P₁ M₁) (homTotalMod k P₂ M₂)).d u + φ0.toFun 0 = x at h1
      rwa [map_zero, add_zero] at h1
    obtain ⟨g, hg⟩ := hext_gr hu_deg
    refine ⟨g, ?_⟩
    have hdg : homTotalDifferential _ _ (DirectSum.of _ (l - 1) g) = DirectSum.of _ l f := by
      have hg' : extHomMap k P₁ M₁ P₂ M₂ u = DirectSum.of _ (l - 1) g := hg.symm
      rw [← hg', extHomMap_map_d k P₁ M₁ P₂ M₂ u, hdu, hx_eq]
    rw [homTotalDifferential_of] at hdg
    have h1 := congrArg (fun v : HomTotal _ _ _ ↦ v l) hdg
    rw [show DirectSum.of _ (l - 1 + 1) (homogeneousMapDifferential _ g) =
      DirectSum.of (fun r ↦ HomogeneousMap (tensorProduct B₁.toDGA B₂.toDGA)
        (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) r) l
        (homogeneousMapCongr (by omega) (homogeneousMapDifferential _ g)) from
        of_homog_congr k (by omega) _ _ rfl,
      DirectSum.of_eq_same] at h1
    exact congrArg Subtype.val (h1.trans (DirectSum.of_eq_same (β := fun i ↦ HomogeneousMap (B₁.toDGA.tensorProduct B₂.toDGA) (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) i) l f))
  · constructor
    · intro c₁ c₂ heq
      apply sub_eq_zero.mp; set c := c₁ - c₂
      have hmeq : (toDerivedCategory' _).map (dgExtMap q₁ q₂ ≫ dgSmulR k c (dgExtModule M₁ M₂)) =
          (toDerivedCategory' _).map 0 := by
        have hsm : dgSmulR k c (dgExtModule M₁ M₂) =
            dgSmulR k c₁ (dgExtModule M₁ M₂) - dgSmulR k c₂ (dgExtModule M₁ M₂) :=
          DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ sub_smul c₁ c₂ x)
        have heq' : (toDerivedCategory' (tensorProduct B₁.toDGA B₂.toDGA)).map
            (dgSmulR k c₁ (dgExtModule M₁ M₂)) =
            (toDerivedCategory' (tensorProduct B₁.toDGA B₂.toDGA)).map
              (dgSmulR k c₂ (dgExtModule M₁ M₂)) := heq
        rw [Functor.map_comp, hsm, Functor.map_sub, heq', sub_self, comp_zero, Functor.map_zero]
      obtain ⟨htpy⟩ := homotopic_of_map_eq hP12_orth hmeq
      letI : Module (B₁.toDGA.tensorProduct B₂.toDGA).Aᵐᵒᵖ (dgExtModule P₁ P₂).M :=
        (dgExtModule P₁ P₂).rmodule
      letI : Module (B₁.toDGA.tensorProduct B₂.toDGA).Aᵐᵒᵖ (dgExtModule M₁ M₂).M :=
        (dgExtModule M₁ M₂).rmodule
      letI : IsScalarTower k (B₁.toDGA.tensorProduct B₂.toDGA).Aᵐᵒᵖ (dgExtModule P₁ P₂).M :=
        (dgExtModule P₁ P₂).isScalarTower
      letI : IsScalarTower k (B₁.toDGA.tensorProduct B₂.toDGA).Aᵐᵒᵖ (dgExtModule M₁ M₂).M :=
        (dgExtModule M₁ M₂).isScalarTower
      letI : Module (B₁.tensorFD B₂).toDGA.Aᵐᵒᵖ (dgExtModule P₁ P₂).M :=
        (dgExtModule P₁ P₂).rmodule
      letI : Module (B₁.tensorFD B₂).toDGA.Aᵐᵒᵖ (dgExtModule M₁ M₂).M :=
        (dgExtModule M₁ M₂).rmodule
      let htpyMap : (dgExtModule P₁ P₂).M →ₗ[(B₁.toDGA.tensorProduct B₂.toDGA).Aᵐᵒᵖ]
          (dgExtModule M₁ M₂).M := htpy.toLinearMap
      let g : HomogeneousMap (tensorProduct B₁.toDGA B₂.toDGA)
          (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) (-1) :=
        ⟨{ toFun := htpyMap
           map_add' := htpyMap.map_add'
           map_smul' := fun r x ↦ by
            change htpyMap (r • x) = r • htpyMap x
            have h1 := htpyMap.map_smul
              (algebraMap k (MulOpposite (tensorProduct B₁.toDGA B₂.toDGA).A) r) x
            rwa [algebraMap_smul, algebraMap_smul] at h1 },
         fun n x hx ↦ htpy.map_grading n x hx, fun a x ↦ htpyMap.map_smul (op a) x⟩
      obtain ⟨u, hu_eq⟩ := hext_bij.2 (DirectSum.of _ (-1) g)
      have hu_deg := hinv_gr (-1) u (hu_eq ▸ ⟨g, rfl⟩)
      have hdu : (dgExtModule (homTotalMod k P₁ M₁) (homTotalMod k P₂ M₂)).d u =
          φ0.toFun (c • ((1 : k) ⊗ₜ[k] (1 : k))) := by
        apply hext_bij.1
        refine (extHomMap_map_d k P₁ M₁ P₂ M₂ u).symm.trans ?_
        let one11 : (dgExtModule k0 k0).M := (1 : k0.M) ⊗ₜ[k] (1 : k0.M)
        have hr : extHomMap k P₁ M₁ P₂ M₂ (φ0.toFun (c • one11)) =
            c • extHomMap k P₁ M₁ P₂ M₂ (φ0.toFun one11) := by
          have h1 : φ0.toFun (c • one11) = c • φ0.toFun one11 := map_smul φ0.toFun c one11
          exact (congrArg (extHomMap k P₁ M₁ P₂ M₂) h1).trans
            (map_smul (extHomMap k P₁ M₁ P₂ M₂) c _)
        have hq' : extHomMap k P₁ M₁ P₂ M₂ (φ0.toFun one11) =
            DirectSum.of (fun i ↦ HomogeneousMap (B₁.toDGA.tensorProduct B₂.toDGA)
              (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) i) 0
              ⟨(dgExtMap q₁ q₂).toFun, fun n x hx ↦ by rw [add_zero]; exact (dgExtMap q₁ q₂).map_grading n x hx,
               fun a x ↦ (dgExtMap q₁ q₂).map_smul x a⟩ := hext_q
        rw [hu_eq]
        change homTotalDifferential (dgExtModule P₁ P₂) (dgExtModule M₁ M₂)
          (DirectSum.of _ (-1) g) = extHomMap k P₁ M₁ P₂ M₂ (φ0.toFun (c • one11))
        have hsm_of : c • DirectSum.of (fun i ↦ HomogeneousMap (B₁.toDGA.tensorProduct B₂.toDGA)
              (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) i) 0
              ⟨(dgExtMap q₁ q₂).toFun, fun n x hx ↦ by rw [add_zero]; exact (dgExtMap q₁ q₂).map_grading n x hx,
               fun a x ↦ (dgExtMap q₁ q₂).map_smul x a⟩ =
            DirectSum.of (fun i ↦ HomogeneousMap (B₁.toDGA.tensorProduct B₂.toDGA)
              (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) i) 0
              (c • ⟨(dgExtMap q₁ q₂).toFun, fun n x hx ↦ by rw [add_zero]; exact (dgExtMap q₁ q₂).map_grading n x hx,
               fun a x ↦ (dgExtMap q₁ q₂).map_smul x a⟩) := by
          have h := (DirectSum.lof k ℤ (fun i ↦ HomogeneousMap (B₁.toDGA.tensorProduct B₂.toDGA)
            (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) i) 0).map_smul c
            ⟨(dgExtMap q₁ q₂).toFun, fun n x hx ↦ by rw [add_zero]; exact (dgExtMap q₁ q₂).map_grading n x hx,
             fun a x ↦ (dgExtMap q₁ q₂).map_smul x a⟩
          rw [DirectSum.lof_eq_of] at h; exact h.symm
        rw [hr, hq', hsm_of]
        rw [homTotalDifferential_of]
        have hof : DirectSum.of (fun r ↦ HomogeneousMap (B₁.toDGA.tensorProduct B₂.toDGA)
              (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) r) (-1 + 1)
              (homogeneousMapDifferential (B₁.toDGA.tensorProduct B₂.toDGA) g) =
            DirectSum.of _ 0
              (homogeneousMapCongr (by omega)
                (homogeneousMapDifferential (B₁.toDGA.tensorProduct B₂.toDGA) g)) :=
          of_homog_congr k (by omega) _ _ rfl
        rw [hof]
        congr 1; apply Subtype.ext; apply LinearMap.ext; intro x
        change (homogeneousMapDifferential (B₁.toDGA.tensorProduct B₂.toDGA) g).val x = _
        rw [homogeneousMapDifferential_val]
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          gradedSign_eq_negOnePow, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg,
          Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul, sub_neg_eq_add]
        have hx := htpy.homotopy_eq x
        change c • (dgExtMap q₁ q₂).toFun x - 0 =
          (dgExtModule M₁ M₂).d (htpy.toLinearMap x) + htpy.toLinearMap ((dgExtModule P₁ P₂).d x) at hx
        rw [sub_zero] at hx; exact hx.symm
      obtain ⟨y, hy_deg, hdy⟩ := hq12_cone_ex (-2)
        (cF.coordinates.symm (u, -(c • ((1 : k) ⊗ₜ[k] (1 : k)))))
        ((cF.grading_iff (-2 + 1) _).mpr (by
          rw [cF.coordinates.apply_symm_apply]
          refine ⟨hu_deg, ?_⟩
          change -(c • ((1 : k) ⊗ₜ[k] (1 : k))) ∈ (dgExtModule k0 k0).grading 0
          exact Submodule.neg_mem _ (Submodule.smul_mem _ c
            (dgExtTmul_mem k0 k0 (show (1 : k0.M) ∈ k0.grading 0 from SetLike.one_mem_graded _)
              (show (1 : k0.M) ∈ k0.grading 0 from SetLike.one_mem_graded _)))))
        (cF.coordinates.injective (by
          rw [map_zero]; apply Prod.ext
          · let one11 : (dgExtModule k0 k0).M := (1 : k0.M) ⊗ₜ[k] (1 : k0.M)
            change (dgExtModule (homTotalMod k P₁ M₁) (homTotalMod k P₂ M₂)).d u +
              φ0.toFun (-(c • one11)) = 0
            rw [show (dgExtModule (homTotalMod k P₁ M₁) (homTotalMod k P₂ M₂)).d u =
              φ0.toFun (c • one11) from hdu, map_neg φ0.toFun (c • one11), add_neg_cancel]
          · change -(dgExtDifferential k0 k0 (-(c • ((1 : k0.M) ⊗ₜ[k] (1 : k0.M))))) = 0
            rw [map_neg, map_smul, neg_neg,
              dgExtDifferential_tmul k0 k0 0 ⟨(1 : k0.M), SetLike.one_mem_graded _⟩ (1 : k0.M)]
            have hd1 : k0.d (1 : k0.M) = 0 := rfl
            rw [hd1, TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero, add_zero, smul_zero]))
      obtain ⟨⟨v, s⟩, hys⟩ := cF.coordinates.symm.surjective y
      subst hys
      have ⟨_, hs_deg⟩ := (cF.grading_iff (-2) _).mp hy_deg
      rw [cF.coordinates.apply_symm_apply] at hs_deg
      have hs0 : s = 0 := by
        rw [hk00_deg0 (-2 + 1) (by omega), Submodule.mem_bot] at hs_deg; exact hs_deg
      subst hs0
      have h2 := congrArg (fun w ↦ (cF.coordinates w).2) hdy
      rw [cF.coordinates.apply_symm_apply] at h2
      change -((dgExtModule k0 k0).d 0) = -(c • ((1 : k) ⊗ₜ[k] (1 : k))) at h2
      rw [map_zero, neg_zero] at h2
      have h3 := congrArg (TensorProduct.lid k k) (neg_eq_zero.mp h2.symm)
      simpa using h3
    · intro ψ
      obtain ⟨φ, hφ⟩ := exists_map_eq hP12_orth ((toDerivedCategory' _).map (dgExtMap q₁ q₂) ≫ ψ)
      let f : HomogeneousMap (tensorProduct B₁.toDGA B₂.toDGA)
          (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) 0 :=
        ⟨φ.toFun, fun n x hx ↦ by rw [add_zero]; exact φ.map_grading n x hx,
         fun a x ↦ φ.map_smul x a⟩
      obtain ⟨x, hx_eq⟩ := hext_bij.2 (DirectSum.of _ 0 f)
      have hx_deg := hinv_gr 0 x (hx_eq ▸ ⟨f, rfl⟩)
      have hdx : (dgExtModule (homTotalMod k P₁ M₁) (homTotalMod k P₂ M₂)).d x = 0 :=
        hext_bij.1 (by
          have h0 : extHomMap k P₁ M₁ P₂ M₂ 0 = 0 := map_zero _
          refine (extHomMap_map_d k P₁ M₁ P₂ M₂ x).symm.trans ?_
          rw [hx_eq]
          change homTotalDifferential _ _ (DirectSum.of _ 0 f) = extHomMap k P₁ M₁ P₂ M₂ 0
          rw [h0, homTotalDifferential_of]
          refine (congrArg _ (Subtype.ext ?_)).trans (map_zero _)
          rw [homogeneousMapDifferential_val]; apply LinearMap.ext; intro z
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
            LinearMap.zero_apply, gradedSign_eq_negOnePow, Int.negOnePow_zero, Units.val_one,
            Int.cast_one, one_smul]
          exact sub_eq_zero.mpr (LinearMap.congr_fun φ.map_d z).symm)
      obtain ⟨y, hy_deg, hdy⟩ := hq12_cone_ex (-1) (cF.coordinates.symm (x, 0))
        ((cF.grading_iff (-1 + 1) _).mpr (by
          rw [cF.coordinates.apply_symm_apply]; exact ⟨hx_deg, zero_mem _⟩))
        (cF.coordinates.injective (by
          rw [map_zero]; apply Prod.ext
          · change (dgExtModule (homTotalMod k P₁ M₁) (homTotalMod k P₂ M₂)).d x + φ0.toFun 0 = 0
            rw [hdx, map_zero φ0.toFun, add_zero]
          · change -((dgExtModule k0 k0).d 0) = 0; simp))
      obtain ⟨⟨u, t⟩, hyu⟩ := cF.coordinates.symm.surjective y
      subst hyu
      have ⟨hu_deg, _⟩ := (cF.grading_iff (-1) _).mp hy_deg
      rw [cF.coordinates.apply_symm_apply] at hu_deg
      set c := TensorProduct.lid k k t
      have ht : t = c • ((1 : k) ⊗ₜ[k] (1 : k)) := hk00_eq_smul t
      have hdu : (dgExtModule (homTotalMod k P₁ M₁) (homTotalMod k P₂ M₂)).d u + φ0.toFun t = x := by
        have h1 := congrArg (fun v ↦ (cF.coordinates v).1) hdy
        rwa [cF.coordinates.apply_symm_apply] at h1
      obtain ⟨g, hg⟩ := hext_gr hu_deg
      have hq_epi : Epi ((toDerivedCategory' (B₁.tensorFD B₂).toDGA).map (dgExtMap q₁ q₂)) :=
        inferInstanceAs (Epi ((toDerivedCategory' (B₁.toDGA.tensorProduct B₂.toDGA)).map (dgExtMap q₁ q₂)))
      refine ⟨c, (cancel_epi ((toDerivedCategory' (B₁.tensorFD B₂).toDGA).map (dgExtMap q₁ q₂))).mp ?_⟩
      change (toDerivedCategory' (B₁.tensorFD B₂).toDGA).map (dgExtMap q₁ q₂) ≫
          (toDerivedCategory' (B₁.tensorFD B₂).toDGA).map (dgSmulR k c (dgExtModule M₁ M₂)) =
        (toDerivedCategory' (B₁.tensorFD B₂).toDGA).map (dgExtMap q₁ q₂) ≫ ψ
      refine (Functor.map_comp (toDerivedCategory' (B₁.tensorFD B₂).toDGA) _ _).symm.trans ?_
      refine Eq.trans ?_ hφ
      apply map_eq_of_homotopic
      letI := (dgExtModule P₁ P₂).rmodule; letI := (dgExtModule M₁ M₂).rmodule
      letI := (dgExtModule P₁ P₂).isScalarTower; letI := (dgExtModule M₁ M₂).isScalarTower
      let gLin : (dgExtModule P₁ P₂).M →ₗ[MulOpposite (tensorProduct B₁.toDGA B₂.toDGA).A]
          (dgExtModule M₁ M₂).M :=
        LinearMap.mk (AddMonoidHom.mk' (fun z ↦ -(g.val z)) (fun a b ↦ by rw [map_add, neg_add]))
          (fun a z ↦ MulOpposite.rec' (fun a' ↦ by
            change -(g.val (op a' • z)) = op a' • -(g.val z); rw [g.2.2 a' z, smul_neg]) a)
      refine ⟨⟨gLin, fun n z hz ↦ by
          rw [show n - 1 = n + -1 by omega]
          exact ((dgExtModule M₁ M₂).grading (n + -1)).neg_mem (g.2.1 n z hz), fun z ↦ by
        let Xh := dgExtModule (homTotalMod k P₁ M₁) (homTotalMod k P₂ M₂)
        let fExt : Xh.M →ₗ[k] HomTotal (B₁.toDGA.tensorProduct B₂.toDGA)
            (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) := extHomMap k P₁ M₁ P₂ M₂
        have hmap : fExt (Xh.d u + φ0.toFun t) = fExt x := congrArg fExt hdu
        rw [map_add fExt] at hmap
        let one11 : (dgExtModule k0 k0).M := (1 : k0.M) ⊗ₜ[k] (1 : k0.M)
        have hmt : extHomMap k P₁ M₁ P₂ M₂ (φ0.toFun t) =
            DirectSum.of (fun i ↦ HomogeneousMap (B₁.toDGA.tensorProduct B₂.toDGA)
              (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) i) 0
              (c • ⟨(dgExtMap q₁ q₂).toFun, fun n x hx ↦ by rw [add_zero]; exact (dgExtMap q₁ q₂).map_grading n x hx,
                fun a x ↦ (dgExtMap q₁ q₂).map_smul x a⟩) := by
          have h1 : φ0.toFun (c • one11) = c • φ0.toFun one11 := map_smul φ0.toFun c one11
          have h2 : fExt (φ0.toFun t) = c • fExt (φ0.toFun one11) :=
            (congrArg fExt ((congrArg φ0.toFun (show t = c • one11 from ht)).trans h1)).trans
              (map_smul fExt c _)
          have hsm_of : c • DirectSum.of (fun i ↦ HomogeneousMap (B₁.toDGA.tensorProduct B₂.toDGA)
                (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) i) 0
                ⟨(dgExtMap q₁ q₂).toFun, fun n x hx ↦ by rw [add_zero]; exact (dgExtMap q₁ q₂).map_grading n x hx,
                 fun a x ↦ (dgExtMap q₁ q₂).map_smul x a⟩ =
              DirectSum.of (fun i ↦ HomogeneousMap (B₁.toDGA.tensorProduct B₂.toDGA)
                (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) i) 0
                (c • ⟨(dgExtMap q₁ q₂).toFun, fun n x hx ↦ by rw [add_zero]; exact (dgExtMap q₁ q₂).map_grading n x hx,
                 fun a x ↦ (dgExtMap q₁ q₂).map_smul x a⟩) := by
            have h := (DirectSum.lof k ℤ (fun i ↦ HomogeneousMap (B₁.toDGA.tensorProduct B₂.toDGA)
              (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) i) 0).map_smul c
              ⟨(dgExtMap q₁ q₂).toFun, fun n x hx ↦ by rw [add_zero]; exact (dgExtMap q₁ q₂).map_grading n x hx,
               fun a x ↦ (dgExtMap q₁ q₂).map_smul x a⟩
            rw [DirectSum.lof_eq_of] at h; exact h.symm
          exact h2.trans ((congrArg (c • ·) hext_q).trans hsm_of)
        have hmu : fExt (Xh.d u) =
            DirectSum.of (fun r ↦ HomogeneousMap (B₁.toDGA.tensorProduct B₂.toDGA)
              (dgExtModule P₁ P₂) (dgExtModule M₁ M₂) r) 0
              (homogeneousMapCongr (by omega)
                (homogeneousMapDifferential (B₁.toDGA.tensorProduct B₂.toDGA) g)) := by
          rw [show fExt (Xh.d u) = extHomMap k P₁ M₁ P₂ M₂ ((dgExtModule (homTotalMod k P₁ M₁) (homTotalMod k P₂ M₂)).d u) from rfl,
            ← extHomMap_map_d k P₁ M₁ P₂ M₂ u, show extHomMap k P₁ M₁ P₂ M₂ u = DirectSum.of _ (-1) g from hg.symm,
            homTotalDifferential_of]
          exact of_homog_congr k (by omega) _ _ rfl
        have hmt' : fExt (φ0.toFun t) = _ := hmt
        rw [hmu, hmt', show fExt x = DirectSum.of _ 0 f from hx_eq, ← map_add] at hmap
        have heq0 := DirectSum.of_injective 0 hmap
        have hz0 := LinearMap.congr_fun (congrArg Subtype.val heq0) z
        change (homogeneousMapDifferential (B₁.toDGA.tensorProduct B₂.toDGA) g).val z +
            c • (dgExtMap q₁ q₂).toFun z = f.val z at hz0
        rw [homogeneousMapDifferential_val] at hz0
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          gradedSign_eq_negOnePow, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg,
          Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul, sub_neg_eq_add] at hz0
        change c • (dgExtMap q₁ q₂).toFun z - φ.toFun z =
          (dgExtModule M₁ M₂).d (-(g.val z)) + -(g.val ((dgExtModule P₁ P₂).d z))
        rw [map_neg]
        have : (dgExtModule M₁ M₂).d (g.val z) + g.val ((dgExtModule P₁ P₂).d z) =
            φ.toFun z - c • (dgExtMap q₁ q₂).toFun z := eq_sub_of_add_eq hz0
        rw [← neg_add, this, neg_sub]⟩⟩

end ExtHomKunneth

/-! ## Section 4: Left K-flatness of the inclusions `D, C₁, C₂ → C → C⟨θ⟩` -/

section LeftKFlat

variable (k : Type) [Field k]

/-- Tensoring with an isomorphism of bimodules (mirrors `GraphBimodule.tensorModuleNatIso'`). -/
def jhTensorModuleNatIso {A B : DifferentialGradedAlgebra.{0, 0} k} {N N' : Bimodule A B}
    (e : N ≅ N') : tensorCompFunctor N ≅ tensorCompFunctor N' where
  hom := tensorModuleNatTrans e.hom
  inv := tensorModuleNatTrans e.inv
  hom_inv_id := by rw [← tensorModuleNatTrans_comp, e.hom_inv_id, tensorModuleNatTrans_id]
  inv_hom_id := by rw [← tensorModuleNatTrans_comp, e.inv_hom_id, tensorModuleNatTrans_id]

/-- Restricting the right algebra of a bimodule restricts the tensor product. -/
def jhTensorCompFunctorRestrictRightIso {A S B : DifferentialGradedAlgebra.{0, 0} k}
    (ψ : B.Hom S) (N : Bimodule A S) :
    tensorCompFunctor (Bimodule.restrictRight ψ N) ≅
      tensorCompFunctor N ⋙ restrictScalarsFunctor ψ :=
  (jhTensorModuleNatIso k (Lift.compTensorRegularRightIsoLocal ψ N)).symm ≪≫
    tensorCompFunctorAssocIso N (regularRight ψ) ≪≫
      Functor.isoWhiskerLeft (tensorCompFunctor N) (tensorRegularRightNatIso ψ)

/-- When `N` preserves quasi-isomorphisms, `M ⊗_A^𝐋 N ≅ M ⊗_A N` in `D(B, d)`. -/
def derivedTensorObjIsoPlainOfPreserves {A B : DifferentialGradedAlgebra.{0, 0} k}
    (N : Bimodule A B) (h : TensorPreservesQuasiIso N)
    (M : DifferentialGradedModule.{0, 0, 0} A) :
    (derivedTensorFunctor N).obj ((toDerivedCategory' A).obj M) ≅
      (toDerivedCategory' B).obj (tensorObj N M) :=
  (derivedTensorIsoOfPreservesQuasiIso N h).app ((toHomotopyCategory A).obj M) ≪≫
    ((quasiIsomorphisms' B).Q.mapIso ((tensorCompFunctor_quotient N).app M)).symm

/-- Left K-flatness for an `(A, k)`-bimodule: tensoring preserves acyclic right DG `A`-modules. -/
def IsLeftKFlat {A : DifferentialGradedAlgebra.{0, 0} k}
    (L : Bimodule A (degreeZero k k)) : Prop :=
  ∀ Z : DifferentialGradedModule.{0, 0, 0} A,
    Z.toCochainComplex.Acyclic → (tensorObj L Z).toCochainComplex.Acyclic

lemma tensorPreservesQuasiIso_of_isLeftKFlat {A : DifferentialGradedAlgebra.{0, 0} k}
    {L : Bimodule A (degreeZero k k)} (hL : IsLeftKFlat k L) :
    TensorPreservesQuasiIso L := by
  intro X Y f hf
  have hQiso : IsIso ((toDerivedCategory' A).map f) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr hf
  have hcone_ac : (coneModule f).toCochainComplex.Acyclic :=
    (isZero_dQ_iff _).mp ((isIso_Q_map_iff_isZero_cone _).mp hQiso)
  have ht_ac : (tensorObj L (coneModule f)).toCochainComplex.Acyclic := hL _ hcone_ac
  obtain ⟨L', M', f', g', hfg', _, _, e_cone, _, _⟩ :=
    exists_associatedTriangle_iso_mappingConeTriangle f
  have hmc_dt : mappingConeTriangle f ∈ distTriang (HomotopyCategory A) :=
    isomorphic_distinguished _ (associatedTriangle_mem_distTriang A f' g' hfg') _ e_cone.symm
  have hdt := (tensorHomotopyFunctor L).map_distinguished _ hmc_dt
  have hdtQ := (quasiIsomorphisms' (degreeZero k k)).Q.map_distinguished _ hdt
  have hcone_zero : IsZero (((quasiIsomorphisms' (degreeZero k k)).Q.obj
      ((tensorHomotopyFunctor L).obj ((toHomotopyCategory A).obj (coneModule f))))) := by
    have e := (quasiIsomorphisms' (degreeZero k k)).Q.mapIso
      ((tensorCompFunctor_quotient L).app (coneModule f))
    exact IsZero.of_iso ((isZero_dQ_iff _).mpr ht_ac) e.symm
  have hmap_iso : IsIso ((quasiIsomorphisms' (degreeZero k k)).Q.map
      ((tensorHomotopyFunctor L).map ((toHomotopyCategory A).map f))) :=
    (Triangle.isZero₃_iff_isIso₁ _ hdtQ).mp hcone_zero
  rw [← isIso_q_map_toHomotopyCategory_map_iff]
  have hnat := ((tensorCompFunctor_quotient L).hom.naturality f)
  have heq : (tensorCompFunctor L ⋙ toHomotopyCategory (degreeZero k k)).map f =
      (tensorCompFunctor_quotient L).hom.app X ≫
        (toHomotopyCategory A ⋙ tensorHomotopyFunctor L).map f ≫
        (tensorCompFunctor_quotient L).inv.app Y := by
    rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app]; exact (Category.comp_id _).symm
  change IsIso ((quasiIsomorphisms' (degreeZero k k)).Q.map
    ((tensorCompFunctor L ⋙ toHomotopyCategory (degreeZero k k)).map f))
  rw [heq, Functor.map_comp, Functor.map_comp]
  haveI : IsIso ((quasiIsomorphisms' (degreeZero k k)).Q.map
      ((tensorCompFunctor_quotient L).hom.app X)) := inferInstance
  haveI : IsIso ((quasiIsomorphisms' (degreeZero k k)).Q.map
      ((toHomotopyCategory A ⋙ tensorHomotopyFunctor L).map f)) := hmap_iso
  haveI : IsIso ((quasiIsomorphisms' (degreeZero k k)).Q.map
      ((tensorCompFunctor_quotient L).inv.app Y)) := inferInstance
  infer_instance

lemma tensorPreservesQuasiIso_regular_of_isLeftKFlat {A B : DifferentialGradedAlgebra.{0, 0} k}
    (φ : A.Hom B)
    (h : IsLeftKFlat k (Bimodule.restrictRight (baseHom B) (Bimodule.regular φ))) :
    TensorPreservesQuasiIso (Bimodule.regular φ) := by
  intro X Y f hf
  have h2 := tensorPreservesQuasiIso_of_isLeftKFlat k h f hf
  set e := Functor.isoWhiskerRight
    (jhTensorCompFunctorRestrictRightIso k (baseHom B) (Bimodule.regular φ))
    (forgetToCochainComplex (degreeZero k k))
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality f).symm)).mp h2

lemma isLeftKFlat_of_iso {A : DifferentialGradedAlgebra.{0, 0} k}
    {L L' : Bimodule A (degreeZero k k)} (e : L ≅ L') (hL : IsLeftKFlat k L) :
    IsLeftKFlat k L' := fun Z hZ ↦
  let iso := (jhTensorModuleNatIso k e).app Z
  acyclic_of_gradedChainEquiv k iso.hom.toFun
    (Function.bijective_iff_has_inverse.mpr ⟨iso.inv.toFun,
      fun x ↦ dgIso_hom_inv_apply k iso x, fun x ↦ dgIso_inv_hom_apply k iso x⟩)
    (fun n x hx ↦ iso.hom.map_grading n x hx)
    (fun x ↦ (LinearMap.congr_fun iso.hom.map_d x).symm) (hL Z hZ)

lemma isLeftKFlat_regularRight (A : DifferentialGradedAlgebra.{0, 0} k) :
    IsLeftKFlat k (regularRight (baseHom A)) := fun Z hZ ↦
  let iso := tensorRegularRightIso (baseHom A) Z
  acyclic_of_gradedChainEquiv k iso.inv.toFun
    (Function.bijective_iff_has_inverse.mpr ⟨iso.hom.toFun,
      fun x ↦ dgIso_inv_hom_apply k iso x, fun x ↦ dgIso_hom_inv_apply k iso x⟩)
    (fun n x hx ↦ iso.inv.map_grading n x hx)
    (fun x ↦ (LinearMap.congr_fun iso.inv.map_d x).symm) hZ

lemma isZero_of_distTriang_of_isZero {C : Type*} [Category C] [HasZeroObject C] [Preadditive C]
    [HasShift C ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
    {T : Triangle C} (hT : T ∈ distTriang C) (h1 : IsZero T.obj₁) (h3 : IsZero T.obj₃) :
    IsZero T.obj₂ :=
  Triangle.isZero₂_of_isZero₁₃ T hT h1 h3

lemma isLeftKFlat_of_admissibleSES {A : DifferentialGradedAlgebra.{0, 0} k}
    {K L M : Bimodule A (degreeZero k k)} (f : K ⟶ L) (g : L ⟶ M)
    (hfg : Bimodule.IsAdmissibleShortExact A (degreeZero k k) f g)
    (hK : IsLeftKFlat k K) (hM : IsLeftKFlat k M) :
    IsLeftKFlat k L := fun Z hZ ↦ by
  have hses := tensorIsAdmissibleShortExact hfg Z
  have hdt := (quasiIsomorphisms' (degreeZero k k)).Q.map_distinguished _
    (associatedTriangle_mem_distTriang (degreeZero k k)
      (tensorHomOfBimoduleHom f Z) (tensorHomOfBimoduleHom g Z) hses)
  exact (isZero_dQ_iff _).mp (isZero_of_distTriang_of_isZero hdt
    ((isZero_dQ_iff _).mpr (hK Z hZ)) ((isZero_dQ_iff _).mpr (hM Z hZ)))

/-- Direct-sum decomposition of a graded submodule split off by a degree-0 idempotent `p`. -/
def idemSubDecomposition {M : Type} [AddCommGroup M] [Module k M]
    (gr : ℤ → Submodule k M) [DirectSum.Decomposition gr]
    (S : Submodule k M) (p : M →ₗ[k] M)
    (hp_mem : ∀ x, p x ∈ S) (hp_fix : ∀ x ∈ S, p x = x)
    (hp_gr : ∀ n x, x ∈ gr n → p x ∈ gr n) :
    DirectSum.Decomposition (fun n ↦ (gr n).comap S.subtype) :=
  { decompose' := fun x ↦
      DirectSum.toModule k ℤ (⨁ n : ℤ, (gr n).comap S.subtype)
        (fun n ↦ (DirectSum.lof k ℤ (fun i ↦ (gr i).comap S.subtype) n).comp
          ({ toFun := fun u ↦ ⟨⟨p u.1, hp_mem u.1⟩, hp_gr n u.1 u.2⟩
             map_add' := fun _ _ ↦ by ext; simp [map_add]
             map_smul' := fun _ _ ↦ by ext; simp [map_smul] } :
            gr n →ₗ[k] (gr n).comap S.subtype))
        (DirectSum.decompose gr x.1)
    left_inv := fun x ↦ by
      apply Subtype.ext
      have h : ∀ g : ⨁ n : ℤ, gr n,
          (DirectSum.coeAddMonoidHom (fun n ↦ (gr n).comap S.subtype)
            (DirectSum.toModule k ℤ _
              (fun n ↦ (DirectSum.lof k ℤ (fun i ↦ (gr i).comap S.subtype) n).comp
                ({ toFun := fun u ↦ ⟨⟨p u.1, hp_mem u.1⟩, hp_gr n u.1 u.2⟩
                   map_add' := fun _ _ ↦ by ext; simp [map_add]
                   map_smul' := fun _ _ ↦ by ext; simp [map_smul] } :
                  gr n →ₗ[k] (gr n).comap S.subtype)) g) : M) =
            p (DirectSum.coeAddMonoidHom gr g) := fun g ↦ by
        induction g using DirectSum.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, Submodule.coe_add, ha, hb]
        | of n u =>
          rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.comp_apply,
            DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of,
            DirectSum.coeAddMonoidHom_of]; rfl
      exact (h _).trans (by
        have hl : DirectSum.coeAddMonoidHom gr (DirectSum.decompose gr x.1) = x.1 :=
          DirectSum.Decomposition.left_inv x.1
        rw [hl, hp_fix x.1 x.2])
    right_inv := fun g ↦ by
      induction g using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb =>
        dsimp only at ha hb ⊢
        rw [map_add, Submodule.coe_add, DirectSum.decompose_add, map_add, ha, hb]
      | of n u =>
        dsimp only
        rw [DirectSum.coeAddMonoidHom_of,
          show DirectSum.decompose gr (u.1 : M) = DirectSum.of (fun i ↦ gr i) n ⟨u.1.1, u.2⟩ from
            DirectSum.decompose_of_mem gr u.2,
          ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.comp_apply,
          DirectSum.lof_eq_of]
        congr 1; apply Subtype.ext; apply Subtype.ext; exact hp_fix u.1.1 u.1.2 }

/-- The underlying `k`-DG module of a right-idempotent submodule `M e = { x | x * e = x }`. -/
def modIdemDGMod {A : DifferentialGradedAlgebra.{0, 0} k}
    (M : DifferentialGradedModule.{0, 0, 0} A) (e : A.A)
    (he_idem : e * e = e) (he0 : e ∈ A.grading 0) (hed : A.d e = 0) :
    DifferentialGradedModule.{0, 0, 0} (degreeZero k k) :=
  letI := M.rmodule; letI := M.isScalarTower
  let S := modIdemSub M e
  let p : M.M →ₗ[k] M.M :=
    { toFun := fun x ↦ op e • x
      map_add' := smul_add _
      map_smul' := fun r x ↦ by
        change op e • (r • x) = r • (op e • x); rw [smul_algebra_smul_comm] }
  letI := idemSubDecomposition k M.grading S p
    (fun x ↦ by
      change op e • (op e • x) = op e • x; rw [← mul_smul, ← op_mul, he_idem])
    (fun x hx ↦ hx)
    (fun n x hx ↦ by
      have h := M.smul_mem n 0 x e hx he0; rwa [add_zero] at h)
  have hd_comm : ∀ x : M.M, M.d (op e • x) = op e • M.d x := fun x ↦ by
    induction x using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp [smul_zero, map_zero]
    | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb]
    | @homogeneous n a =>
      have h := M.leibniz n 0 a.1 e a.2 he0
      rwa [hed, MulOpposite.op_zero, zero_smul, smul_zero, add_zero] at h
  have hdm : ∀ x ∈ S, M.d x ∈ S := fun x hx ↦ by
    have hx' : op e • x = x := hx
    change op e • M.d x = M.d x
    rw [← hd_comm x, hx']
  mkDegZeroMod k S (fun n ↦ (M.grading n).comap S.subtype)
    { toFun := fun x ↦ ⟨M.d x.1, hdm x.1 x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    (LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun M.d_comp_d x.1))
    (fun n x hx ↦ M.d_mem n x.1 hx)

lemma modIdemDGMod_acyclic {A : DifferentialGradedAlgebra.{0, 0} k}
    (M : DifferentialGradedModule.{0, 0, 0} A) (e : A.A)
    (he_idem : e * e = e) (he0 : e ∈ A.grading 0) (hed : A.d e = 0)
    (hM : M.toCochainComplex.Acyclic) :
    (modIdemDGMod k M e he_idem he0 hed).toCochainComplex.Acyclic := by
  let := M.rmodule; let := M.isScalarTower
  have hd_comm : ∀ x : M.M, M.d (op e • x) = op e • M.d x := fun x ↦ by
    induction x using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp [smul_zero, map_zero]
    | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb]
    | @homogeneous n a =>
      have h := M.leibniz n 0 a.1 e a.2 he0
      rwa [hed, MulOpposite.op_zero, zero_smul, smul_zero, add_zero] at h
  rw [FiniteDirectedDGA.acyclic_iff_exists_d_eq] at hM ⊢
  intro m z hz hdz
  obtain ⟨y, hy, hdy⟩ := hM m z.1 hz (congrArg Subtype.val hdz)
  refine ⟨⟨op e • y, by change op e • (op e • y) = op e • y; rw [← mul_smul, ← op_mul, he_idem]⟩,
    ?_, Subtype.ext ?_⟩
  · change op e • y ∈ M.grading m
    have h := M.smul_mem m 0 y e hy he0; rwa [add_zero] at h
  · change M.d (op e • y) = z.1
    rw [hd_comm y, hdy]; exact z.2

/-- The underlying `k`-DG module of a right ideal `e A = { a | e * a = a }` for a degree-0
cocycle idempotent `e`. -/
def rightIdemDGMod {A : DifferentialGradedAlgebra.{0, 0} k} (e : A.A)
    (he_idem : e * e = e) (he0 : e ∈ A.grading 0) (hed : A.d e = 0) :
    DifferentialGradedModule.{0, 0, 0} (degreeZero k k) :=
  let S := rightIdemSub k e
  letI := idemSubDecomposition k A.grading S (LinearMap.mulLeft k e)
    (fun x ↦ (mem_rightIdemSub k).mpr (by change e * (e * x) = e * x; rw [← mul_assoc, he_idem]))
    (fun x hx ↦ (mem_rightIdemSub k).mp hx)
    (fun n x hx ↦ by
      have h := SetLike.GradedMul.mul_mem he0 hx; rwa [zero_add] at h)
  have hdm : ∀ x ∈ S, A.d x ∈ S := fun x hx ↦ (mem_rightIdemSub k).mpr (by
    have hcomm : ∀ y : A.A, A.d (e * y) = e * A.d y := fun y ↦ by
      induction y using DirectSum.Decomposition.inductionOn A.grading with
      | zero => simp [mul_zero, map_zero]
      | add a b ha hb => rw [mul_add, map_add, map_add, mul_add, ha, hb]
      | @homogeneous n a =>
        have h := A.leibniz 0 n e a.1 he0 a.2
        rwa [hed, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
    rw [← hcomm x, (mem_rightIdemSub k).mp hx])
  mkDegZeroMod k S (fun n ↦ (A.grading n).comap S.subtype)
    { toFun := fun x ↦ ⟨A.d x.1, hdm x.1 x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    (LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun A.d_comp_d x.1))
    (fun n x hx ↦ A.d_mem n x.1 hx)

/-- The underlying `k`-DG module of a left ideal `A e = { a | a * e = a }`. -/
def leftIdemDGMod {A : DifferentialGradedAlgebra.{0, 0} k} (e : A.A)
    (he_idem : e * e = e) (he0 : e ∈ A.grading 0) (hed : A.d e = 0) :
    DifferentialGradedModule.{0, 0, 0} (degreeZero k k) :=
  modIdemDGMod k (regularModule A) e he_idem he0 hed

/-- Construct a DG `(A, k)`-bimodule from a right DG `k`-module `M` and a total left `A`-action
`act : A →ₗ[k] Module.End k M` satisfying the four DG left-module axioms. -/
def mkLeftBim {A : DifferentialGradedAlgebra.{0, 0} k}
    (M : DifferentialGradedModule.{0, 0, 0} (degreeZero k k))
    (act : A.A →ₗ[k] Module.End k M.M)
    (h_gr : ∀ (n p : ℤ) (a : A.A) (x : M.M), a ∈ A.grading n → x ∈ M.grading p →
      act a x ∈ M.grading (p + n))
    (h_one : ∀ x : M.M, act 1 x = x)
    (h_mul : ∀ (a b : A.A) (x : M.M), act (a * b) x = act a (act b x))
    (h_d : ∀ (n : ℤ) (a : A.A) (x : M.M), a ∈ A.grading n →
      act (A.d a) x = M.d (act a x) - (n.negOnePow : ℤ) • act a (M.d x)) :
    Bimodule A (degreeZero k k) :=
  letI := M.rmodule; letI := M.isScalarTower
  have hrmod (c : (degreeZero k k).A) (x : M.M) : op c • x = (c : k) • x := by
    have : c = algebraMap k (degreeZero k k).A c := rfl
    rw [← algebraMap_smul (MulOpposite (degreeZero k k).A) (c : k) x]; rfl
  let hom (n : ℤ) : A.grading n →ₗ[k] HomogeneousMap (degreeZero k k) M M n :=
    { toFun := fun a ↦ ⟨act a.1, fun p x hx ↦ h_gr n p a.1 x a.2 hx, fun c x ↦ by
        rw [hrmod, hrmod, map_smul]⟩
      map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun x ↦ by
        change act (_ + _) x = act _ x + act _ x; rw [map_add, LinearMap.add_apply])
      map_smul' := fun r _ ↦ Subtype.ext (LinearMap.ext fun x ↦ by
        change act (r • _) x = r • act _ x; rw [map_smul, LinearMap.smul_apply]) }
  let la : A.LeftAction M.toCochainComplex :=
    { action := fun n ↦ (homogeneousMapToCochainₗ (degreeZero k k) M M n).comp (hom n)
      map_one := by
        simp only [LinearMap.comp_apply, homogeneousMapToCochainₗ_apply]
        rw [show hom 0 ⟨1, SetLike.one_mem_graded A.grading⟩ =
            homogeneousMapId (degreeZero k k) M from Subtype.ext (LinearMap.ext h_one)]
        exact homogeneousMapToCochain_id (degreeZero k k) M
      map_mul := fun n m a b ↦ by
        simp only [LinearMap.comp_apply, homogeneousMapToCochainₗ_apply]
        rw [show hom (n + m) ⟨a.1 * b.1, SetLike.mul_mem_graded a.2 b.2⟩ =
            homogeneousMapComp (degreeZero k k) rfl (hom n a) (hom m b) from
          Subtype.ext (LinearMap.ext fun x ↦ h_mul a.1 b.1 x)]
        exact homogeneousMapToCochain_comp (degreeZero k k) rfl (hom n a) (hom m b)
      map_d := fun n a ↦ by
        simp only [LinearMap.comp_apply, homogeneousMapToCochainₗ_apply]
        rw [show hom (n + 1) ⟨A.d a.1, A.d_mem n a.1 a.2⟩ =
            homogeneousMapDifferential (degreeZero k k) (hom n a) from
          Subtype.ext (LinearMap.ext fun x ↦ by
            rw [homogeneousMapDifferential_val]
            simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
              gradedSign_eq_negOnePow, Int.cast_smul_eq_zsmul]
            exact h_d n a.1 x a.2)]
        exact homogeneousMapToCochain_d (degreeZero k k) (hom n a) }
  { rightModule := M
    leftAction := ⟨la, fun n a ↦
      isRightLinearCochain_homogeneousMapToCochain (degreeZero k k) M (hom n a)⟩ }

lemma mkLeftBim_leftActionTotal {A : DifferentialGradedAlgebra.{0, 0} k}
    (M : DifferentialGradedModule.{0, 0, 0} (degreeZero k k))
    (act : A.A →ₗ[k] Module.End k M.M)
    (h_gr h_one h_mul h_d) (a : A.A) (x : M.M) :
    leftActionTotal A (degreeZero k k) (mkLeftBim k M act h_gr h_one h_mul h_d).rightModule
        (mkLeftBim k M act h_gr h_one h_mul h_d).leftAction.val a x = act a x := by
  let N := mkLeftBim k M act h_gr h_one h_mul h_d
  change leftActionTotal A (degreeZero k k) N.rightModule N.leftAction.val a x = act a x
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => rw [map_zero, map_zero]; rfl
  | add a b ha hb =>
    exact (congrArg (fun f : N.rightModule.M →ₗ[k] N.rightModule.M ↦ f x) (map_add _ a b)).trans
      ((congrArg₂ (· + ·) ha hb).trans (by rw [map_add, LinearMap.add_apply]; rfl))
  | @homogeneous n a =>
    induction x using DirectSum.Decomposition.inductionOn M.grading with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add x y hx hy => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
    | @homogeneous p x =>
      let N := mkLeftBim k M act h_gr h_one h_mul h_d
      change leftActionTotal A (degreeZero k k) N.rightModule N.leftAction.val a.1 x.1 = _
      rw [leftActionTotal_apply A (degreeZero k k) N.rightModule N.leftAction.val n a,
        totalizeCochain_apply_of_eq (degreeZero k k) N.rightModule n p (p + n) rfl
          (N.leftAction.val.action n a) x]
      exact homogeneousMapToCochain_v (degreeZero k k) _ p (p + n) rfl x

/-- The DG `(A, k)`-bimodule `(A e) ⊗_k V` where `A` acts by left multiplication on `A e`. -/
def leftIdemTensorBim {A : DifferentialGradedAlgebra.{0, 0} k} (e : A.A)
    (he_idem : e * e = e) (he0 : e ∈ A.grading 0) (hed : A.d e = 0)
    (V : DifferentialGradedModule.{0, 0, 0} (degreeZero k k)) :
    Bimodule A (degreeZero k k) :=
  let L := leftIdemDGMod k e he_idem he0 hed
  let M := restrictScalars (baseHom (tensorProduct (degreeZero k k) (degreeZero k k)))
    (dgExtModule L V)
  let actL (a : A.A) : L.M →ₗ[k] L.M :=
    { toFun := fun u ↦ ⟨a * u.1, by
        have hu : u.1 * e = u.1 := u.2
        change (a * u.1) * e = a * u.1; rw [mul_assoc, hu]⟩
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun r _ ↦ Subtype.ext (mul_smul_comm _ _ _) }
  let act : A.A →ₗ[k] Module.End k M.M :=
    { toFun := fun a ↦ TensorProduct.map (actL a) LinearMap.id
      map_add' := fun a b ↦ TensorProduct.ext' fun u v ↦ by
        change actL (a + b) u ⊗ₜ[k] v = actL a u ⊗ₜ[k] v + actL b u ⊗ₜ[k] v
        rw [← TensorProduct.add_tmul]
        exact congrArg (· ⊗ₜ[k] v) (Subtype.ext (add_mul a b u.1))
      map_smul' := fun r a ↦ TensorProduct.ext' fun u v ↦ by
        change actL (r • a) u ⊗ₜ[k] v = r • (actL a u ⊗ₜ[k] v)
        rw [TensorProduct.smul_tmul']
        exact congrArg (· ⊗ₜ[k] v) (Subtype.ext (smul_mul_assoc r a u.1)) }
  mkLeftBim k M act
    (fun n p a x ha hx ↦ by
      change x ∈ dgExtGrading L V p at hx
      change TensorProduct.map (actL a) LinearMap.id x ∈ dgExtGrading L V (p + n)
      refine Submodule.span_induction
        (p := fun z _ ↦ TensorProduct.map (actL a) LinearMap.id z ∈ dgExtGrading L V (p + n))
        ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
        (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hx
      rintro _ ⟨i, j, u, v, hu, hv, rfl, rfl⟩
      rw [TensorProduct.map_tmul, LinearMap.id_apply, show i + j + n = (i + n) + j by omega]
      exact dgExtTmul_mem L V (show a * u.1 ∈ A.grading (i + n) by
        rw [show i + n = n + i by omega]; exact SetLike.GradedMul.mul_mem ha hu) hv)
    (fun x ↦ by
      change TensorProduct.map (actL 1) LinearMap.id x = x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, hx, hy]
      | tmul u v =>
        rw [TensorProduct.map_tmul, LinearMap.id_apply]
        congr 1; exact Subtype.ext (one_mul u.1))
    (fun a b x ↦ by
      change TensorProduct.map (actL (a * b)) LinearMap.id x =
        TensorProduct.map (actL a) LinearMap.id (TensorProduct.map (actL b) LinearMap.id x)
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply]
        congr 1; exact Subtype.ext (mul_assoc a b u.1))
    (fun n a x ha ↦ by
      change TensorProduct.map (actL (A.d a)) LinearMap.id x =
        dgExtDifferential L V (TensorProduct.map (actL a) LinearMap.id x) -
          (n.negOnePow : ℤ) • TensorProduct.map (actL a) LinearMap.id (dgExtDifferential L V x)
      induction x using TensorProduct.inductionOn with
      | add x y hx hy =>
        simp only [map_add, smul_add, hx, hy]; abel
      | tmul u v =>
        induction u using DirectSum.Decomposition.inductionOn L.grading with
        | zero => simp only [TensorProduct.zero_tmul, map_zero, smul_zero, sub_self]
        | add u₁ u₂ h₁ h₂ =>
          simp only [TensorProduct.add_tmul, map_add, smul_add, h₁, h₂]; abel
        | @homogeneous p u =>
          have hau : actL a u.1 ∈ L.grading (n + p) := SetLike.GradedMul.mul_mem ha u.2
          have hd1 : dgExtDifferential L V (actL a u.1 ⊗ₜ[k] v) =
              L.d (actL a u.1) ⊗ₜ[k] v + ((n + p).negOnePow : ℤ) • (actL a u.1 ⊗ₜ[k] V.d v) :=
            dgExtDifferential_tmul L V (n + p) ⟨_, hau⟩ v
          have hd2 : dgExtDifferential L V (u.1 ⊗ₜ[k] v) =
              L.d u.1 ⊗ₜ[k] v + (p.negOnePow : ℤ) • (u.1 ⊗ₜ[k] V.d v) :=
            dgExtDifferential_tmul L V p u v
          rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.map_tmul,
            LinearMap.id_apply, hd1, hd2, map_add, map_zsmul, TensorProduct.map_tmul,
            TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply, smul_add, smul_smul,
            ← Units.val_mul, ← Int.negOnePow_add]
          have hleib : actL (A.d a) u.1 =
              L.d (actL a u.1) - (n.negOnePow : ℤ) • actL a (L.d u.1) := Subtype.ext (by
            change A.d a * u.1.1 = A.d (a * u.1.1) - (n.negOnePow : ℤ) • (a * A.d u.1.1)
            rw [A.leibniz n p a u.1.1 ha u.2]; abel)
          rw [hleib, TensorProduct.sub_tmul, zsmul_tmul' k]
          abel)

lemma leftIdemTensorBim_leftActionTotal {A : DifferentialGradedAlgebra.{0, 0} k} (e : A.A)
    (he_idem he0 hed) (V : DifferentialGradedModule.{0, 0, 0} (degreeZero k k))
    (a : A.A) (u : (leftIdemDGMod k e he_idem he0 hed).M) (v : V.M) :
    leftActionTotal A (degreeZero k k)
        (leftIdemTensorBim k e he_idem he0 hed V).rightModule
        (leftIdemTensorBim k e he_idem he0 hed V).leftAction.val a (u ⊗ₜ[k] v) =
      (⟨a * u.1, by
        have hu : u.1 * e = u.1 := u.2
        change (a * u.1) * e = a * u.1; rw [mul_assoc, hu]⟩ :
        (leftIdemDGMod k e he_idem he0 hed).M) ⊗ₜ[k] v := by
  let L := leftIdemDGMod k e he_idem he0 hed
  let M := restrictScalars (baseHom (tensorProduct (degreeZero k k) (degreeZero k k)))
    (dgExtModule L V)
  let N := leftIdemTensorBim k e he_idem he0 hed V
  change leftActionTotal A (degreeZero k k) N.rightModule N.leftAction.val a (u ⊗ₜ[k] v) = _
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero =>
    exact (congrArg (fun f : N.rightModule.M →ₗ[k] N.rightModule.M ↦ f (u ⊗ₜ[k] v))
      (map_zero _)).trans (by
        change 0 = (⟨0 * u.1, _⟩ : L.M) ⊗ₜ[k] v
        rw [show (⟨0 * u.1, _⟩ : L.M) = 0 from Subtype.ext (zero_mul u.1), TensorProduct.zero_tmul])
  | add a b ha hb =>
    exact (congrArg (fun f : N.rightModule.M →ₗ[k] N.rightModule.M ↦ f (u ⊗ₜ[k] v))
      (map_add _ a b)).trans ((congrArg₂ (· + ·) ha hb).trans (by
        let wa : L.M := ⟨a * u.1, show op e • (a * u.1) = a * u.1 by
          change a * u.1 * e = a * u.1; rw [mul_assoc, show u.1 * e = u.1 from u.2]⟩
        let wb : L.M := ⟨b * u.1, show op e • (b * u.1) = b * u.1 by
          change b * u.1 * e = b * u.1; rw [mul_assoc, show u.1 * e = u.1 from u.2]⟩
        let wab : L.M := ⟨(a + b) * u.1, show op e • ((a + b) * u.1) = (a + b) * u.1 by
          change (a + b) * u.1 * e = (a + b) * u.1; rw [mul_assoc, show u.1 * e = u.1 from u.2]⟩
        exact (TensorProduct.add_tmul wa wb v).symm.trans
          (congrArg (· ⊗ₜ[k] v) (Subtype.ext (add_mul a b u.1).symm))))
  | @homogeneous n a =>
    induction u using DirectSum.Decomposition.inductionOn L.grading with
    | zero =>
      rw [TensorProduct.zero_tmul]
      exact (map_zero _).trans (by
        let w0 : L.M := ⟨a.1 * (0 : L.M).1, show op e • _ = _ by
          change a.1 * (0 : L.M).1 * e = _; rw [mul_assoc, show (0 : L.M).1 * e = _ from (0 : L.M).2]⟩
        exact (TensorProduct.zero_tmul L.M v).symm.trans
          (congrArg (· ⊗ₜ[k] v) (Subtype.ext (show (0 : A.A) = a.1 * 0 from (mul_zero a.1).symm))))
    | add u₁ u₂ h₁ h₂ =>
      rw [TensorProduct.add_tmul]
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans (by
        let w₁ : L.M := ⟨a.1 * u₁.1, show op e • _ = _ by
          change a.1 * u₁.1 * e = _; rw [mul_assoc, show u₁.1 * e = _ from u₁.2]⟩
        let w₂ : L.M := ⟨a.1 * u₂.1, show op e • _ = _ by
          change a.1 * u₂.1 * e = _; rw [mul_assoc, show u₂.1 * e = _ from u₂.2]⟩
        exact (TensorProduct.add_tmul w₁ w₂ v).symm.trans
          (congrArg (· ⊗ₜ[k] v) (Subtype.ext (mul_add a.1 u₁.1 u₂.1).symm))))
    | @homogeneous p u =>
      induction v using DirectSum.Decomposition.inductionOn V.grading with
      | zero =>
        rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero]; exact map_zero _
      | add v₁ v₂ h₁ h₂ =>
        rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
        exact (map_add _ _ _).trans (congrArg₂ (· + ·) h₁ h₂)
      | @homogeneous q v =>
        have huv : (u.1 ⊗ₜ[k] v.1 : N.rightModule.M) ∈ N.rightModule.grading (p + q) :=
          dgExtTmul_mem L V u.2 v.2
        rw [leftActionTotal_apply A (degreeZero k k) N.rightModule N.leftAction.val n a,
          totalizeCochain_apply_of_eq (degreeZero k k) N.rightModule n (p + q) (p + q + n) rfl
            (N.leftAction.val.action n a) ⟨u.1 ⊗ₜ[k] v.1, huv⟩]
        exact rfl

set_option maxHeartbeats 800000 in
/-- Canonical isomorphism `Z ⊗_A (A e ⊗_k V) ≅ (Z e) ⊗_k V` as right DG `k`-modules.
`hom` sends `z ⊗ (u ⊗ v) ↦ (z · u) ⊗ v`, and `inv` sends `z ⊗ v ↦ z ⊗ (e ⊗ v)`. -/
def leftIdemTensorObjIso {A : DifferentialGradedAlgebra.{0, 0} k} (e : A.A)
    (he_idem : e * e = e) (he0 : e ∈ A.grading 0) (hed : A.d e = 0)
    (V : DifferentialGradedModule.{0, 0, 0} (degreeZero k k))
    (Z : DifferentialGradedModule.{0, 0, 0} A) :
    tensorObj (leftIdemTensorBim k e he_idem he0 hed V) Z ≅
      restrictScalars (baseHom (tensorProduct (degreeZero k k) (degreeZero k k)))
        (dgExtModule (modIdemDGMod k Z e he_idem he0 hed) V) :=
  let L := leftIdemDGMod k e he_idem he0 hed
  let N := leftIdemTensorBim k e he_idem he0 hed V
  let Ze := modIdemDGMod k Z e he_idem he0 hed
  let P := restrictScalars (baseHom (tensorProduct (degreeZero k k) (degreeZero k k)))
    (dgExtModule Ze V)
  letI := Z.rmodule
  letI := Z.isScalarTower
  have hrmod : ∀ (c : (degreeZero k k).A) (w : P.M),
      (letI := P.rmodule; op c • w) = (c : k) • w := fun c w ↦ by
    letI := P.rmodule; letI := P.isScalarTower
    rw [← algebraMap_smul (MulOpposite (degreeZero k k).A) (c : k) w]; rfl
  let mkZ : Z.M → L.M →ₗ[k] Ze.M := fun w ↦
    { toFun := fun u ↦ ⟨op u.1 • w, by
        have hu' : u.1 * e = u.1 := u.2
        change op e • (op u.1 • w) = op u.1 • w
        rw [← mul_smul, ← MulOpposite.op_mul, hu']⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (by
        change op (u₁.1 + u₂.1) • w = op u₁.1 • w + op u₂.1 • w
        rw [MulOpposite.op_add, add_smul])
      map_smul' := fun r u ↦ Subtype.ext (by
        change op (r • u.1) • w = r • (op u.1 • w)
        rw [MulOpposite.op_smul, smul_assoc]) }
  let eL : L.M := ⟨e, he_idem⟩
  have heL0 : eL ∈ L.grading 0 := he0
  have heLd : L.d eL = 0 := Subtype.ext hed
  let bil : BalancedBilinearMap Z N P :=
    { toLinearMap :=
        { toFun := fun z ↦ TensorProduct.map (mkZ z) LinearMap.id
          map_add' := fun z₁ z₂ ↦ TensorProduct.ext' fun u v ↦ by
            change (⟨op u.1 • (z₁ + z₂), _⟩ : Ze.M) ⊗ₜ[k] v =
              (⟨op u.1 • z₁, _⟩ : Ze.M) ⊗ₜ[k] v + (⟨op u.1 • z₂, _⟩ : Ze.M) ⊗ₜ[k] v
            rw [← TensorProduct.add_tmul]
            exact congrArg (· ⊗ₜ[k] v) (Subtype.ext (smul_add _ _ _))
          map_smul' := fun r z ↦ TensorProduct.ext' fun u v ↦ by
            change (⟨op u.1 • (r • z), _⟩ : Ze.M) ⊗ₜ[k] v = r • ((⟨op u.1 • z, _⟩ : Ze.M) ⊗ₜ[k] v)
            rw [TensorProduct.smul_tmul']
            exact congrArg (· ⊗ₜ[k] v) (Subtype.ext (smul_algebra_smul_comm _ _ _)) }
      map_grading := fun p q z y ↦ by
        have hy : (y.1 : L.M ⊗[k] V.M) ∈ dgExtGrading L V q := y.2
        change _ ∈ dgExtGrading Ze V (p + q)
        refine Submodule.span_induction
          (p := fun w _ ↦ TensorProduct.map (mkZ z.1) LinearMap.id w ∈ dgExtGrading Ze V (p + q))
          ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
          (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hy
        rintro _ ⟨i, j, u, v, hu, hv, rfl, rfl⟩
        rw [TensorProduct.map_tmul, LinearMap.id_apply, show p + (i + j) = (p + i) + j by omega]
        exact dgExtTmul_mem Ze V (Z.smul_mem p i z.1 u.1 z.2 hu) hv
      map_d := fun p z y ↦ by
        let fL := mkZ z.1
        let fLd := mkZ (Z.d z.1)
        change dgExtDifferential Ze V (TensorProduct.map fL LinearMap.id y) =
          TensorProduct.map fLd LinearMap.id y +
            (p.negOnePow : ℤ) • TensorProduct.map fL LinearMap.id (dgExtDifferential L V y)
        generalize (y : L.M ⊗[k] V.M) = w
        induction w using TensorProduct.inductionOn with
        | add a b ha hb => simp only [map_add, smul_add, ha, hb]; abel
        | tmul u v =>
          induction u using DirectSum.Decomposition.inductionOn L.grading with
          | zero => simp only [TensorProduct.zero_tmul, map_zero, smul_zero, add_zero]
          | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, smul_add, h₁, h₂]; abel
          | @homogeneous i u =>
            have hzu : fL u.1 ∈ Ze.grading (p + i) := Z.smul_mem p i z.1 u.1.1 z.2 u.2
            have hd1 := dgExtDifferential_tmul Ze V (p + i) ⟨fL u.1, hzu⟩ v
            have hd2 := dgExtDifferential_tmul L V i u v
            have hleib : Ze.d (fL u.1) = fLd u.1 + (p.negOnePow : ℤ) • fL (L.d u.1) :=
              Subtype.ext (Z.leibniz p i z.1 u.1.1 z.2 u.2)
            rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
              hd1, hd2, hleib, TensorProduct.add_tmul, zsmul_tmul' k,
              map_add, map_zsmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
              LinearMap.id_apply, smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
            abel
      balance := fun p q n z y a ↦ by
        have hact : ((show N.rightModule.grading (q + n) from
            (N.leftAction.val.action n a).v q (q + n) (by omega) y) : N.rightModule.M) =
            leftActionTotal A (degreeZero k k) N.rightModule N.leftAction.val a.1 y.1 := by
          rw [leftActionTotal_apply A (degreeZero k k) N.rightModule N.leftAction.val n a,
            totalizeCochain_apply_of_eq (degreeZero k k) N.rightModule n q (q + n) rfl _ y]
          rfl
        rw [hact]
        let fL : L.M ⊗[k] V.M →ₗ[k] Ze.M ⊗[k] V.M := TensorProduct.map (mkZ (op a.1 • z.1)) LinearMap.id
        let fR : L.M ⊗[k] V.M →ₗ[k] Ze.M ⊗[k] V.M := TensorProduct.map (mkZ z.1) LinearMap.id
        have hstep : ∀ w : L.M ⊗[k] V.M,
            fL w = fR (leftActionTotal A (degreeZero k k) N.rightModule N.leftAction.val a.1 w) := by
          intro w
          induction w using TensorProduct.inductionOn with
          | add w₁ w₂ h₁ h₂ =>
            have hact_add : leftActionTotal A (degreeZero k k) N.rightModule N.leftAction.val a.1
                (w₁ + w₂) =
                leftActionTotal A (degreeZero k k) N.rightModule N.leftAction.val a.1 w₁ +
                leftActionTotal A (degreeZero k k) N.rightModule N.leftAction.val a.1 w₂ :=
              map_add _ w₁ w₂
            exact (map_add fL w₁ w₂).trans ((congrArg₂ (· + ·) h₁ h₂).trans
              ((map_add fR _ _).symm.trans (congrArg fR hact_add.symm)))
          | tmul u v =>
            rw [leftIdemTensorBim_leftActionTotal]
            exact congrArg (· ⊗ₜ[k] v) (Subtype.ext (by
              change op u.1 • (op a.1 • z.1) = op (a.1 * u.1) • z.1
              rw [← mul_smul, ← MulOpposite.op_mul]))
        exact hstep y.1
      map_right := fun z y c ↦ by
        have h1 : (letI := N.rightModule.rmodule; op c • y) = (c : k) • y := by
          letI := N.rightModule.rmodule; letI := N.rightModule.isScalarTower
          rw [← algebraMap_smul (MulOpposite (degreeZero k k).A) (c : k) y]; rfl
        rw [h1, hrmod c]
        exact map_smul _ (c : k) y }
  let fwd := Classical.choose ((tensorDGFunctor N).universal Z P bil)
  have hfwd := (Classical.choose_spec ((tensorDGFunctor N).universal Z P bil)).1
  let bwdLin : P.M →ₗ[k] (tensorObj N Z).M :=
    TensorProduct.lift
      { toFun := fun z ↦
          { toFun := fun v ↦ (tensorPure N Z).toLinearMap z.1 (eL ⊗ₜ[k] v)
            map_add' := fun v₁ v₂ ↦ by
              rw [TensorProduct.tmul_add]; exact map_add ((tensorPure N Z).toLinearMap z.1) _ _
            map_smul' := fun r v ↦ by
              rw [TensorProduct.tmul_smul]; exact map_smul ((tensorPure N Z).toLinearMap z.1) r _ }
        map_add' := fun z₁ z₂ ↦ LinearMap.ext fun v ↦ by
          change (tensorPure N Z).toLinearMap (z₁.1 + z₂.1) (eL ⊗ₜ[k] v) = _
          exact congrArg (fun f : N.rightModule.M →ₗ[k] (tensorObj N Z).M ↦ f (eL ⊗ₜ[k] v))
            (map_add (tensorPure N Z).toLinearMap z₁.1 z₂.1)
        map_smul' := fun r z ↦ LinearMap.ext fun v ↦ by
          change (tensorPure N Z).toLinearMap (r • z.1) (eL ⊗ₜ[k] v) = _
          exact congrArg (fun f : N.rightModule.M →ₗ[k] (tensorObj N Z).M ↦ f (eL ⊗ₜ[k] v))
            (map_smul (tensorPure N Z).toLinearMap r z.1) }
  let bwd : P ⟶ tensorObj N Z :=
    { toFun := bwdLin
      map_smul := fun w c ↦ by
        have h1 : (letI := P.rmodule; op c • w) = (c : k) • w := hrmod c w
        have h2 : (letI := (tensorObj N Z).rmodule; op c • bwdLin w) = (c : k) • bwdLin w := by
          letI := (tensorObj N Z).rmodule; letI := (tensorObj N Z).isScalarTower
          rw [← algebraMap_smul (MulOpposite (degreeZero k k).A) (c : k) (bwdLin w)]; rfl
        rw [h1, h2, map_smul]
      map_grading := fun n w hw ↦ by
        change w ∈ dgExtGrading Ze V n at hw
        refine Submodule.span_induction
          (p := fun t _ ↦ bwdLin t ∈ (tensorObj N Z).grading n)
          ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
          (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hw
        rintro _ ⟨i, j, z, v, hz, hv, rfl, rfl⟩
        change (tensorPure N Z).toLinearMap z.1 (eL ⊗ₜ[k] v) ∈ (tensorObj N Z).grading (i + j)
        exact (tensorPure N Z).map_grading i j ⟨z.1, hz⟩
          ⟨eL ⊗ₜ[k] v, by
            change eL ⊗ₜ[k] v ∈ dgExtGrading L V j
            rw [show j = 0 + j by omega]; exact dgExtTmul_mem L V heL0 hv⟩
      map_d := TensorProduct.ext' fun z v ↦ by
        let fL : Ze.M ⊗[k] V.M →ₗ[k] (tensorObj N Z).M := bwdLin
        change fL (dgExtDifferential Ze V (z ⊗ₜ[k] v)) =
          (tensorObj N Z).d ((tensorPure N Z).toLinearMap z.1 (eL ⊗ₜ[k] v))
        induction z using DirectSum.Decomposition.inductionOn Ze.grading with
        | zero =>
          let t0 : N.rightModule.M := eL ⊗ₜ[k] v
          change fL (dgExtDifferential Ze V (0 ⊗ₜ[k] v)) =
            (tensorObj N Z).d ((tensorPure N Z).toLinearMap (0 : Z.M) t0)
          have hp0 : (tensorPure N Z).toLinearMap (0 : Z.M) t0 = 0 :=
            congrArg (fun g : N.rightModule.M →ₗ[k] (tensorObj N Z).M ↦ g t0) (map_zero _)
          rw [TensorProduct.zero_tmul, map_zero, map_zero, hp0, map_zero]
        | add z₁ z₂ h₁ h₂ =>
          let a₁ : Z.M := z₁.1; let a₂ : Z.M := z₂.1
          let t0 : N.rightModule.M := eL ⊗ₜ[k] v
          change fL (dgExtDifferential Ze V ((z₁ + z₂) ⊗ₜ[k] v)) =
            (tensorObj N Z).d ((tensorPure N Z).toLinearMap (a₁ + a₂) t0)
          have hpa : (tensorPure N Z).toLinearMap (a₁ + a₂) t0 =
              (tensorPure N Z).toLinearMap a₁ t0 + (tensorPure N Z).toLinearMap a₂ t0 :=
            congrArg (fun g : N.rightModule.M →ₗ[k] (tensorObj N Z).M ↦ g t0) (map_add _ a₁ a₂)
          rw [TensorProduct.add_tmul, map_add, map_add, hpa, map_add]
          exact congrArg₂ (· + ·) h₁ h₂
        | @homogeneous i z =>
          rw [dgExtDifferential_tmul Ze V i z v, map_add, map_zsmul,
            (tensorPure N Z).map_d i ⟨z.1.1, z.2⟩ (eL ⊗ₜ[k] v)]
          congr 1
          change (i.negOnePow : ℤ) • (tensorPure N Z).toLinearMap z.1.1 (eL ⊗ₜ[k] V.d v) =
            (i.negOnePow : ℤ) • (tensorPure N Z).toLinearMap z.1.1 (dgExtDifferential L V (eL ⊗ₜ[k] v))
          rw [dgExtDifferential_tmul L V 0 ⟨eL, heL0⟩ v, heLd, TensorProduct.zero_tmul, zero_add,
            Int.negOnePow_zero, Units.val_one, one_zsmul] }
  { hom := fwd
    inv := bwd
    hom_inv_id := DifferentialGradedModule.Hom.ext (tensorObj_linearMap_ext N Z
      (bwd.toFun.comp fwd.toFun) LinearMap.id fun z y ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        have hstep : ∀ (a : Z.M) (b : L.M ⊗[k] V.M),
            bwdLin (bil.toLinearMap a b) = (tensorPure N Z).toLinearMap a b := by
          intro a b
          let lhs : Z.M →ₗ[k] L.M ⊗[k] V.M →ₗ[k] (tensorObj N Z).M :=
            LinearMap.compr₂ bil.toLinearMap bwdLin
          let rhs : Z.M →ₗ[k] L.M ⊗[k] V.M →ₗ[k] (tensorObj N Z).M := (tensorPure N Z).toLinearMap
          change lhs a b = rhs a b
          induction b using TensorProduct.inductionOn with
          | add b₁ b₂ h₁ h₂ => simp only [map_add, h₁, h₂]
          | tmul u v =>
            induction a using DirectSum.Decomposition.inductionOn Z.grading with
            | zero => simp only [map_zero, LinearMap.zero_apply]
            | add a₁ a₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
            | @homogeneous p a =>
              induction u using DirectSum.Decomposition.inductionOn L.grading with
              | zero => simp only [TensorProduct.zero_tmul, map_zero]
              | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
              | @homogeneous i u =>
                induction v using DirectSum.Decomposition.inductionOn V.grading with
                | zero => simp only [TensorProduct.tmul_zero, map_zero]
                | add v₁ v₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
                | @homogeneous j v =>
                  change (tensorPure N Z).toLinearMap (op u.1.1 • a.1) (eL ⊗ₜ[k] v.1) =
                    (tensorPure N Z).toLinearMap a.1 (u.1 ⊗ₜ[k] v.1)
                  have hev_mem : (eL ⊗ₜ[k] v.1 : N.rightModule.M) ∈ N.rightModule.grading j := by
                    have h := dgExtTmul_mem L V heL0 v.2; rwa [zero_add] at h
                  have hbal := (tensorPure N Z).balance p j i a ⟨eL ⊗ₜ[k] v.1, hev_mem⟩ ⟨u.1.1, u.2⟩
                  rw [hbal, show ((show N.rightModule.grading (j + i) from
                        (N.leftAction.val.action i ⟨u.1.1, u.2⟩).v j (j + i) (by omega)
                          ⟨eL ⊗ₜ[k] v.1, hev_mem⟩) : N.rightModule.M) =
                      leftActionTotal A (degreeZero k k) N.rightModule N.leftAction.val
                        u.1.1 (eL ⊗ₜ[k] v.1) from by
                    rw [leftActionTotal_apply A (degreeZero k k) N.rightModule N.leftAction.val i
                        ⟨u.1.1, u.2⟩,
                      totalizeCochain_apply_of_eq (degreeZero k k) N.rightModule i j (j + i) rfl
                        _ ⟨eL ⊗ₜ[k] v.1, hev_mem⟩]; rfl,
                    leftIdemTensorBim_leftActionTotal]
                  congr 2; exact Subtype.ext (show u.1.1 * e = u.1.1 from u.1.2)
        have hf := hfwd z y
        exact (congrArg bwd.toFun hf).trans (hstep z y))
    inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun w ↦ by
      let g : Ze.M ⊗[k] V.M →ₗ[k] Ze.M ⊗[k] V.M := fwd.toFun.comp bwdLin
      change g w = w
      induction w using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, ha, hb]
      | tmul z v =>
        change fwd.toFun ((tensorPure N Z).toLinearMap z.1 (eL ⊗ₜ[k] v)) = z ⊗ₜ[k] v
        have hf := hfwd z.1 (eL ⊗ₜ[k] v)
        change fwd.toFun ((tensorPure N Z).toLinearMap z.1 (eL ⊗ₜ[k] v)) = _ at hf
        rw [hf]
        change (⟨op e • z.1, _⟩ : Ze.M) ⊗ₜ[k] v = z ⊗ₜ[k] v
        congr 1; exact Subtype.ext z.2) }

lemma leftIdemTensorObjIso_hom_pure {A : DifferentialGradedAlgebra.{0, 0} k} (e : A.A)
    (he_idem : e * e = e) (he0 : e ∈ A.grading 0) (hed : A.d e = 0)
    (V : DifferentialGradedModule.{0, 0, 0} (degreeZero k k))
    (Z : DifferentialGradedModule.{0, 0, 0} A)
    (z : Z.M) (u : (leftIdemDGMod k e he_idem he0 hed).M) (v : V.M) :
    (leftIdemTensorObjIso k e he_idem he0 hed V Z).hom.toFun
      ((tensorPure (leftIdemTensorBim k e he_idem he0 hed V) Z).toLinearMap z (u ⊗ₜ[k] v)) =
      (⟨(letI := Z.rmodule; op u.1 • z), by
        letI := Z.rmodule; have hu' : u.1 * e = u.1 := u.2
        change op e • (op u.1 • z) = op u.1 • z
        rw [← mul_smul, ← MulOpposite.op_mul, hu']⟩ : (modIdemDGMod k Z e he_idem he0 hed).M) ⊗ₜ[k] v := by
  exact (Classical.choose_spec
    ((tensorDGFunctor (leftIdemTensorBim k e he_idem he0 hed V)).universal Z _ _)).1 z (u ⊗ₜ[k] v)

lemma leftIdemTensorObjIso_inv_tmul {A : DifferentialGradedAlgebra.{0, 0} k} (e : A.A)
    (he_idem : e * e = e) (he0 : e ∈ A.grading 0) (hed : A.d e = 0)
    (V : DifferentialGradedModule.{0, 0, 0} (degreeZero k k))
    (Z : DifferentialGradedModule.{0, 0, 0} A)
    (z : (modIdemDGMod k Z e he_idem he0 hed).M) (v : V.M) :
    (leftIdemTensorObjIso k e he_idem he0 hed V Z).inv.toFun (z ⊗ₜ[k] v) =
      (tensorPure (leftIdemTensorBim k e he_idem he0 hed V) Z).toLinearMap z.1
        ((⟨e, he_idem⟩ : (leftIdemDGMod k e he_idem he0 hed).M) ⊗ₜ[k] v) := rfl

lemma isLeftKFlat_leftIdemTensorBim {A : DifferentialGradedAlgebra.{0, 0} k} (e : A.A)
    (he_idem : e * e = e) (he0 : e ∈ A.grading 0) (hed : A.d e = 0)
    (V : DifferentialGradedModule.{0, 0, 0} (degreeZero k k)) (hV : IsBoundedDG k V) :
    IsLeftKFlat k (leftIdemTensorBim k e he_idem he0 hed V) := by
  intro Z hZ
  let iso := leftIdemTensorObjIso k e he_idem he0 hed V Z
  obtain ⟨lo, hi, hVbdd⟩ := hV
  exact acyclic_of_gradedChainEquiv k iso.inv.toFun
    (Function.bijective_iff_has_inverse.mpr
      ⟨iso.hom.toFun,
       fun w ↦ LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun iso.inv_hom_id) w,
       fun t ↦ LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun iso.hom_inv_id) t⟩)
    (fun n w hw ↦ iso.inv.map_grading n w hw)
    (fun w ↦ (LinearMap.congr_fun iso.inv.map_d w).symm)
    (acyclic_dgExtModule_left (modIdemDGMod k Z e he_idem he0 hed) V
      (modIdemDGMod_acyclic k Z e he_idem he0 hed hZ) lo hi hVbdd)

end LeftKFlat

section PSLeftKFlat

variable (k : Type) [Field k]

lemma leftActionTotal_restrictRight_regular {A B : DifferentialGradedAlgebra.{0, 0} k}
    (φ : A.Hom B) (a : A.A) (y : B.A) :
    let N := Bimodule.restrictRight (baseHom B) (Bimodule.regular φ)
    leftActionTotal A (degreeZero k k) N.rightModule N.leftAction.val a y =
      φ.toAlgebraHom a * y := by
  let N := Bimodule.restrictRight (baseHom B) (Bimodule.regular φ)
  change leftActionTotal A (degreeZero k k) N.rightModule N.leftAction.val a y =
    φ.toAlgebraHom a * y
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => exact (congrArg (fun f : N.rightModule.M →ₗ[k] N.rightModule.M ↦ f y)
      (map_zero _)).trans (by rw [map_zero, zero_mul]; rfl)
  | add a b ha hb =>
    exact (congrArg (fun f : N.rightModule.M →ₗ[k] N.rightModule.M ↦ f y)
      (map_add _ a b)).trans ((congrArg₂ (· + ·) ha hb).trans (by rw [map_add, add_mul]; rfl))
  | @homogeneous n a =>
    induction y using DirectSum.Decomposition.inductionOn B.grading with
    | zero => exact (map_zero _).trans (show (0 : B.A) = φ.toAlgebraHom a.1 * 0 from (mul_zero _).symm)
    | add x y hx hy =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
        (show φ.toAlgebraHom a.1 * x + φ.toAlgebraHom a.1 * y = φ.toAlgebraHom a.1 * (x + y) from
          (mul_add _ _ _).symm))
    | @homogeneous p y =>
      rw [leftActionTotal_apply A (degreeZero k k) N.rightModule N.leftAction.val n a,
        totalizeCochain_apply_of_eq (degreeZero k k) N.rightModule n p (p + n) rfl
          (N.leftAction.val.action n a) y]
      exact regularBimoduleStructure_action φ n p a y

/-- Build a bimodule `Hom` in `Bimodule A (degreeZero k k)` from a `k`-linear map. -/
def mkLeftBimHom {A : DifferentialGradedAlgebra.{0, 0} k}
    {M N : Bimodule A (degreeZero k k)} (f : M.rightModule.M →ₗ[k] N.rightModule.M)
    (hgr : ∀ n x, x ∈ M.rightModule.grading n → f x ∈ N.rightModule.grading n)
    (hd : ∀ x, f (M.rightModule.d x) = N.rightModule.d (f x))
    (hleft : ∀ (a : A.A) (x : M.rightModule.M),
      f (leftActionTotal A (degreeZero k k) M.rightModule M.leftAction.val a x) =
        leftActionTotal A (degreeZero k k) N.rightModule N.leftAction.val a (f x)) :
    M ⟶ N :=
  let hrmod (X : Bimodule A (degreeZero k k)) (c : (degreeZero k k).A) (x : X.rightModule.M) :
      (let := X.rightModule.rmodule; op c • x) = (c : k) • x := by
    let := X.rightModule.rmodule; let := X.rightModule.isScalarTower
    rw [← algebraMap_smul (MulOpposite (degreeZero k k).A) (c : k) x]; rfl
  homOfLeftActionTotal A (degreeZero k k)
    { toFun := f
      map_smul := fun x c ↦ by rw [hrmod M, hrmod N, map_smul]
      map_grading := hgr
      map_d := LinearMap.ext hd } hleft

/-- Build a `Bimodule.GradedHom` in `Bimodule A (degreeZero k k)` from a `k`-linear map. -/
def mkLeftBimGradedHom {A : DifferentialGradedAlgebra.{0, 0} k}
    {M N : Bimodule A (degreeZero k k)} (f : M.rightModule.M →ₗ[k] N.rightModule.M)
    (hgr : ∀ n x, x ∈ M.rightModule.grading n → f x ∈ N.rightModule.grading n)
    (hleft : ∀ (a : A.A) (x : M.rightModule.M),
      f (leftActionTotal A (degreeZero k k) M.rightModule M.leftAction.val a x) =
        leftActionTotal A (degreeZero k k) N.rightModule N.leftAction.val a (f x)) :
    Bimodule.GradedHom A (degreeZero k k) M N :=
  let hrmod (X : Bimodule A (degreeZero k k)) (c : (degreeZero k k).A) (x : X.rightModule.M) :
      (let := X.rightModule.rmodule; op c • x) = (c : k) • x := by
    let := X.rightModule.rmodule; let := X.rightModule.isScalarTower
    rw [← algebraMap_smul (MulOpposite (degreeZero k k).A) (c : k) x]; rfl
  gradedHomOfLeftActionTotal
    { toFun := f
      map_smul := fun x c ↦ by rw [hrmod M, hrmod N, map_smul]
      map_grading := hgr } hleft

/-- A graded-split short exact sequence of DG `(A, k)`-bimodules preserves `IsLeftKFlat`. -/
lemma isLeftKFlat_of_splitSES {A : DifferentialGradedAlgebra.{0, 0} k}
    {K L M : Bimodule A (degreeZero k k)} (f : K ⟶ L) (g : L ⟶ M)
    (π : L.rightModule.M →ₗ[k] K.rightModule.M)
    (s : M.rightModule.M →ₗ[k] L.rightModule.M)
    (hπ_gr : ∀ n x, x ∈ L.rightModule.grading n → π x ∈ K.rightModule.grading n)
    (hπ_left : ∀ a x, π (leftActionTotal A (degreeZero k k) L.rightModule L.leftAction.val a x) =
      leftActionTotal A (degreeZero k k) K.rightModule K.leftAction.val a (π x))
    (hs_gr : ∀ n x, x ∈ M.rightModule.grading n → s x ∈ L.rightModule.grading n)
    (hs_left : ∀ a x, s (leftActionTotal A (degreeZero k k) M.rightModule M.leftAction.val a x) =
      leftActionTotal A (degreeZero k k) L.rightModule L.leftAction.val a (s x))
    (hπf : ∀ x, π (f.rightHom.toFun x) = x)
    (hgs : ∀ y, g.rightHom.toFun (s y) = y)
    (hgf : ∀ x, g.rightHom.toFun (f.rightHom.toFun x) = 0)
    (hsum : ∀ z, f.rightHom.toFun (π z) + s (g.rightHom.toFun z) = z)
    (hK : IsLeftKFlat k K) (hM : IsLeftKFlat k M) :
    IsLeftKFlat k L :=
  isLeftKFlat_of_admissibleSES k f g
    { injective := fun x₁ x₂ h ↦ by rw [← hπf x₁, ← hπf x₂, h]
      surjective := fun y ↦ ⟨s y, hgs y⟩
      exact := le_antisymm
        (by rintro _ ⟨x, rfl⟩; exact LinearMap.mem_ker.mpr (hgf x))
        (fun z hz ↦ ⟨π z, by have h := hsum z; rw [LinearMap.mem_ker.mp hz, map_zero, add_zero] at h; exact h⟩)
      splitMono := ⟨mkLeftBimGradedHom k π hπ_gr hπ_left, hπf⟩
      splitEpi := ⟨mkLeftBimGradedHom k s hs_gr hs_left, hgs⟩ } hK hM

/-- Transfer `IsLeftKFlat` across a bijective degree-0 left-`A`-linear chain map. -/
lemma isLeftKFlat_of_bijective {A : DifferentialGradedAlgebra.{0, 0} k}
    {M N : Bimodule A (degreeZero k k)} (f : M ⟶ N)
    (hbij : Function.Bijective f.rightHom.toFun) (hM : IsLeftKFlat k M) :
    IsLeftKFlat k N := by
  classical
  let eLin := LinearEquiv.ofBijective f.rightHom.toFun hbij
  have hinv_gr : ∀ n y, y ∈ N.rightModule.grading n → eLin.symm y ∈ M.rightModule.grading n := by
    intro n y hy
    have hdec : eLin.symm y = ∑ m ∈ (DirectSum.decompose M.rightModule.grading (eLin.symm y)).support,
        (DirectSum.decompose M.rightModule.grading (eLin.symm y) m : M.rightModule.M) :=
      (DirectSum.sum_support_decompose M.rightModule.grading _).symm
    rw [hdec]; refine Submodule.sum_mem _ fun m _ ↦ ?_
    by_cases hmn : m = n
    · subst hmn; exact (DirectSum.decompose M.rightModule.grading _ m).2
    · suffices (DirectSum.decompose M.rightModule.grading (eLin.symm y) m : M.rightModule.M) = 0 by
        rw [this]; exact zero_mem _
      apply hbij.1; rw [map_zero]
      have hfy : f.rightHom.toFun (eLin.symm y) = y := eLin.apply_symm_apply y
      rw [hdec, map_sum] at hfy
      have h2 := congrArg (fun u ↦ (u m : N.rightModule.M))
        ((congrArg (DirectSum.decompose N.rightModule.grading) hfy).trans
          (DirectSum.decompose_of_mem N.rightModule.grading hy))
      rw [show (DirectSum.decompose N.rightModule.grading (∑ s ∈ _, _) m : N.rightModule.M) =
          ∑ s ∈ _, (DirectSum.decompose N.rightModule.grading _ m : N.rightModule.M) from
        map_sum ((N.rightModule.grading m).subtype ∘ₗ
          DirectSum.component k ℤ (fun i ↦ N.rightModule.grading i) m ∘ₗ
          (DirectSum.decomposeLinearEquiv N.rightModule.grading).toLinearMap) _ _,
        DirectSum.of_eq_of_ne (β := fun i ↦ N.rightModule.grading i) n m _ hmn,
        ZeroMemClass.coe_zero] at h2
      by_cases hm : m ∈ (DirectSum.decompose M.rightModule.grading (eLin.symm y)).support
      · rw [Finset.sum_eq_single m (fun s _ hsm ↦
            DirectSum.decompose_of_mem_ne N.rightModule.grading
              (f.rightHom.map_grading s _ (DirectSum.decompose M.rightModule.grading _ s).2) hsm)
            (fun h ↦ absurd hm h),
          DirectSum.decompose_of_mem_same N.rightModule.grading
            (f.rightHom.map_grading m _ (DirectSum.decompose M.rightModule.grading _ m).2)] at h2
        exact h2
      · rw [DFinsupp.notMem_support_iff.mp hm, ZeroMemClass.coe_zero, map_zero]
  have hrmod (X : Bimodule A (degreeZero k k)) (c : (degreeZero k k).A) (x : X.rightModule.M) :
      (let := X.rightModule.rmodule; op c • x) = (c : k) • x := by
    let := X.rightModule.rmodule; let := X.rightModule.isScalarTower
    rw [← algebraMap_smul (MulOpposite (degreeZero k k).A) (c : k) x]; rfl
  let gR : N.rightModule ⟶ M.rightModule :=
    { toFun := eLin.symm.toLinearMap
      map_smul := fun y c ↦ by rw [hrmod N, hrmod M, map_smul]
      map_grading := hinv_gr
      map_d := LinearMap.ext fun y ↦ hbij.1 (by
        change f.rightHom.toFun (eLin.symm (N.rightModule.d y)) =
          f.rightHom.toFun (M.rightModule.d (eLin.symm y))
        rw [show f.rightHom.toFun (eLin.symm (N.rightModule.d y)) = N.rightModule.d y from
            eLin.apply_symm_apply _]
        exact (congrArg N.rightModule.d (eLin.apply_symm_apply y).symm).trans
          (LinearMap.congr_fun f.rightHom.map_d _).symm) }
  exact isLeftKFlat_of_iso k (isoOfRightIso A (degreeZero k k)
    { hom := f.rightHom, inv := gR
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ eLin.symm_apply_apply x)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun y ↦ eLin.apply_symm_apply y) }
    (fun a x ↦ Bimodule.GradedHom.map_leftActionTotal (Bimodule.Hom.toGradedHom A _ f) a x)) hM

lemma rightIdemDGMod_bounded (B : FiniteDirectedDGA k) (u : Fin B.numVertices) :
    IsBoundedDG k (rightIdemDGMod k (B.idem u) (B.idem_self u) (B.idem_deg0 u)
      (B.idem_d u)) := by
  obtain ⟨lo, hi, h⟩ := hasFiniteVertexCell_bounded k B (.vertexProj u)
  refine ⟨lo, hi, fun q hq ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ Subtype.ext ?_⟩
  have hmem : (⟨x.1, (mem_rightIdemSub k).mp x.2⟩ : (B.vertexProj u).M) ∈ (B.vertexProj u).grading q :=
    hx
  have hbot : (⟨x.1, (mem_rightIdemSub k).mp x.2⟩ : (B.vertexProj u).M) = 0 :=
    (Submodule.mem_bot k).mp (h q hq ▸ hmem)
  exact congrArg (fun t : (B.vertexProj u).M ↦ t.1) hbot

lemma isBoundedDG_shift {A : DifferentialGradedAlgebra.{0, 0} k}
    {V : DifferentialGradedModule.{0, 0, 0} A} (hV : IsBoundedDG k V) (n : ℤ) :
    IsBoundedDG k (DifferentialGradedModule.shift V n) := by
  obtain ⟨lo, hi, h⟩ := hV
  exact ⟨lo - n, hi - n, fun q hq ↦ h (q + n) (by omega)⟩

/-- Generic splitting of the range of `p ⊗ q` into `range p ⊗ range q` when `p, q` are
idempotent `k`-linear maps. -/
def idemProdRangeEquiv {X Y : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (p : Module.End k X) (q : Module.End k Y) (hp : ∀ x, p (p x) = p x) (hq : ∀ y, q (q y) = q y) :
    (LinearMap.range p ⊗[k] LinearMap.range q) ≃ₗ[k] LinearMap.range (TensorProduct.map p q) :=
  let fwdRaw : LinearMap.range p ⊗[k] LinearMap.range q →ₗ[k] X ⊗[k] Y :=
    TensorProduct.map (LinearMap.range p).subtype (LinearMap.range q).subtype
  have hmem : ∀ z, fwdRaw z ∈ LinearMap.range (TensorProduct.map p q) := fun z ↦ ⟨fwdRaw z, by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul u v =>
      obtain ⟨x, hx⟩ := u.2; obtain ⟨y, hy⟩ := v.2
      simp only [fwdRaw, TensorProduct.map_tmul, Submodule.coe_subtype, ← hx, ← hy, hp, hq]⟩
  let invRaw : X ⊗[k] Y →ₗ[k] LinearMap.range p ⊗[k] LinearMap.range q :=
    TensorProduct.map (p.rangeRestrict) (q.rangeRestrict)
  LinearEquiv.ofLinearMap (fwdRaw.codRestrict _ hmem) (invRaw.comp (Submodule.subtype _))
    (LinearMap.ext fun z ↦ Subtype.ext (by
      obtain ⟨w, hw⟩ := z.2
      change fwdRaw (invRaw z.1) = z.1; rw [← hw]; clear hw z
      induction w using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul x y =>
        change p (p x) ⊗ₜ[k] q (q y) = p x ⊗ₜ[k] q y; rw [hp, hq]))
    (TensorProduct.ext' fun u v ↦ by
      obtain ⟨x, hx⟩ := u.2; obtain ⟨y, hy⟩ := v.2
      change p.rangeRestrict u.1 ⊗ₜ[k] q.rangeRestrict v.1 = u ⊗ₜ[k] v
      congr 1 <;> apply Subtype.ext
      · change p u.1 = u.1; rw [← hx, hp]
      · change q v.1 = v.1; rw [← hy, hq])

lemma range_mulRight_eq_leftIdemSub {A : DifferentialGradedAlgebra.{0, 0} k} (e : A.A)
    (he : e * e = e) : LinearMap.range (LinearMap.mulRight k e) = leftIdemSub k e := by
  ext x; simp only [LinearMap.mem_range, LinearMap.mulRight_apply, mem_leftIdemSub]
  exact ⟨by rintro ⟨a, rfl⟩; rw [mul_assoc, he], fun h ↦ ⟨x, h⟩⟩

lemma range_mulLeft_eq_rightIdemSub {A : DifferentialGradedAlgebra.{0, 0} k} (e : A.A)
    (he : e * e = e) : LinearMap.range (LinearMap.mulLeft k e) = rightIdemSub k e := by
  ext x; simp only [LinearMap.mem_range, LinearMap.mulLeft_apply, mem_rightIdemSub]
  exact ⟨by rintro ⟨a, rfl⟩; rw [← mul_assoc, he], fun h ↦ ⟨x, h⟩⟩

lemma gradedTensor_tmul_mul_tmul {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} k}
    (a₁ : A₁.A) {q r : ℤ} (b₁ : A₂.grading q) (a₂ : A₁.grading r) (b₂ : A₂.A) :
    GradedTensorProduct.of k A₁.grading A₂.grading (a₁ ⊗ₜ[k] b₁.1) *
        GradedTensorProduct.of k A₁.grading A₂.grading (a₂.1 ⊗ₜ[k] b₂) =
      ((q * r).negOnePow : ℤ) • GradedTensorProduct.of k A₁.grading A₂.grading
        ((a₁ * a₂.1) ⊗ₜ[k] (b₁.1 * b₂)) :=
  (GradedTensorProduct.tmul_coe_mul_coe_tmul A₁.grading A₂.grading a₁ b₁ a₂ b₂).trans
    (by simp [GradedTensorProduct.tmul, Units.smul_def, Int.negOnePow_def])

/-- `leftIdemSub (e₁ ᵍ⊗ e₂) ≃ₗ[k] leftIdemSub e₁ ⊗ leftIdemSub e₂` for degree-0 idempotents. -/
def leftIdemTensorEquiv {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} k}
    (e₁ : A₁.A) (e₂ : A₂.A) (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂)
    (h1 : e₁ ∈ A₁.grading 0) (h2 : e₂ ∈ A₂.grading 0) :
    (leftIdemSub k e₁ ⊗[k] leftIdemSub k e₂) ≃ₗ[k]
      leftIdemSub k (A := tensorProduct A₁ A₂)
        (GradedTensorProduct.of k A₁.grading A₂.grading (e₁ ⊗ₜ[k] e₂)) :=
  let ofE := GradedTensorProduct.of k A₁.grading A₂.grading
  let e12 : (tensorProduct A₁ A₂).A := ofE (e₁ ⊗ₜ[k] e₂)
  have h12 : e12 * e12 = e12 := by
    change ofE (e₁ ⊗ₜ[k] e₂) * ofE (e₁ ⊗ₜ[k] e₂) = ofE (e₁ ⊗ₜ[k] e₂)
    rw [gradedTensor_tmul_mul_tmul k e₁ ⟨e₂, h2⟩ ⟨e₁, h1⟩ e₂, he₁, he₂]; simp [ofE]
  let p₁ := LinearMap.mulRight k e₁
  let p₂ := LinearMap.mulRight k e₂
  have hcomm : ∀ w : A₁.A ⊗[k] A₂.A, ofE (TensorProduct.map p₁ p₂ w) = ofE w * ofE (e₁ ⊗ₜ[k] e₂) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, add_mul, ha, hb]
    | tmul a b =>
      induction b using DirectSum.Decomposition.inductionOn A₂.grading with
      | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, zero_mul]
      | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, map_add, add_mul, hu, hv]
      | @homogeneous q u =>
        rw [TensorProduct.map_tmul]
        simpa [p₁, p₂, ofE] using (gradedTensor_tmul_mul_tmul k a u ⟨e₁, h1⟩ e₂).symm
  let eq1 : (LinearMap.range p₁ ⊗[k] LinearMap.range p₂) ≃ₗ[k]
      LinearMap.range (TensorProduct.map p₁ p₂) :=
    idemProdRangeEquiv k p₁ p₂ (fun x ↦ by change x * e₁ * e₁ = x * e₁; rw [mul_assoc, he₁])
      (fun y ↦ by change y * e₂ * e₂ = y * e₂; rw [mul_assoc, he₂])
  let eq2 : LinearMap.range (TensorProduct.map p₁ p₂) ≃ₗ[k] leftIdemSub k (A := tensorProduct A₁ A₂) e12 :=
    (ofE.submoduleMap _).trans (LinearEquiv.ofEq _ _ (by
      ext z; simp only [Submodule.mem_map, LinearMap.mem_range]
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        refine (mem_leftIdemSub k).mpr ?_
        have h1 : ofE (TensorProduct.map p₁ p₂ w) * ofE (e₁ ⊗ₜ[k] e₂) =
            ofE (TensorProduct.map p₁ p₂ w) := by
          rw [hcomm w, mul_assoc]; exact congrArg (ofE w * ·) h12
        exact h1
      · intro hz
        refine ⟨TensorProduct.map p₁ p₂ (ofE.symm z), ⟨ofE.symm z, rfl⟩, ?_⟩
        change ofE (TensorProduct.map p₁ p₂ (ofE.symm z)) = z
        rw [hcomm, ofE.apply_symm_apply]; exact (mem_leftIdemSub k).mp hz))
  (TensorProduct.congr (LinearEquiv.ofEq _ _ (range_mulRight_eq_leftIdemSub k e₁ he₁).symm)
    (LinearEquiv.ofEq _ _ (range_mulRight_eq_leftIdemSub k e₂ he₂).symm)).trans (eq1.trans eq2)

/-- `rightIdemSub (e₁ ᵍ⊗ e₂) ≃ₗ[k] rightIdemSub e₁ ⊗ rightIdemSub e₂` for degree-0 idempotents. -/
def rightIdemTensorEquiv {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} k}
    (e₁ : A₁.A) (e₂ : A₂.A) (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂)
    (h1 : e₁ ∈ A₁.grading 0) (h2 : e₂ ∈ A₂.grading 0) :
    (rightIdemSub k e₁ ⊗[k] rightIdemSub k e₂) ≃ₗ[k]
      rightIdemSub k (A := tensorProduct A₁ A₂)
        (GradedTensorProduct.of k A₁.grading A₂.grading (e₁ ⊗ₜ[k] e₂)) :=
  let ofE := GradedTensorProduct.of k A₁.grading A₂.grading
  let e12 : (tensorProduct A₁ A₂).A := ofE (e₁ ⊗ₜ[k] e₂)
  have h12 : e12 * e12 = e12 := by
    change ofE (e₁ ⊗ₜ[k] e₂) * ofE (e₁ ⊗ₜ[k] e₂) = ofE (e₁ ⊗ₜ[k] e₂)
    rw [gradedTensor_tmul_mul_tmul k e₁ ⟨e₂, h2⟩ ⟨e₁, h1⟩ e₂, he₁, he₂]; simp [ofE]
  let p₁ := LinearMap.mulLeft k e₁
  let p₂ := LinearMap.mulLeft k e₂
  have hcomm : ∀ w : A₁.A ⊗[k] A₂.A, ofE (TensorProduct.map p₁ p₂ w) = ofE (e₁ ⊗ₜ[k] e₂) * ofE w := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
    | tmul a b =>
      induction a using DirectSum.Decomposition.inductionOn A₁.grading with
      | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, mul_zero]
      | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, map_add, mul_add, hu, hv]
      | @homogeneous r u =>
        rw [TensorProduct.map_tmul]
        simpa [p₁, p₂, ofE] using (gradedTensor_tmul_mul_tmul k e₁ ⟨e₂, h2⟩ u b).symm
  let eq1 := idemProdRangeEquiv k p₁ p₂
    (fun x ↦ by change e₁ * (e₁ * x) = e₁ * x; rw [← mul_assoc, he₁])
    (fun y ↦ by change e₂ * (e₂ * y) = e₂ * y; rw [← mul_assoc, he₂])
  let eq2 : LinearMap.range (TensorProduct.map p₁ p₂) ≃ₗ[k] rightIdemSub k (A := tensorProduct A₁ A₂) e12 :=
    (ofE.submoduleMap _).trans (LinearEquiv.ofEq _ _ (by
      ext z; simp only [Submodule.mem_map, LinearMap.mem_range]
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        refine (mem_rightIdemSub k).mpr ?_
        have h1 : ofE (e₁ ⊗ₜ[k] e₂) * ofE (TensorProduct.map p₁ p₂ w) =
            ofE (TensorProduct.map p₁ p₂ w) := by
          rw [hcomm w, ← mul_assoc]; exact congrArg (· * ofE w) h12
        exact h1
      · intro hz
        refine ⟨TensorProduct.map p₁ p₂ (ofE.symm z), ⟨ofE.symm z, rfl⟩, ?_⟩
        change ofE (TensorProduct.map p₁ p₂ (ofE.symm z)) = z
        rw [hcomm, ofE.apply_symm_apply]; exact (mem_rightIdemSub k).mp hz))
  (TensorProduct.congr (LinearEquiv.ofEq _ _ (range_mulLeft_eq_rightIdemSub k e₁ he₁).symm)
    (LinearEquiv.ofEq _ _ (range_mulLeft_eq_rightIdemSub k e₂ he₂).symm)).trans (eq1.trans eq2)

/-- Induction principle for `(p1AA k).A` via `GradedTensorProduct.of`. -/
lemma aa_induction' {P : (p1AA k).A → Prop} (hadd : ∀ u v, P u → P v → P (u + v))
    (htmul : ∀ x y : (p1PinFD k).toDGA.A, P (aaOf k (x ⊗ₜ[k] y))) (z : (p1AA k).A) : P z := by
  let ofE := GradedTensorProduct.of k (p1PinFD k).toDGA.grading (p1PinFD k).toDGA.grading
  rw [show z = ofE (ofE.symm z) from (ofE.apply_symm_apply z).symm]
  generalize ofE.symm z = w
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
  | tmul x y => exact htmul x y

/-- `aaSub k a b ≃ₗ[k] range (pinProj k a) ⊗ range (pinProj k b)`. -/
def aaSubRangeEquiv (a b : Bool) :
    (LinearMap.range (pinProj k a) ⊗[k] LinearMap.range (pinProj k b)) ≃ₗ[k] aaSub k a b :=
  let eq1 := idemProdRangeEquiv k (pinProj k a) (pinProj k b)
    (fun x ↦ by simpa using pinProj_comp k a a x)
    (fun y ↦ by simpa using pinProj_comp k b b y)
  eq1.trans (((GradedTensorProduct.of k (p1PinFD k).toDGA.grading (p1PinFD k).toDGA.grading).submoduleMap _).trans
    (LinearEquiv.ofEq _ _ (by
      ext z; simp only [Submodule.mem_map, LinearMap.mem_range]
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        refine (mem_aaSub_iff k a b _).mpr ?_
        change aaProj k a b (aaOf k (TensorProduct.map (pinProj k a) (pinProj k b) w)) = _
        induction w using TensorProduct.inductionOn with
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul x y =>
          rw [TensorProduct.map_tmul]
          change aaProj k a b (pinProj k a x ᵍ⊗ₜ[k] pinProj k b y) = _
          rw [aaProj_tmul]; simp [pinProj_comp]
      · intro hz
        let ofE := GradedTensorProduct.of k (p1PinFD k).toDGA.grading (p1PinFD k).toDGA.grading
        have hz' : aaProj k a b z = z := (mem_aaSub_iff k a b z).mp hz
        refine ⟨TensorProduct.map (pinProj k a) (pinProj k b) (ofE.symm z), ⟨ofE.symm z, rfl⟩, ?_⟩
        change aaOf k (TensorProduct.map (pinProj k a) (pinProj k b) (ofE.symm z)) = z
        rw [← hz']; clear hz' hz
        refine aa_induction' k (P := fun w ↦ aaOf k (TensorProduct.map (pinProj k a) (pinProj k b)
            (ofE.symm (aaProj k a b w))) = aaProj k a b w)
          (fun u v hu hv ↦ by simp only [map_add, hu, hv]) (fun x y ↦ by
            rw [aaProj_tmul]
            change aaOf k (TensorProduct.map (pinProj k a) (pinProj k b)
              (ofE.symm (ofE (pinProj k a x ⊗ₜ[k] pinProj k b y)))) =
              aaOf k (pinProj k a x ⊗ₜ[k] pinProj k b y)
            rw [ofE.symm_apply_apply, TensorProduct.map_tmul]
            simp [pinProj_comp]) z)))

/-- Graded sign-swap equivalence `M₁ ⊗ M₂ ≃ₗ[k] M₂ ⊗ M₁` sending `x ⊗ y ↦ (-1)^{|x||y|} y ⊗ x`. -/
def gradedSwapEquiv (M₁ M₂ : DifferentialGradedModule.{0, 0, 0} (degreeZero k k)) :
    (M₁.M ⊗[k] M₂.M) ≃ₗ[k] (M₂.M ⊗[k] M₁.M) :=
  let e := dgExtModule_swap_iso M₁ M₂
  LinearEquiv.ofLinearMap e.hom.toFun e.inv.toFun
    (LinearMap.ext fun x ↦ dgIso_inv_hom_apply k e x)
    (LinearMap.ext fun x ↦ dgIso_hom_inv_apply k e x)

/-- Graded Koszul sign involution `M ≃ₗ[k] M` sending `x ↦ (-1)^{|x|} x`. -/
def gradedTwistEquiv (M : DifferentialGradedModule.{0, 0, 0} (degreeZero k k)) :
    M.M ≃ₗ[k] M.M :=
  LinearEquiv.ofLinearMap (koszulPower M 1) (koszulPower M 1)
    (LinearMap.ext fun x ↦ by
      induction x using DirectSum.Decomposition.inductionOn M.grading with
      | zero => simp [map_zero]
      | add a b ha hb =>
        change koszulPower M 1 (koszulPower M 1 (a + b)) = a + b
        rw [map_add, map_add]; exact congrArg₂ (· + ·) ha hb
      | @homogeneous p a =>
        change koszulPower M 1 (koszulPower M 1 a.1) = a.1
        rw [show koszulPower M 1 a.1 = (p.negOnePow : ℤ) • a.1 by
            simpa [one_mul] using koszulPower_apply_coe M 1 p a,
          map_zsmul, show koszulPower M 1 a.1 = (p.negOnePow : ℤ) • a.1 by
            simpa [one_mul] using koszulPower_apply_coe M 1 p a,
          smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
          Int.negOnePow_even _ ⟨p, rfl⟩, Units.val_one, one_zsmul])
    (LinearMap.ext fun x ↦ by
      induction x using DirectSum.Decomposition.inductionOn M.grading with
      | zero => simp [map_zero]
      | add a b ha hb =>
        change koszulPower M 1 (koszulPower M 1 (a + b)) = a + b
        rw [map_add, map_add]; exact congrArg₂ (· + ·) ha hb
      | @homogeneous p a =>
        change koszulPower M 1 (koszulPower M 1 a.1) = a.1
        rw [show koszulPower M 1 a.1 = (p.negOnePow : ℤ) • a.1 by
            simpa [one_mul] using koszulPower_apply_coe M 1 p a,
          map_zsmul, show koszulPower M 1 a.1 = (p.negOnePow : ℤ) • a.1 by
            simpa [one_mul] using koszulPower_apply_coe M 1 p a,
          smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
          Int.negOnePow_even _ ⟨p, rfl⟩, Units.val_one, one_zsmul])

lemma modIdemSub_regular_eq {A : DifferentialGradedAlgebra.{0, 0} k} (e : A.A) :
    modIdemSub (regularModule A) e = leftIdemSub k e := by
  ext x; exact (mem_leftIdemSub k).symm

lemma p1ForgetAlgHom_idem (v : Fin 8) :
    p1ForgetAlgHom k ((p1DiagFD k).idem v) = (p1PinFD k).idem v :=
  p1ForgetAlgHom_vertexIdempotent k (P1V.of false v)

lemma aa_induction_hom' {P : (p1AA k).A → Prop} (h0 : P 0)
    (hadd : ∀ u v, P u → P v → P (u + v))
    (htmul : ∀ (p q : ℤ) (x : (p1PinFD k).toDGA.grading p) (y : (p1PinFD k).toDGA.grading q),
      P (aaOf k (x.1 ⊗ₜ[k] y.1))) : ∀ z : (p1AA k).A, P z :=
  aa_induction' k hadd fun x y ↦ by
    induction x using DirectSum.Decomposition.inductionOn (p1PinFD k).toDGA.grading with
    | zero => rw [TensorProduct.zero_tmul, map_zero]; exact h0
    | add a b ha hb => rw [TensorProduct.add_tmul, map_add]; exact hadd _ _ ha hb
    | @homogeneous p x =>
      induction y using DirectSum.Decomposition.inductionOn (p1PinFD k).toDGA.grading with
      | zero => rw [TensorProduct.tmul_zero, map_zero]; exact h0
      | add c d hc hd => rw [TensorProduct.tmul_add, map_add]; exact hadd _ _ hc hd
      | @homogeneous q y => exact htmul p q x y

lemma aaProj_mul_e44_zero_of_pin {a b : Bool} (hab : a = true ∨ b = true)
    (z : (p1AA k).A) (hz : z ∈ aaSub k a b) :
    z * aaOf k ((p1PinFD k).idem (4 : Fin 8) ⊗ₜ[k] (p1PinFD k).idem (4 : Fin 8)) = 0 := by
  rw [← aaProj_eq_self_of_mem k hz]; clear hz
  have h4 : (p1PinFD k).idem (4 : Fin 8) ∈ (p1PinFD k).toDGA.grading 0 := (p1PinFD k).idem_deg0 (4 : Fin 8)
  refine aa_induction_hom' k
    (P := fun w ↦ aaProj k a b w * aaOf k ((p1PinFD k).idem (4 : Fin 8) ⊗ₜ[k] (p1PinFD k).idem (4 : Fin 8)) = 0)
    (by rw [map_zero, zero_mul])
    (fun u v hu hv ↦ by rw [map_add, add_mul, hu, hv, add_zero])
    (fun p q x y ↦ ?_) z
  rw [show aaProj k a b (aaOf k (x.1 ⊗ₜ[k] y.1)) =
      aaOf k (pinProj k a x.1 ⊗ₜ[k] pinProj k b y.1) from aaProj_tmul k a b x.1 y.1]
  have hy := pinProj_mem_grading k b q y.1 y.2
  rw [gradedTensor_tmul_mul_tmul k (pinProj k a x.1) ⟨_, hy⟩ ⟨_, h4⟩ ((p1PinFD k).idem (4 : Fin 8))]
  rcases hab with rfl | rfl
  · rw [p1_pinProj_true_mul_e4 k x.1, TensorProduct.zero_tmul, map_zero, smul_zero]
  · rw [p1_pinProj_true_mul_e4 k y.1, TensorProduct.tmul_zero, map_zero, smul_zero]

lemma aaProj_e55_mul_zero_of_pin {a b : Bool} (hab : a = true ∨ b = true)
    (z : (p1AA k).A) (hz : z ∈ aaSub k a b) :
    aaOf k ((p1PinFD k).idem (5 : Fin 8) ⊗ₜ[k] (p1PinFD k).idem (5 : Fin 8)) * z = 0 := by
  rw [← aaProj_eq_self_of_mem k hz]; clear hz
  have h5 : (p1PinFD k).idem (5 : Fin 8) ∈ (p1PinFD k).toDGA.grading 0 := (p1PinFD k).idem_deg0 (5 : Fin 8)
  refine aa_induction_hom' k
    (P := fun w ↦ aaOf k ((p1PinFD k).idem (5 : Fin 8) ⊗ₜ[k] (p1PinFD k).idem (5 : Fin 8)) * aaProj k a b w = 0)
    (by rw [map_zero, mul_zero])
    (fun u v hu hv ↦ by rw [map_add, mul_add, hu, hv, add_zero])
    (fun p q x y ↦ ?_) z
  rw [show aaProj k a b (aaOf k (x.1 ⊗ₜ[k] y.1)) =
      aaOf k (pinProj k a x.1 ⊗ₜ[k] pinProj k b y.1) from aaProj_tmul k a b x.1 y.1]
  have hx := pinProj_mem_grading k a p x.1 x.2
  rw [gradedTensor_tmul_mul_tmul k ((p1PinFD k).idem (5 : Fin 8)) ⟨_, h5⟩ ⟨_, hx⟩ (pinProj k b y.1)]
  rcases hab with rfl | rfl
  · rw [p1_e5_mul_pinProj_true k x.1, TensorProduct.zero_tmul, map_zero, smul_zero]
  · rw [p1_e5_mul_pinProj_true k y.1, TensorProduct.tmul_zero, map_zero, smul_zero]

lemma aaProj_tt_d_etaEta :
    aaProj k true true ((p1AA k).d (aaOf k (p1Eta k ⊗ₜ[k] p1Eta k))) = 0 := by
  have hd := DifferentialGradedAlgebra.tensorProductDifferential_tmul_aux
    (p1PinFD k).toDGA (p1PinFD k).toDGA (-1) ⟨p1Eta k, p1Eta_mem_grading k⟩ (p1Eta k)
  change aaProj k true true (DifferentialGradedAlgebra.tensorProductDifferential _ _
    ((⟨p1Eta k, p1Eta_mem_grading k⟩ : (p1PinFD k).toDGA.grading (-1)).1 ᵍ⊗ₜ[k] p1Eta k)) = 0
  rw [hd, map_add, map_zsmul, aaProj_tmul, aaProj_tmul, p1Eta_d, pinProj_true_p1ForgetHom]
  simp [GradedTensorProduct.tmul]

lemma aaKoszul_d' (z : (p1AA k).A) : (p1AA k).d (aaKoszul k z) = -(aaKoszul k ((p1AA k).d z)) := by
  induction z using DirectSum.Decomposition.inductionOn (p1AA k).grading with
  | zero => simp [map_zero, neg_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb, neg_add]
  | @homogeneous p a =>
    rw [aaKoszul_of_mem k a.2, map_zsmul, aaKoszul_of_mem k ((p1AA k).d_mem p a.1 a.2),
      Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one,
      mul_neg, mul_one, neg_smul]
    exact (neg_neg _).symm

lemma aaSub_mul_ff_tt {x y : (p1AA k).A} (hx : x ∈ aaSub k false false) (hy : y ∈ aaSub k true true) :
    x * y ∈ aaSub k true true :=
  @aaSub_mul_mem k _ false false true true x y hx hy (fun h ↦ Bool.false_ne_true h.1) (fun h ↦ Bool.false_ne_true h.1)

lemma aaSub_mul_tt_ff {x y : (p1AA k).A} (hx : x ∈ aaSub k true true) (hy : y ∈ aaSub k false false) :
    x * y ∈ aaSub k true true :=
  @aaSub_mul_mem k _ true true false false x y hx hy (fun h ↦ Bool.false_ne_true h.2) (fun h ↦ Bool.false_ne_true h.2)

lemma aaSub_mul_ff_tf {x y : (p1AA k).A} (hx : x ∈ aaSub k false false) (hy : y ∈ aaSub k true false) :
    x * y ∈ aaSub k true false :=
  @aaSub_mul_mem k _ false false true false x y hx hy (fun h ↦ Bool.false_ne_true h.1) (fun h ↦ Bool.false_ne_true h.1)

lemma aaSub_mul_tf_ff {x y : (p1AA k).A} (hx : x ∈ aaSub k true false) (hy : y ∈ aaSub k false false) :
    x * y ∈ aaSub k true false :=
  @aaSub_mul_mem k _ true false false false x y hx hy (fun h ↦ Bool.false_ne_true h.2) (fun h ↦ Bool.false_ne_true h.1)

lemma aaSub_mul_ff_ft {x y : (p1AA k).A} (hx : x ∈ aaSub k false false) (hy : y ∈ aaSub k false true) :
    x * y ∈ aaSub k false true :=
  @aaSub_mul_mem k _ false false false true x y hx hy (fun h ↦ Bool.false_ne_true h.1) (fun h ↦ Bool.false_ne_true h.1)

lemma aaSub_mul_ft_ff {x y : (p1AA k).A} (hx : x ∈ aaSub k false true) (hy : y ∈ aaSub k false false) :
    x * y ∈ aaSub k false true :=
  @aaSub_mul_mem k _ false true false false x y hx hy (fun h ↦ Bool.false_ne_true h.1) (fun h ↦ Bool.false_ne_true h.2)

lemma aaSub_mul_ff_ff {x y : (p1AA k).A} (hx : x ∈ aaSub k false false) (hy : y ∈ aaSub k false false) :
    x * y ∈ aaSub k false false :=
  @aaSub_mul_mem k _ false false false false x y hx hy (fun h ↦ Bool.false_ne_true h.1) (fun h ↦ Bool.false_ne_true h.1)

/-- Shorthand for `η ⊗ η ∈ A ⊗ A`. -/
def p1EtaEta : (p1AA k).A := aaOf k (p1Eta k ⊗ₜ[k] p1Eta k)

lemma p1EtaEta_mem : p1EtaEta k ∈ aaSub k true true := by
  rw [mem_aaSub_iff]
  change aaProj k true true (p1Eta k ᵍ⊗ₜ[k] p1Eta k) = p1EtaEta k
  rw [aaProj_tmul, p1Eta_pinProj]
  simp [GradedTensorProduct.tmul, p1EtaEta, aaOf]

lemma p1EtaEta_mem_grading : p1EtaEta k ∈ (p1AA k).grading (-2) :=
  DifferentialGradedAlgebra.tmul_mem_grading _ _ (-1) (-1) _ _
    (p1Eta_mem_grading k) (p1Eta_mem_grading k)

/-- The `k`-linear multiplication map `D e_{(4,4)} ⊗ e_{(5,5)} D → aaSub k true true`
sending `u ⊗ v ↦ mapD u * (η ⊗ η) * mapD v`. -/
def aaSubTTMul :
    (leftIdemSub k (A := (p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA)
        (GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading
          ((p1DiagFD k).idem (4 : Fin 8) ⊗ₜ[k] (p1DiagFD k).idem (4 : Fin 8))) ⊗[k]
      rightIdemSub k (A := (p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA)
        (GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading
          ((p1DiagFD k).idem (5 : Fin 8) ⊗ₜ[k] (p1DiagFD k).idem (5 : Fin 8)))) →ₗ[k]
      aaSub k true true :=
  let mapD := (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom
  TensorProduct.lift
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟨mapD u.1 * p1EtaEta k * mapD v.1,
            aaSub_mul_tt_ff k (aaSub_mul_ff_tt k (mapD_mem_aaSubFF k u.1) (p1EtaEta_mem k))
              (mapD_mem_aaSubFF k v.1)⟩
          map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add, mul_add])
          map_smul' := fun r _ ↦ Subtype.ext (by simp [map_smul, mul_smul_comm]) }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp [map_add, add_mul])
      map_smul' := fun r _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp [map_smul, smul_mul_assoc]) }

set_option maxHeartbeats 400000 in
lemma aaSubTT_mul_bijective : Function.Bijective (aaSubTTMul k) := by
  let e4 := (p1DiagFD k).idem (4 : Fin 8)
  let e5 := (p1DiagFD k).idem (5 : Fin 8)
  let D := (p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA
  let e44 : D.A := GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading
    (e4 ⊗ₜ[k] e4)
  let e55 : D.A := GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading
    (e5 ⊗ₜ[k] e5)
  let mapD := (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom
  let f := aaSubTTMul k
  let L4 := leftIdemDGMod k e4 ((p1DiagFD k).idem_self (4 : Fin 8)) ((p1DiagFD k).idem_deg0 (4 : Fin 8)) ((p1DiagFD k).idem_d (4 : Fin 8))
  let R5 := rightIdemDGMod k e5 ((p1DiagFD k).idem_self (5 : Fin 8)) ((p1DiagFD k).idem_deg0 (5 : Fin 8)) ((p1DiagFD k).idem_d (5 : Fin 8))
  let eqL4 : leftIdemSub k e4 ≃ₗ[k] L4.M := LinearEquiv.ofEq _ _ (modIdemSub_regular_eq k e4).symm
  let eqR5 : rightIdemSub k e5 ≃ₗ[k] R5.M := LinearEquiv.refl k _
  let eL : (L4.M ⊗[k] L4.M) ≃ₗ[k] leftIdemSub k (A := D) e44 :=
    (TensorProduct.congr eqL4.symm eqL4.symm).trans
      (leftIdemTensorEquiv k e4 e4 ((p1DiagFD k).idem_self (4 : Fin 8)) ((p1DiagFD k).idem_self (4 : Fin 8))
        ((p1DiagFD k).idem_deg0 (4 : Fin 8)) ((p1DiagFD k).idem_deg0 (4 : Fin 8)))
  let eR : (R5.M ⊗[k] R5.M) ≃ₗ[k] rightIdemSub k (A := D) e55 :=
    rightIdemTensorEquiv k e5 e5 ((p1DiagFD k).idem_self (5 : Fin 8)) ((p1DiagFD k).idem_self (5 : Fin 8))
      ((p1DiagFD k).idem_deg0 (5 : Fin 8)) ((p1DiagFD k).idem_deg0 (5 : Fin 8))
  let ePin : (L4.M ⊗[k] R5.M) ≃ₗ[k] LinearMap.range (pinProj k true) :=
    (TensorProduct.congr eqL4.symm eqR5.symm).trans (pinSplitEquiv k)
  let eMid : ((L4.M ⊗[k] L4.M) ⊗[k] (R5.M ⊗[k] R5.M)) ≃ₗ[k]
      ((L4.M ⊗[k] R5.M) ⊗[k] (L4.M ⊗[k] R5.M)) :=
    (TensorProduct.congr (TensorProduct.congr (LinearEquiv.refl k L4.M) (gradedTwistEquiv k L4))
      (LinearEquiv.refl k (R5.M ⊗[k] R5.M))).trans
    ((TensorProduct.assoc k L4.M L4.M (R5.M ⊗[k] R5.M)).trans
    ((TensorProduct.congr (LinearEquiv.refl k L4.M)
      ((TensorProduct.assoc k L4.M R5.M R5.M).symm.trans
      ((TensorProduct.congr (gradedSwapEquiv k (DifferentialGradedModule.shift L4 1) R5)
        (LinearEquiv.refl k R5.M)).trans
      (TensorProduct.assoc k R5.M L4.M R5.M)))).trans
    (TensorProduct.assoc k L4.M R5.M (L4.M ⊗[k] R5.M)).symm))
  let eTot : ((L4.M ⊗[k] L4.M) ⊗[k] (R5.M ⊗[k] R5.M)) ≃ₗ[k] aaSub k true true :=
    eMid.trans ((TensorProduct.congr ePin ePin).trans (aaSubRangeEquiv k true true))
  have heq : f.comp (TensorProduct.congr eL eR).toLinearMap = eTot.toLinearMap := by
    refine TensorProduct.ext' fun u v ↦ ?_
    let g₁ : (L4.M ⊗[k] L4.M) ⊗[k] (R5.M ⊗[k] R5.M) →ₗ[k] aaSub k true true :=
      f.comp (TensorProduct.congr eL eR).toLinearMap
    let g₂ : (L4.M ⊗[k] L4.M) ⊗[k] (R5.M ⊗[k] R5.M) →ₗ[k] aaSub k true true := eTot.toLinearMap
    change g₁ (u ⊗ₜ[k] v) = g₂ (u ⊗ₜ[k] v)
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]
    | tmul a₁ b₁ =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ => rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]
      | tmul a₂ b₂ =>
        induction b₁ using DirectSum.Decomposition.inductionOn L4.grading with
        | zero => simp [TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero]
        | add x y hx hy => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hy]
        | @homogeneous q b₁ =>
          induction a₂ using DirectSum.Decomposition.inductionOn R5.grading with
          | zero => simp [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
          | add x y hx hy => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hx, hy]
          | @homogeneous r a₂ =>
            apply Subtype.ext
            let ι : (p1DiagFD k).toDGA.A →ₐ[k] (p1PinFD k).toDGA.A := (p1ForgetHom k).toAlgebraHom
            have hb₁' : ι b₁.1.1 ∈ (p1PinFD k).toDGA.grading q :=
              (p1ForgetHom k).map_grading q b₁.1.1 b₁.2
            have ha₂' : ι a₂.1.1 ∈ (p1PinFD k).toDGA.grading r :=
              (p1ForgetHom k).map_grading r a₂.1.1 a₂.2
            have heta : p1Eta k ∈ (p1PinFD k).toDGA.grading (-1) := p1Eta_mem_grading k
            have hbe : ι b₁.1.1 * p1Eta k ∈ (p1PinFD k).toDGA.grading (q + -1) :=
              SetLike.GradedMul.mul_mem hb₁' heta
            have hlhs : (g₁ ((a₁ ⊗ₜ[k] b₁.1) ⊗ₜ[k] (a₂.1 ⊗ₜ[k] b₂))).1 =
                ((q * -1 + (q + -1) * r).negOnePow : ℤ) •
                  aaOf k ((ι a₁.1 * p1Eta k * ι a₂.1.1) ⊗ₜ[k] (ι b₁.1.1 * p1Eta k * ι b₂.1)) := by
              change mapD (a₁.1 ᵍ⊗ₜ[k] b₁.1.1 : (p1DiagFD k).toDGA.grading ᵍ⊗[k] (p1DiagFD k).toDGA.grading) *
                aaOf k (p1Eta k ⊗ₜ[k] p1Eta k) *
                mapD (a₂.1.1 ᵍ⊗ₜ[k] b₂.1 : (p1DiagFD k).toDGA.grading ᵍ⊗[k] (p1DiagFD k).toDGA.grading) = _
              rw [DifferentialGradedAlgebra.tensorHomPair_tmul,
                DifferentialGradedAlgebra.tensorHomPair_tmul]
              change aaOf k (ι a₁.1 ⊗ₜ[k] ι b₁.1.1) * aaOf k (p1Eta k ⊗ₜ[k] p1Eta k) *
                aaOf k (ι a₂.1.1 ⊗ₜ[k] ι b₂.1) = _
              rw [gradedTensor_tmul_mul_tmul k (ι a₁.1) ⟨_, hb₁'⟩ ⟨_, heta⟩ (p1Eta k),
                smul_mul_assoc,
                gradedTensor_tmul_mul_tmul k (ι a₁.1 * p1Eta k) ⟨_, hbe⟩ ⟨_, ha₂'⟩ (ι b₂.1),
                smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
            have htw : gradedTwistEquiv k L4 b₁.1 = (q.negOnePow : ℤ) • b₁.1 := by
              simpa [gradedTwistEquiv, one_mul] using koszulPower_apply_coe L4 1 q b₁
            have hsw : gradedSwapEquiv k (DifferentialGradedModule.shift L4 1) R5 (b₁.1 ⊗ₜ[k] a₂.1) =
                (((q - 1) * r).negOnePow : ℤ) • (a₂.1 ⊗ₜ[k] b₁.1) :=
              swap_hom_tmul (DifferentialGradedModule.shift L4 1) R5
                ⟨b₁.1, by change b₁.1 ∈ L4.grading (q - 1 + 1); rw [sub_add_cancel]; exact b₁.2⟩ a₂
            have hrhs : (g₂ ((a₁ ⊗ₜ[k] b₁.1) ⊗ₜ[k] (a₂.1 ⊗ₜ[k] b₂))).1 =
                ((q + (q - 1) * r).negOnePow : ℤ) •
                  aaOf k ((ι a₁.1 * p1Eta k * ι a₂.1.1) ⊗ₜ[k] (ι b₁.1.1 * p1Eta k * ι b₂.1)) := by
              change (aaSubRangeEquiv k true true (TensorProduct.map ePin.toLinearMap ePin.toLinearMap
                (eMid ((a₁ ⊗ₜ[k] b₁.1) ⊗ₜ[k] (a₂.1 ⊗ₜ[k] b₂))))).1 = _
              have hm : eMid ((a₁ ⊗ₜ[k] b₁.1) ⊗ₜ[k] (a₂.1 ⊗ₜ[k] b₂)) =
                  ((q + (q - 1) * r).negOnePow : ℤ) • ((a₁ ⊗ₜ[k] a₂.1) ⊗ₜ[k] (b₁.1 ⊗ₜ[k] b₂)) := by
                dsimp only [eMid, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
                  LinearEquiv.refl_apply, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul]
                rw [htw, zsmul_tmul' k, map_zsmul, hsw, zsmul_tmul' k, zsmul_tmul' k,
                  map_zsmul, map_zsmul, TensorProduct.assoc_tmul,
                  ← Int.cast_smul_eq_zsmul k, TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul k,
                  ← Int.cast_smul_eq_zsmul k, TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul k,
                  map_zsmul, map_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
                  TensorProduct.assoc_symm_tmul]
              rw [hm, map_zsmul, map_zsmul, Submodule.coe_smul_of_tower]
              rfl
            rw [hlhs, hrhs]
            congr 1; apply congrArg (fun u : ℤˣ ↦ (u : ℤ))
            rw [show q * -1 + (q + -1) * r = (q + (q - 1) * r) - (q + q) by ring,
              Int.negOnePow_sub, Int.negOnePow_even _ ⟨q, rfl⟩, mul_one]
  have hb : Function.Bijective (⇑f ∘ ⇑(TensorProduct.congr eL eR)) := by
    rw [show ⇑f ∘ ⇑(TensorProduct.congr eL eR) = ⇑eTot from funext fun x ↦ LinearMap.congr_fun heq x]
    exact eTot.bijective
  exact (Function.Bijective.of_comp_iff f (TensorProduct.congr eL eR).bijective).mp hb

/-- Helper: in `A₀ ⊗ A₀`, `p1ForgetEquiv ⊗ p1ForgetEquiv` is `mapD`. -/
def aaMapDEquivFF :
    ((p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA).A ≃ₗ[k] aaSub k false false :=
  (GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading).symm.trans
    ((TensorProduct.congr (p1ForgetEquiv k) (p1ForgetEquiv k)).trans (aaSubRangeEquiv k false false))

lemma aaMapDEquivFF_apply (z : ((p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA).A) :
    (aaMapDEquivFF k z).1 =
      (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom z := by
  let f : ((p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA).A →ₗ[k] (p1AA k).A :=
    (aaSub k false false).subtype.comp (aaMapDEquivFF k).toLinearMap
  let g : ((p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA).A →ₗ[k] (p1AA k).A :=
    (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom.toLinearMap
  change f z = g z
  let ofD := GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading
  rw [← ofD.apply_symm_apply z]
  have hfg : f.comp ofD.toLinearMap = g.comp ofD.toLinearMap := TensorProduct.ext' fun x y ↦ by
    change aaOf k (p1ForgetAlgHom k x ⊗ₜ[k] p1ForgetAlgHom k y) =
      (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom
        (x ᵍ⊗ₜ[k] y)
    rw [DifferentialGradedAlgebra.tensorHomPair_tmul]; rfl
  exact LinearMap.congr_fun hfg (ofD.symm z)

/-- The quotient DG `k`-module `C⟨θ⟩ / C = aaSub true true[1]`. -/
def psThetaQuotMod : DifferentialGradedModule.{0, 0, 0} (degreeZero k k) :=
  letI := idemSubDecomposition k (p1AA k).grading (aaSub k true true) (aaProj k true true)
    (fun x ↦ ⟨x, rfl⟩) (fun _ hx ↦ aaProj_eq_self_of_mem k hx)
    (fun n x hx ↦ aaProj_mem_grading k true true n x hx)
  DifferentialGradedModule.shift (mkDegZeroMod k (aaSub k true true)
    (fun n ↦ ((p1AA k).grading n).comap (aaSub k true true).subtype)
    { toFun := fun t ↦ PSAlg.aaSubMk k true true ((p1AA k).d t.1)
      map_add' := fun _ _ ↦ Subtype.ext (by simp [PSAlg.aaSubMk_val, map_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [PSAlg.aaSubMk_val, map_smul]) }
    (LinearMap.ext fun t ↦ Subtype.ext (by
      change aaProj k true true ((p1AA k).d (aaProj k true true ((p1AA k).d t.1))) = 0
      have hsum := aaProj_sum k ((p1AA k).d t.1)
      rw [aaProj_d_eq_zero k (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) t.2, zero_add] at hsum
      have hd := congrArg (fun u ↦ aaProj k true true ((p1AA k).d u)) hsum
      have hdd : (p1AA k).d ((p1AA k).d t.1) = 0 := congrArg (fun f ↦ f t.1) (p1AA k).d_comp_d
      rw [map_add, map_add, map_add, map_add, hdd, map_zero,
        aaProj_d_eq_zero k (Or.inr (Or.inl ⟨rfl, rfl⟩)) ⟨_, rfl⟩,
        aaProj_d_eq_zero k (Or.inl ⟨rfl, rfl⟩) ⟨_, rfl⟩, zero_add, zero_add] at hd
      exact hd))
    (fun n t ht ↦ aaProj_mem_grading k true true (n + 1) _ ((p1AA k).d_mem n t.1 ht))) 1

/-- Left `C`-action on `psThetaQuotMod k`: `c · t = aaKoszul c.d0 * t`. -/
def psThetaQuotAct : (puncturedSquareFD k).toDGA.A →ₗ[k] Module.End k (psThetaQuotMod k).M where
  toFun c :=
    { toFun := fun t ↦ ⟨aaKoszul k c.d0.1 * t.1, aaSub_mul_ff_tt k (aaKoszul_mem_aaSub k c.d0.2) t.2⟩
      map_add' := fun t₁ t₂ ↦ Subtype.ext (by
        change aaKoszul k c.d0.1 * (t₁.1 + t₂.1) = aaKoszul k c.d0.1 * t₁.1 + aaKoszul k c.d0.1 * t₂.1
        exact mul_add _ _ _)
      map_smul' := fun r t ↦ Subtype.ext (by
        change aaKoszul k c.d0.1 * (r • t.1) = r • (aaKoszul k c.d0.1 * t.1)
        exact mul_smul_comm _ _ _) }
  map_add' c₁ c₂ := LinearMap.ext fun t ↦ Subtype.ext (by
    change aaKoszul k (c₁.d0.1 + c₂.d0.1) * t.1 = aaKoszul k c₁.d0.1 * t.1 + aaKoszul k c₂.d0.1 * t.1
    rw [map_add, add_mul])
  map_smul' r c := LinearMap.ext fun t ↦ Subtype.ext (by
    change aaKoszul k (r • c.d0.1) * t.1 = r • (aaKoszul k c.d0.1 * t.1)
    rw [map_smul, smul_mul_assoc])

/-- `C⟨θ⟩ / C` as a DG `(C, k)`-bimodule. -/
def psThetaQuotBim : Bimodule (puncturedSquareFD k).toDGA (degreeZero k k) :=
  mkLeftBim k (psThetaQuotMod k) (psThetaQuotAct k)
    (fun n p c t hc ht ↦ by
      change aaKoszul k c.d0.1 * t.1 ∈ (p1AA k).grading (p + n + 1)
      have h := SetLike.GradedMul.mul_mem (aaKoszul_mem_grading k hc.1) ht
      rwa [show n + (p + 1) = p + n + 1 by omega] at h)
    (fun t ↦ Subtype.ext (by change aaKoszul k 1 * t.1 = t.1; rw [aaKoszul_one, one_mul]))
    (fun a b t ↦ Subtype.ext (by
      change aaKoszul k (a.d0.1 * b.d0.1) * t.1 = aaKoszul k a.d0.1 * (aaKoszul k b.d0.1 * t.1)
      rw [aaKoszul_mul, mul_assoc]))
    (fun n c t hc ↦ by
      let := (psThetaQuotMod k).decomposition
      induction t using DirectSum.Decomposition.inductionOn (psThetaQuotMod k).grading with
      | zero => exact (map_zero _).trans (by simp [map_zero])
      | add t₁ t₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]; abel
      | @homogeneous m t =>
        have hT := congrArg (fun x : PSTheta k ↦ x.t)
          (PSTheta.diff_leibniz k n m ⟨c, 0⟩ ⟨0, t.1⟩ ⟨hc, zero_mem _⟩ ⟨zero_mem _, t.2⟩)
        apply Subtype.ext
        have h' := congrArg Subtype.val hT
        simp only [PSTheta.diff, PSTheta.mul_t_val, PSTheta.mul_c, PSTheta.add_t, PSTheta.zsmul_t,
          PSAlg.zero_d0, PSAlg.add_d0, omegaEmb, LinearMap.coe_mk, AddHom.coe_mk, mul_zero,
          add_zero, zero_add, Submodule.coe_zero, Submodule.coe_add, Submodule.coe_neg,
          AddSubgroupClass.coe_zsmul, PSAlg.aaSubMk_val, map_zero, neg_zero] at h'
        change aaKoszul k (PSAlg.diff k c).d0.1 * t.1.1 =
          (1 : ℤ).negOnePow • aaProj k true true ((p1AA k).d (aaKoszul k c.d0.1 * t.1.1)) -
            (n.negOnePow : ℤ) • (aaKoszul k c.d0.1 *
              ((1 : ℤ).negOnePow • aaProj k true true ((p1AA k).d t.1.1)))
        have h'' : -aaProj k true true ((p1AA k).d (aaKoszul k c.d0.1 * t.1.1)) =
            aaKoszul k (PSAlg.diff k c).d0.1 * t.1.1 +
              (n.negOnePow : ℤ) • (aaKoszul k c.d0.1 * -(aaProj k true true ((p1AA k).d t.1.1))) := h'
        rw [mul_neg, smul_neg, ← sub_eq_add_neg] at h''
        refine (eq_add_of_sub_eq h''.symm).trans ?_
        simp only [Int.negOnePow_one, Units.neg_smul, one_smul, mul_neg, smul_neg, sub_neg_eq_add])

lemma psThetaQuotBim_leftActionTotal (a : (puncturedSquareFD k).toDGA.A) (t : (psThetaQuotMod k).M) :
    leftActionTotal (puncturedSquareFD k).toDGA (degreeZero k k)
      (psThetaQuotBim k).rightModule (psThetaQuotBim k).leftAction.val a t =
      ⟨aaKoszul k a.d0.1 * t.1, aaSub_mul_ff_tt k (aaKoszul_mem_aaSub k a.d0.2) t.2⟩ :=
  mkLeftBim_leftActionTotal k (psThetaQuotMod k) (psThetaQuotAct k) _ _ _ _ a t

/-- The 1-arrow model bimodule `C e_{(4,4)} ⊗ (e_{(5,5)} D)[3]`. -/
abbrev psThetaFreeBim : Bimodule (puncturedSquareFD k).toDGA (degreeZero k k) :=
  leftIdemTensorBim k
    ((puncturedSquareFD k).idem (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)) : Fin 64))
    ((puncturedSquareFD k).idem_self _) ((puncturedSquareFD k).idem_deg0 _)
    ((puncturedSquareFD k).idem_d _)
    (DifferentialGradedModule.shift
      (rightIdemDGMod k
        (((p1DiagFD k).tensorFD (p1DiagFD k)).idem (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64))
        (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_self _)
        (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_deg0 _)
        (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_d _)) 3)

set_option maxHeartbeats 600000 in
/-- Bimodule map `psThetaFreeBim k ⟶ psThetaQuotBim k` sending `u ⊗ v ↦ aaKoszul u.d0 * (η ⊗ η) * mapD v`. -/
def psThetaQuotMap : psThetaFreeBim k ⟶ psThetaQuotBim k :=
  let C := (puncturedSquareFD k).toDGA
  let D := (p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA
  let e44C : C.A := (puncturedSquareFD k).idem (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)) : Fin 64)
  let e55D : D.A := ((p1DiagFD k).tensorFD (p1DiagFD k)).idem (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64)
  let mapD := (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom
  have he44C_d0 : e44C.d0.1 = aaOf k ((p1PinFD k).idem (4 : Fin 8) ⊗ₜ[k] (p1PinFD k).idem (4 : Fin 8)) := rfl
  let Qmod := psThetaQuotMod k
  let Qbim := psThetaQuotBim k
  let R55 := rightIdemDGMod k e55D (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_self _)
    (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_deg0 _) (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_d _)
  let V := DifferentialGradedModule.shift R55 3
  let M := psThetaFreeBim k
  let LC := leftIdemDGMod k e44C ((puncturedSquareFD k).idem_self _)
    ((puncturedSquareFD k).idem_deg0 _) ((puncturedSquareFD k).idem_d _)
  have hLC_zero : ∀ u : LC.M, u.1.j1.1 = 0 ∧ u.1.j2.1 = 0 ∧ u.1.u12.1 = 0 ∧ u.1.u21.1 = 0 := by
    intro u
    have hu : u.1 * e44C = u.1 := u.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := congrArg (fun x : PSAlg k ↦ x.j1.1) hu
      change u.1.d0.1 * 0 + u.1.j1.1 * e44C.d0.1 = u.1.j1.1 at this
      rw [mul_zero, zero_add, he44C_d0, aaProj_mul_e44_zero_of_pin k (Or.inl rfl) _ u.1.j1.2] at this
      exact this.symm
    · have := congrArg (fun x : PSAlg k ↦ x.j2.1) hu
      change u.1.d0.1 * 0 + u.1.j2.1 * e44C.d0.1 = u.1.j2.1 at this
      rw [mul_zero, zero_add, he44C_d0, aaProj_mul_e44_zero_of_pin k (Or.inr rfl) _ u.1.j2.2] at this
      exact this.symm
    · have := congrArg (fun x : PSAlg k ↦ x.u12.1) hu
      change u.1.d0.1 * 0 + u.1.u12.1 * e44C.d0.1 + u.1.j1.1 * 0 = u.1.u12.1 at this
      rw [mul_zero, mul_zero, zero_add, add_zero, he44C_d0,
        aaProj_mul_e44_zero_of_pin k (Or.inl rfl) _ u.1.u12.2] at this
      exact this.symm
    · have := congrArg (fun x : PSAlg k ↦ x.u21.1) hu
      change u.1.d0.1 * 0 + u.1.u21.1 * e44C.d0.1 + u.1.j2.1 * 0 = u.1.u21.1 at this
      rw [mul_zero, mul_zero, zero_add, add_zero, he44C_d0,
        aaProj_mul_e44_zero_of_pin k (Or.inl rfl) _ u.1.u21.2] at this
      exact this.symm
  have hee_mem : aaOf k (p1Eta k ⊗ₜ[k] p1Eta k) ∈ aaSub k true true := by
    rw [mem_aaSub_iff]; change aaProj k true true (p1Eta k ᵍ⊗ₜ[k] p1Eta k) = _
    rw [aaProj_tmul, p1Eta_pinProj]; simp [GradedTensorProduct.tmul, aaOf]
  let φLin : LC.M ⊗[k] V.M →ₗ[k] Qmod.M :=
    TensorProduct.lift
      { toFun := fun (u : LC.M) ↦
          { toFun := fun (v : V.M) ↦ ⟨aaKoszul k u.1.d0.1 * p1EtaEta k * mapD v.1,
              aaSub_mul_tt_ff k (aaSub_mul_ff_tt k (aaKoszul_mem_aaSub k u.1.d0.2) hee_mem)
                (mapD_mem_aaSubFF k v.1)⟩
            map_add' := fun v₁ v₂ ↦ Subtype.ext (by
              change aaKoszul k u.1.d0.1 * p1EtaEta k * mapD (v₁.1 + v₂.1) =
                aaKoszul k u.1.d0.1 * p1EtaEta k * mapD v₁.1 + aaKoszul k u.1.d0.1 * p1EtaEta k * mapD v₂.1
              exact (congrArg _ (map_add mapD v₁.1 v₂.1)).trans (mul_add _ _ _))
            map_smul' := fun r v ↦ Subtype.ext (by
              change aaKoszul k u.1.d0.1 * p1EtaEta k * mapD (r • v.1) =
                r • (aaKoszul k u.1.d0.1 * p1EtaEta k * mapD v.1)
              exact (congrArg _ (map_smul mapD r v.1)).trans (mul_smul_comm _ _ _)) }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ Subtype.ext (by
          change aaKoszul k (u₁.1.d0.1 + u₂.1.d0.1) * p1EtaEta k * mapD v.1 =
            aaKoszul k u₁.1.d0.1 * p1EtaEta k * mapD v.1 + aaKoszul k u₂.1.d0.1 * p1EtaEta k * mapD v.1
          rw [map_add (aaKoszul k), add_mul, add_mul])
        map_smul' := fun r u ↦ LinearMap.ext fun v ↦ Subtype.ext (by
          change aaKoszul k (r • u.1.d0.1) * p1EtaEta k * mapD v.1 =
            r • (aaKoszul k u.1.d0.1 * p1EtaEta k * mapD v.1)
          rw [map_smul (aaKoszul k), smul_mul_assoc, smul_mul_assoc]) }
  mkLeftBimHom k φLin
    (fun n w hw ↦ by
      change w ∈ dgExtGrading LC V n at hw
      refine Submodule.span_induction (p := fun z _ ↦ φLin z ∈ Qmod.grading n) ?_
        (by rw [map_zero]; exact zero_mem _)
        (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
        (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hw
      rintro _ ⟨i, j, u, v, hu, hv, rfl, rfl⟩
      change aaKoszul k u.1.d0.1 * aaOf k (p1Eta k ⊗ₜ[k] p1Eta k) * mapD v.1 ∈ (p1AA k).grading (i + j + 1)
      have h1 := aaKoszul_mem_grading k hu.1
      have h2 : aaOf k (p1Eta k ⊗ₜ[k] p1Eta k) ∈ (p1AA k).grading (-2) :=
        DifferentialGradedAlgebra.tmul_mem_grading _ _ (-1) (-1) _ _ (p1Eta_mem_grading k) (p1Eta_mem_grading k)
      have h3 := (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).map_grading
        (j + 3) v.1 hv
      have h := SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem h1 h2) h3
      rwa [show i + -2 + (j + 3) = i + j + 1 by omega] at h)
    (fun w ↦ by
      suffices h : φLin.comp (dgExtDifferential LC V) = Qmod.d.comp φLin from LinearMap.congr_fun h w
      refine TensorProduct.ext' fun u v ↦ ?_
      change φLin (dgExtDifferential LC V (u ⊗ₜ[k] v)) = Qmod.d (φLin (u ⊗ₜ[k] v))
      let fD : LC.M →ₗ[k] Qmod.M :=
        (φLin.comp (dgExtDifferential LC V)).comp ((TensorProduct.mk k LC.M V.M).flip v)
      let gD : LC.M →ₗ[k] Qmod.M :=
        (Qmod.d.comp φLin).comp ((TensorProduct.mk k LC.M V.M).flip v)
      suffices hu : ∀ x : LC.M, fD x = gD x from hu u
      intro x
      induction x using DirectSum.Decomposition.inductionOn LC.grading with
      | zero => exact (map_zero fD).trans (map_zero gD).symm
      | add a b ha hb => exact (map_add fD a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add gD a b).symm)
      | @homogeneous i u =>
        let fV : V.M →ₗ[k] Qmod.M :=
          (φLin.comp (dgExtDifferential LC V)).comp (TensorProduct.mk k LC.M V.M u.1)
        let gV : V.M →ₗ[k] Qmod.M :=
          (Qmod.d.comp φLin).comp (TensorProduct.mk k LC.M V.M u.1)
        suffices hv : ∀ y : V.M, fV y = gV y from hv v
        intro y
        induction y using DirectSum.Decomposition.inductionOn V.grading with
        | zero => exact (map_zero fV).trans (map_zero gV).symm
        | add a b ha hb => exact (map_add fV a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add gV a b).symm)
        | @homogeneous j v =>
          apply Subtype.ext
          change (φLin (dgExtDifferential LC V (u.1 ⊗ₜ[k] v.1))).1 = (Qmod.d (φLin (u.1 ⊗ₜ[k] v.1))).1
          rw [dgExtDifferential_tmul LC V i u v.1, map_add φLin, map_zsmul φLin]
          have hz := hLC_zero u.1
          have hku : aaKoszul k u.1.1.d0.1 ∈ (p1AA k).grading i := aaKoszul_mem_grading k u.2.1
          have hee_deg : aaOf k (p1Eta k ⊗ₜ[k] p1Eta k) ∈ (p1AA k).grading (-2) :=
            DifferentialGradedAlgebra.tmul_mem_grading _ _ (-1) (-1) _ _
              (p1Eta_mem_grading k) (p1Eta_mem_grading k)
          have hv_deg := (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).map_grading
            (j + 3) v.1.1 v.2
          have hleib1 := (p1AA k).leibniz i (-2 + (j + 3)) (aaKoszul k u.1.1.d0.1)
            (aaOf k (p1Eta k ⊗ₜ[k] p1Eta k) * mapD v.1.1) hku
            (SetLike.GradedMul.mul_mem hee_deg hv_deg)
          have hleib2 := (p1AA k).leibniz (-2) (j + 3) (aaOf k (p1Eta k ⊗ₜ[k] p1Eta k))
            (mapD v.1.1) hee_deg hv_deg
          have hd_d0 : (C.d u.1.1).d0.1 = (p1AA k).d u.1.1.d0.1 := by
            change aaProj k false false ((p1AA k).d u.1.1.d0.1 + (p1AA k).d u.1.1.j1.1 +
              (p1AA k).d u.1.1.j2.1) = _
            rw [hz.1, hz.2.1, map_zero, add_zero, add_zero]
            have hsum := aaProj_sum k ((p1AA k).d u.1.1.d0.1)
            rw [aaProj_d_eq_zero k (Or.inl ⟨rfl, rfl⟩) u.1.1.d0.2,
              aaProj_d_eq_zero k (Or.inr (Or.inl ⟨rfl, rfl⟩)) u.1.1.d0.2,
              aaProj_d_eq_zero k (Or.inl ⟨rfl, rfl⟩) u.1.1.d0.2] at hsum
            simpa using hsum
          have hkill : aaProj k true true (aaKoszul k u.1.1.d0.1 *
              ((p1AA k).d (aaOf k (p1Eta k ⊗ₜ[k] p1Eta k)) * mapD v.1.1)) = 0 := by
            have hsum := aaProj_sum k ((p1AA k).d (aaOf k (p1Eta k ⊗ₜ[k] p1Eta k)))
            rw [aaProj_tt_d_etaEta k, add_zero] at hsum
            rw [← hsum, add_mul, add_mul, mul_add, mul_add, map_add, map_add]
            rw [@aaProj_eq_zero_of_ne k _ true true false false (by decide) _
                (aaSub_mul_ff_ff k (aaKoszul_mem_aaSub k u.1.1.d0.2)
                  (aaSub_mul_ff_ff k ⟨_, rfl⟩ (mapD_mem_aaSubFF k v.1.1))),
              @aaProj_eq_zero_of_ne k _ true true true false (by decide) _
                (aaSub_mul_ff_tf k (aaKoszul_mem_aaSub k u.1.1.d0.2)
                  (aaSub_mul_tf_ff k ⟨_, rfl⟩ (mapD_mem_aaSubFF k v.1.1))),
              @aaProj_eq_zero_of_ne k _ true true false true (by decide) _
                (aaSub_mul_ff_ft k (aaKoszul_mem_aaSub k u.1.1.d0.2)
                  (aaSub_mul_ft_ff k ⟨_, rfl⟩ (mapD_mem_aaSubFF k v.1.1))), add_zero, add_zero]
          have hproj1 : aaProj k true true (aaKoszul k ((p1AA k).d u.1.1.d0.1) *
              (aaOf k (p1Eta k ⊗ₜ[k] p1Eta k) * mapD v.1.1)) =
              aaKoszul k ((p1AA k).d u.1.1.d0.1) * aaOf k (p1Eta k ⊗ₜ[k] p1Eta k) * mapD v.1.1 := by
            rw [← mul_assoc]
            have hdmem : (p1AA k).d u.1.1.d0.1 ∈ aaSub k false false := by
              rw [← hd_d0]; exact (C.d u.1.1).d0.2
            exact @aaProj_eq_self_of_mem k _ true true _ (aaSub_mul_tt_ff k
              (aaSub_mul_ff_tt k (aaKoszul_mem_aaSub k hdmem) hee_mem)
              (mapD_mem_aaSubFF k v.1.1))
          have hproj2 : aaProj k true true (aaKoszul k u.1.1.d0.1 *
              (aaOf k (p1Eta k ⊗ₜ[k] p1Eta k) * mapD (D.d v.1.1))) =
              aaKoszul k u.1.1.d0.1 * aaOf k (p1Eta k ⊗ₜ[k] p1Eta k) * mapD (D.d v.1.1) := by
            rw [← mul_assoc]
            exact @aaProj_eq_self_of_mem k _ true true _ (aaSub_mul_tt_ff k
              (aaSub_mul_ff_tt k (aaKoszul_mem_aaSub k u.1.1.d0.2) hee_mem)
              (mapD_mem_aaSubFF k _))
          have hdv_map : mapD (D.d v.1.1) = (p1AA k).d (mapD v.1.1) :=
            (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).map_d v.1.1
          have hneg1 : (1 : ℤ).negOnePow = -1 := Int.negOnePow_one
          have hneg2 : ((-2 : ℤ).negOnePow : ℤ) = 1 := by simp [Int.negOnePow_def]
          have hneg3 : ((3 : ℤ).negOnePow) = -1 := by decide
          change aaKoszul k (C.d u.1.1).d0.1 * aaOf k (p1Eta k ⊗ₜ[k] p1Eta k) * mapD v.1.1 +
              (i.negOnePow : ℤ) • (aaKoszul k u.1.1.d0.1 * aaOf k (p1Eta k ⊗ₜ[k] p1Eta k) *
                mapD ((3 : ℤ).negOnePow • D.d v.1.1)) =
            (1 : ℤ).negOnePow • aaProj k true true ((p1AA k).d
              (aaKoszul k u.1.1.d0.1 * aaOf k (p1Eta k ⊗ₜ[k] p1Eta k) * mapD v.1.1))
          rw [mul_assoc (aaKoszul k u.1.1.d0.1) (aaOf k (p1Eta k ⊗ₜ[k] p1Eta k)) (mapD v.1.1),
            hleib1, hleib2, hneg2, one_zsmul, ← hdv_map, aaKoszul_d', neg_mul, mul_add]
          simp only [map_add, map_neg, map_zsmul, hkill, zero_add,
            hproj1, hproj2, hneg1, Units.neg_smul, one_smul, neg_add, neg_neg, hd_d0, hneg3,
            mul_neg, smul_neg])
    (fun c w ↦ by
      let φRaw : LC.M ⊗[k] V.M →ₗ[k] Qmod.M := φLin
      induction (w : LC.M ⊗[k] V.M) using TensorProduct.inductionOn with
      | add a b ha hb =>
        exact (congrArg φRaw (map_add _ a b)).trans ((map_add φRaw _ _).trans
          ((congrArg₂ (· + ·) ha hb).trans ((map_add _ _ _).symm.trans (congrArg _ (map_add φRaw a b).symm))))
      | tmul u v =>
        change φRaw (leftActionTotal C (degreeZero k k) M.rightModule M.leftAction.val c (u ⊗ₜ[k] v)) =
          leftActionTotal C (degreeZero k k) Qbim.rightModule Qbim.leftAction.val c (φRaw (u ⊗ₜ[k] v))
        rw [leftIdemTensorBim_leftActionTotal]
        have hactQ := psThetaQuotBim_leftActionTotal k c (φLin (u ⊗ₜ[k] v))
        refine Eq.trans ?_ hactQ.symm
        apply Subtype.ext
        change aaKoszul k (c.d0.1 * u.1.d0.1) * p1EtaEta k * mapD v.1 =
          aaKoszul k c.d0.1 * (aaKoszul k u.1.d0.1 * p1EtaEta k * mapD v.1)
        rw [aaKoszul_mul, mul_assoc, mul_assoc, ← mul_assoc (aaKoszul k u.1.d0.1)])

set_option maxHeartbeats 600000 in
/-- `psThetaQuotMap k` is bijective, so `psThetaFreeBim k ≅ psThetaQuotBim k`. -/
lemma psThetaQuotMap_bijective : Function.Bijective (psThetaQuotMap k).rightHom.toFun := by
  let C := (puncturedSquareFD k).toDGA
  let D := (p1DiagFD k).toDGA.tensorProduct (p1DiagFD k).toDGA
  let e4 := (p1DiagFD k).idem (4 : Fin 8)
  let e5 := (p1DiagFD k).idem (5 : Fin 8)
  let e44D : D.A := ((p1DiagFD k).tensorFD (p1DiagFD k)).idem (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)) : Fin 64)
  let e55D : D.A := ((p1DiagFD k).tensorFD (p1DiagFD k)).idem (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64)
  have he44D_eq : e44D = GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading (e4 ⊗ₜ[k] e4) := by
    have h := finProdFinEquiv.symm_apply_apply ((4 : Fin 8), (4 : Fin 8))
    change GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading
      ((p1DiagFD k).idem (finProdFinEquiv.symm (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)))).1 ⊗ₜ[k]
        (p1DiagFD k).idem (finProdFinEquiv.symm (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)))).2) = _
    rw [h]
  have he55D_eq : e55D = GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading (e5 ⊗ₜ[k] e5) := by
    have h := finProdFinEquiv.symm_apply_apply ((5 : Fin 8), (5 : Fin 8))
    change GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading
      ((p1DiagFD k).idem (finProdFinEquiv.symm (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)))).1 ⊗ₜ[k]
        (p1DiagFD k).idem (finProdFinEquiv.symm (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)))).2) = _
    rw [h]
  let e44C : C.A := (puncturedSquareFD k).idem (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)) : Fin 64)
  let mapD := (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom k) (p1ForgetHom k)).toAlgebraHom
  have he44C_d0 : e44C.d0.1 = aaOf k ((p1PinFD k).idem (4 : Fin 8) ⊗ₜ[k] (p1PinFD k).idem (4 : Fin 8)) := rfl
  have he44D_map : mapD e44D = aaOf k ((p1PinFD k).idem (4 : Fin 8) ⊗ₜ[k] (p1PinFD k).idem (4 : Fin 8)) := by
    rw [he44D_eq]; change mapD (e4 ᵍ⊗ₜ[k] e4) = _
    rw [DifferentialGradedAlgebra.tensorHomPair_tmul, show (p1ForgetHom k).toAlgebraHom e4 =
      (p1PinFD k).idem (4 : Fin 8) from p1ForgetAlgHom_idem k 4]
  have he44C_eq : e44C = (psInclD k).toAlgebraHom e44D :=
    PSAlg.ext_val (he44C_d0.trans he44D_map.symm) rfl rfl rfl rfl
  let LC := leftIdemDGMod k e44C ((puncturedSquareFD k).idem_self _)
    ((puncturedSquareFD k).idem_deg0 _) ((puncturedSquareFD k).idem_d _)
  let V := DifferentialGradedModule.shift
    (rightIdemDGMod k e55D (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_self _)
      (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_deg0 _) (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_d _)) 3
  have hLC_zero : ∀ u : LC.M, u.1.j1.1 = 0 ∧ u.1.j2.1 = 0 ∧ u.1.u12.1 = 0 ∧ u.1.u21.1 = 0 := by
    intro u; have hu : u.1 * e44C = u.1 := u.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := congrArg (fun x : PSAlg k ↦ x.j1.1) hu
      change u.1.d0.1 * 0 + u.1.j1.1 * e44C.d0.1 = u.1.j1.1 at this
      rw [mul_zero, zero_add, he44C_d0, aaProj_mul_e44_zero_of_pin k (Or.inl rfl) _ u.1.j1.2] at this; exact this.symm
    · have := congrArg (fun x : PSAlg k ↦ x.j2.1) hu
      change u.1.d0.1 * 0 + u.1.j2.1 * e44C.d0.1 = u.1.j2.1 at this
      rw [mul_zero, zero_add, he44C_d0, aaProj_mul_e44_zero_of_pin k (Or.inr rfl) _ u.1.j2.2] at this; exact this.symm
    · have := congrArg (fun x : PSAlg k ↦ x.u12.1) hu
      change u.1.d0.1 * 0 + u.1.u12.1 * e44C.d0.1 + u.1.j1.1 * 0 = u.1.u12.1 at this
      rw [mul_zero, mul_zero, zero_add, add_zero, he44C_d0, aaProj_mul_e44_zero_of_pin k (Or.inl rfl) _ u.1.u12.2] at this; exact this.symm
    · have := congrArg (fun x : PSAlg k ↦ x.u21.1) hu
      change u.1.d0.1 * 0 + u.1.u21.1 * e44C.d0.1 + u.1.j2.1 * 0 = u.1.u21.1 at this
      rw [mul_zero, mul_zero, zero_add, add_zero, he44C_d0, aaProj_mul_e44_zero_of_pin k (Or.inl rfl) _ u.1.u21.2] at this; exact this.symm
  have hφ_tmul : ∀ (u : LC.M) (v : V.M),
      ((psThetaQuotMap k).rightHom.toFun (u ⊗ₜ[k] v)).1 = aaKoszul k u.1.d0.1 * p1EtaEta k * mapD v.1 :=
    fun _ _ ↦ rfl
  let φBim := psThetaQuotMap k
  let φLin : LC.M ⊗[k] V.M →ₗ[k] (psThetaQuotMod k).M := φBim.rightHom.toFun
  let Qmod := psThetaQuotMod k
  have hke44 : aaKoszul k (mapD e44D) = mapD e44D := by
      rw [aaKoszul_of_mem k ((DifferentialGradedAlgebra.tensorHomPair
        (p1ForgetHom k) (p1ForgetHom k)).map_grading 0 e44D
          (((p1DiagFD k).tensorFD (p1DiagFD k)).idem_deg0 _))]; simp [mapD]
  have hmapD_inj : Function.Injective mapD := fun x y hxy ↦
    (aaMapDEquivFF k).injective (Subtype.ext (by rw [aaMapDEquivFF_apply, aaMapDEquivFF_apply, hxy]))
  let fwdDC : leftIdemSub k (A := D) e44D →ₗ[k] LC.M :=
    { toFun := fun u ↦ ⟨(psInclD k).toAlgebraHom ((aaMapDEquivFF k).symm
          ⟨aaKoszul k (mapD u.1), aaKoszul_mem_aaSub k (mapD_mem_aaSubFF k u.1)⟩), by
        set w := (aaMapDEquivFF k).symm
          ⟨aaKoszul k (mapD u.1), aaKoszul_mem_aaSub k (mapD_mem_aaSubFF k u.1)⟩
        have hw : mapD w = aaKoszul k (mapD u.1) := by
          rw [← aaMapDEquivFF_apply]; exact congrArg Subtype.val ((aaMapDEquivFF k).apply_symm_apply _)
        have hwe : w * e44D = w := hmapD_inj (by
          rw [map_mul, hw, ← hke44, ← aaKoszul_mul, ← map_mul, (mem_leftIdemSub k).mp u.2])
        rw [he44C_eq]
        exact ((psInclD k).toAlgebraHom.map_mul w e44D).symm.trans
          (congrArg (psInclD k).toAlgebraHom hwe)⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (by
        let s₁ : aaSub k false false := ⟨aaKoszul k (mapD u₁.1), aaKoszul_mem_aaSub k (mapD_mem_aaSubFF k u₁.1)⟩
        let s₂ : aaSub k false false := ⟨aaKoszul k (mapD u₂.1), aaKoszul_mem_aaSub k (mapD_mem_aaSubFF k u₂.1)⟩
        let s₁₂ : aaSub k false false := ⟨aaKoszul k (mapD (u₁.1 + u₂.1)), aaKoszul_mem_aaSub k (mapD_mem_aaSubFF k (u₁.1 + u₂.1))⟩
        have hs : s₁₂ = s₁ + s₂ := Subtype.ext (by
          change aaKoszul k (mapD (u₁.1 + u₂.1)) = aaKoszul k (mapD u₁.1) + aaKoszul k (mapD u₂.1)
          rw [map_add, map_add])
        change (psInclD k).toAlgebraHom ((aaMapDEquivFF k).symm s₁₂) =
          (psInclD k).toAlgebraHom ((aaMapDEquivFF k).symm s₁) + (psInclD k).toAlgebraHom ((aaMapDEquivFF k).symm s₂)
        rw [hs, map_add]
        exact map_add (psInclD k).toAlgebraHom ((aaMapDEquivFF k).symm s₁) ((aaMapDEquivFF k).symm s₂))
      map_smul' := fun r u ↦ Subtype.ext (by
        let s : aaSub k false false := ⟨aaKoszul k (mapD u.1), aaKoszul_mem_aaSub k (mapD_mem_aaSubFF k u.1)⟩
        let sr : aaSub k false false := ⟨aaKoszul k (mapD (r • u.1)), aaKoszul_mem_aaSub k (mapD_mem_aaSubFF k (r • u.1))⟩
        have hs : sr = r • s := Subtype.ext (by
          change aaKoszul k (mapD (r • u.1)) = r • aaKoszul k (mapD u.1)
          rw [map_smul, map_smul])
        change (psInclD k).toAlgebraHom ((aaMapDEquivFF k).symm sr) =
          r • (psInclD k).toAlgebraHom ((aaMapDEquivFF k).symm s)
        rw [hs, map_smul]
        exact map_smul (psInclD k).toAlgebraHom r ((aaMapDEquivFF k).symm s)) }
  let bwdDC : LC.M →ₗ[k] leftIdemSub k (A := D) e44D :=
    { toFun := fun u ↦ ⟨(aaMapDEquivFF k).symm
          ⟨aaKoszul k u.1.d0.1, aaKoszul_mem_aaSub k u.1.d0.2⟩, by
        rw [mem_leftIdemSub]
        set w := (aaMapDEquivFF k).symm ⟨aaKoszul k u.1.d0.1, aaKoszul_mem_aaSub k u.1.d0.2⟩
        have hw : mapD w = aaKoszul k u.1.d0.1 := by
          rw [← aaMapDEquivFF_apply]; exact congrArg Subtype.val ((aaMapDEquivFF k).apply_symm_apply _)
        have hu0 : u.1.d0.1 * mapD e44D = u.1.d0.1 := by
          have h := congrArg (fun x : PSAlg k ↦ x.d0.1) (show u.1 * e44C = u.1 from u.2)
          change u.1.d0.1 * e44C.d0.1 = u.1.d0.1 at h
          rwa [he44C_d0, ← he44D_map] at h
        exact hmapD_inj (by rw [map_mul, hw, ← hke44, ← aaKoszul_mul, hu0])⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (by
        let s₁ : aaSub k false false := ⟨aaKoszul k u₁.1.d0.1, aaKoszul_mem_aaSub k u₁.1.d0.2⟩
        let s₂ : aaSub k false false := ⟨aaKoszul k u₂.1.d0.1, aaKoszul_mem_aaSub k u₂.1.d0.2⟩
        let s₁₂ : aaSub k false false := ⟨aaKoszul k (u₁.1.d0.1 + u₂.1.d0.1), aaKoszul_mem_aaSub k (add_mem u₁.1.d0.2 u₂.1.d0.2)⟩
        have hs : s₁₂ = s₁ + s₂ := Subtype.ext (map_add (aaKoszul k) u₁.1.d0.1 u₂.1.d0.1)
        change (aaMapDEquivFF k).symm s₁₂ = (aaMapDEquivFF k).symm s₁ + (aaMapDEquivFF k).symm s₂
        rw [hs, map_add])
      map_smul' := fun r u ↦ Subtype.ext (by
        let s : aaSub k false false := ⟨aaKoszul k u.1.d0.1, aaKoszul_mem_aaSub k u.1.d0.2⟩
        let sr : aaSub k false false := ⟨aaKoszul k (r • u.1.d0.1), aaKoszul_mem_aaSub k (Submodule.smul_mem _ r u.1.d0.2)⟩
        have hs : sr = r • s := Subtype.ext (map_smul (aaKoszul k) r u.1.d0.1)
        change (aaMapDEquivFF k).symm sr = r • (aaMapDEquivFF k).symm s
        rw [hs, map_smul]) }
  let eDC : leftIdemSub k (A := D) e44D ≃ₗ[k] LC.M :=
    LinearEquiv.ofLinearMap fwdDC bwdDC
      (LinearMap.ext fun u ↦ Subtype.ext (by
        have hz := hLC_zero u
        have hw : mapD (bwdDC u).1 = aaKoszul k u.1.d0.1 := by
          rw [← aaMapDEquivFF_apply]; exact congrArg Subtype.val ((aaMapDEquivFF k).apply_symm_apply _)
        refine PSAlg.ext_val (?_ : (fwdDC (bwdDC u)).1.d0.1 = u.1.d0.1)
          hz.1.symm hz.2.1.symm hz.2.2.1.symm hz.2.2.2.symm
        change mapD ((aaMapDEquivFF k).symm ⟨aaKoszul k (mapD (bwdDC u).1), _⟩) = u.1.d0.1
        rw [← aaMapDEquivFF_apply, show ((aaMapDEquivFF k) ((aaMapDEquivFF k).symm _)).1 =
          aaKoszul k (mapD (bwdDC u).1) from congrArg Subtype.val ((aaMapDEquivFF k).apply_symm_apply _),
          hw, aaKoszul_invol]))
      (LinearMap.ext fun u ↦ Subtype.ext (hmapD_inj (by
        let w1 := (aaMapDEquivFF k).symm ⟨aaKoszul k (mapD u.1), aaKoszul_mem_aaSub k (mapD_mem_aaSubFF k u.1)⟩
        have hw1 : mapD w1 = aaKoszul k (mapD u.1) :=
          (aaMapDEquivFF_apply k w1).symm.trans (congrArg Subtype.val ((aaMapDEquivFF k).apply_symm_apply _))
        have hw2 : mapD ((aaMapDEquivFF k).symm ⟨aaKoszul k (mapD w1), aaKoszul_mem_aaSub k (mapD_mem_aaSubFF k w1)⟩) =
            aaKoszul k (mapD w1) :=
          (aaMapDEquivFF_apply k _).symm.trans (congrArg Subtype.val ((aaMapDEquivFF k).apply_symm_apply _))
        exact hw2.trans ((congrArg (aaKoszul k) hw1).trans (aaKoszul_invol k (mapD u.1))))))
  let eDC_raw : leftIdemSub k (A := D)
      (GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading (e4 ⊗ₜ[k] e4)) ≃ₗ[k] LC.M :=
    (LinearEquiv.ofEq _ _ (congrArg (leftIdemSub k) he44D_eq.symm)).trans eDC
  let eR_raw : rightIdemSub k (A := D)
      (GradedTensorProduct.of k (p1DiagFD k).toDGA.grading (p1DiagFD k).toDGA.grading (e5 ⊗ₜ[k] e5)) ≃ₗ[k]
      rightIdemSub k (A := D) e55D :=
    LinearEquiv.ofEq _ _ (congrArg (rightIdemSub k) he55D_eq.symm)
  let eTot := TensorProduct.congr eDC_raw eR_raw
  have hcomp : ⇑φBim.rightHom.toFun ∘ ⇑eTot = ⇑(aaSubTTMul k) := by
    have hlin : (φLin : LC.M ⊗[k] V.M →ₗ[k] Qmod.M).comp eTot.toLinearMap = aaSubTTMul k :=
      TensorProduct.ext' fun u v ↦ Subtype.ext (by
        change aaKoszul k (mapD ((aaMapDEquivFF k).symm _)) * p1EtaEta k * mapD v.1 =
          mapD u.1 * p1EtaEta k * mapD v.1
        rw [← aaMapDEquivFF_apply, show ((aaMapDEquivFF k) ((aaMapDEquivFF k).symm _)).1 =
          aaKoszul k (mapD u.1) from congrArg Subtype.val ((aaMapDEquivFF k).apply_symm_apply _),
          aaKoszul_invol])
    exact funext fun z ↦ LinearMap.congr_fun hlin z
  refine (Function.Bijective.of_comp_iff (⇑φBim.rightHom.toFun) eTot.bijective).mp ?_
  rw [hcomp]; exact aaSubTT_mul_bijective k

set_option maxHeartbeats 1200000 in
/-- The 1-arrow inclusion `psThetaIncl k : C ⟶ C⟨θ⟩` is left K-flat. -/
theorem tensorPreservesQuasiIso_psThetaIncl :
    TensorPreservesQuasiIso (Bimodule.regular (psThetaIncl k)) := by
  apply tensorPreservesQuasiIso_regular_of_isLeftKFlat
  let C := (puncturedSquareFD k).toDGA
  let T := PSTheta.toDGA k
  let K : Bimodule C (degreeZero k k) := regularRight C.baseHom
  let L : Bimodule C (degreeZero k k) :=
    Bimodule.restrictRight T.baseHom (Bimodule.regular (psThetaIncl k))
  let Qmod := psThetaQuotMod k
  let Qbim : Bimodule C (degreeZero k k) := psThetaQuotBim k
  have hQ_flat : IsLeftKFlat k Qbim := isLeftKFlat_of_bijective k (psThetaQuotMap k)
    (psThetaQuotMap_bijective k)
    (isLeftKFlat_leftIdemTensorBim k _ ((puncturedSquareFD k).idem_self _)
      ((puncturedSquareFD k).idem_deg0 _) ((puncturedSquareFD k).idem_d _) _
      (isBoundedDG_shift k (rightIdemDGMod_bounded k ((p1DiagFD k).tensorFD (p1DiagFD k))
        (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64)) 3))
  let inC : C.A →ₗ[k] PSTheta k :=
    { toFun := fun c ↦ ⟨c, 0⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let prT : PSTheta k →ₗ[k] aaSub k true true :=
    { toFun := fun x ↦ x.t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let prC : PSTheta k →ₗ[k] C.A :=
    { toFun := fun x ↦ x.c
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let inT : aaSub k true true →ₗ[k] PSTheta k :=
    { toFun := fun t ↦ ⟨0, t⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hleftC : ∀ (a c : C.A),
      leftActionTotal C (degreeZero k k) (regularRight C.baseHom).rightModule
        (regularRight C.baseHom).leftAction.val a c = a * c := fun a c ↦
    leftActionTotal_restrictRight_regular k C.idHom a c
  have hleftT : ∀ (a : C.A) (x : T.A),
      leftActionTotal C (degreeZero k k) (Bimodule.restrictRight T.baseHom (Bimodule.regular (psThetaIncl k))).rightModule
        (Bimodule.restrictRight T.baseHom (Bimodule.regular (psThetaIncl k))).leftAction.val a x =
        (psThetaIncl k).toAlgebraHom a * x := fun a x ↦
    leftActionTotal_restrictRight_regular k (psThetaIncl k) a x
  have hleftQ : ∀ (a : C.A) (t : Qmod.M),
      leftActionTotal C (degreeZero k k) Qbim.rightModule Qbim.leftAction.val a t =
        ⟨aaKoszul k a.d0.1 * t.1, aaSub_mul_ff_tt k (aaKoszul_mem_aaSub k a.d0.2) t.2⟩ :=
    psThetaQuotBim_leftActionTotal k
  let fB : K ⟶ L := mkLeftBimHom k (inC : K.rightModule.M →ₗ[k] L.rightModule.M)
      (fun n c hc ↦ ⟨hc, zero_mem _⟩)
      (fun c ↦ PSTheta.ext_val (by
        change PSAlg.diff k c = PSAlg.diff k c + omegaEmb k 0
        apply PSAlg.ext_val <;> simp [omegaEmb])
        (by
          change (0 : (p1AA k).A) = -(aaProj k true true ((p1AA k).d 0))
          rw [map_zero, map_zero, neg_zero]))
      (fun a c ↦
        let c' : C.A := c
        (congrArg inC (hleftC a c')).trans
          ((show inC (a * c') = (psThetaIncl k).toAlgebraHom a * inC c' from
            PSTheta.ext_val rfl (by change (0 : (p1AA k).A) = _ * 0 + 0 * _; simp)).trans (hleftT a (inC c')).symm))
  let gB : L ⟶ Qbim := mkLeftBimHom k (prT : L.rightModule.M →ₗ[k] Qbim.rightModule.M)
      (fun n x hx ↦ hx.2)
      (fun x ↦ Subtype.ext (by
        change -(aaProj k true true ((p1AA k).d x.t.1)) =
          (1 : ℤ).negOnePow • aaProj k true true ((p1AA k).d x.t.1)
        simp [Int.negOnePow_one]))
      (fun a x ↦
        let x' : T.A := x
        (congrArg prT (hleftT a x')).trans
          ((show prT ((psThetaIncl k).toAlgebraHom a * x') =
              ⟨aaKoszul k a.d0.1 * x'.t.1, aaSub_mul_ff_tt k (aaKoszul_mem_aaSub k a.d0.2) x'.t.2⟩ from
            Subtype.ext (by change aaKoszul k a.d0.1 * x'.t.1 + 0 * _ = _; simp)).trans (hleftQ a (prT x')).symm))
  exact @isLeftKFlat_of_splitSES k _ C K L Qbim fB gB
    (prC : L.rightModule.M →ₗ[k] K.rightModule.M)
    (inT : Qbim.rightModule.M →ₗ[k] L.rightModule.M)
    (fun n x hx ↦ hx.1)
    (fun a x ↦ (congrArg prC (hleftT a x)).trans (hleftC a (prC x)).symm)
    (fun n t ht ↦ ⟨zero_mem _, ht⟩)
    (fun a t ↦ (congrArg inT (hleftQ a t)).trans
      ((show inT ⟨aaKoszul k a.d0.1 * t.1, aaSub_mul_ff_tt k (aaKoszul_mem_aaSub k a.d0.2) t.2⟩ =
          (psThetaIncl k).toAlgebraHom a * inT t from
        PSTheta.ext_val (by change (0 : C.A) = a * (0 : C.A); exact (mul_zero a).symm)
          (by change aaKoszul k a.d0.1 * t.1 = aaKoszul k a.d0.1 * t.1 + 0 * _; simp)).trans (hleftT a (inT t)).symm))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun x ↦ PSTheta.ext_val (add_zero _) (zero_add _))
    (isLeftKFlat_regularRight k C) hQ_flat

end PSLeftKFlat

end IntegralARC.PuncturedSquare
