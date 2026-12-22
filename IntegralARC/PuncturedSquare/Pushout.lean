/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.Graphs
public import IntegralARC.Lift.FiniteDirected
public import IntegralARC.Lift.ExteriorProduct

/-! # The punctured square pushout DG algebra `C` (Construction 4.1)

Over any commutative ring `R : Type`, let `A₀ = p1DiagFD R` (8 vertices, without the pin `η`) and
`A = p1PinFD R` (8 vertices, with the pin `η : 5 ⟶ 4` of degree `-1` and `dη = g - t`). This file
constructs the 64-vertex punctured pushout square DG algebra
`C = (A ⊗ A₀) ∪_{A₀ ⊗ A₀} (A₀ ⊗ A)` as a `FiniteDirectedDGA R` (`puncturedSquareFD R`).

Because arrows strictly decrease vertex index and `η : 5 ⟶ 4`, every path in `A` containing `η`
starts at a vertex `≥ 5` and ends at a vertex `≤ 4`. Consequently, splitting `A = A₀ ⊕ J` by
whether a path contains `η` gives `J * J = 0` and `d(J) * J = J * d(J) = 0`. Thus `C` splits
explicitly as a five-summand `R`-module
`C = (A₀ ⊗ A₀) ⊕ (J ⊗ A₀) ⊕ (A₀ ⊗ J) ⊕ (J ⊗ J)₁₂ ⊕ (J ⊗ J)₂₁`,
equipped with the multiplication induced by `AA = A ⊗ A` (sending `(J ⊗ A₀) · (A₀ ⊗ J)` to
`(J ⊗ J)₁₂` and `(A₀ ⊗ J) · (J ⊗ A₀)` to `(J ⊗ J)₂₁`, with all higher products vanishing) and the
componentwise differential induced by `d_{AA}`.

## Main definitions and results

* `puncturedSquareFD R`: the 64-vertex `FiniteDirectedDGA R` with vertices `finProdFinEquiv (i, j)`.
* `psInclD R`, `psIncl1 R`, `psIncl2 R`, `psProjAA R`: the canonical DG algebra homomorphisms
  from `A₀ ⊗ A₀`, `A ⊗ A₀`, `A₀ ⊗ A` into `C` and the projection `C → A ⊗ A`.
* `psEta1 R`, `psEta2 R`, `psOmega R`: the two pin images and `ω = η₂ η₁ + η₁ η₂`, with proofs
  that `ω` has degree `-2`, `d ω = 0`, `psProjAA ω = 0`, and `e_{(4,4)} ω e_{(5,5)} = ω`.
* `psGraphMod R n`: the restricted exterior product `Y_n` of `L_n ⊠ L_n` along `psProjAA R`.
* `puncturedSquareFD_isSupportedIn R`: `IsSupportedIn (puncturedSquareFD R).toDGA 42`.
* `exists_psGraphRes n`: bounded finite vertex-cell resolution of `psGraphMod ℤ n` in degrees `≤ 2`.
-/

@[expose] public noncomputable section

namespace IntegralARC.PuncturedSquare

open CategoryTheory TauCeti TauCeti.PathAlgebra DifferentialGraded DifferentialGradedModule
  IntegralARC.Lift IntegralARC.ProjectiveLine IntegralARC.Line
open scoped TensorProduct DirectSum GradedTensorProduct

local instance (priority := high) psModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) psAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) :
    Module R A.A := A.isAlg.toModule

/-! ## Section 1: Pin splitting of `A = p1PinFD R` -/

section PinSplit

/-- Whether a path in `P1V true` contains the pin arrow `η`. -/
def pathHasPin {i : P1V true} : ∀ {j : P1V true}, Quiver.Path i j → Bool
  | _, .nil => false
  | _, .cons p e => pathHasPin p || e.1.isPin

@[simp]
lemma pathHasPin_nil (i : P1V true) : pathHasPin (Quiver.Path.nil (a := i)) = false := rfl

@[simp]
lemma pathHasPin_cons {i j k : P1V true} (p : Quiver.Path i j) (e : j ⟶ k) :
    pathHasPin (p.cons e) = (pathHasPin p || e.1.isPin) := rfl

lemma pathHasPin_comp {i j k : P1V true} (p : Quiver.Path i j) (q : Quiver.Path j k) :
    pathHasPin (p.comp q) = (pathHasPin p || pathHasPin q) := by
  induction q with
  | nil => simp
  | cons q e ih => simp [Quiver.Path.comp_cons, ih, Bool.or_assoc]

lemma path_tgt_le_src {i j : P1V true} (p : Quiver.Path i j) : j.toFin ≤ i.toFin := by
  induction p with
  | nil => exact le_rfl
  | @cons j k p e ih =>
    have hlt : k.toFin < j.toFin := by
      have h := e.1.tgt_lt_src
      change (e.1.tgt : Fin 8) < (e.1.src : Fin 8) at h
      rwa [e.2.2.1, e.2.2.2] at h
    exact hlt.le.trans ih

lemma pin_bounds {i j : P1V true} {p : Quiver.Path i j} (hp : pathHasPin p = true) :
    (5 : Fin 8) ≤ i.toFin ∧ j.toFin ≤ (4 : Fin 8) := by
  induction p with
  | nil => simp at hp
  | @cons j k p e ih =>
    have hlt : k.toFin < j.toFin := by
      have h := e.1.tgt_lt_src
      rwa [e.2.2.1, e.2.2.2] at h
    simp only [pathHasPin_cons, Bool.or_eq_true] at hp
    rcases hp with hp | he
    · obtain ⟨hi, hj⟩ := ih hp
      exact ⟨hi, hlt.le.trans hj⟩
    · have heta : e.1 = .eta := by
        cases hlbl : e.1 <;> simp [hlbl, P1Label.isPin] at he ⊢
      have hj5 : j.toFin = 5 := by
        have := e.2.2.1; rw [heta] at this; exact this.symm
      have hk4 : k.toFin = 4 := by
        have := e.2.2.2; rw [heta] at this; exact this.symm
      have hji : j.toFin ≤ i.toFin := path_tgt_le_src p
      exact ⟨hj5 ▸ hji, hk4 ▸ le_rfl⟩

/-- Lift a pin-free path in `P1V true` back to `P1V false`. -/
def liftPinFreePath {i : P1V true} : ∀ {j : P1V true} (p : Quiver.Path i j),
    pathHasPin p = false → Quiver.Path (P1V.of false i.toFin) (P1V.of false j.toFin)
  | _, .nil, _ => .nil
  | _, .cons q e, hp =>
    have hq : pathHasPin q = false := by
      simp only [pathHasPin_cons, Bool.or_eq_false_iff] at hp; exact hp.1
    have he : e.1.isPin = false := by
      simp only [pathHasPin_cons, Bool.or_eq_false_iff] at hp; exact hp.2
    (liftPinFreePath q hq).cons ⟨e.1, Or.inr he, e.2.2.1, e.2.2.2⟩

variable (R : Type) [CommRing R]

lemma p1ForgetAlgHom_liftPinFreePath {i j : P1V true} (p : Quiver.Path i j)
    (hp : pathHasPin p = false) :
    p1ForgetAlgHom R (ofPath ⟨P1V.of false i.toFin, P1V.of false j.toFin, liftPinFreePath p hp⟩) =
      ofPath ⟨i, j, p⟩ := by
  induction p with
  | nil =>
    simp only [liftPinFreePath]
    rw [← vertexIdempotent_eq_ofPath, p1ForgetAlgHom_vertexIdempotent, ← vertexIdempotent_eq_ofPath]
    rfl
  | @cons j k q e ih =>
    have hq : pathHasPin q = false := by
      simp only [pathHasPin_cons, Bool.or_eq_false_iff] at hp; exact hp.1
    have he : e.1.isPin = false := by
      simp only [pathHasPin_cons, Bool.or_eq_false_iff] at hp; exact hp.2
    let e0 : P1V.of false j.toFin ⟶ P1V.of false k.toFin :=
      ⟨e.1, Or.inr he, e.2.2.1, e.2.2.2⟩
    have hsplit0 : (ofPath ⟨P1V.of false i.toFin, P1V.of false k.toFin,
        (liftPinFreePath q hq).cons e0⟩ : pathAlgebra R (P1V false)) =
        ofArrow (k := R) e0 * ofPath ⟨P1V.of false i.toFin, P1V.of false j.toFin,
          liftPinFreePath q hq⟩ := by
      rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl
    have hsplit1 : (ofPath ⟨i, k, q.cons e⟩ : pathAlgebra R (P1V true)) =
        ofArrow (k := R) e * ofPath ⟨i, j, q⟩ := by
      rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl
    rw [show liftPinFreePath (q.cons e) hp = (liftPinFreePath q hq).cons e0 from rfl,
      hsplit0, map_mul, ih hq, p1ForgetAlgHom_ofArrow, hsplit1]
    rfl

/-- Idempotent `R`-linear projection of `pathAlgebra R (P1V true)` onto the span of pin-free
(`b = false`) or pin-containing (`b = true`) paths. -/
def pathPinProj (b : Bool) : pathAlgebra R (P1V true) →ₗ[R] pathAlgebra R (P1V true) :=
  (pathAlgebraBasis R (P1V true)).constr R fun p ↦
    if pathHasPin p.2.2 = b then pathAlgebraBasis R (P1V true) p else 0

private lemma pathPinProj_ofPath (b : Bool) {i j : P1V true} (p : Quiver.Path i j) :
    pathPinProj R b (ofPath (k := R) ⟨i, j, p⟩) =
      if pathHasPin p = b then ofPath (k := R) ⟨i, j, p⟩ else 0 := by
  have h := (pathAlgebraBasis R (P1V true)).constr_basis R
    (fun q : TauCeti.Quiver.TotalPath (P1V true) ↦
      if pathHasPin q.2.2 = b then pathAlgebraBasis R (P1V true) q else 0) ⟨i, j, p⟩
  simpa [pathPinProj, coe_pathAlgebraBasis] using h

private lemma pathPinProj_idem (b : Bool) (i : P1V true) :
    pathPinProj R b (vertexIdempotent R i) = if b = false then vertexIdempotent R i else 0 := by
  rw [vertexIdempotent_eq_ofPath, pathPinProj_ofPath, pathHasPin_nil]
  cases b <;> rfl

private lemma pathPinProj_one (b : Bool) :
    pathPinProj R b (1 : pathAlgebra R (P1V true)) = if b = false then 1 else 0 := by
  rw [one_def (k := R) (Q := P1V true), map_sum]
  simp_rw [pathPinProj_idem]
  cases b <;> simp

private lemma pathPinProj_add (x : pathAlgebra R (P1V true)) :
    pathPinProj R false x + pathPinProj R true x = x := by
  have h : pathPinProj R false + pathPinProj R true = LinearMap.id := by
    apply (pathAlgebraBasis R (P1V true)).ext
    intro ⟨i, j, p⟩
    simp only [LinearMap.add_apply, LinearMap.id_apply, coe_pathAlgebraBasis, pathPinProj_ofPath]
    cases pathHasPin p <;> simp
  exact congrArg (fun f ↦ f x) h

private lemma pathPinProj_comp (a b : Bool) (x : pathAlgebra R (P1V true)) :
    pathPinProj R a (pathPinProj R b x) = if a = b then pathPinProj R b x else 0 := by
  have h : (pathPinProj R a).comp (pathPinProj R b) = if a = b then pathPinProj R b else 0 := by
    apply (pathAlgebraBasis R (P1V true)).ext
    intro ⟨i, j, p⟩
    simp only [LinearMap.comp_apply, coe_pathAlgebraBasis, pathPinProj_ofPath]
    cases a <;> cases b <;> cases hp : pathHasPin p <;> simp [pathPinProj_ofPath, hp]
  have hx := congrArg (fun f ↦ f x) h
  cases a <;> cases b <;> simpa using hx

private lemma pathPinProj_mem_gradeBy (b : Bool) (n : ℤ) (x : pathAlgebra R (P1V true))
    (hx : x ∈ gradeBy R (p1DiagDeg (withPin := true)) n) :
    pathPinProj R b x ∈ gradeBy R (p1DiagDeg (withPin := true)) n := by
  rw [gradeBy_eq_span_image_basis] at hx
  refine Submodule.span_induction
    (p := fun u _ ↦ pathPinProj R b u ∈ gradeBy R (p1DiagDeg (withPin := true)) n)
    ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hx
  rintro _ ⟨⟨i, j, p⟩, hp, rfl⟩
  rw [coe_pathAlgebraBasis, pathPinProj_ofPath]
  split_ifs
  · rw [← hp]; exact ofPath_mem_gradeBy (p1DiagDeg (withPin := true)) ⟨i, j, p⟩
  · exact zero_mem _

private lemma pathPinProj_mul_idem (b : Bool) (x : pathAlgebra R (P1V true)) (i : P1V true) :
    pathPinProj R b (x * vertexIdempotent R i) = pathPinProj R b x * vertexIdempotent R i := by
  have h : (pathPinProj R b).comp (LinearMap.mulRight R (vertexIdempotent R i)) =
      (LinearMap.mulRight R (vertexIdempotent R i)).comp (pathPinProj R b) := by
    apply (pathAlgebraBasis R (P1V true)).ext
    intro ⟨u, v, p⟩
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, coe_pathAlgebraBasis]
    by_cases hui : u = i
    · subst hui
      rw [ofPath_mul_vertexIdempotent, pathPinProj_ofPath]
      split_ifs
      · exact (ofPath_mul_vertexIdempotent p).symm
      · simp
    · rw [ofPath_mul_vertexIdempotent_of_ne ⟨u, v, p⟩ (Ne.symm hui), map_zero, pathPinProj_ofPath]
      split_ifs
      · exact (ofPath_mul_vertexIdempotent_of_ne ⟨u, v, p⟩ (Ne.symm hui)).symm
      · simp
  exact congrArg (fun f ↦ f x) h

private lemma pathPinProj_idem_mul (b : Bool) (i : P1V true) (x : pathAlgebra R (P1V true)) :
    pathPinProj R b (vertexIdempotent R i * x) = vertexIdempotent R i * pathPinProj R b x := by
  have h : (pathPinProj R b).comp (LinearMap.mulLeft R (vertexIdempotent R i)) =
      (LinearMap.mulLeft R (vertexIdempotent R i)).comp (pathPinProj R b) := by
    apply (pathAlgebraBasis R (P1V true)).ext
    intro ⟨u, v, p⟩
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, coe_pathAlgebraBasis]
    by_cases hvi : i = v
    · subst hvi
      rw [vertexIdempotent_mul_ofPath, pathPinProj_ofPath]
      split_ifs
      · exact (vertexIdempotent_mul_ofPath p).symm
      · simp
    · rw [vertexIdempotent_mul_ofPath_of_ne ⟨u, v, p⟩ hvi, map_zero, pathPinProj_ofPath]
      split_ifs
      · exact (vertexIdempotent_mul_ofPath_of_ne ⟨u, v, p⟩ hvi).symm
      · simp
  exact congrArg (fun f ↦ f x) h

private lemma p1ForgetAlgHom_ofPath_img {u : P1V false} :
    ∀ {v : P1V false} (q : Quiver.Path u v),
      ∃ q' : Quiver.Path (P1V.of true u.toFin) (P1V.of true v.toFin),
        p1ForgetAlgHom R (ofPath ⟨u, v, q⟩) = ofPath ⟨_, _, q'⟩ ∧ pathHasPin q' = false
  | _, .nil => by
    refine ⟨.nil, ?_, rfl⟩
    rw [← vertexIdempotent_eq_ofPath, p1ForgetAlgHom_vertexIdempotent, vertexIdempotent_eq_ofPath]
  | _, .cons q a => by
    obtain ⟨q', hq', hpin'⟩ := p1ForgetAlgHom_ofPath_img q
    have ha : a.1.isPin = false := a.2.1.resolve_left (by decide)
    refine ⟨q'.cons (p1ForgetArrow a), ?_, ?_⟩
    · have hs0 : (ofPath ⟨u, _, q.cons a⟩ : pathAlgebra R (P1V false)) =
          ofArrow (k := R) a * ofPath ⟨u, _, q⟩ := by
        rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl
      have hs1 : (ofPath ⟨P1V.of true u.toFin, _,
          q'.cons (p1ForgetArrow a)⟩ : pathAlgebra R (P1V true)) =
          ofArrow (k := R) (p1ForgetArrow a) * ofPath ⟨_, _, q'⟩ := by
        rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl
      rw [hs0, map_mul, hq', p1ForgetAlgHom_ofArrow, hs1]
    · simp [hpin', p1ForgetArrow, ha]

private lemma pathPinProj_false_p1ForgetAlgHom (x : pathAlgebra R (P1V false)) :
    pathPinProj R false (p1ForgetAlgHom R x) = p1ForgetAlgHom R x := by
  have hspan : x ∈ Submodule.span R (Set.range (pathAlgebraBasis R (P1V false))) := by
    rw [(pathAlgebraBasis R (P1V false)).span_eq]; trivial
  refine Submodule.span_induction
    (p := fun u _ ↦ pathPinProj R false (p1ForgetAlgHom R u) = p1ForgetAlgHom R u)
    ?_ (by simp)
    (fun u v _ _ hu hv ↦ by simp only [map_add, hu, hv])
    (fun r u _ hu ↦ by simp only [map_smul, hu]) hspan
  rintro _ ⟨⟨i, j, p⟩, rfl⟩
  rw [coe_pathAlgebraBasis]
  obtain ⟨q', hq', hpin'⟩ := p1ForgetAlgHom_ofPath_img R p
  rw [hq', pathPinProj_ofPath, if_pos hpin']

private lemma pathPinProj_true_p1ForgetAlgHom (x : pathAlgebra R (P1V false)) :
    pathPinProj R true (p1ForgetAlgHom R x) = 0 := by
  have h := pathPinProj_comp R true false (p1ForgetAlgHom R x)
  rw [pathPinProj_false_p1ForgetAlgHom] at h
  exact h

private lemma pathPinProj_true_d_false (x : pathAlgebra R (P1V true)) :
    pathPinProj R true (liftDerivation R (p1DiagDeg (withPin := true)) (p1DiagBoundary R)
      (pathPinProj R false x)) = 0 := by
  have h : (pathPinProj R true).comp
      ((liftDerivation R (p1DiagDeg (withPin := true)) (p1DiagBoundary R)).comp
        (pathPinProj R false)) = 0 := by
    apply (pathAlgebraBasis R (P1V true)).ext
    intro ⟨i, j, p⟩
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, coe_pathAlgebraBasis, pathPinProj_ofPath]
    split_ifs with hp
    · rw [← p1ForgetAlgHom_liftPinFreePath R p hp]
      let q0 : pathAlgebra R (P1V false) :=
        ofPath (k := R) (Q := P1V false) ⟨P1V.of false i.toFin, P1V.of false j.toFin,
          liftPinFreePath p hp⟩
      have hd : p1ForgetAlgHom R ((p1DiagFD R).toDGA.d q0) =
          (p1PinFD R).toDGA.d (p1ForgetAlgHom R q0) := (p1ForgetHom R).map_d q0
      change pathPinProj R true ((p1PinFD R).toDGA.d (p1ForgetAlgHom R q0)) = 0
      rw [← hd]
      exact pathPinProj_true_p1ForgetAlgHom R _
    · simp
  exact congrArg (fun f ↦ f x) h

private lemma pathPinProj_mul_aux (a b : Bool) (x y : pathAlgebra R (P1V true)) :
    (a = true ∧ b = true → pathPinProj R a x * pathPinProj R b y = 0) ∧
    (¬ (a = true ∧ b = true) →
      pathPinProj R (a || b) (pathPinProj R a x * pathPinProj R b y) =
        pathPinProj R a x * pathPinProj R b y) := by
  have hspan (u : pathAlgebra R (P1V true)) :
      u ∈ Submodule.span R (Set.range (pathAlgebraBasis R (P1V true))) := by
    rw [(pathAlgebraBasis R (P1V true)).span_eq]; trivial
  have hmain : ∀ u v : pathAlgebra R (P1V true),
      (a = true ∧ b = true → pathPinProj R a u * pathPinProj R b v = 0) ∧
      (¬ (a = true ∧ b = true) →
        pathPinProj R (a || b) (pathPinProj R a u * pathPinProj R b v) =
          pathPinProj R a u * pathPinProj R b v) := by
    intro u
    refine Submodule.span_induction ?_ (by simp)
      (fun u₁ u₂ _ _ h₁ h₂ v ↦ ⟨fun hab ↦ by
        simp only [map_add, add_mul, (h₁ v).1 hab, (h₂ v).1 hab, add_zero],
        fun hab ↦ by
        simp only [map_add, add_mul, (h₁ v).2 hab, (h₂ v).2 hab]⟩)
      (fun r u₁ _ h₁ v ↦ ⟨fun hab ↦ by
        simp only [map_smul, smul_mul_assoc, (h₁ v).1 hab, smul_zero],
        fun hab ↦ by
        simp only [map_smul, smul_mul_assoc, (h₁ v).2 hab]⟩) (hspan u)
    rintro _ ⟨⟨i₁, j₁, p₁⟩, rfl⟩ v
    refine Submodule.span_induction ?_ (by simp)
      (fun v₁ v₂ _ _ h₁ h₂ ↦ ⟨fun hab ↦ by
        simp only [map_add, mul_add, h₁.1 hab, h₂.1 hab, add_zero],
        fun hab ↦ by
        simp only [map_add, mul_add, h₁.2 hab, h₂.2 hab]⟩)
      (fun r v₁ _ h₁ ↦ ⟨fun hab ↦ by
        simp only [map_smul, mul_smul_comm, h₁.1 hab, smul_zero],
        fun hab ↦ by
        simp only [map_smul, mul_smul_comm, h₁.2 hab]⟩) (hspan v)
    rintro _ ⟨⟨i₂, j₂, p₂⟩, rfl⟩
    simp only [coe_pathAlgebraBasis, pathPinProj_ofPath]
    by_cases h1 : pathHasPin p₁ = a <;> by_cases h2 : pathHasPin p₂ = b
    · rw [if_pos h1, if_pos h2]
      by_cases hji : j₂ = i₁
      · subst hji
        have hmul : (ofPath ⟨j₂, j₁, p₁⟩ : pathAlgebra R (P1V true)) * ofPath ⟨i₂, j₂, p₂⟩ =
            ofPath ⟨i₂, j₁, p₂.comp p₁⟩ := ofPath_mul_ofPath_of_comp p₁ p₂
        constructor
        · rintro ⟨rfl, rfl⟩
          exfalso
          have hb1 : (5 : ℕ) ≤ j₂.toFin.val := (pin_bounds h1).1
          have hb2 : j₂.toFin.val ≤ 4 := (pin_bounds h2).2
          omega
        · intro _
          rw [hmul, pathPinProj_ofPath, pathHasPin_comp, h2, h1, Bool.or_comm, if_pos rfl]
      · have hmul : (ofPath ⟨i₁, j₁, p₁⟩ : pathAlgebra R (P1V true)) * ofPath ⟨i₂, j₂, p₂⟩ = 0 := by
          rw [← ofPath_mul_vertexIdempotent p₁, ← vertexIdempotent_mul_ofPath p₂, mul_assoc,
            ← mul_assoc (vertexIdempotent R i₁ : pathAlgebra R (P1V true)),
            vertexIdempotent_mul_vertexIdempotent_of_ne (Ne.symm hji), zero_mul, mul_zero]
        exact ⟨fun _ ↦ hmul, fun _ ↦ by rw [hmul, map_zero]⟩
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  exact hmain x y

private lemma pin_d_ofPath_idem {i j : P1V true} (p : Quiver.Path i j) :
    let d := liftDerivation R (p1DiagDeg (withPin := true)) (p1DiagBoundary R)
    pathPinProj R false (d (ofPath (k := R) ⟨i, j, p⟩)) * vertexIdempotent R i =
      pathPinProj R false (d (ofPath (k := R) ⟨i, j, p⟩)) ∧
    vertexIdempotent R j * pathPinProj R false (d (ofPath (k := R) ⟨i, j, p⟩)) =
      pathPinProj R false (d (ofPath (k := R) ⟨i, j, p⟩)) := by
  dsimp only
  let d := liftDerivation R (p1DiagDeg (withPin := true)) (p1DiagBoundary R)
  have hdei : d (vertexIdempotent R i) = 0 := liftDerivation_vertexIdempotent R _ _ i
  have hdej : d (vertexIdempotent R j) = 0 := liftDerivation_vertexIdempotent R _ _ j
  have hej0 : (vertexIdempotent R j : pathAlgebra R (P1V true)) ∈
      gradeBy R (p1DiagDeg (withPin := true)) 0 := vertexIdempotent_mem_gradeBy_zero _ j
  have hp : (ofPath (k := R) ⟨i, j, p⟩ : pathAlgebra R (P1V true)) ∈
      gradeBy R (p1DiagDeg (withPin := true)) (p.addWeight (p1DiagDeg (withPin := true))) :=
    ofPath_mem_gradeBy _ ⟨i, j, p⟩
  constructor
  · rw [← pathPinProj_mul_idem]
    have hL := liftDerivation_mul R (p1DiagDeg (withPin := true)) (p1DiagBoundary R)
      (p1DiagBoundary_left R) (p1DiagBoundary_right R) hp (vertexIdempotent R i)
    rw [ofPath_mul_vertexIdempotent p, show _ = (0 : pathAlgebra R (P1V true)) from hdei,
      mul_zero, smul_zero, add_zero] at hL
    exact congrArg (pathPinProj R false) hL.symm
  · rw [← pathPinProj_idem_mul]
    have hL := liftDerivation_mul R (p1DiagDeg (withPin := true)) (p1DiagBoundary R)
      (p1DiagBoundary_left R) (p1DiagBoundary_right R) hej0 (ofPath (k := R) ⟨i, j, p⟩)
    rw [vertexIdempotent_mul_ofPath p, show _ = (0 : pathAlgebra R (P1V true)) from hdej,
      zero_mul, zero_add] at hL
    exact congrArg (pathPinProj R false) (by simpa using hL.symm)

private lemma pathPinProj_false_d_true_mul_true (x y : pathAlgebra R (P1V true)) :
    pathPinProj R false (liftDerivation R (p1DiagDeg (withPin := true)) (p1DiagBoundary R)
      (pathPinProj R true x)) * pathPinProj R true y = 0 := by
  have hspan (u : pathAlgebra R (P1V true)) :
      u ∈ Submodule.span R (Set.range (pathAlgebraBasis R (P1V true))) := by
    rw [(pathAlgebraBasis R (P1V true)).span_eq]; trivial
  refine Submodule.span_induction ?_ (by simp)
    (fun u₁ u₂ _ _ h₁ h₂ ↦ by simp only [map_add, add_mul, h₁, h₂, add_zero])
    (fun r u₁ _ h₁ ↦ by simp only [map_smul, smul_mul_assoc, h₁, smul_zero]) (hspan x)
  rintro _ ⟨⟨i₁, j₁, p₁⟩, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun v₁ v₂ _ _ h₁ h₂ ↦ by simp only [map_add, mul_add, h₁, h₂, add_zero])
    (fun r v₁ _ h₁ ↦ by simp only [map_smul, mul_smul_comm, h₁, smul_zero]) (hspan y)
  rintro _ ⟨⟨i₂, j₂, p₂⟩, rfl⟩
  simp only [coe_pathAlgebraBasis, pathPinProj_ofPath]
  by_cases h1 : pathHasPin p₁ = true <;> by_cases h2 : pathHasPin p₂ = true
  · rw [if_pos h1, if_pos h2]
    rw [← (pin_d_ofPath_idem R p₁).1, ← vertexIdempotent_mul_ofPath p₂, mul_assoc,
      ← mul_assoc (vertexIdempotent R i₁ : pathAlgebra R (P1V true))]
    have hne : i₁ ≠ j₂ := by
      intro heq
      have hb1 : (5 : ℕ) ≤ i₁.toFin.val := (pin_bounds h1).1
      have hb2 : j₂.toFin.val ≤ 4 := (pin_bounds h2).2
      rw [heq] at hb1; omega
    rw [vertexIdempotent_mul_vertexIdempotent_of_ne hne, zero_mul, mul_zero]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma pathPinProj_true_mul_false_d_true (x y : pathAlgebra R (P1V true)) :
    pathPinProj R true x * pathPinProj R false
      (liftDerivation R (p1DiagDeg (withPin := true)) (p1DiagBoundary R)
        (pathPinProj R true y)) = 0 := by
  have hspan (u : pathAlgebra R (P1V true)) :
      u ∈ Submodule.span R (Set.range (pathAlgebraBasis R (P1V true))) := by
    rw [(pathAlgebraBasis R (P1V true)).span_eq]; trivial
  refine Submodule.span_induction ?_ (by simp)
    (fun u₁ u₂ _ _ h₁ h₂ ↦ by simp only [map_add, add_mul, h₁, h₂, add_zero])
    (fun r u₁ _ h₁ ↦ by simp only [map_smul, smul_mul_assoc, h₁, smul_zero]) (hspan x)
  rintro _ ⟨⟨i₁, j₁, p₁⟩, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun v₁ v₂ _ _ h₁ h₂ ↦ by simp only [map_add, mul_add, h₁, h₂, add_zero])
    (fun r v₁ _ h₁ ↦ by simp only [map_smul, mul_smul_comm, h₁, smul_zero]) (hspan y)
  rintro _ ⟨⟨i₂, j₂, p₂⟩, rfl⟩
  simp only [coe_pathAlgebraBasis, pathPinProj_ofPath]
  by_cases h1 : pathHasPin p₁ = true <;> by_cases h2 : pathHasPin p₂ = true
  · rw [if_pos h1, if_pos h2]
    rw [← ofPath_mul_vertexIdempotent p₁, ← (pin_d_ofPath_idem R p₂).2, mul_assoc,
      ← mul_assoc (vertexIdempotent R i₁ : pathAlgebra R (P1V true))]
    have hne : i₁ ≠ j₂ := by
      intro heq
      have hb1 : (5 : ℕ) ≤ i₁.toFin.val := (pin_bounds h1).1
      have hb2 : j₂.toFin.val ≤ 4 := (pin_bounds h2).2
      rw [heq] at hb1; omega
    rw [vertexIdempotent_mul_vertexIdempotent_of_ne hne, zero_mul, mul_zero]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Idempotent `R`-linear projection of `A = (p1PinFD R).toDGA` onto the span of pin-free
(`b = false`) or pin-containing (`b = true`) paths. -/
def pinProj (b : Bool) : (p1PinFD R).toDGA.A →ₗ[R] (p1PinFD R).toDGA.A :=
  pathPinProj R b

private lemma pinProj_ofPath (b : Bool) {i j : P1V true} (p : Quiver.Path i j) :
    pinProj R b (ofPath (k := R) ⟨i, j, p⟩ : pathAlgebra R (P1V true)) =
      if pathHasPin p = b then (ofPath (k := R) ⟨i, j, p⟩ : pathAlgebra R (P1V true)) else 0 :=
  pathPinProj_ofPath R b p

lemma pinProj_idem (b : Bool) (i : Fin 8) :
    pinProj R b ((p1PinFD R).idem i) = if b = false then (p1PinFD R).idem i else 0 :=
  pathPinProj_idem R b (P1V.of true i)

lemma pinProj_one (b : Bool) :
    pinProj R b (1 : (p1PinFD R).toDGA.A) = if b = false then 1 else 0 :=
  pathPinProj_one R b

lemma pinProj_add (x : (p1PinFD R).toDGA.A) :
    pinProj R false x + pinProj R true x = x :=
  pathPinProj_add R x

lemma pinProj_comp (a b : Bool) (x : (p1PinFD R).toDGA.A) :
    pinProj R a (pinProj R b x) = if a = b then pinProj R b x else 0 :=
  pathPinProj_comp R a b x

lemma pinProj_mem_grading (b : Bool) (n : ℤ) (x : (p1PinFD R).toDGA.A)
    (hx : x ∈ (p1PinFD R).toDGA.grading n) :
    pinProj R b x ∈ (p1PinFD R).toDGA.grading n :=
  pathPinProj_mem_gradeBy R b n x hx

lemma pinProj_false_p1ForgetHom (x : (p1DiagFD R).toDGA.A) :
    pinProj R false ((p1ForgetHom R).toAlgebraHom x) = (p1ForgetHom R).toAlgebraHom x :=
  pathPinProj_false_p1ForgetAlgHom R x

lemma pinProj_true_p1ForgetHom (x : (p1DiagFD R).toDGA.A) :
    pinProj R true ((p1ForgetHom R).toAlgebraHom x) = 0 :=
  pathPinProj_true_p1ForgetAlgHom R x

lemma pinProj_true_d_false (x : (p1PinFD R).toDGA.A) :
    pinProj R true ((p1PinFD R).toDGA.d (pinProj R false x)) = 0 :=
  pathPinProj_true_d_false R x

lemma pinProj_true_mul_true (x y : (p1PinFD R).toDGA.A) :
    pinProj R true x * pinProj R true y = 0 :=
  (pathPinProj_mul_aux R true true x y).1 ⟨rfl, rfl⟩

lemma pinProj_mul_eq (a b : Bool) (hab : ¬ (a = true ∧ b = true)) (x y : (p1PinFD R).toDGA.A) :
    pinProj R (a || b) (pinProj R a x * pinProj R b y) = pinProj R a x * pinProj R b y :=
  (pathPinProj_mul_aux R a b x y).2 hab

lemma pinProj_false_d_true_mul_true (x y : (p1PinFD R).toDGA.A) :
    pinProj R false ((p1PinFD R).toDGA.d (pinProj R true x)) * pinProj R true y = 0 :=
  pathPinProj_false_d_true_mul_true R x y

lemma pinProj_true_mul_false_d_true (x y : (p1PinFD R).toDGA.A) :
    pinProj R true x * pinProj R false ((p1PinFD R).toDGA.d (pinProj R true y)) = 0 :=
  pathPinProj_true_mul_false_d_true R x y

end PinSplit

/-! ## Section 2: Four-way decomposition of `AA = A ⊗_R A` -/

section AASplit

variable (R : Type) [CommRing R]

/-- `A ⊗_R A` as a `DifferentialGradedAlgebra R`. -/
abbrev p1AA : DifferentialGradedAlgebra.{0, 0} R :=
  (p1PinFD R).toDGA.tensorProduct (p1PinFD R).toDGA

abbrev aaOf :
    ((p1PinFD R).toDGA.A ⊗[R] (p1PinFD R).toDGA.A) ≃ₗ[R] (p1AA R).A :=
  GradedTensorProduct.of R (p1PinFD R).toDGA.grading (p1PinFD R).toDGA.grading

private lemma aa_tmul_mul_deg0 {A B : DifferentialGradedAlgebra.{0, 0} R}
    (a₁ a₂ : A.A) (b₁ b₂ : B.A) (hb₁ : b₁ ∈ B.grading 0) :
    ((a₁ ᵍ⊗ₜ[R] b₁ : A.grading ᵍ⊗[R] B.grading) *
      (a₂ ᵍ⊗ₜ[R] b₂ : A.grading ᵍ⊗[R] B.grading)) =
    ((a₁ * a₂) ᵍ⊗ₜ[R] (b₁ * b₂) : A.grading ᵍ⊗[R] B.grading) := by
  induction a₂ using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp [GradedTensorProduct.tmul]
  | add x y hx hy =>
    simp only [GradedTensorProduct.tmul, TensorProduct.add_tmul, map_add, mul_add, mul_add] at hx hy ⊢
    rw [hx, hy]
  | @homogeneous p a₂ =>
    simpa using GradedTensorProduct.tmul_coe_mul_coe_tmul A.grading B.grading a₁ ⟨b₁, hb₁⟩ a₂ b₂

private lemma aa_tmul_mul_deg0_right {A B : DifferentialGradedAlgebra.{0, 0} R}
    (a₁ a₂ : A.A) (b₁ b₂ : B.A) (ha₂ : a₂ ∈ A.grading 0) :
    ((a₁ ᵍ⊗ₜ[R] b₁ : A.grading ᵍ⊗[R] B.grading) *
      (a₂ ᵍ⊗ₜ[R] b₂ : A.grading ᵍ⊗[R] B.grading)) =
    ((a₁ * a₂) ᵍ⊗ₜ[R] (b₁ * b₂) : A.grading ᵍ⊗[R] B.grading) := by
  induction b₁ using DirectSum.Decomposition.inductionOn B.grading with
  | zero => simp [GradedTensorProduct.tmul]
  | add x y hx hy =>
    simp only [GradedTensorProduct.tmul, TensorProduct.tmul_add, map_add, add_mul, add_mul] at hx hy ⊢
    rw [hx, hy]
  | @homogeneous q b₁ =>
    simpa using GradedTensorProduct.tmul_coe_mul_coe_tmul A.grading B.grading a₁ b₁ ⟨a₂, ha₂⟩ b₂

/-- Idempotent `R`-linear projection onto the `(a, b)` pin-component of `A ⊗_R A`. -/
def aaProj (a b : Bool) : (p1AA R).A →ₗ[R] (p1AA R).A :=
  (aaOf R).toLinearMap.comp
    ((TensorProduct.map (pinProj R a) (pinProj R b)).comp (aaOf R).symm.toLinearMap)

/-- The `(a, b)` pin-summand submodule of `A ⊗_R A`. -/
def aaSub (a b : Bool) : Submodule R (p1AA R).A :=
  LinearMap.range (aaProj R a b)

lemma aaProj_tmul (a b : Bool) (x y : (p1PinFD R).toDGA.A) :
    aaProj R a b (x ᵍ⊗ₜ[R] y : (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) =
      (pinProj R a x ᵍ⊗ₜ[R] pinProj R b y :
        (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) := by
  change aaOf R (TensorProduct.map (pinProj R a) (pinProj R b) ((aaOf R).symm (aaOf R (x ⊗ₜ[R] y)))) = _
  rw [(aaOf R).symm_apply_apply, TensorProduct.map_tmul]

private lemma aa_induction {P : (p1AA R).A → Prop}
    (hadd : ∀ x y, P x → P y → P (x + y))
    (htmul : ∀ x y : (p1PinFD R).toDGA.A,
      P (x ᵍ⊗ₜ[R] y : (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading))
    (z : (p1AA R).A) : P z := by
  obtain ⟨t, rfl⟩ := (aaOf R).surjective z
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact htmul x y
  | add s t hs ht => rw [map_add]; exact hadd _ _ hs ht

private lemma aa_induction_hom {P : (p1AA R).A → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (htmul : ∀ (p q : ℤ) (x : (p1PinFD R).toDGA.grading p) (y : (p1PinFD R).toDGA.grading q),
      P ((x : (p1PinFD R).toDGA.A) ᵍ⊗ₜ[R] (y : (p1PinFD R).toDGA.A) :
        (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading))
    (z : (p1AA R).A) : P z := by
  refine aa_induction R hadd (fun x y ↦ ?_) z
  induction x using DirectSum.Decomposition.inductionOn (p1PinFD R).toDGA.grading with
  | zero =>
    rw [show ((0 : (p1PinFD R).toDGA.A) ᵍ⊗ₜ[R] y :
      (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) = 0 from by
      simp [GradedTensorProduct.tmul]]
    exact h0
  | add u v hu hv =>
    change P (aaOf R ((u + v) ⊗ₜ[R] y))
    rw [TensorProduct.add_tmul, map_add]
    exact hadd _ _ hu hv
  | @homogeneous p x =>
    induction y using DirectSum.Decomposition.inductionOn (p1PinFD R).toDGA.grading with
    | zero =>
      rw [show ((x : (p1PinFD R).toDGA.A) ᵍ⊗ₜ[R] (0 : (p1PinFD R).toDGA.A) :
        (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) = 0 from by
        simp [GradedTensorProduct.tmul]]
      exact h0
    | add u v hu hv =>
      change P (aaOf R ((x : (p1PinFD R).toDGA.A) ⊗ₜ[R] (u + v)))
      rw [TensorProduct.tmul_add, map_add]
      exact hadd _ _ hu hv
    | @homogeneous q y => exact htmul p q x y

lemma aaProj_comp (a₁ b₁ a₂ b₂ : Bool) (z : (p1AA R).A) :
    aaProj R a₁ b₁ (aaProj R a₂ b₂ z) = if a₁ = a₂ ∧ b₁ = b₂ then aaProj R a₂ b₂ z else 0 := by
  refine aa_induction R (P := fun z ↦
      aaProj R a₁ b₁ (aaProj R a₂ b₂ z) = if a₁ = a₂ ∧ b₁ = b₂ then aaProj R a₂ b₂ z else 0)
    (fun u v hu hv ↦ ?_) (fun x y ↦ ?_) z
  · simp only [map_add, hu, hv]; split_ifs <;> simp
  · rw [aaProj_tmul, aaProj_tmul, pinProj_comp, pinProj_comp]
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp [GradedTensorProduct.tmul]

lemma mem_aaSub_iff (a b : Bool) (z : (p1AA R).A) :
    z ∈ aaSub R a b ↔ aaProj R a b z = z := by
  constructor
  · rintro ⟨w, rfl⟩
    simpa using aaProj_comp R a b a b w
  · intro h; exact ⟨z, h⟩

lemma aaProj_eq_self_of_mem {a b : Bool} {z : (p1AA R).A} (hz : z ∈ aaSub R a b) :
    aaProj R a b z = z := (mem_aaSub_iff R a b z).mp hz

lemma aaProj_eq_zero_of_ne {a₁ b₁ a₂ b₂ : Bool} (h : ¬ (a₁ = a₂ ∧ b₁ = b₂))
    {z : (p1AA R).A} (hz : z ∈ aaSub R a₂ b₂) : aaProj R a₁ b₁ z = 0 := by
  rw [← aaProj_eq_self_of_mem R hz, aaProj_comp, if_neg h]

lemma aaProj_sum (z : (p1AA R).A) :
    aaProj R false false z + aaProj R true false z +
      aaProj R false true z + aaProj R true true z = z := by
  refine aa_induction R (P := fun z ↦
      aaProj R false false z + aaProj R true false z +
        aaProj R false true z + aaProj R true true z = z)
    (fun u v hu hv ↦ ?_) (fun x y ↦ ?_) z
  · simp only [map_add]
    calc _ = (aaProj R false false u + aaProj R true false u + aaProj R false true u +
                aaProj R true true u) +
              (aaProj R false false v + aaProj R true false v + aaProj R false true v +
                aaProj R true true v) := by abel
      _ = u + v := by rw [hu, hv]
  · simp only [aaProj_tmul]
    change aaOf R (pinProj R false x ⊗ₜ[R] pinProj R false y) +
      aaOf R (pinProj R true x ⊗ₜ[R] pinProj R false y) +
      aaOf R (pinProj R false x ⊗ₜ[R] pinProj R true y) +
      aaOf R (pinProj R true x ⊗ₜ[R] pinProj R true y) = aaOf R (x ⊗ₜ[R] y)
    rw [← map_add, ← map_add, ← map_add, ← TensorProduct.add_tmul, pinProj_add,
      add_assoc, ← TensorProduct.add_tmul, pinProj_add, ← TensorProduct.tmul_add, pinProj_add]

lemma aaProj_one_mem : (1 : (p1AA R).A) ∈ aaSub R false false := by
  rw [mem_aaSub_iff]
  have h1 : (1 : (p1AA R).A) =
      ((1 : (p1PinFD R).toDGA.A) ᵍ⊗ₜ[R] (1 : (p1PinFD R).toDGA.A) :
        (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) :=
    (GradedTensorProduct.of_one (p1PinFD R).toDGA.grading (p1PinFD R).toDGA.grading).symm
  rw [h1, aaProj_tmul, pinProj_one]
  rfl

lemma aaProj_mem_grading (a b : Bool) (n : ℤ) (z : (p1AA R).A)
    (hz : z ∈ (p1AA R).grading n) : aaProj R a b z ∈ (p1AA R).grading n := by
  change z ∈ DifferentialGradedAlgebra.tensorProductGrading _ _ n at hz
  refine Submodule.span_induction
    (p := fun u _ ↦ aaProj R a b u ∈ (p1AA R).grading n)
    ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hz
  rintro _ ⟨p, q, x, y, hx, hy, rfl, rfl⟩
  rw [aaProj_tmul]
  exact DifferentialGradedAlgebra.tmul_mem_grading _ _ p q _ _
    (pinProj_mem_grading R a p x hx) (pinProj_mem_grading R b q y hy)

private lemma aaProj_mul_props (a₁ b₁ a₂ b₂ : Bool) (z w : (p1AA R).A) :
    ((a₁ = true ∧ a₂ = true) ∨ (b₁ = true ∧ b₂ = true) →
      aaProj R a₁ b₁ z * aaProj R a₂ b₂ w = 0) ∧
    (¬ (a₁ = true ∧ a₂ = true) ∧ ¬ (b₁ = true ∧ b₂ = true) →
      aaProj R a₁ b₁ z * aaProj R a₂ b₂ w ∈ aaSub R (a₁ || a₂) (b₁ || b₂)) := by
  revert w
  refine aa_induction_hom R (P := fun z ↦ ∀ w : (p1AA R).A,
      ((a₁ = true ∧ a₂ = true) ∨ (b₁ = true ∧ b₂ = true) →
        aaProj R a₁ b₁ z * aaProj R a₂ b₂ w = 0) ∧
      (¬ (a₁ = true ∧ a₂ = true) ∧ ¬ (b₁ = true ∧ b₂ = true) →
        aaProj R a₁ b₁ z * aaProj R a₂ b₂ w ∈ aaSub R (a₁ || a₂) (b₁ || b₂)))
    (by simp)
    (fun z₁ z₂ h₁ h₂ w ↦ ⟨fun h ↦ by simp only [map_add, add_mul, (h₁ w).1 h, (h₂ w).1 h, add_zero],
      fun h ↦ by simp only [map_add, add_mul]; exact add_mem ((h₁ w).2 h) ((h₂ w).2 h)⟩) ?_ z
  intro p₁ q₁ x₁ y₁ w
  refine aa_induction_hom R (P := fun w ↦
      ((a₁ = true ∧ a₂ = true) ∨ (b₁ = true ∧ b₂ = true) →
        aaProj R a₁ b₁ (x₁.1 ᵍ⊗ₜ[R] y₁.1 :
          (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) * aaProj R a₂ b₂ w = 0) ∧
      (¬ (a₁ = true ∧ a₂ = true) ∧ ¬ (b₁ = true ∧ b₂ = true) →
        aaProj R a₁ b₁ (x₁.1 ᵍ⊗ₜ[R] y₁.1 :
          (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) * aaProj R a₂ b₂ w ∈
            aaSub R (a₁ || a₂) (b₁ || b₂)))
    (by simp)
    (fun w₁ w₂ h₁ h₂ ↦ ⟨fun h ↦ by simp only [map_add, mul_add, h₁.1 h, h₂.1 h, add_zero],
      fun h ↦ by simp only [map_add, mul_add]; exact add_mem (h₁.2 h) (h₂.2 h)⟩) ?_ w
  intro p₂ q₂ x₂ y₂
  rw [aaProj_tmul, aaProj_tmul]
  have hy₁ : pinProj R b₁ y₁.1 ∈ (p1PinFD R).toDGA.grading q₁ :=
    pinProj_mem_grading R b₁ q₁ y₁.1 y₁.2
  have hx₂ : pinProj R a₂ x₂.1 ∈ (p1PinFD R).toDGA.grading p₂ :=
    pinProj_mem_grading R a₂ p₂ x₂.1 x₂.2
  have hmul := GradedTensorProduct.tmul_coe_mul_coe_tmul
    (p1PinFD R).toDGA.grading (p1PinFD R).toDGA.grading
    (pinProj R a₁ x₁.1) ⟨pinProj R b₁ y₁.1, hy₁⟩ ⟨pinProj R a₂ x₂.1, hx₂⟩ (pinProj R b₂ y₂.1)
  change (pinProj R a₁ x₁.1 ᵍ⊗ₜ[R] (⟨pinProj R b₁ y₁.1, hy₁⟩ : (p1PinFD R).toDGA.grading q₁).1) *
    ((⟨pinProj R a₂ x₂.1, hx₂⟩ : (p1PinFD R).toDGA.grading p₂).1 ᵍ⊗ₜ[R] pinProj R b₂ y₂.1) = _ at hmul
  rw [show (pinProj R a₁ x₁.1 ᵍ⊗ₜ[R] pinProj R b₁ y₁.1 :
      (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) *
    (pinProj R a₂ x₂.1 ᵍ⊗ₜ[R] pinProj R b₂ y₂.1 :
      (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) =
    (q₁ * p₂).negOnePow • ((pinProj R a₁ x₁.1 * pinProj R a₂ x₂.1) ᵍ⊗ₜ[R]
      (pinProj R b₁ y₁.1 * pinProj R b₂ y₂.1) :
      (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) from hmul]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [pinProj_true_mul_true]; simp [GradedTensorProduct.tmul]
    · rw [pinProj_true_mul_true]; simp [GradedTensorProduct.tmul]
  · rintro ⟨ha, hb⟩
    rw [mem_aaSub_iff, Units.smul_def, map_zsmul, aaProj_tmul,
      pinProj_mul_eq R a₁ a₂ ha, pinProj_mul_eq R b₁ b₂ hb]

lemma aaSub_mul_eq_zero {a₁ b₁ a₂ b₂ : Bool}
    (h : (a₁ = true ∧ a₂ = true) ∨ (b₁ = true ∧ b₂ = true))
    {z w : (p1AA R).A} (hz : z ∈ aaSub R a₁ b₁) (hw : w ∈ aaSub R a₂ b₂) : z * w = 0 := by
  rw [← aaProj_eq_self_of_mem R hz, ← aaProj_eq_self_of_mem R hw]
  exact (aaProj_mul_props R a₁ b₁ a₂ b₂ z w).1 h

lemma aaSub_mul_mem {a₁ b₁ a₂ b₂ : Bool}
    {z w : (p1AA R).A} (hz : z ∈ aaSub R a₁ b₁) (hw : w ∈ aaSub R a₂ b₂)
    (ha : ¬ (a₁ = true ∧ a₂ = true)) (hb : ¬ (b₁ = true ∧ b₂ = true)) :
    z * w ∈ aaSub R (a₁ || a₂) (b₁ || b₂) := by
  rw [← aaProj_eq_self_of_mem R hz, ← aaProj_eq_self_of_mem R hw]
  exact (aaProj_mul_props R a₁ b₁ a₂ b₂ z w).2 ⟨ha, hb⟩

lemma aaProj_d_eq_zero {a₁ b₁ a₂ b₂ : Bool}
    (h : (a₁ = false ∧ a₂ = true) ∨ (b₁ = false ∧ b₂ = true) ∨
      (a₁ = true ∧ b₁ = true ∧ a₂ = false ∧ b₂ = false))
    {z : (p1AA R).A} (hz : z ∈ aaSub R a₁ b₁) :
    aaProj R a₂ b₂ ((p1AA R).d z) = 0 := by
  rw [← aaProj_eq_self_of_mem R hz]
  refine aa_induction_hom R (P := fun z ↦ aaProj R a₂ b₂ ((p1AA R).d (aaProj R a₁ b₁ z)) = 0)
    (by simp)
    (fun u v hu hv ↦ by simp only [map_add, hu, hv, add_zero]) ?_ z
  intro p q x y
  rw [aaProj_tmul]
  have hx : pinProj R a₁ x.1 ∈ (p1PinFD R).toDGA.grading p :=
    pinProj_mem_grading R a₁ p x.1 x.2
  have hd := DifferentialGradedAlgebra.tensorProductDifferential_tmul_aux
    (p1PinFD R).toDGA (p1PinFD R).toDGA p ⟨pinProj R a₁ x.1, hx⟩ (pinProj R b₁ y.1)
  change aaProj R a₂ b₂ (DifferentialGradedAlgebra.tensorProductDifferential _ _
    ((⟨pinProj R a₁ x.1, hx⟩ : (p1PinFD R).toDGA.grading p).1 ᵍ⊗ₜ[R] pinProj R b₁ y.1)) = 0
  rw [hd, map_add, map_zsmul, aaProj_tmul, aaProj_tmul]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rw [pinProj_true_d_false, pinProj_comp]; simp [GradedTensorProduct.tmul, pinProj_comp]
  · rw [pinProj_comp, pinProj_true_d_false]; simp [GradedTensorProduct.tmul, pinProj_comp]
  · rw [pinProj_comp, pinProj_comp]; simp [GradedTensorProduct.tmul, pinProj_comp]

lemma aaProj_d_mul_eq_zero_left {b₁ b₂ b₃ : Bool} {z w : (p1AA R).A}
    (hz : z ∈ aaSub R true b₂) (hw : w ∈ aaSub R true b₃) :
    aaProj R false b₁ ((p1AA R).d z) * w = 0 := by
  rw [← aaProj_eq_self_of_mem R hz, ← aaProj_eq_self_of_mem R hw]
  refine aa_induction_hom R (P := fun z ↦
      aaProj R false b₁ ((p1AA R).d (aaProj R true b₂ z)) * aaProj R true b₃ w = 0)
    (by simp)
    (fun z₁ z₂ h₁ h₂ ↦ by simp only [map_add, add_mul, h₁, h₂, add_zero]) ?_ z
  intro p₁ q₁ x₁ y₁
  refine aa_induction_hom R (P := fun w ↦
      aaProj R false b₁ ((p1AA R).d (aaProj R true b₂ (x₁.1 ᵍ⊗ₜ[R] y₁.1 :
        (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading))) * aaProj R true b₃ w = 0)
    (by simp)
    (fun w₁ w₂ h₁ h₂ ↦ by simp only [map_add, mul_add, h₁, h₂, add_zero]) ?_ w
  intro p₂ q₂ x₂ y₂
  rw [aaProj_tmul, aaProj_tmul]
  have hx₁ : pinProj R true x₁.1 ∈ (p1PinFD R).toDGA.grading p₁ :=
    pinProj_mem_grading R true p₁ x₁.1 x₁.2
  have hd := DifferentialGradedAlgebra.tensorProductDifferential_tmul_aux
    (p1PinFD R).toDGA (p1PinFD R).toDGA p₁ ⟨pinProj R true x₁.1, hx₁⟩ (pinProj R b₂ y₁.1)
  rw [show (p1AA R).d (pinProj R true x₁.1 ᵍ⊗ₜ[R] pinProj R b₂ y₁.1) = _ from hd,
    map_add, map_zsmul, aaProj_tmul, aaProj_tmul]
  simp only [pinProj_comp, Bool.false_eq_true, ↓reduceIte, GradedTensorProduct.tmul,
    TensorProduct.zero_tmul, map_zero, smul_zero, add_zero]
  have hy₁ : pinProj R b₁ (pinProj R b₂ y₁.1) ∈ (p1PinFD R).toDGA.grading q₁ :=
    pinProj_mem_grading R b₁ q₁ _ (pinProj_mem_grading R b₂ q₁ y₁.1 y₁.2)
  have hx₂ : pinProj R true x₂.1 ∈ (p1PinFD R).toDGA.grading p₂ :=
    pinProj_mem_grading R true p₂ x₂.1 x₂.2
  have hmul := GradedTensorProduct.tmul_coe_mul_coe_tmul
    (p1PinFD R).toDGA.grading (p1PinFD R).toDGA.grading
    (pinProj R false ((p1PinFD R).toDGA.d (pinProj R true x₁.1)))
    ⟨_, hy₁⟩ ⟨_, hx₂⟩ (pinProj R b₃ y₂.1)
  simpa [pinProj_false_d_true_mul_true, GradedTensorProduct.tmul, pinProj_comp] using hmul

lemma aaProj_mul_d_eq_zero_left {b₁ b₂ b₃ : Bool} {z w : (p1AA R).A}
    (hz : z ∈ aaSub R true b₃) (hw : w ∈ aaSub R true b₂) :
    z * aaProj R false b₁ ((p1AA R).d w) = 0 := by
  rw [← aaProj_eq_self_of_mem R hz, ← aaProj_eq_self_of_mem R hw]
  refine aa_induction_hom R (P := fun z ↦
      aaProj R true b₃ z * aaProj R false b₁ ((p1AA R).d (aaProj R true b₂ w)) = 0)
    (by simp)
    (fun z₁ z₂ h₁ h₂ ↦ by simp only [map_add, add_mul, h₁, h₂, add_zero]) ?_ z
  intro p₁ q₁ x₁ y₁
  refine aa_induction_hom R (P := fun w ↦
      aaProj R true b₃ (x₁.1 ᵍ⊗ₜ[R] y₁.1 :
        (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) *
        aaProj R false b₁ ((p1AA R).d (aaProj R true b₂ w)) = 0)
    (by simp)
    (fun w₁ w₂ h₁ h₂ ↦ by simp only [map_add, mul_add, h₁, h₂, add_zero]) ?_ w
  intro p₂ q₂ x₂ y₂
  rw [aaProj_tmul, aaProj_tmul]
  have hx₂ : pinProj R true x₂.1 ∈ (p1PinFD R).toDGA.grading p₂ :=
    pinProj_mem_grading R true p₂ x₂.1 x₂.2
  have hd := DifferentialGradedAlgebra.tensorProductDifferential_tmul_aux
    (p1PinFD R).toDGA (p1PinFD R).toDGA p₂ ⟨pinProj R true x₂.1, hx₂⟩ (pinProj R b₂ y₂.1)
  rw [show (p1AA R).d (pinProj R true x₂.1 ᵍ⊗ₜ[R] pinProj R b₂ y₂.1) = _ from hd,
    map_add, map_zsmul, aaProj_tmul, aaProj_tmul]
  simp only [pinProj_comp, Bool.false_eq_true, ↓reduceIte, GradedTensorProduct.tmul,
    TensorProduct.zero_tmul, map_zero, smul_zero, add_zero]
  have hy₁ : pinProj R b₃ y₁.1 ∈ (p1PinFD R).toDGA.grading q₁ :=
    pinProj_mem_grading R b₃ q₁ y₁.1 y₁.2
  have hdx₂ : pinProj R false ((p1PinFD R).toDGA.d (pinProj R true x₂.1)) ∈
      (p1PinFD R).toDGA.grading (p₂ + 1) :=
    pinProj_mem_grading R false _ _ ((p1PinFD R).toDGA.d_mem p₂ _ hx₂)
  have hmul := GradedTensorProduct.tmul_coe_mul_coe_tmul
    (p1PinFD R).toDGA.grading (p1PinFD R).toDGA.grading
    (pinProj R true x₁.1) ⟨_, hy₁⟩ ⟨_, hdx₂⟩ (pinProj R b₁ (pinProj R b₂ y₂.1))
  simpa [pinProj_true_mul_false_d_true, GradedTensorProduct.tmul, pinProj_comp] using hmul

lemma aaProj_d_mul_eq_zero_right {a₁ a₂ a₃ : Bool} {z w : (p1AA R).A}
    (hz : z ∈ aaSub R a₂ true) (hw : w ∈ aaSub R a₃ true) :
    aaProj R a₁ false ((p1AA R).d z) * w = 0 := by
  rw [← aaProj_eq_self_of_mem R hz, ← aaProj_eq_self_of_mem R hw]
  refine aa_induction_hom R (P := fun z ↦
      aaProj R a₁ false ((p1AA R).d (aaProj R a₂ true z)) * aaProj R a₃ true w = 0)
    (by simp)
    (fun z₁ z₂ h₁ h₂ ↦ by simp only [map_add, add_mul, h₁, h₂, add_zero]) ?_ z
  intro p₁ q₁ x₁ y₁
  refine aa_induction_hom R (P := fun w ↦
      aaProj R a₁ false ((p1AA R).d (aaProj R a₂ true (x₁.1 ᵍ⊗ₜ[R] y₁.1 :
        (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading))) * aaProj R a₃ true w = 0)
    (by simp)
    (fun w₁ w₂ h₁ h₂ ↦ by simp only [map_add, mul_add, h₁, h₂, add_zero]) ?_ w
  intro p₂ q₂ x₂ y₂
  rw [aaProj_tmul, aaProj_tmul]
  have hx₁ : pinProj R a₂ x₁.1 ∈ (p1PinFD R).toDGA.grading p₁ :=
    pinProj_mem_grading R a₂ p₁ x₁.1 x₁.2
  have hy₁ : pinProj R true y₁.1 ∈ (p1PinFD R).toDGA.grading q₁ :=
    pinProj_mem_grading R true q₁ y₁.1 y₁.2
  have hd := DifferentialGradedAlgebra.tensorProductDifferential_tmul_aux
    (p1PinFD R).toDGA (p1PinFD R).toDGA p₁ ⟨pinProj R a₂ x₁.1, hx₁⟩ (pinProj R true y₁.1)
  rw [show (p1AA R).d (pinProj R a₂ x₁.1 ᵍ⊗ₜ[R] pinProj R true y₁.1) = _ from hd,
    map_add, map_zsmul, aaProj_tmul, aaProj_tmul, pinProj_comp]
  simp only [Bool.false_eq_true, ↓reduceIte, GradedTensorProduct.tmul, TensorProduct.tmul_zero,
    map_zero, zero_add, smul_mul_assoc]
  have hdy₁ : pinProj R false ((p1PinFD R).toDGA.d (pinProj R true y₁.1)) ∈
      (p1PinFD R).toDGA.grading (q₁ + 1) :=
    pinProj_mem_grading R false _ _ ((p1PinFD R).toDGA.d_mem q₁ _ hy₁)
  have hx₂ : pinProj R a₃ x₂.1 ∈ (p1PinFD R).toDGA.grading p₂ :=
    pinProj_mem_grading R a₃ p₂ x₂.1 x₂.2
  have hmul := GradedTensorProduct.tmul_coe_mul_coe_tmul
    (p1PinFD R).toDGA.grading (p1PinFD R).toDGA.grading
    (pinProj R a₁ (pinProj R a₂ x₁.1)) ⟨_, hdy₁⟩ ⟨_, hx₂⟩ (pinProj R true y₂.1)
  change _ • ((_ ᵍ⊗ₜ[R] (⟨_, hdy₁⟩ : (p1PinFD R).toDGA.grading (q₁ + 1)).1) *
    ((⟨_, hx₂⟩ : (p1PinFD R).toDGA.grading p₂).1 ᵍ⊗ₜ[R] _)) = 0
  rw [hmul, pinProj_false_d_true_mul_true]
  simp [GradedTensorProduct.tmul]

lemma aaProj_mul_d_eq_zero_right {a₁ a₂ a₃ : Bool} {z w : (p1AA R).A}
    (hz : z ∈ aaSub R a₃ true) (hw : w ∈ aaSub R a₂ true) :
    z * aaProj R a₁ false ((p1AA R).d w) = 0 := by
  rw [← aaProj_eq_self_of_mem R hz, ← aaProj_eq_self_of_mem R hw]
  refine aa_induction_hom R (P := fun z ↦
      aaProj R a₃ true z * aaProj R a₁ false ((p1AA R).d (aaProj R a₂ true w)) = 0)
    (by simp)
    (fun z₁ z₂ h₁ h₂ ↦ by simp only [map_add, add_mul, h₁, h₂, add_zero]) ?_ z
  intro p₁ q₁ x₁ y₁
  refine aa_induction_hom R (P := fun w ↦
      aaProj R a₃ true (x₁.1 ᵍ⊗ₜ[R] y₁.1 :
        (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) *
        aaProj R a₁ false ((p1AA R).d (aaProj R a₂ true w)) = 0)
    (by simp)
    (fun w₁ w₂ h₁ h₂ ↦ by simp only [map_add, mul_add, h₁, h₂, add_zero]) ?_ w
  intro p₂ q₂ x₂ y₂
  rw [aaProj_tmul, aaProj_tmul]
  have hx₂ : pinProj R a₂ x₂.1 ∈ (p1PinFD R).toDGA.grading p₂ :=
    pinProj_mem_grading R a₂ p₂ x₂.1 x₂.2
  have hd := DifferentialGradedAlgebra.tensorProductDifferential_tmul_aux
    (p1PinFD R).toDGA (p1PinFD R).toDGA p₂ ⟨pinProj R a₂ x₂.1, hx₂⟩ (pinProj R true y₂.1)
  rw [show (p1AA R).d (pinProj R a₂ x₂.1 ᵍ⊗ₜ[R] pinProj R true y₂.1) = _ from hd,
    map_add, map_zsmul, aaProj_tmul, aaProj_tmul, pinProj_comp]
  simp only [Bool.false_eq_true, ↓reduceIte, GradedTensorProduct.tmul, TensorProduct.tmul_zero,
    map_zero, zero_add, mul_smul_comm]
  have hy₁ : pinProj R true y₁.1 ∈ (p1PinFD R).toDGA.grading q₁ :=
    pinProj_mem_grading R true q₁ y₁.1 y₁.2
  have hx₂' : pinProj R a₁ (pinProj R a₂ x₂.1) ∈ (p1PinFD R).toDGA.grading p₂ :=
    pinProj_mem_grading R a₁ p₂ _ hx₂
  have hmul := GradedTensorProduct.tmul_coe_mul_coe_tmul
    (p1PinFD R).toDGA.grading (p1PinFD R).toDGA.grading
    (pinProj R a₃ x₁.1) ⟨_, hy₁⟩ ⟨_, hx₂'⟩
    (pinProj R false ((p1PinFD R).toDGA.d (pinProj R true y₂.1)))
  change _ • ((_ ᵍ⊗ₜ[R] (⟨_, hy₁⟩ : (p1PinFD R).toDGA.grading q₁).1) *
    ((⟨_, hx₂'⟩ : (p1PinFD R).toDGA.grading p₂).1 ᵍ⊗ₜ[R] _)) = 0
  rw [hmul, pinProj_true_mul_false_d_true]
  simp [GradedTensorProduct.tmul]

end AASplit

/-! ## Section 3: The 5-summand punctured pushout DG algebra `PSAlg R` -/

/-- Underlying carrier of the punctured pushout square DG algebra
`C = (A₀ ⊗ A₀) ⊕ (J ⊗ A₀) ⊕ (A₀ ⊗ J) ⊕ (J ⊗ J)₁₂ ⊕ (J ⊗ J)₂₁`. -/
@[ext]
structure PSAlg (R : Type) [CommRing R] where
  d0 : aaSub R false false
  j1 : aaSub R true false
  j2 : aaSub R false true
  u12 : aaSub R true true
  u21 : aaSub R true true

namespace PSAlg

variable {R : Type} [CommRing R]

lemma ext_val {x y : PSAlg R} (h0 : x.d0.1 = y.d0.1) (h1 : x.j1.1 = y.j1.1)
    (h2 : x.j2.1 = y.j2.1) (h12 : x.u12.1 = y.u12.1) (h21 : x.u21.1 = y.u21.1) : x = y :=
  PSAlg.ext (Subtype.ext h0) (Subtype.ext h1) (Subtype.ext h2) (Subtype.ext h12) (Subtype.ext h21)

instance : Zero (PSAlg R) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : Add (PSAlg R) := ⟨fun x y ↦
  ⟨x.d0 + y.d0, x.j1 + y.j1, x.j2 + y.j2, x.u12 + y.u12, x.u21 + y.u21⟩⟩
instance : Neg (PSAlg R) := ⟨fun x ↦ ⟨-x.d0, -x.j1, -x.j2, -x.u12, -x.u21⟩⟩
instance : Sub (PSAlg R) := ⟨fun x y ↦
  ⟨x.d0 - y.d0, x.j1 - y.j1, x.j2 - y.j2, x.u12 - y.u12, x.u21 - y.u21⟩⟩
instance : SMul ℕ (PSAlg R) := ⟨fun n x ↦
  ⟨n • x.d0, n • x.j1, n • x.j2, n • x.u12, n • x.u21⟩⟩
instance : SMul ℤ (PSAlg R) := ⟨fun n x ↦
  ⟨n • x.d0, n • x.j1, n • x.j2, n • x.u12, n • x.u21⟩⟩
instance : SMul R (PSAlg R) := ⟨fun r x ↦
  ⟨r • x.d0, r • x.j1, r • x.j2, r • x.u12, r • x.u21⟩⟩

@[simp] lemma zero_d0 : (0 : PSAlg R).d0 = 0 := rfl
@[simp] lemma zero_j1 : (0 : PSAlg R).j1 = 0 := rfl
@[simp] lemma zero_j2 : (0 : PSAlg R).j2 = 0 := rfl
@[simp] lemma zero_u12 : (0 : PSAlg R).u12 = 0 := rfl
@[simp] lemma zero_u21 : (0 : PSAlg R).u21 = 0 := rfl

@[simp] lemma add_d0 (x y : PSAlg R) : (x + y).d0 = x.d0 + y.d0 := rfl
@[simp] lemma add_j1 (x y : PSAlg R) : (x + y).j1 = x.j1 + y.j1 := rfl
@[simp] lemma add_j2 (x y : PSAlg R) : (x + y).j2 = x.j2 + y.j2 := rfl
@[simp] lemma add_u12 (x y : PSAlg R) : (x + y).u12 = x.u12 + y.u12 := rfl
@[simp] lemma add_u21 (x y : PSAlg R) : (x + y).u21 = x.u21 + y.u21 := rfl

@[simp] lemma neg_d0 (x : PSAlg R) : (-x).d0 = -x.d0 := rfl
@[simp] lemma neg_j1 (x : PSAlg R) : (-x).j1 = -x.j1 := rfl
@[simp] lemma neg_j2 (x : PSAlg R) : (-x).j2 = -x.j2 := rfl
@[simp] lemma neg_u12 (x : PSAlg R) : (-x).u12 = -x.u12 := rfl
@[simp] lemma neg_u21 (x : PSAlg R) : (-x).u21 = -x.u21 := rfl

@[simp] lemma smul_d0 (r : R) (x : PSAlg R) : (r • x).d0 = r • x.d0 := rfl
@[simp] lemma smul_j1 (r : R) (x : PSAlg R) : (r • x).j1 = r • x.j1 := rfl
@[simp] lemma smul_j2 (r : R) (x : PSAlg R) : (r • x).j2 = r • x.j2 := rfl
@[simp] lemma smul_u12 (r : R) (x : PSAlg R) : (r • x).u12 = r • x.u12 := rfl
@[simp] lemma smul_u21 (r : R) (x : PSAlg R) : (r • x).u21 = r • x.u21 := rfl

@[simp] lemma zsmul_d0 (n : ℤ) (x : PSAlg R) : (n • x).d0 = n • x.d0 := rfl
@[simp] lemma zsmul_j1 (n : ℤ) (x : PSAlg R) : (n • x).j1 = n • x.j1 := rfl
@[simp] lemma zsmul_j2 (n : ℤ) (x : PSAlg R) : (n • x).j2 = n • x.j2 := rfl
@[simp] lemma zsmul_u12 (n : ℤ) (x : PSAlg R) : (n • x).u12 = n • x.u12 := rfl
@[simp] lemma zsmul_u21 (n : ℤ) (x : PSAlg R) : (n • x).u21 = n • x.u21 := rfl

instance : AddCommGroup (PSAlg R) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> rfl
  nsmul := (· • ·)
  nsmul_zero x := by apply ext_val <;> exact zero_nsmul _
  nsmul_succ n x := by
    apply ext_val <;> exact succ_nsmul _ n
  zsmul := (· • ·)
  zsmul_zero' x := by apply ext_val <;> exact zero_zsmul _
  zsmul_succ' n x := by apply ext_val <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by apply ext_val <;> exact SubNegMonoid.zsmul_neg' n _

instance : Module R (PSAlg R) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add]
  add_smul _ _ _ := by ext <;> simp [add_smul]
  zero_smul _ := by ext <;> simp

instance : One (PSAlg R) := ⟨⟨⟨1, aaProj_one_mem R⟩, 0, 0, 0, 0⟩⟩

instance : Mul (PSAlg R) := ⟨fun x y ↦
  { d0 := ⟨x.d0.1 * y.d0.1, by
      have h := aaSub_mul_mem R x.d0.2 y.d0.2 (by simp) (by simp)
      exact h⟩
    j1 := ⟨x.d0.1 * y.j1.1 + x.j1.1 * y.d0.1, by
      have h1 := aaSub_mul_mem R x.d0.2 y.j1.2 (by simp) (by simp)
      have h2 := aaSub_mul_mem R x.j1.2 y.d0.2 (by simp) (by simp)
      exact add_mem h1 h2⟩
    j2 := ⟨x.d0.1 * y.j2.1 + x.j2.1 * y.d0.1, by
      have h1 := aaSub_mul_mem R x.d0.2 y.j2.2 (by simp) (by simp)
      have h2 := aaSub_mul_mem R x.j2.2 y.d0.2 (by simp) (by simp)
      exact add_mem h1 h2⟩
    u12 := ⟨x.d0.1 * y.u12.1 + x.u12.1 * y.d0.1 + x.j1.1 * y.j2.1, by
      have h1 := aaSub_mul_mem R x.d0.2 y.u12.2 (by simp) (by simp)
      have h2 := aaSub_mul_mem R x.u12.2 y.d0.2 (by simp) (by simp)
      have h3 := aaSub_mul_mem R x.j1.2 y.j2.2 (by simp) (by simp)
      exact add_mem (add_mem h1 h2) h3⟩
    u21 := ⟨x.d0.1 * y.u21.1 + x.u21.1 * y.d0.1 + x.j2.1 * y.j1.1, by
      have h1 := aaSub_mul_mem R x.d0.2 y.u21.2 (by simp) (by simp)
      have h2 := aaSub_mul_mem R x.u21.2 y.d0.2 (by simp) (by simp)
      have h3 := aaSub_mul_mem R x.j2.2 y.j1.2 (by simp) (by simp)
      exact add_mem (add_mem h1 h2) h3⟩ }⟩

@[simp] lemma one_d0_val : (1 : PSAlg R).d0.1 = 1 := rfl
@[simp] lemma one_j1_val : (1 : PSAlg R).j1.1 = 0 := rfl
@[simp] lemma one_j2_val : (1 : PSAlg R).j2.1 = 0 := rfl
@[simp] lemma one_u12_val : (1 : PSAlg R).u12.1 = 0 := rfl
@[simp] lemma one_u21_val : (1 : PSAlg R).u21.1 = 0 := rfl

@[simp] lemma mul_d0_val (x y : PSAlg R) : (x * y).d0.1 = x.d0.1 * y.d0.1 := rfl
@[simp] lemma mul_j1_val (x y : PSAlg R) : (x * y).j1.1 = x.d0.1 * y.j1.1 + x.j1.1 * y.d0.1 := rfl
@[simp] lemma mul_j2_val (x y : PSAlg R) : (x * y).j2.1 = x.d0.1 * y.j2.1 + x.j2.1 * y.d0.1 := rfl
@[simp] lemma mul_u12_val (x y : PSAlg R) :
    (x * y).u12.1 = x.d0.1 * y.u12.1 + x.u12.1 * y.d0.1 + x.j1.1 * y.j2.1 := rfl
@[simp] lemma mul_u21_val (x y : PSAlg R) :
    (x * y).u21.1 = x.d0.1 * y.u21.1 + x.u21.1 * y.d0.1 + x.j2.1 * y.j1.1 := rfl

instance : Ring (PSAlg R) where
  mul_assoc _ _ _ := by
    apply ext_val <;> simp only [mul_d0_val, mul_j1_val, mul_j2_val, mul_u12_val, mul_u21_val] <;>
      noncomm_ring
  one_mul _ := by apply ext_val <;> simp
  mul_one _ := by apply ext_val <;> simp
  zero_mul _ := by apply ext_val <;> simp
  mul_zero _ := by apply ext_val <;> simp
  left_distrib _ _ _ := by
    apply ext_val <;>
      simp only [mul_d0_val, mul_j1_val, mul_j2_val, mul_u12_val, mul_u21_val,
        add_d0, add_j1, add_j2, add_u12, add_u21, Submodule.coe_add] <;>
      noncomm_ring
  right_distrib _ _ _ := by
    apply ext_val <;>
      simp only [mul_d0_val, mul_j1_val, mul_j2_val, mul_u12_val, mul_u21_val,
        add_d0, add_j1, add_j2, add_u12, add_u21, Submodule.coe_add] <;>
      noncomm_ring

instance : Algebra R (PSAlg R) :=
  Algebra.ofModule (fun r x y ↦ by
    apply ext_val <;>
      simp only [mul_d0_val, mul_j1_val, mul_j2_val, mul_u12_val, mul_u21_val,
        smul_d0, smul_j1, smul_j2, smul_u12, smul_u21, Submodule.coe_smul_of_tower,
        smul_add, smul_mul_assoc])
    (fun r x y ↦ by
      apply ext_val <;>
        simp only [mul_d0_val, mul_j1_val, mul_j2_val, mul_u12_val, mul_u21_val,
          smul_d0, smul_j1, smul_j2, smul_u12, smul_u21, Submodule.coe_smul_of_tower,
          smul_add, mul_smul_comm])

variable (R)

/-- Componentwise `ℤ`-grading on `PSAlg R`. -/
def grading (n : ℤ) : Submodule R (PSAlg R) where
  carrier := {x | x.d0.1 ∈ (p1AA R).grading n ∧ x.j1.1 ∈ (p1AA R).grading n ∧
    x.j2.1 ∈ (p1AA R).grading n ∧ x.u12.1 ∈ (p1AA R).grading n ∧ x.u21.1 ∈ (p1AA R).grading n}
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, add_mem hx.2.1 hy.2.1, add_mem hx.2.2.1 hy.2.2.1,
    add_mem hx.2.2.2.1 hy.2.2.2.1, add_mem hx.2.2.2.2 hy.2.2.2.2⟩
  zero_mem' := ⟨zero_mem _, zero_mem _, zero_mem _, zero_mem _, zero_mem _⟩
  smul_mem' r _ hx := ⟨Submodule.smul_mem _ r hx.1, Submodule.smul_mem _ r hx.2.1,
    Submodule.smul_mem _ r hx.2.2.1, Submodule.smul_mem _ r hx.2.2.2.1,
    Submodule.smul_mem _ r hx.2.2.2.2⟩

def aaSubMk (a b : Bool) (z : (p1AA R).A) : aaSub R a b :=
  ⟨aaProj R a b z, ⟨z, rfl⟩⟩

@[simp] lemma aaSubMk_val (a b : Bool) (z : (p1AA R).A) :
    (aaSubMk R a b z).1 = aaProj R a b z := rfl

def liftDeg (mk : ∀ n : ℤ, (p1AA R).grading n →ₗ[R] grading R n)
    (z : (p1AA R).A) : ⨁ n : ℤ, grading R n :=
  DirectSum.toModule R ℤ (⨁ n : ℤ, grading R n)
    (fun n ↦ (DirectSum.lof R ℤ (fun i ↦ grading R i) n).comp (mk n))
    (DirectSum.decompose (p1AA R).grading z)

lemma liftDeg_hom (mk : ∀ n : ℤ, (p1AA R).grading n →ₗ[R] grading R n)
    (n : ℤ) (z : (p1AA R).A) (hz : z ∈ (p1AA R).grading n) :
    liftDeg R mk z = DirectSum.of (fun i ↦ grading R i) n (mk n ⟨z, hz⟩) := by
  rw [liftDeg, DirectSum.decompose_of_mem (p1AA R).grading hz,
    ← DirectSum.lof_eq_of R, DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.lof_eq_of]

lemma coe_liftDeg (mk : ∀ n : ℤ, (p1AA R).grading n →ₗ[R] grading R n)
    (f : (p1AA R).A →ₗ[R] PSAlg R)
    (hmk : ∀ n (u : (p1AA R).grading n), (mk n u).1 = f u.1)
    (z : (p1AA R).A) :
    DirectSum.coeAddMonoidHom (grading R) (liftDeg R mk z) = f z := by
  have hlin : ∀ g : ⨁ n : ℤ, (p1AA R).grading n,
      DirectSum.coeAddMonoidHom (grading R)
        (DirectSum.toModule R ℤ (⨁ n : ℤ, grading R n)
          (fun n ↦ (DirectSum.lof R ℤ (fun i ↦ grading R i) n).comp (mk n)) g) =
        f (DirectSum.coeAddMonoidHom (p1AA R).grading g) := by
    intro g
    induction g using DirectSum.induction_on with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | of n u =>
      rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof, LinearMap.comp_apply,
        DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of,
        DirectSum.coeAddMonoidHom_of, hmk]
  rw [liftDeg, hlin]
  exact congrArg f (DirectSum.Decomposition.left_inv z)

def mkD0 (n : ℤ) : (p1AA R).grading n →ₗ[R] grading R n where
  toFun u := ⟨⟨aaSubMk R false false u.1, 0, 0, 0, 0⟩,
    ⟨aaProj_mem_grading R false false n u.1 u.2, zero_mem _, zero_mem _, zero_mem _, zero_mem _⟩⟩
  map_add' _ _ := Subtype.ext (by apply ext_val <;> simp)
  map_smul' _ _ := Subtype.ext (by apply ext_val <;> simp)

def mkJ1 (n : ℤ) : (p1AA R).grading n →ₗ[R] grading R n where
  toFun u := ⟨⟨0, aaSubMk R true false u.1, 0, 0, 0⟩,
    ⟨zero_mem _, aaProj_mem_grading R true false n u.1 u.2, zero_mem _, zero_mem _, zero_mem _⟩⟩
  map_add' _ _ := Subtype.ext (by apply ext_val <;> simp)
  map_smul' _ _ := Subtype.ext (by apply ext_val <;> simp)

def mkJ2 (n : ℤ) : (p1AA R).grading n →ₗ[R] grading R n where
  toFun u := ⟨⟨0, 0, aaSubMk R false true u.1, 0, 0⟩,
    ⟨zero_mem _, zero_mem _, aaProj_mem_grading R false true n u.1 u.2, zero_mem _, zero_mem _⟩⟩
  map_add' _ _ := Subtype.ext (by apply ext_val <;> simp)
  map_smul' _ _ := Subtype.ext (by apply ext_val <;> simp)

def mkU12 (n : ℤ) : (p1AA R).grading n →ₗ[R] grading R n where
  toFun u := ⟨⟨0, 0, 0, aaSubMk R true true u.1, 0⟩,
    ⟨zero_mem _, zero_mem _, zero_mem _, aaProj_mem_grading R true true n u.1 u.2, zero_mem _⟩⟩
  map_add' _ _ := Subtype.ext (by apply ext_val <;> simp)
  map_smul' _ _ := Subtype.ext (by apply ext_val <;> simp)

def mkU21 (n : ℤ) : (p1AA R).grading n →ₗ[R] grading R n where
  toFun u := ⟨⟨0, 0, 0, 0, aaSubMk R true true u.1⟩,
    ⟨zero_mem _, zero_mem _, zero_mem _, zero_mem _, aaProj_mem_grading R true true n u.1 u.2⟩⟩
  map_add' _ _ := Subtype.ext (by apply ext_val <;> simp)
  map_smul' _ _ := Subtype.ext (by apply ext_val <;> simp)

def decomposeFun : PSAlg R →ₗ[R] ⨁ n : ℤ, grading R n where
  toFun x := liftDeg R (mkD0 R) x.d0.1 + liftDeg R (mkJ1 R) x.j1.1 + liftDeg R (mkJ2 R) x.j2.1 +
    liftDeg R (mkU12 R) x.u12.1 + liftDeg R (mkU21 R) x.u21.1
  map_add' x y := by
    have hadd : ∀ (mk : ∀ n : ℤ, (p1AA R).grading n →ₗ[R] grading R n) (a b : (p1AA R).A),
        liftDeg R mk (a + b) = liftDeg R mk a + liftDeg R mk b := fun mk a b ↦ by
      simp only [liftDeg, DirectSum.decompose_add, map_add]
    simp only [add_d0, add_j1, add_j2, add_u12, add_u21, Submodule.coe_add, hadd]
    abel
  map_smul' r x := by
    have hsmul : ∀ (mk : ∀ n : ℤ, (p1AA R).grading n →ₗ[R] grading R n) (a : (p1AA R).A),
        liftDeg R mk (r • a) = r • liftDeg R mk a := fun mk a ↦ by
      simp only [liftDeg, DirectSum.decompose_smul, map_smul]
    simp only [smul_d0, smul_j1, smul_j2, smul_u12, smul_u21, Submodule.coe_smul_of_tower,
      RingHom.id_apply, hsmul, smul_add]

instance instGradedAlgebra : GradedAlgebra (grading R) where
  one_mem := ⟨SetLike.GradedOne.one_mem, zero_mem _, zero_mem _, zero_mem _, zero_mem _⟩
  mul_mem _ _ _ _ hx hy :=
    ⟨SetLike.GradedMul.mul_mem hx.1 hy.1,
     add_mem (SetLike.GradedMul.mul_mem hx.1 hy.2.1) (SetLike.GradedMul.mul_mem hx.2.1 hy.1),
     add_mem (SetLike.GradedMul.mul_mem hx.1 hy.2.2.1) (SetLike.GradedMul.mul_mem hx.2.2.1 hy.1),
     add_mem (add_mem (SetLike.GradedMul.mul_mem hx.1 hy.2.2.2.1)
         (SetLike.GradedMul.mul_mem hx.2.2.2.1 hy.1))
       (SetLike.GradedMul.mul_mem hx.2.1 hy.2.2.1),
     add_mem (add_mem (SetLike.GradedMul.mul_mem hx.1 hy.2.2.2.2)
         (SetLike.GradedMul.mul_mem hx.2.2.2.2 hy.1))
       (SetLike.GradedMul.mul_mem hx.2.2.1 hy.2.1)⟩
  decompose' := decomposeFun R
  left_inv x := by
    simp only [decomposeFun, LinearMap.coe_mk, AddHom.coe_mk, map_add]
    rw [coe_liftDeg R (mkD0 R)
        { toFun := fun z ↦ ⟨aaSubMk R false false z, 0, 0, 0, 0⟩
          map_add' := fun _ _ ↦ by apply ext_val <;> simp
          map_smul' := fun _ _ ↦ by apply ext_val <;> simp } (fun _ _ ↦ rfl),
      coe_liftDeg R (mkJ1 R)
        { toFun := fun z ↦ ⟨0, aaSubMk R true false z, 0, 0, 0⟩
          map_add' := fun _ _ ↦ by apply ext_val <;> simp
          map_smul' := fun _ _ ↦ by apply ext_val <;> simp } (fun _ _ ↦ rfl),
      coe_liftDeg R (mkJ2 R)
        { toFun := fun z ↦ ⟨0, 0, aaSubMk R false true z, 0, 0⟩
          map_add' := fun _ _ ↦ by apply ext_val <;> simp
          map_smul' := fun _ _ ↦ by apply ext_val <;> simp } (fun _ _ ↦ rfl),
      coe_liftDeg R (mkU12 R)
        { toFun := fun z ↦ ⟨0, 0, 0, aaSubMk R true true z, 0⟩
          map_add' := fun _ _ ↦ by apply ext_val <;> simp
          map_smul' := fun _ _ ↦ by apply ext_val <;> simp } (fun _ _ ↦ rfl),
      coe_liftDeg R (mkU21 R)
        { toFun := fun z ↦ ⟨0, 0, 0, 0, aaSubMk R true true z⟩
          map_add' := fun _ _ ↦ by apply ext_val <;> simp
          map_smul' := fun _ _ ↦ by apply ext_val <;> simp } (fun _ _ ↦ rfl)]
    apply ext_val <;>
      simp [aaProj_eq_self_of_mem R x.d0.2, aaProj_eq_self_of_mem R x.j1.2,
        aaProj_eq_self_of_mem R x.j2.2, aaProj_eq_self_of_mem R x.u12.2,
        aaProj_eq_self_of_mem R x.u21.2]
  right_inv g := by
    induction g using DirectSum.induction_on with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | of n x =>
      rw [DirectSum.coeAddMonoidHom_of]
      simp only [decomposeFun, LinearMap.coe_mk, AddHom.coe_mk,
        liftDeg_hom R (mkD0 R) n x.1.d0.1 x.2.1,
        liftDeg_hom R (mkJ1 R) n x.1.j1.1 x.2.2.1,
        liftDeg_hom R (mkJ2 R) n x.1.j2.1 x.2.2.2.1,
        liftDeg_hom R (mkU12 R) n x.1.u12.1 x.2.2.2.2.1,
        liftDeg_hom R (mkU21 R) n x.1.u21.1 x.2.2.2.2.2,
        ← map_add]
      congr 1
      apply Subtype.ext
      apply ext_val <;>
        simp [mkD0, mkJ1, mkJ2, mkU12, mkU21,
          aaProj_eq_self_of_mem R x.1.d0.2, aaProj_eq_self_of_mem R x.1.j1.2,
          aaProj_eq_self_of_mem R x.1.j2.2, aaProj_eq_self_of_mem R x.1.u12.2,
          aaProj_eq_self_of_mem R x.1.u21.2]

/-- The differential on `PSAlg R`, induced componentwise from `d_{A ⊗ A}`. -/
def diff : PSAlg R →ₗ[R] PSAlg R where
  toFun x :=
    let d := (p1AA R).d
    { d0 := aaSubMk R false false (d x.d0.1 + d x.j1.1 + d x.j2.1)
      j1 := aaSubMk R true false (d x.j1.1 + d x.u12.1 + d x.u21.1)
      j2 := aaSubMk R false true (d x.j2.1 + d x.u12.1 + d x.u21.1)
      u12 := aaSubMk R true true (d x.u12.1)
      u21 := aaSubMk R true true (d x.u21.1) }
  map_add' x y := by
    apply ext_val <;>
      simp only [aaSubMk_val, add_d0, add_j1, add_j2, add_u12, add_u21, Submodule.coe_add,
        map_add] <;> abel
  map_smul' r x := by
    apply ext_val <;>
      simp only [aaSubMk_val, smul_d0, smul_j1, smul_j2, smul_u12, smul_u21,
        Submodule.coe_smul_of_tower, RingHom.id_apply, map_add, map_smul, smul_add]

private lemma aa_d_sq (z : (p1AA R).A) : (p1AA R).d ((p1AA R).d z) = 0 :=
  congrArg (fun f ↦ f z) (p1AA R).d_comp_d

lemma diff_sq (x : PSAlg R) : diff R (diff R x) = 0 := by
  let d := (p1AA R).d
  have hdd0 : aaProj R false false (d x.d0.1) = d x.d0.1 := by
    have h := aaProj_sum R (d x.d0.1)
    rw [aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.d0.2,
      aaProj_d_eq_zero R (Or.inr (Or.inl ⟨rfl, rfl⟩)) x.d0.2,
      aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.d0.2] at h
    simpa using h
  have hdj1 : aaProj R false false (d x.j1.1) + aaProj R true false (d x.j1.1) = d x.j1.1 := by
    have h := aaProj_sum R (d x.j1.1)
    rw [aaProj_d_eq_zero R (Or.inr (Or.inl ⟨rfl, rfl⟩)) x.j1.2,
      aaProj_d_eq_zero R (Or.inr (Or.inl ⟨rfl, rfl⟩)) x.j1.2] at h
    simpa using h
  have hdj2 : aaProj R false false (d x.j2.1) + aaProj R false true (d x.j2.1) = d x.j2.1 := by
    have h := aaProj_sum R (d x.j2.1)
    rw [aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.j2.2,
      aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.j2.2] at h
    simpa using h
  have hdu12 : aaProj R true false (d x.u12.1) + aaProj R false true (d x.u12.1) +
      aaProj R true true (d x.u12.1) = d x.u12.1 := by
    have h := aaProj_sum R (d x.u12.1)
    rw [aaProj_d_eq_zero R (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) x.u12.2] at h
    simpa using h
  have hdu21 : aaProj R true false (d x.u21.1) + aaProj R false true (d x.u21.1) +
      aaProj R true true (d x.u21.1) = d x.u21.1 := by
    have h := aaProj_sum R (d x.u21.1)
    rw [aaProj_d_eq_zero R (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) x.u21.2] at h
    simpa using h
  have hz_10_01 (z : (p1AA R).A) (hz : z ∈ aaSub R false true) : aaProj R true false (d z) = 0 :=
    aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) hz
  have hz_01_10 (z : (p1AA R).A) (hz : z ∈ aaSub R true false) : aaProj R false true (d z) = 0 :=
    aaProj_d_eq_zero R (Or.inr (Or.inl ⟨rfl, rfl⟩)) hz
  have hz_11_10 (z : (p1AA R).A) (hz : z ∈ aaSub R true false) : aaProj R true true (d z) = 0 :=
    aaProj_d_eq_zero R (Or.inr (Or.inl ⟨rfl, rfl⟩)) hz
  have hz_11_01 (z : (p1AA R).A) (hz : z ∈ aaSub R false true) : aaProj R true true (d z) = 0 :=
    aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) hz
  have hz_00_11 (z : (p1AA R).A) (hz : z ∈ aaSub R true true) : aaProj R false false (d z) = 0 :=
    aaProj_d_eq_zero R (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) hz
  apply ext_val
  · change aaProj R false false (d (aaProj R false false (d x.d0.1 + d x.j1.1 + d x.j2.1)) +
      d (aaProj R true false (d x.j1.1 + d x.u12.1 + d x.u21.1)) +
      d (aaProj R false true (d x.j2.1 + d x.u12.1 + d x.u21.1))) = 0
    simp only [map_add]
    have h1 := congrArg (aaProj R false false) (congrArg d hdd0)
    have h2 := congrArg (aaProj R false false) (congrArg d hdj1)
    have h3 := congrArg (aaProj R false false) (congrArg d hdj2)
    have h4 := congrArg (aaProj R false false) (congrArg d hdu12)
    have h5 := congrArg (aaProj R false false) (congrArg d hdu21)
    simp only [map_add, show d (d x.d0.1) = 0 from aa_d_sq R _, show d (d x.j1.1) = 0 from aa_d_sq R _,
      show d (d x.j2.1) = 0 from aa_d_sq R _, show d (d x.u12.1) = 0 from aa_d_sq R _,
      show d (d x.u21.1) = 0 from aa_d_sq R _, map_zero,
      hz_00_11 _ ⟨_, rfl⟩, add_zero] at h1 h2 h3 h4 h5
    calc _ = aaProj R false false (d (aaProj R false false (d x.d0.1))) +
              (aaProj R false false (d (aaProj R false false (d x.j1.1))) +
                aaProj R false false (d (aaProj R true false (d x.j1.1)))) +
              (aaProj R false false (d (aaProj R false false (d x.j2.1))) +
                aaProj R false false (d (aaProj R false true (d x.j2.1)))) +
              (aaProj R false false (d (aaProj R true false (d x.u12.1))) +
                aaProj R false false (d (aaProj R false true (d x.u12.1)))) +
              (aaProj R false false (d (aaProj R true false (d x.u21.1))) +
                aaProj R false false (d (aaProj R false true (d x.u21.1)))) := by abel
      _ = 0 := by rw [h1, h2, h3, h4, h5]; simp
  · change aaProj R true false (d (aaProj R true false (d x.j1.1 + d x.u12.1 + d x.u21.1)) +
      d (aaProj R true true (d x.u12.1)) + d (aaProj R true true (d x.u21.1))) = 0
    simp only [map_add]
    have h2 := congrArg (aaProj R true false) (congrArg d hdj1)
    have h4 := congrArg (aaProj R true false) (congrArg d hdu12)
    have h5 := congrArg (aaProj R true false) (congrArg d hdu21)
    have h10_00 (z : (p1AA R).A) : aaProj R true false (d (aaProj R false false z)) = 0 :=
      aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) ⟨z, rfl⟩
    simp only [map_add, show d (d x.j1.1) = 0 from aa_d_sq R _,
      show d (d x.u12.1) = 0 from aa_d_sq R _, show d (d x.u21.1) = 0 from aa_d_sq R _, map_zero,
      h10_00, hz_10_01 _ ⟨_, rfl⟩, zero_add, add_zero] at h2 h4 h5
    calc _ = aaProj R true false (d (aaProj R true false (d x.j1.1))) +
              (aaProj R true false (d (aaProj R true false (d x.u12.1))) +
                aaProj R true false (d (aaProj R true true (d x.u12.1)))) +
              (aaProj R true false (d (aaProj R true false (d x.u21.1))) +
                aaProj R true false (d (aaProj R true true (d x.u21.1)))) := by abel
      _ = 0 := by rw [h2, h4, h5]; simp
  · change aaProj R false true (d (aaProj R false true (d x.j2.1 + d x.u12.1 + d x.u21.1)) +
      d (aaProj R true true (d x.u12.1)) + d (aaProj R true true (d x.u21.1))) = 0
    simp only [map_add]
    have h3 := congrArg (aaProj R false true) (congrArg d hdj2)
    have h4 := congrArg (aaProj R false true) (congrArg d hdu12)
    have h5 := congrArg (aaProj R false true) (congrArg d hdu21)
    have h01_00 (z : (p1AA R).A) : aaProj R false true (d (aaProj R false false z)) = 0 :=
      aaProj_d_eq_zero R (Or.inr (Or.inl ⟨rfl, rfl⟩)) ⟨z, rfl⟩
    simp only [map_add, show d (d x.j2.1) = 0 from aa_d_sq R _,
      show d (d x.u12.1) = 0 from aa_d_sq R _, show d (d x.u21.1) = 0 from aa_d_sq R _, map_zero,
      h01_00, hz_01_10 _ ⟨_, rfl⟩, zero_add, add_zero] at h3 h4 h5
    calc _ = aaProj R false true (d (aaProj R false true (d x.j2.1))) +
              (aaProj R false true (d (aaProj R false true (d x.u12.1))) +
                aaProj R false true (d (aaProj R true true (d x.u12.1)))) +
              (aaProj R false true (d (aaProj R false true (d x.u21.1))) +
                aaProj R false true (d (aaProj R true true (d x.u21.1)))) := by abel
      _ = 0 := by rw [h3, h4, h5]; simp
  · change aaProj R true true (d (aaProj R true true (d x.u12.1))) = 0
    have h4 := congrArg (aaProj R true true) (congrArg d hdu12)
    simp only [map_add, show d (d x.u12.1) = 0 from aa_d_sq R _, map_zero,
      hz_11_10 _ ⟨_, rfl⟩, hz_11_01 _ ⟨_, rfl⟩, zero_add] at h4
    exact h4
  · change aaProj R true true (d (aaProj R true true (d x.u21.1))) = 0
    have h5 := congrArg (aaProj R true true) (congrArg d hdu21)
    simp only [map_add, show d (d x.u21.1) = 0 from aa_d_sq R _, map_zero,
      hz_11_10 _ ⟨_, rfl⟩, hz_11_01 _ ⟨_, rfl⟩, zero_add] at h5
    exact h5

private lemma aaProj_d_mul_split (a b a₁ b₁ a₂ b₂ : Bool)
    {z w : (p1AA R).A} (hz : z ∈ aaSub R a₁ b₁) (hw : w ∈ aaSub R a₂ b₂) :
    aaProj R a b ((p1AA R).d z * w) =
      (aaProj R a b (aaProj R false false ((p1AA R).d z) * w) +
       aaProj R a b (aaProj R true false ((p1AA R).d z) * w)) +
      (aaProj R a b (aaProj R false true ((p1AA R).d z) * w) +
       aaProj R a b (aaProj R true true ((p1AA R).d z) * w)) := by
  have h := (aaProj_sum R ((p1AA R).d z)).symm
  conv_lhs => rw [h]
  simp only [add_mul, map_add]
  abel

private lemma aaProj_mul_d_split (a b : Bool) (z w : (p1AA R).A) :
    aaProj R a b (z * (p1AA R).d w) =
      (aaProj R a b (z * aaProj R false false ((p1AA R).d w)) +
       aaProj R a b (z * aaProj R true false ((p1AA R).d w))) +
      (aaProj R a b (z * aaProj R false true ((p1AA R).d w)) +
       aaProj R a b (z * aaProj R true true ((p1AA R).d w))) := by
  have h := (aaProj_sum R ((p1AA R).d w)).symm
  conv_lhs => rw [h]
  simp only [mul_add, map_add]
  abel

private lemma aaProj_mul_sub (a b a₁ b₁ a₂ b₂ : Bool) {u v : (p1AA R).A}
    (hu : u ∈ aaSub R a₁ b₁) (hv : v ∈ aaSub R a₂ b₂) :
    aaProj R a b (u * v) =
      if ¬ (a₁ = true ∧ a₂ = true) ∧ ¬ (b₁ = true ∧ b₂ = true) ∧
          a = (a₁ || a₂) ∧ b = (b₁ || b₂) then u * v else 0 := by
  by_cases ha : a₁ = true ∧ a₂ = true
  · rw [aaSub_mul_eq_zero R (Or.inl ha) hu hv, map_zero, if_neg (by tauto)]
  by_cases hb : b₁ = true ∧ b₂ = true
  · rw [aaSub_mul_eq_zero R (Or.inr hb) hu hv, map_zero, if_neg (by tauto)]
  have hmem := aaSub_mul_mem R hu hv ha hb
  by_cases hab : a = (a₁ || a₂) ∧ b = (b₁ || b₂)
  · rw [if_pos ⟨ha, hb, hab⟩, hab.1, hab.2, aaProj_eq_self_of_mem R hmem]
  · rw [if_neg (by tauto), aaProj_eq_zero_of_ne R hab hmem]

lemma diff_leibniz (n m : ℤ) (x y : PSAlg R)
    (hx : x ∈ grading R n) (hy : y ∈ grading R m) :
    diff R (x * y) = diff R x * y + (n.negOnePow : ℤ) • (x * diff R y) := by
  let d := (p1AA R).d
  have hL : ∀ {u v : (p1AA R).A}, u ∈ (p1AA R).grading n → v ∈ (p1AA R).grading m →
      d (u * v) = d u * v + (n.negOnePow : ℤ) • (u * d v) := fun {u v} hu hv ↦
    (p1AA R).leibniz n m u v hu hv
  -- Direct expansion of `aaProj p q (d u * v)` and `aaProj p q (u * d v)` on the 4 projections.
  have eL : ∀ (p q a₁ b₁ a₂ b₂ : Bool) {u v : (p1AA R).A},
      u ∈ aaSub R a₁ b₁ → v ∈ aaSub R a₂ b₂ →
      aaProj R p q (d u * v) =
        ((if p = a₂ ∧ q = b₂ then aaProj R false false (d u) * v else 0) +
         (if a₂ = false ∧ p = true ∧ q = b₂ then aaProj R true false (d u) * v else 0)) +
        ((if b₂ = false ∧ p = a₂ ∧ q = true then aaProj R false true (d u) * v else 0) +
         (if a₂ = false ∧ b₂ = false ∧ p = true ∧ q = true then aaProj R true true (d u) * v else 0)) := by
    intro p q a₁ b₁ a₂ b₂ u v hu hv
    rw [aaProj_d_mul_split R p q a₁ b₁ a₂ b₂ hu hv,
      aaProj_mul_sub R p q false false a₂ b₂ ⟨_, rfl⟩ hv,
      aaProj_mul_sub R p q true false a₂ b₂ ⟨_, rfl⟩ hv,
      aaProj_mul_sub R p q false true a₂ b₂ ⟨_, rfl⟩ hv,
      aaProj_mul_sub R p q true true a₂ b₂ ⟨_, rfl⟩ hv]
    cases a₂ <;> cases b₂ <;> cases p <;> cases q <;> simp [d]
  have eR : ∀ (p q a₁ b₁ a₂ b₂ : Bool) {u v : (p1AA R).A},
      u ∈ aaSub R a₁ b₁ → v ∈ aaSub R a₂ b₂ →
      aaProj R p q (u * d v) =
        ((if p = a₁ ∧ q = b₁ then u * aaProj R false false (d v) else 0) +
         (if a₁ = false ∧ p = true ∧ q = b₁ then u * aaProj R true false (d v) else 0)) +
        ((if b₁ = false ∧ p = a₁ ∧ q = true then u * aaProj R false true (d v) else 0) +
         (if a₁ = false ∧ b₁ = false ∧ p = true ∧ q = true then u * aaProj R true true (d v) else 0)) := by
    intro p q a₁ b₁ a₂ b₂ u v hu hv
    rw [aaProj_mul_d_split R p q u v,
      aaProj_mul_sub R p q a₁ b₁ false false hu ⟨_, rfl⟩,
      aaProj_mul_sub R p q a₁ b₁ true false hu ⟨_, rfl⟩,
      aaProj_mul_sub R p q a₁ b₁ false true hu ⟨_, rfl⟩,
      aaProj_mul_sub R p q a₁ b₁ true true hu ⟨_, rfl⟩]
    cases a₁ <;> cases b₁ <;> cases p <;> cases q <;> simp [d]
  apply ext_val
  · -- d0 component
    change aaProj R false false (d (x.d0.1 * y.d0.1) + d (x.d0.1 * y.j1.1 + x.j1.1 * y.d0.1) +
      d (x.d0.1 * y.j2.1 + x.j2.1 * y.d0.1)) =
      aaProj R false false (d x.d0.1 + d x.j1.1 + d x.j2.1) * y.d0.1 +
      (n.negOnePow : ℤ) • (x.d0.1 * aaProj R false false (d y.d0.1 + d y.j1.1 + d y.j2.1))
    simp only [map_add, hL hx.1 hy.1, hL hx.1 hy.2.1, hL hx.2.1 hy.1,
      hL hx.1 hy.2.2.1, hL hx.2.2.1 hy.1, map_zsmul,
      eL _ _ _ _ _ _ x.d0.2 y.d0.2, eR _ _ _ _ _ _ x.d0.2 y.d0.2,
      eL _ _ _ _ _ _ x.d0.2 y.j1.2, eR _ _ _ _ _ _ x.d0.2 y.j1.2,
      eL _ _ _ _ _ _ x.j1.2 y.d0.2, eR _ _ _ _ _ _ x.j1.2 y.d0.2,
      eL _ _ _ _ _ _ x.d0.2 y.j2.2, eR _ _ _ _ _ _ x.d0.2 y.j2.2,
      eL _ _ _ _ _ _ x.j2.2 y.d0.2, eR _ _ _ _ _ _ x.j2.2 y.d0.2]
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
      and_true, true_and, add_zero, zero_add, smul_zero, add_mul, mul_add, smul_add]
    abel
  · -- j1 component
    change aaProj R true false (d (x.d0.1 * y.j1.1 + x.j1.1 * y.d0.1) +
      d (x.d0.1 * y.u12.1 + x.u12.1 * y.d0.1 + x.j1.1 * y.j2.1) +
      d (x.d0.1 * y.u21.1 + x.u21.1 * y.d0.1 + x.j2.1 * y.j1.1)) =
      (aaProj R false false (d x.d0.1 + d x.j1.1 + d x.j2.1) * y.j1.1 +
        aaProj R true false (d x.j1.1 + d x.u12.1 + d x.u21.1) * y.d0.1) +
      (n.negOnePow : ℤ) • (x.d0.1 * aaProj R true false (d y.j1.1 + d y.u12.1 + d y.u21.1) +
        x.j1.1 * aaProj R false false (d y.d0.1 + d y.j1.1 + d y.j2.1))
    simp only [map_add, hL hx.1 hy.2.1, hL hx.2.1 hy.1, hL hx.1 hy.2.2.2.1, hL hx.2.2.2.1 hy.1,
      hL hx.2.1 hy.2.2.1, hL hx.1 hy.2.2.2.2, hL hx.2.2.2.2 hy.1, hL hx.2.2.1 hy.2.1, map_zsmul,
      eL _ _ _ _ _ _ x.d0.2 y.j1.2, eR _ _ _ _ _ _ x.d0.2 y.j1.2,
      eL _ _ _ _ _ _ x.j1.2 y.d0.2, eR _ _ _ _ _ _ x.j1.2 y.d0.2,
      eL _ _ _ _ _ _ x.d0.2 y.u12.2, eR _ _ _ _ _ _ x.d0.2 y.u12.2,
      eL _ _ _ _ _ _ x.u12.2 y.d0.2, eR _ _ _ _ _ _ x.u12.2 y.d0.2,
      eL _ _ _ _ _ _ x.j1.2 y.j2.2, eR _ _ _ _ _ _ x.j1.2 y.j2.2,
      eL _ _ _ _ _ _ x.d0.2 y.u21.2, eR _ _ _ _ _ _ x.d0.2 y.u21.2,
      eL _ _ _ _ _ _ x.u21.2 y.d0.2, eR _ _ _ _ _ _ x.u21.2 y.d0.2,
      eL _ _ _ _ _ _ x.j2.2 y.j1.2, eR _ _ _ _ _ _ x.j2.2 y.j1.2]
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
      and_true, true_and, add_zero, zero_add, smul_zero, add_mul, mul_add, smul_add,
      show aaProj R false false (d x.j1.1) * y.j1.1 = 0 from
        aaProj_d_mul_eq_zero_left R x.j1.2 y.j1.2,
      show x.j1.1 * aaProj R false false (d y.j1.1) = 0 from
        aaProj_mul_d_eq_zero_left R x.j1.2 y.j1.2]
    abel
  · -- j2 component
    change aaProj R false true (d (x.d0.1 * y.j2.1 + x.j2.1 * y.d0.1) +
      d (x.d0.1 * y.u12.1 + x.u12.1 * y.d0.1 + x.j1.1 * y.j2.1) +
      d (x.d0.1 * y.u21.1 + x.u21.1 * y.d0.1 + x.j2.1 * y.j1.1)) =
      (aaProj R false false (d x.d0.1 + d x.j1.1 + d x.j2.1) * y.j2.1 +
        aaProj R false true (d x.j2.1 + d x.u12.1 + d x.u21.1) * y.d0.1) +
      (n.negOnePow : ℤ) • (x.d0.1 * aaProj R false true (d y.j2.1 + d y.u12.1 + d y.u21.1) +
        x.j2.1 * aaProj R false false (d y.d0.1 + d y.j1.1 + d y.j2.1))
    simp only [map_add, hL hx.1 hy.2.2.1, hL hx.2.2.1 hy.1, hL hx.1 hy.2.2.2.1, hL hx.2.2.2.1 hy.1,
      hL hx.2.1 hy.2.2.1, hL hx.1 hy.2.2.2.2, hL hx.2.2.2.2 hy.1, hL hx.2.2.1 hy.2.1, map_zsmul,
      eL _ _ _ _ _ _ x.d0.2 y.j2.2, eR _ _ _ _ _ _ x.d0.2 y.j2.2,
      eL _ _ _ _ _ _ x.j2.2 y.d0.2, eR _ _ _ _ _ _ x.j2.2 y.d0.2,
      eL _ _ _ _ _ _ x.d0.2 y.u12.2, eR _ _ _ _ _ _ x.d0.2 y.u12.2,
      eL _ _ _ _ _ _ x.u12.2 y.d0.2, eR _ _ _ _ _ _ x.u12.2 y.d0.2,
      eL _ _ _ _ _ _ x.j1.2 y.j2.2, eR _ _ _ _ _ _ x.j1.2 y.j2.2,
      eL _ _ _ _ _ _ x.d0.2 y.u21.2, eR _ _ _ _ _ _ x.d0.2 y.u21.2,
      eL _ _ _ _ _ _ x.u21.2 y.d0.2, eR _ _ _ _ _ _ x.u21.2 y.d0.2,
      eL _ _ _ _ _ _ x.j2.2 y.j1.2, eR _ _ _ _ _ _ x.j2.2 y.j1.2]
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
      and_true, true_and, add_zero, zero_add, smul_zero, add_mul, mul_add, smul_add,
      show aaProj R false false (d x.j2.1) * y.j2.1 = 0 from
        aaProj_d_mul_eq_zero_right R x.j2.2 y.j2.2,
      show x.j2.1 * aaProj R false false (d y.j2.1) = 0 from
        aaProj_mul_d_eq_zero_right R x.j2.2 y.j2.2]
    abel
  · -- u12 component
    change aaProj R true true (d (x.d0.1 * y.u12.1 + x.u12.1 * y.d0.1 + x.j1.1 * y.j2.1)) =
      (aaProj R false false (d x.d0.1 + d x.j1.1 + d x.j2.1) * y.u12.1 +
        aaProj R true true (d x.u12.1) * y.d0.1 +
        aaProj R true false (d x.j1.1 + d x.u12.1 + d x.u21.1) * y.j2.1) +
      (n.negOnePow : ℤ) • (x.d0.1 * aaProj R true true (d y.u12.1) +
        x.u12.1 * aaProj R false false (d y.d0.1 + d y.j1.1 + d y.j2.1) +
        x.j1.1 * aaProj R false true (d y.j2.1 + d y.u12.1 + d y.u21.1))
    simp only [map_add, hL hx.1 hy.2.2.2.1, hL hx.2.2.2.1 hy.1, hL hx.2.1 hy.2.2.1, map_zsmul,
      eL _ _ _ _ _ _ x.d0.2 y.u12.2, eR _ _ _ _ _ _ x.d0.2 y.u12.2,
      eL _ _ _ _ _ _ x.u12.2 y.d0.2, eR _ _ _ _ _ _ x.u12.2 y.d0.2,
      eL _ _ _ _ _ _ x.j1.2 y.j2.2, eR _ _ _ _ _ _ x.j1.2 y.j2.2]
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
      and_true, true_and, add_zero, zero_add, smul_zero, add_mul, mul_add, smul_add,
      show aaProj R false false (d x.j1.1) * y.u12.1 = 0 from
        aaProj_d_mul_eq_zero_left R x.j1.2 y.u12.2,
      show aaProj R false false (d x.j2.1) * y.u12.1 = 0 from
        aaProj_d_mul_eq_zero_right R x.j2.2 y.u12.2,
      show aaProj R true false (d x.u12.1) * y.j2.1 = 0 from
        aaProj_d_mul_eq_zero_right R x.u12.2 y.j2.2,
      show aaProj R true false (d x.u21.1) * y.j2.1 = 0 from
        aaProj_d_mul_eq_zero_right R x.u21.2 y.j2.2,
      show x.u12.1 * aaProj R false false (d y.j1.1) = 0 from
        aaProj_mul_d_eq_zero_left R x.u12.2 y.j1.2,
      show x.u12.1 * aaProj R false false (d y.j2.1) = 0 from
        aaProj_mul_d_eq_zero_right R x.u12.2 y.j2.2,
      show x.j1.1 * aaProj R false true (d y.u12.1) = 0 from
        aaProj_mul_d_eq_zero_left R x.j1.2 y.u12.2,
      show x.j1.1 * aaProj R false true (d y.u21.1) = 0 from
        aaProj_mul_d_eq_zero_left R x.j1.2 y.u21.2]
    abel
  · -- u21 component
    change aaProj R true true (d (x.d0.1 * y.u21.1 + x.u21.1 * y.d0.1 + x.j2.1 * y.j1.1)) =
      (aaProj R false false (d x.d0.1 + d x.j1.1 + d x.j2.1) * y.u21.1 +
        aaProj R true true (d x.u21.1) * y.d0.1 +
        aaProj R false true (d x.j2.1 + d x.u12.1 + d x.u21.1) * y.j1.1) +
      (n.negOnePow : ℤ) • (x.d0.1 * aaProj R true true (d y.u21.1) +
        x.u21.1 * aaProj R false false (d y.d0.1 + d y.j1.1 + d y.j2.1) +
        x.j2.1 * aaProj R true false (d y.j1.1 + d y.u12.1 + d y.u21.1))
    simp only [map_add, hL hx.1 hy.2.2.2.2, hL hx.2.2.2.2 hy.1, hL hx.2.2.1 hy.2.1, map_zsmul,
      eL _ _ _ _ _ _ x.d0.2 y.u21.2, eR _ _ _ _ _ _ x.d0.2 y.u21.2,
      eL _ _ _ _ _ _ x.u21.2 y.d0.2, eR _ _ _ _ _ _ x.u21.2 y.d0.2,
      eL _ _ _ _ _ _ x.j2.2 y.j1.2, eR _ _ _ _ _ _ x.j2.2 y.j1.2]
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
      and_true, true_and, add_zero, zero_add, smul_zero, add_mul, mul_add, smul_add,
      show aaProj R false false (d x.j1.1) * y.u21.1 = 0 from
        aaProj_d_mul_eq_zero_left R x.j1.2 y.u21.2,
      show aaProj R false false (d x.j2.1) * y.u21.1 = 0 from
        aaProj_d_mul_eq_zero_right R x.j2.2 y.u21.2,
      show aaProj R false true (d x.u12.1) * y.j1.1 = 0 from
        aaProj_d_mul_eq_zero_left R x.u12.2 y.j1.2,
      show aaProj R false true (d x.u21.1) * y.j1.1 = 0 from
        aaProj_d_mul_eq_zero_left R x.u21.2 y.j1.2,
      show x.u21.1 * aaProj R false false (d y.j1.1) = 0 from
        aaProj_mul_d_eq_zero_left R x.u21.2 y.j1.2,
      show x.u21.1 * aaProj R false false (d y.j2.1) = 0 from
        aaProj_mul_d_eq_zero_right R x.u21.2 y.j2.2,
      show x.j2.1 * aaProj R true false (d y.u12.1) = 0 from
        aaProj_mul_d_eq_zero_right R x.j2.2 y.u12.2,
      show x.j2.1 * aaProj R true false (d y.u21.1) = 0 from
        aaProj_mul_d_eq_zero_right R x.j2.2 y.u21.2]
    abel

/-- The punctured pushout square as a `DifferentialGradedAlgebra R`. -/
abbrev toDGA : DifferentialGradedAlgebra.{0, 0} R where
  A := PSAlg R
  grading := grading R
  d := diff R
  d_comp_d := LinearMap.ext (diff_sq R)
  d_mem n x hx := by
    refine ⟨aaProj_mem_grading R _ _ _ _ (add_mem (add_mem ((p1AA R).d_mem n _ hx.1)
        ((p1AA R).d_mem n _ hx.2.1)) ((p1AA R).d_mem n _ hx.2.2.1)),
      aaProj_mem_grading R _ _ _ _ (add_mem (add_mem ((p1AA R).d_mem n _ hx.2.1)
        ((p1AA R).d_mem n _ hx.2.2.2.1)) ((p1AA R).d_mem n _ hx.2.2.2.2)),
      aaProj_mem_grading R _ _ _ _ (add_mem (add_mem ((p1AA R).d_mem n _ hx.2.2.1)
        ((p1AA R).d_mem n _ hx.2.2.2.1)) ((p1AA R).d_mem n _ hx.2.2.2.2)),
      aaProj_mem_grading R _ _ _ _ ((p1AA R).d_mem n _ hx.2.2.2.1),
      aaProj_mem_grading R _ _ _ _ ((p1AA R).d_mem n _ hx.2.2.2.2)⟩
  leibniz := diff_leibniz R

end PSAlg

/-! ## Section 4: Finite directed structure `puncturedSquareFD R` -/

section FiniteDirected

variable (R : Type) [CommRing R]

abbrev pinPath (b : Bool) : Type :=
  { p : TauCeti.Quiver.TotalPath (P1V true) // pathHasPin p.2.2 = b }

instance instFiniteTotalPathPin : Finite (TauCeti.Quiver.TotalPath (P1V true)) := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver true
  have : ∀ a b : P1V true, Finite (a ⟶ b) := fun a b ↦ inferInstanceAs (Finite (P1DiagHom true a b))
  exact finite_paths_of_isAcyclic (p1Data ℤ true).acyclic

instance instFinitePinPath (b : Bool) : Finite (pinPath b) :=
  Subtype.finite

def aaPathBasis :
    Module.Basis (TauCeti.Quiver.TotalPath (P1V true) × TauCeti.Quiver.TotalPath (P1V true)) R
      (p1AA R).A :=
  ((pathAlgebraBasis R (P1V true)).tensorProduct (pathAlgebraBasis R (P1V true))).map (aaOf R)

def pinOfPath (p : TauCeti.Quiver.TotalPath (P1V true)) : (p1PinFD R).toDGA.A :=
  ofPath (k := R) (Q := P1V true) p

lemma pinProj_pinOfPath (b : Bool) (p : TauCeti.Quiver.TotalPath (P1V true)) :
    pinProj R b (pinOfPath R p) = if pathHasPin p.2.2 = b then pinOfPath R p else 0 :=
  pathPinProj_ofPath R b p.2.2

lemma aaPathBasis_apply (p q : TauCeti.Quiver.TotalPath (P1V true)) :
    aaPathBasis R (p, q) =
      (pinOfPath R p ᵍ⊗ₜ[R] pinOfPath R q :
        (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) := by
  have hp : pathAlgebraBasis R (P1V true) p = ofPath (k := R) (Q := P1V true) p := by
    rw [coe_pathAlgebraBasis]
  have hq : pathAlgebraBasis R (P1V true) q = ofPath (k := R) (Q := P1V true) q := by
    rw [coe_pathAlgebraBasis]
  change aaOf R ((pathAlgebraBasis R (P1V true)).tensorProduct (pathAlgebraBasis R (P1V true)) (p, q)) =
    aaOf R (pinOfPath R p ⊗ₜ[R] pinOfPath R q)
  rw [Module.Basis.tensorProduct_apply]
  exact congrArg (aaOf R) (congrArg₂ (· ⊗ₜ[R] ·) hp hq)

def aaSubBasis (a b : Bool) : Module.Basis (pinPath a × pinPath b) R (aaSub R a b) := by
  classical
  letI := Fintype.ofFinite (TauCeti.Quiver.TotalPath (P1V true))
  refine Module.Basis.mk
    (v := fun pq ↦ ⟨aaPathBasis R (pq.1.1, pq.2.1), by
      rw [mem_aaSub_iff, aaPathBasis_apply, aaProj_tmul, pinProj_pinOfPath, pinProj_pinOfPath,
        if_pos pq.1.2, if_pos pq.2.2]⟩)
    ?_ ?_
  · have hinj : Function.Injective (fun pq : pinPath a × pinPath b ↦ (pq.1.1, pq.2.1)) :=
      fun _ _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    have hli := (aaPathBasis R).linearIndependent.comp _ hinj
    exact LinearIndependent.of_comp (aaSub R a b).subtype hli
  · intro ⟨y, hy⟩ _
    obtain ⟨z, rfl⟩ := hy
    have hsum : (⟨aaProj R a b z, ⟨z, rfl⟩⟩ : aaSub R a b) =
        ∑ pq : TauCeti.Quiver.TotalPath (P1V true) × TauCeti.Quiver.TotalPath (P1V true),
          (aaPathBasis R).repr z pq • ⟨aaProj R a b (aaPathBasis R pq), ⟨_, rfl⟩⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul, ← map_smul, ← map_sum,
        (aaPathBasis R).sum_repr]
    rw [hsum]
    refine Submodule.sum_mem _ fun pq _ ↦ Submodule.smul_mem _ _ ?_
    by_cases h : pathHasPin pq.1.2.2 = a ∧ pathHasPin pq.2.2.2 = b
    · refine Submodule.subset_span ⟨(⟨pq.1, h.1⟩, ⟨pq.2, h.2⟩), ?_⟩
      apply Subtype.ext
      rcases pq with ⟨p, q⟩
      change aaPathBasis R (p, q) = aaProj R a b (aaPathBasis R (p, q))
      rw [aaPathBasis_apply, aaProj_tmul, pinProj_pinOfPath, pinProj_pinOfPath,
        if_pos h.1, if_pos h.2]
    · have hz : aaProj R a b (aaPathBasis R pq) = 0 := by
        rcases pq with ⟨p, q⟩
        rw [aaPathBasis_apply, aaProj_tmul, pinProj_pinOfPath, pinProj_pinOfPath]
        by_cases h1 : pathHasPin p.2.2 = a
        · have h2 : pathHasPin q.2.2 ≠ b := fun h2 ↦ h ⟨h1, h2⟩
          rw [if_pos h1, if_neg h2]; simp [GradedTensorProduct.tmul]
        · rw [if_neg h1]; simp [GradedTensorProduct.tmul]
      have h0 : (⟨aaProj R a b (aaPathBasis R pq), ⟨_, rfl⟩⟩ : aaSub R a b) = 0 := Subtype.ext hz
      rw [h0]
      exact zero_mem _

def psEquivProd :
    ((aaSub R false false × aaSub R true false) ×
      (aaSub R false true × (aaSub R true true × aaSub R true true))) ≃ₗ[R] PSAlg R where
  toFun t := ⟨t.1.1, t.1.2, t.2.1, t.2.2.1, t.2.2.2⟩
  invFun x := ((x.d0, x.j1), (x.j2, (x.u12, x.u21)))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev PSIdx : Type :=
  ((pinPath false × pinPath false) ⊕ (pinPath true × pinPath false)) ⊕
    ((pinPath false × pinPath true) ⊕
      ((pinPath true × pinPath true) ⊕ (pinPath true × pinPath true)))

def psRawBasis : Module.Basis PSIdx R (PSAlg R) :=
  (((aaSubBasis R false false).prod (aaSubBasis R true false)).prod
    ((aaSubBasis R false true).prod
      ((aaSubBasis R true true).prod (aaSubBasis R true true)))).map (psEquivProd R)

def psIdxPair : PSIdx →
    TauCeti.Quiver.TotalPath (P1V true) × TauCeti.Quiver.TotalPath (P1V true)
  | .inl (.inl pq) => (pq.1.1, pq.2.1)
  | .inl (.inr pq) => (pq.1.1, pq.2.1)
  | .inr (.inl pq) => (pq.1.1, pq.2.1)
  | .inr (.inr (.inl pq)) => (pq.1.1, pq.2.1)
  | .inr (.inr (.inr pq)) => (pq.1.1, pq.2.1)

def psIdem (k : Fin 64) : PSAlg R :=
  let p : Fin 8 × Fin 8 := finProdFinEquiv.symm k
  ⟨⟨(((p1PinFD R).idem p.1) ᵍ⊗ₜ[R] ((p1PinFD R).idem p.2) :
      (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading), by
    refine (mem_aaSub_iff R false false _).mpr ?_
    change aaProj R false false (((p1PinFD R).idem (p.1 : Fin (p1PinFD R).numVertices)) ᵍ⊗ₜ[R]
      ((p1PinFD R).idem (p.2 : Fin (p1PinFD R).numVertices))) = _
    rw [aaProj_tmul]
    exact congrArg₂ (fun a b ↦ (a ᵍ⊗ₜ[R] b :
        (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading))
      (pinProj_idem R false p.1) (pinProj_idem R false p.2)⟩, 0, 0, 0, 0⟩

lemma psIdem_val (k : Fin 64) :
    (psIdem R k).d0.1 = ((p1PinFD R).tensorFD (p1PinFD R)).idem k := rfl

lemma aaPathBasis_mem_grading (p q : TauCeti.Quiver.TotalPath (P1V true)) :
    aaPathBasis R (p, q) ∈ (p1AA R).grading
      (p.2.2.addWeight (p1DiagDeg (withPin := true)) +
        q.2.2.addWeight (p1DiagDeg (withPin := true))) := by
  rw [aaPathBasis_apply]
  exact DifferentialGradedAlgebra.tmul_mem_grading _ _ _ _ _ _
    (ofPath_mem_gradeBy _ p) (ofPath_mem_gradeBy _ q)

/-- Multiply a pure tensor in `A ⊗ A` on the left and right by vertex idempotents `e_{(i,j)}`
and `e_{(i',j')}` without Koszul sign twists. -/
private lemma psIdem_mul_tmul_mul (i j i' j' : Fin 8) (a b : (p1PinFD R).toDGA.A) :
    (psIdem R (finProdFinEquiv (i, j))).d0.1 * (aaOf R (a ⊗ₜ[R] b)) *
      (psIdem R (finProdFinEquiv (i', j'))).d0.1 =
      aaOf R (((p1PinFD R).idem (i : Fin (p1PinFD R).numVertices) * a *
          (p1PinFD R).idem (i' : Fin (p1PinFD R).numVertices)) ⊗ₜ[R]
        ((p1PinFD R).idem (j : Fin (p1PinFD R).numVertices) * b *
          (p1PinFD R).idem (j' : Fin (p1PinFD R).numVertices))) := by
  have he : ∀ (u v : Fin 8),
      (psIdem R (finProdFinEquiv (u, v))).d0.1 =
        aaOf R ((p1PinFD R).idem (u : Fin (p1PinFD R).numVertices) ⊗ₜ[R]
          (p1PinFD R).idem (v : Fin (p1PinFD R).numVertices)) := fun u v ↦ by
    dsimp only [psIdem]
    rw [Equiv.symm_apply_apply]
  have hmul : ∀ (x₁ x₂ y₁ y₂ x₃ y₃ : (p1PinFD R).toDGA.A),
      y₁ ∈ (p1PinFD R).toDGA.grading 0 → x₃ ∈ (p1PinFD R).toDGA.grading 0 →
      aaOf R (x₁ ⊗ₜ[R] y₁) * aaOf R (x₂ ⊗ₜ[R] y₂) * aaOf R (x₃ ⊗ₜ[R] y₃) =
        aaOf R ((x₁ * x₂ * x₃) ⊗ₜ[R] (y₁ * y₂ * y₃)) := fun x₁ x₂ y₁ y₂ x₃ y₃ hy₁ hx₃ ↦ by
    have h1 : aaOf R (x₁ ⊗ₜ[R] y₁) * aaOf R (x₂ ⊗ₜ[R] y₂) = aaOf R ((x₁ * x₂) ⊗ₜ[R] (y₁ * y₂)) :=
      aa_tmul_mul_deg0 R x₁ x₂ y₁ y₂ hy₁
    rw [h1]
    exact aa_tmul_mul_deg0_right R (x₁ * x₂) x₃ (y₁ * y₂) y₃ hx₃
  rw [he i j, he i' j']
  exact hmul _ a _ b _ _
    ((p1PinFD R).idem_deg0 (j : Fin (p1PinFD R).numVertices))
    ((p1PinFD R).idem_deg0 (i' : Fin (p1PinFD R).numVertices))

lemma aaPathBasis_idem (p q : TauCeti.Quiver.TotalPath (P1V true)) :
    (psIdem R (finProdFinEquiv (p.2.1.toFin, q.2.1.toFin))).d0.1 *
      aaPathBasis R (p, q) *
      (psIdem R (finProdFinEquiv (p.1.toFin, q.1.toFin))).d0.1 =
      aaPathBasis R (p, q) := by
  have hba : aaPathBasis R (p, q) = aaOf R (pinOfPath R p ⊗ₜ[R] pinOfPath R q) :=
    aaPathBasis_apply R p q
  rw [hba, psIdem_mul_tmul_mul]
  have hpL : (p1PinFD R).idem (p.2.1.toFin : Fin (p1PinFD R).numVertices) * pinOfPath R p =
      pinOfPath R p := vertexIdempotent_mul_ofPath p.2.2
  have hpR : pinOfPath R p * (p1PinFD R).idem (p.1.toFin : Fin (p1PinFD R).numVertices) =
      pinOfPath R p := ofPath_mul_vertexIdempotent p.2.2
  have hqL : (p1PinFD R).idem (q.2.1.toFin : Fin (p1PinFD R).numVertices) * pinOfPath R q =
      pinOfPath R q := vertexIdempotent_mul_ofPath q.2.2
  have hqR : pinOfPath R q * (p1PinFD R).idem (q.1.toFin : Fin (p1PinFD R).numVertices) =
      pinOfPath R q := ofPath_mul_vertexIdempotent q.2.2
  exact congrArg (aaOf R) (congrArg₂ (· ⊗ₜ[R] ·) (by rw [hpL, hpR]) (by rw [hqL, hqR]))

/-- The 64-vertex punctured pushout square DG algebra `C = (A ⊗ A₀) ∪_{A₀ ⊗ A₀} (A₀ ⊗ A)`
as a `FiniteDirectedDGA R`, with vertices indexed by `Fin 8 × Fin 8` via `finProdFinEquiv`. -/
def puncturedSquareFD : FiniteDirectedDGA R := by
  classical
  letI : Fintype PSIdx := Fintype.ofFinite PSIdx
  let e : PSIdx ≃ Fin (Fintype.card PSIdx) := Fintype.equivFin PSIdx
  let AA := (p1PinFD R).tensorFD (p1PinFD R)
  refine
    { toDGA := PSAlg.toDGA R
      numVertices := 64
      idem := psIdem R
      idem_mul := fun k₁ k₂ ↦ ?_
      sum_idem := ?_
      idem_deg0 := fun k ↦ ⟨AA.idem_deg0 k, zero_mem _, zero_mem _, zero_mem _, zero_mem _⟩
      idem_d := fun k ↦ ?_
      directed := fun k₁ k₂ hlt x ↦ ?_
      diag_eq := fun k x ↦ ?_
      diag_inj := fun k r hr ↦ ?_
      dim := Fintype.card PSIdx
      basis := (psRawBasis R).reindex e
      basisDeg := fun γ ↦
        (psIdxPair (e.symm γ)).1.2.2.addWeight (p1DiagDeg (withPin := true)) +
          (psIdxPair (e.symm γ)).2.2.2.addWeight (p1DiagDeg (withPin := true))
      basis_mem := fun γ ↦ ?_
      basisSrc := fun γ ↦
        finProdFinEquiv ((psIdxPair (e.symm γ)).1.2.1.toFin, (psIdxPair (e.symm γ)).2.2.1.toFin)
      basisTgt := fun γ ↦
        finProdFinEquiv ((psIdxPair (e.symm γ)).1.1.toFin, (psIdxPair (e.symm γ)).2.1.toFin)
      basis_idem := fun γ ↦ ?_ }
  · apply PSAlg.ext_val
    · by_cases hk : k₁ = k₂
      · subst hk; exact (AA.idem_self k₁).trans (by simp [psIdem_val]; rfl)
      · have hne : (k₁ : Fin AA.numVertices) ≠ k₂ := hk
        exact (AA.idem_ne_mul hne).trans (by simp [hk]; rfl)
    · by_cases hk : k₁ = k₂ <;> simp [hk, psIdem]
    · by_cases hk : k₁ = k₂ <;> simp [hk, psIdem]
    · by_cases hk : k₁ = k₂ <;> simp [hk, psIdem]
    · by_cases hk : k₁ = k₂ <;> simp [hk, psIdem]
  · let projD0 : PSAlg R →ₗ[R] (p1AA R).A :=
      { toFun := fun x ↦ x.d0.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let projJ1 : PSAlg R →ₗ[R] (p1AA R).A :=
      { toFun := fun x ↦ x.j1.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let projJ2 : PSAlg R →ₗ[R] (p1AA R).A :=
      { toFun := fun x ↦ x.j2.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let projU12 : PSAlg R →ₗ[R] (p1AA R).A :=
      { toFun := fun x ↦ x.u12.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let projU21 : PSAlg R →ₗ[R] (p1AA R).A :=
      { toFun := fun x ↦ x.u21.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    apply PSAlg.ext_val
    · change projD0 (∑ k : Fin 64, psIdem R k) = 1
      rw [map_sum]; exact AA.sum_idem
    · change projJ1 (∑ k : Fin 64, psIdem R k) = 0; rw [map_sum]; simp [projJ1, psIdem]
    · change projJ2 (∑ k : Fin 64, psIdem R k) = 0; rw [map_sum]; simp [projJ2, psIdem]
    · change projU12 (∑ k : Fin 64, psIdem R k) = 0; rw [map_sum]; simp [projU12, psIdem]
    · change projU21 (∑ k : Fin 64, psIdem R k) = 0; rw [map_sum]; simp [projU21, psIdem]
  · apply PSAlg.ext_val
    · change aaProj R false false ((p1AA R).d (psIdem R k).d0.1 + (p1AA R).d 0 + (p1AA R).d 0) = 0
      rw [show (p1AA R).d (psIdem R k).d0.1 = 0 from AA.idem_d k]; simp
    · simp [PSAlg.diff, psIdem]
    · simp [PSAlg.diff, psIdem]
    · simp [PSAlg.diff, psIdem]
    · simp [PSAlg.diff, psIdem]
  · have hdir : ∀ z : (p1AA R).A, (psIdem R k₁).d0.1 * z * (psIdem R k₂).d0.1 = 0 :=
      fun z ↦ AA.directed k₁ k₂ hlt z
    have hz : ∀ k, (psIdem R k).j1.1 = 0 ∧ (psIdem R k).j2.1 = 0 ∧
        (psIdem R k).u12.1 = 0 ∧ (psIdem R k).u21.1 = 0 := fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩
    apply PSAlg.ext_val <;>
      simp only [PSAlg.mul_d0_val, PSAlg.mul_j1_val, PSAlg.mul_j2_val, PSAlg.mul_u12_val,
        PSAlg.mul_u21_val, PSAlg.zero_d0, PSAlg.zero_j1, PSAlg.zero_j2, PSAlg.zero_u12,
        PSAlg.zero_u21, ZeroMemClass.coe_zero, (hz k₁).1, (hz k₁).2.1, (hz k₁).2.2.1,
        (hz k₁).2.2.2, (hz k₂).1, (hz k₂).2.1, (hz k₂).2.2.1, (hz k₂).2.2.2,
        zero_mul, mul_zero, add_zero, zero_add, hdir]
  · have hkill : ∀ {a b : Bool}, ¬ (a = false ∧ b = false) → ∀ {z : (p1AA R).A},
        z ∈ aaSub R a b → (psIdem R k).d0.1 * z * (psIdem R k).d0.1 = 0 := by
      intro a b hab z hz
      obtain ⟨r, hr⟩ := AA.diag_eq k z
      have hr' : (psIdem R k).d0.1 * z * (psIdem R k).d0.1 = r • (psIdem R k).d0.1 := hr
      have hmem : (psIdem R k).d0.1 * z * (psIdem R k).d0.1 ∈ aaSub R a b := by
        have h1 := aaSub_mul_mem R (psIdem R k).d0.2 hz (by simp) (by simp)
        have h2 := aaSub_mul_mem R h1 (psIdem R k).d0.2 (by simp) (by simp)
        simpa using h2
      have h0 : aaProj R a b (r • (psIdem R k).d0.1) = 0 := by
        rw [map_smul, aaProj_eq_zero_of_ne R hab (psIdem R k).d0.2, smul_zero]
      rw [← aaProj_eq_self_of_mem R hmem, hr', h0]
    obtain ⟨r, hr⟩ := AA.diag_eq k x.d0.1
    have hr' : (psIdem R k).d0.1 * x.d0.1 * (psIdem R k).d0.1 = r • (psIdem R k).d0.1 := hr
    have hzk : (psIdem R k).j1.1 = 0 ∧ (psIdem R k).j2.1 = 0 ∧
        (psIdem R k).u12.1 = 0 ∧ (psIdem R k).u21.1 = 0 := ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨r, PSAlg.ext_val ?_ ?_ ?_ ?_ ?_⟩
    · change (psIdem R k).d0.1 * x.d0.1 * (psIdem R k).d0.1 = r • (psIdem R k).d0.1; exact hr'
    · simp only [PSAlg.mul_j1_val, PSAlg.mul_d0_val, PSAlg.smul_j1, SetLike.val_smul,
        hzk.1, zero_mul, mul_zero, add_zero, smul_zero, hkill (by decide) x.j1.2]
    · simp only [PSAlg.mul_j2_val, PSAlg.mul_d0_val, PSAlg.smul_j2, SetLike.val_smul,
        hzk.2.1, zero_mul, mul_zero, add_zero, smul_zero, hkill (by decide) x.j2.2]
    · simp only [PSAlg.mul_u12_val, PSAlg.mul_j1_val, PSAlg.mul_d0_val, PSAlg.smul_u12,
        SetLike.val_smul, hzk.1, hzk.2.1, hzk.2.2.1, zero_mul, mul_zero, add_zero, smul_zero,
        hkill (by decide) x.u12.2]
    · simp only [PSAlg.mul_u21_val, PSAlg.mul_j2_val, PSAlg.mul_d0_val, PSAlg.smul_u21,
        SetLike.val_smul, hzk.1, hzk.2.1, hzk.2.2.2, zero_mul, mul_zero, add_zero, smul_zero,
        hkill (by decide) x.u21.2]
  · apply AA.diag_inj k r
    exact congrArg (fun x : PSAlg R ↦ x.d0.1) hr
  · change ((psRawBasis R).reindex e) γ ∈ PSAlg.grading R _
    rw [Module.Basis.reindex_apply]
    rcases e.symm γ with (pq | pq) | (pq | (pq | pq)) <;>
      simp [psRawBasis, psEquivProd, aaSubBasis, psIdxPair, PSAlg.grading,
        aaPathBasis_mem_grading]
  · change psIdem R _ * ((psRawBasis R).reindex e) γ * psIdem R _ = ((psRawBasis R).reindex e) γ
    rw [Module.Basis.reindex_apply]
    rcases e.symm γ with (pq | pq) | (pq | (pq | pq)) <;>
      (apply PSAlg.ext_val <;>
        (simp [psRawBasis, psEquivProd, aaSubBasis, psIdxPair,
          show ∀ k, (psIdem R k).j1.1 = 0 from fun _ ↦ rfl,
          show ∀ k, (psIdem R k).j2.1 = 0 from fun _ ↦ rfl,
          show ∀ k, (psIdem R k).u12.1 = 0 from fun _ ↦ rfl,
          show ∀ k, (psIdem R k).u21.1 = 0 from fun _ ↦ rfl];
         try exact aaPathBasis_idem R pq.1.1 pq.2.1))

end FiniteDirected

/-! ## Section 5: Structural DG algebra maps -/

section Maps

variable (R : Type) [CommRing R]

lemma mapD_mem_aaSubFF (z : ((p1DiagFD R).tensorFD (p1DiagFD R)).toDGA.A) :
    (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom R) (p1ForgetHom R)).toAlgebraHom z ∈
      aaSub R false false := by
  let eOf := GradedTensorProduct.of R (p1DiagFD R).toDGA.grading (p1DiagFD R).toDGA.grading
  obtain ⟨t, rfl⟩ := eOf.surjective z
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add, map_add]; exact add_mem hs ht
  | tmul x y =>
    rw [mem_aaSub_iff]
    change aaProj R false false
      ((DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom R) (p1ForgetHom R)).toAlgebraHom
        (x ᵍ⊗ₜ[R] y : (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) = _
    rw [DifferentialGradedAlgebra.tensorHomPair_tmul, aaProj_tmul]
    exact congrArg₂ (fun a b ↦ (a ᵍ⊗ₜ[R] b :
        (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading))
      (pinProj_false_p1ForgetHom R x) (pinProj_false_p1ForgetHom R y)

lemma map1_zero_right (z : ((p1PinFD R).tensorFD (p1DiagFD R)).toDGA.A) (a : Bool) :
    aaProj R a true ((DifferentialGradedAlgebra.tensorHomPair
      (p1PinFD R).toDGA.idHom (p1ForgetHom R)).toAlgebraHom z) = 0 := by
  let eOf := GradedTensorProduct.of R (p1PinFD R).toDGA.grading (p1DiagFD R).toDGA.grading
  obtain ⟨t, rfl⟩ := eOf.surjective z
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht, add_zero]
  | tmul x y =>
    change aaProj R a true ((DifferentialGradedAlgebra.tensorHomPair _ _).toAlgebraHom
      (x ᵍ⊗ₜ[R] y : (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) = 0
    rw [DifferentialGradedAlgebra.tensorHomPair_tmul, aaProj_tmul]
    change (pinProj R a x ᵍ⊗ₜ[R] pinProj R true ((p1ForgetHom R).toAlgebraHom y) :
      (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) = 0
    rw [pinProj_true_p1ForgetHom]; simp [GradedTensorProduct.tmul]

lemma map2_zero_left (z : ((p1DiagFD R).tensorFD (p1PinFD R)).toDGA.A) (b : Bool) :
    aaProj R true b ((DifferentialGradedAlgebra.tensorHomPair
      (p1ForgetHom R) (p1PinFD R).toDGA.idHom).toAlgebraHom z) = 0 := by
  let eOf := GradedTensorProduct.of R (p1DiagFD R).toDGA.grading (p1PinFD R).toDGA.grading
  obtain ⟨t, rfl⟩ := eOf.surjective z
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht, add_zero]
  | tmul x y =>
    change aaProj R true b ((DifferentialGradedAlgebra.tensorHomPair _ _).toAlgebraHom
      (x ᵍ⊗ₜ[R] y : (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading)) = 0
    rw [DifferentialGradedAlgebra.tensorHomPair_tmul, aaProj_tmul]
    change (pinProj R true ((p1ForgetHom R).toAlgebraHom x) ᵍ⊗ₜ[R] pinProj R b y :
      (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) = 0
    rw [pinProj_true_p1ForgetHom]; simp [GradedTensorProduct.tmul]

/-- Canonical DG algebra inclusion `D = A₀ ⊗ A₀ → C`. -/
def psInclDAux : ((p1DiagFD R).toDGA.tensorProduct (p1DiagFD R).toDGA).Hom (PSAlg.toDGA R) :=
  let φ := DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom R) (p1ForgetHom R)
  { toAlgebraHom :=
      { toFun := fun z ↦ ⟨⟨φ.toAlgebraHom z, mapD_mem_aaSubFF R z⟩, 0, 0, 0, 0⟩
        map_one' := PSAlg.ext_val (map_one _) rfl rfl rfl rfl
        map_mul' := fun x y ↦ PSAlg.ext_val (map_mul _ _ _) (by simp) (by simp) (by simp) (by simp)
        map_zero' := PSAlg.ext_val (map_zero _) rfl rfl rfl rfl
        map_add' := fun x y ↦ PSAlg.ext_val (map_add _ _ _) (by simp) (by simp) (by simp) (by simp)
        commutes' := fun r ↦ PSAlg.ext_val
          (by change φ.toAlgebraHom (algebraMap R _ r) = r • 1
              rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one])
          (by simp [Algebra.algebraMap_eq_smul_one]) (by simp [Algebra.algebraMap_eq_smul_one])
          (by simp [Algebra.algebraMap_eq_smul_one]) (by simp [Algebra.algebraMap_eq_smul_one]) }
    map_grading := fun n z hz ↦
      ⟨φ.map_grading n z hz, zero_mem _, zero_mem _, zero_mem _, zero_mem _⟩
    map_d := fun z ↦ by
      apply PSAlg.ext_val
      · change φ.toAlgebraHom (((p1DiagFD R).toDGA.tensorProduct (p1DiagFD R).toDGA).d z) =
          aaProj R false false ((p1AA R).d (φ.toAlgebraHom z) + (p1AA R).d 0 + (p1AA R).d 0)
        rw [map_zero, add_zero, add_zero, ← φ.map_d]
        exact (aaProj_eq_self_of_mem R (mapD_mem_aaSubFF R _)).symm
      · simp [PSAlg.diff, PSAlg.aaSubMk_val]
      · simp [PSAlg.diff, PSAlg.aaSubMk_val]
      · simp [PSAlg.diff, PSAlg.aaSubMk_val]
      · simp [PSAlg.diff, PSAlg.aaSubMk_val] }

/-- Canonical DG algebra inclusion `D = A₀ ⊗ A₀ → C`. -/
abbrev psInclD : ((p1DiagFD R).tensorFD (p1DiagFD R)).toDGA.Hom (puncturedSquareFD R).toDGA :=
  psInclDAux R

/-- Auxiliary `A ⊗ A₀ → PSAlg.toDGA R`. -/
def psIncl1Aux : ((p1PinFD R).toDGA.tensorProduct (p1DiagFD R).toDGA).Hom (PSAlg.toDGA R) :=
  let φ := DifferentialGradedAlgebra.tensorHomPair (p1PinFD R).toDGA.idHom (p1ForgetHom R)
  have hsum (z : ((p1PinFD R).toDGA.tensorProduct (p1DiagFD R).toDGA).A) :
      aaProj R false false (φ.toAlgebraHom z) + aaProj R true false (φ.toAlgebraHom z) =
        φ.toAlgebraHom z := by
    have h := aaProj_sum R (φ.toAlgebraHom z)
    rw [map1_zero_right R z false, map1_zero_right R z true] at h
    simpa using h
  { toAlgebraHom :=
      { toFun := fun z ↦
          ⟨⟨aaProj R false false (φ.toAlgebraHom z), ⟨_, rfl⟩⟩,
           ⟨aaProj R true false (φ.toAlgebraHom z), ⟨_, rfl⟩⟩, 0, 0, 0⟩
        map_one' := PSAlg.ext_val
          (by dsimp only; rw [map_one, aaProj_eq_self_of_mem R (aaProj_one_mem R)]; rfl)
          (by dsimp only; rw [map_one, aaProj_eq_zero_of_ne R (by decide) (aaProj_one_mem R)]; rfl)
          rfl rfl rfl
        map_mul' := fun x y ↦ by
          have hmul : φ.toAlgebraHom (x * y) =
              aaProj R false false (φ.toAlgebraHom x) * aaProj R false false (φ.toAlgebraHom y) +
              (aaProj R false false (φ.toAlgebraHom x) * aaProj R true false (φ.toAlgebraHom y) +
               aaProj R true false (φ.toAlgebraHom x) * aaProj R false false (φ.toAlgebraHom y)) := by
            conv_lhs => rw [map_mul, ← hsum x, ← hsum y]
            rw [add_mul, mul_add, mul_add,
              aaSub_mul_eq_zero R (Or.inl ⟨rfl, rfl⟩) ⟨_, rfl⟩ ⟨_, rfl⟩, add_zero, add_assoc]
          have hff : aaProj R false false (φ.toAlgebraHom x) *
              aaProj R false false (φ.toAlgebraHom y) ∈ aaSub R false false := by
            have h := aaSub_mul_mem R
              (⟨_, rfl⟩ : aaProj R false false (φ.toAlgebraHom x) ∈ aaSub R false false)
              (⟨_, rfl⟩ : aaProj R false false (φ.toAlgebraHom y) ∈ aaSub R false false)
              (by simp) (by simp)
            exact h
          have htf1 : aaProj R false false (φ.toAlgebraHom x) *
              aaProj R true false (φ.toAlgebraHom y) ∈ aaSub R true false := by
            have h := aaSub_mul_mem R
              (⟨_, rfl⟩ : aaProj R false false (φ.toAlgebraHom x) ∈ aaSub R false false)
              (⟨_, rfl⟩ : aaProj R true false (φ.toAlgebraHom y) ∈ aaSub R true false)
              (by simp) (by simp)
            exact h
          have htf2 : aaProj R true false (φ.toAlgebraHom x) *
              aaProj R false false (φ.toAlgebraHom y) ∈ aaSub R true false := by
            have h := aaSub_mul_mem R
              (⟨_, rfl⟩ : aaProj R true false (φ.toAlgebraHom x) ∈ aaSub R true false)
              (⟨_, rfl⟩ : aaProj R false false (φ.toAlgebraHom y) ∈ aaSub R false false)
              (by simp) (by simp)
            exact h
          apply PSAlg.ext_val
          · change aaProj R false false (φ.toAlgebraHom (x * y)) = _
            rw [hmul, map_add, map_add, aaProj_eq_self_of_mem R hff,
              aaProj_eq_zero_of_ne R (by decide) htf1, aaProj_eq_zero_of_ne R (by decide) htf2]
            simp
          · change aaProj R true false (φ.toAlgebraHom (x * y)) = _
            rw [hmul, map_add, map_add, aaProj_eq_zero_of_ne R (by decide) hff,
              aaProj_eq_self_of_mem R htf1, aaProj_eq_self_of_mem R htf2, zero_add]
            rfl
          · simp
          · simp
          · simp
        map_zero' := PSAlg.ext_val (by simp) (by simp) rfl rfl rfl
        map_add' := fun x y ↦ PSAlg.ext_val (by simp) (by simp) (by simp) (by simp) (by simp)
        commutes' := fun r ↦ PSAlg.ext_val
          (by change aaProj R false false (φ.toAlgebraHom (algebraMap R _ r)) = r • 1
              rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
                aaProj_eq_self_of_mem R (aaProj_one_mem R)])
          (by change aaProj R true false (φ.toAlgebraHom (algebraMap R _ r)) = 0
              rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
                aaProj_eq_zero_of_ne R (by decide) (aaProj_one_mem R), smul_zero])
          (by simp [Algebra.algebraMap_eq_smul_one]) (by simp [Algebra.algebraMap_eq_smul_one])
          (by simp [Algebra.algebraMap_eq_smul_one]) }
    map_grading := fun n z hz ↦
      ⟨aaProj_mem_grading R _ _ n _ (φ.map_grading n z hz),
       aaProj_mem_grading R _ _ n _ (φ.map_grading n z hz),
       zero_mem _, zero_mem _, zero_mem _⟩
    map_d := fun z ↦ by
      apply PSAlg.ext_val
      · change aaProj R false false (φ.toAlgebraHom
            (((p1PinFD R).toDGA.tensorProduct (p1DiagFD R).toDGA).d z)) =
          aaProj R false false ((p1AA R).d (aaProj R false false (φ.toAlgebraHom z)) +
            (p1AA R).d (aaProj R true false (φ.toAlgebraHom z)) + (p1AA R).d 0)
        rw [φ.map_d, map_zero, add_zero, ← map_add, hsum]
      · change aaProj R true false (φ.toAlgebraHom
            (((p1PinFD R).toDGA.tensorProduct (p1DiagFD R).toDGA).d z)) =
          aaProj R true false ((p1AA R).d (aaProj R true false (φ.toAlgebraHom z)) +
            (p1AA R).d 0 + (p1AA R).d 0)
        rw [φ.map_d, map_zero, add_zero, add_zero]
        conv_lhs => rw [← hsum z]
        rw [map_add, map_add, aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) ⟨_, rfl⟩, zero_add]
      · simp [PSAlg.diff, PSAlg.aaSubMk_val]
      · simp [PSAlg.diff, PSAlg.aaSubMk_val]
      · simp [PSAlg.diff, PSAlg.aaSubMk_val] }

/-- Canonical DG algebra inclusion `A ⊗ A₀ → C`. -/
abbrev psIncl1 : ((p1PinFD R).tensorFD (p1DiagFD R)).toDGA.Hom (puncturedSquareFD R).toDGA :=
  psIncl1Aux R

/-- Auxiliary `A₀ ⊗ A → PSAlg.toDGA R`. -/
def psIncl2Aux : ((p1DiagFD R).toDGA.tensorProduct (p1PinFD R).toDGA).Hom (PSAlg.toDGA R) :=
  let φ := DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom R) (p1PinFD R).toDGA.idHom
  have hsum (z : ((p1DiagFD R).toDGA.tensorProduct (p1PinFD R).toDGA).A) :
      aaProj R false false (φ.toAlgebraHom z) + aaProj R false true (φ.toAlgebraHom z) =
        φ.toAlgebraHom z := by
    have h := aaProj_sum R (φ.toAlgebraHom z)
    rw [map2_zero_left R z false, map2_zero_left R z true] at h
    simpa using h
  { toAlgebraHom :=
      { toFun := fun z ↦
          ⟨⟨aaProj R false false (φ.toAlgebraHom z), ⟨_, rfl⟩⟩, 0,
           ⟨aaProj R false true (φ.toAlgebraHom z), ⟨_, rfl⟩⟩, 0, 0⟩
        map_one' := PSAlg.ext_val
          (by dsimp only; rw [map_one, aaProj_eq_self_of_mem R (aaProj_one_mem R)]; rfl)
          rfl
          (by dsimp only; rw [map_one, aaProj_eq_zero_of_ne R (by decide) (aaProj_one_mem R)]; rfl)
          rfl rfl
        map_mul' := fun x y ↦ by
          have hmul : φ.toAlgebraHom (x * y) =
              aaProj R false false (φ.toAlgebraHom x) * aaProj R false false (φ.toAlgebraHom y) +
              (aaProj R false false (φ.toAlgebraHom x) * aaProj R false true (φ.toAlgebraHom y) +
               aaProj R false true (φ.toAlgebraHom x) * aaProj R false false (φ.toAlgebraHom y)) := by
            conv_lhs => rw [map_mul, ← hsum x, ← hsum y]
            rw [add_mul, mul_add, mul_add,
              aaSub_mul_eq_zero R (Or.inr ⟨rfl, rfl⟩) ⟨_, rfl⟩ ⟨_, rfl⟩, add_zero, add_assoc]
          have hff : aaProj R false false (φ.toAlgebraHom x) *
              aaProj R false false (φ.toAlgebraHom y) ∈ aaSub R false false := by
            have h := aaSub_mul_mem R
              (⟨_, rfl⟩ : aaProj R false false (φ.toAlgebraHom x) ∈ aaSub R false false)
              (⟨_, rfl⟩ : aaProj R false false (φ.toAlgebraHom y) ∈ aaSub R false false)
              (by simp) (by simp)
            exact h
          have hft1 : aaProj R false false (φ.toAlgebraHom x) *
              aaProj R false true (φ.toAlgebraHom y) ∈ aaSub R false true := by
            have h := aaSub_mul_mem R
              (⟨_, rfl⟩ : aaProj R false false (φ.toAlgebraHom x) ∈ aaSub R false false)
              (⟨_, rfl⟩ : aaProj R false true (φ.toAlgebraHom y) ∈ aaSub R false true)
              (by simp) (by simp)
            exact h
          have hft2 : aaProj R false true (φ.toAlgebraHom x) *
              aaProj R false false (φ.toAlgebraHom y) ∈ aaSub R false true := by
            have h := aaSub_mul_mem R
              (⟨_, rfl⟩ : aaProj R false true (φ.toAlgebraHom x) ∈ aaSub R false true)
              (⟨_, rfl⟩ : aaProj R false false (φ.toAlgebraHom y) ∈ aaSub R false false)
              (by simp) (by simp)
            exact h
          apply PSAlg.ext_val
          · change aaProj R false false (φ.toAlgebraHom (x * y)) = _
            rw [hmul, map_add, map_add, aaProj_eq_self_of_mem R hff,
              aaProj_eq_zero_of_ne R (by decide) hft1, aaProj_eq_zero_of_ne R (by decide) hft2]
            simp
          · simp
          · change aaProj R false true (φ.toAlgebraHom (x * y)) = _
            rw [hmul, map_add, map_add, aaProj_eq_zero_of_ne R (by decide) hff,
              aaProj_eq_self_of_mem R hft1, aaProj_eq_self_of_mem R hft2, zero_add]
            rfl
          · simp
          · simp
        map_zero' := PSAlg.ext_val (by simp) rfl (by simp) rfl rfl
        map_add' := fun x y ↦ PSAlg.ext_val (by simp) (by simp) (by simp) (by simp) (by simp)
        commutes' := fun r ↦ PSAlg.ext_val
          (by change aaProj R false false (φ.toAlgebraHom (algebraMap R _ r)) = r • 1
              rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
                aaProj_eq_self_of_mem R (aaProj_one_mem R)])
          (by simp [Algebra.algebraMap_eq_smul_one])
          (by change aaProj R false true (φ.toAlgebraHom (algebraMap R _ r)) = 0
              rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
                aaProj_eq_zero_of_ne R (by decide) (aaProj_one_mem R), smul_zero])
          (by simp [Algebra.algebraMap_eq_smul_one]) (by simp [Algebra.algebraMap_eq_smul_one]) }
    map_grading := fun n z hz ↦
      ⟨aaProj_mem_grading R _ _ n _ (φ.map_grading n z hz),
       zero_mem _,
       aaProj_mem_grading R _ _ n _ (φ.map_grading n z hz),
       zero_mem _, zero_mem _⟩
    map_d := fun z ↦ by
      apply PSAlg.ext_val
      · change aaProj R false false (φ.toAlgebraHom
            (((p1DiagFD R).toDGA.tensorProduct (p1PinFD R).toDGA).d z)) =
          aaProj R false false ((p1AA R).d (aaProj R false false (φ.toAlgebraHom z)) +
            (p1AA R).d 0 + (p1AA R).d (aaProj R false true (φ.toAlgebraHom z)))
        rw [φ.map_d, map_zero, add_zero, ← map_add, hsum]
      · simp [PSAlg.diff, PSAlg.aaSubMk_val]
      · change aaProj R false true (φ.toAlgebraHom
            (((p1DiagFD R).toDGA.tensorProduct (p1PinFD R).toDGA).d z)) =
          aaProj R false true ((p1AA R).d (aaProj R false true (φ.toAlgebraHom z)) +
            (p1AA R).d 0 + (p1AA R).d 0)
        rw [φ.map_d, map_zero, add_zero, add_zero]
        conv_lhs => rw [← hsum z]
        rw [map_add, map_add, aaProj_d_eq_zero R (Or.inr (Or.inl ⟨rfl, rfl⟩)) ⟨_, rfl⟩, zero_add]
      · simp [PSAlg.diff, PSAlg.aaSubMk_val]
      · simp [PSAlg.diff, PSAlg.aaSubMk_val] }

/-- Canonical DG algebra inclusion `A₀ ⊗ A → C`. -/
abbrev psIncl2 : ((p1DiagFD R).tensorFD (p1PinFD R)).toDGA.Hom (puncturedSquareFD R).toDGA :=
  psIncl2Aux R

/-- Auxiliary projection `PSAlg.toDGA R → A ⊗ A`. -/
def psProjAAAux : (PSAlg.toDGA R).Hom (p1AA R) where
  toAlgebraHom :=
    { toFun := fun x ↦ x.d0.1 + x.j1.1 + x.j2.1 + x.u12.1 + x.u21.1
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [PSAlg.mul_d0_val, PSAlg.mul_j1_val, PSAlg.mul_j2_val,
          PSAlg.mul_u12_val, PSAlg.mul_u21_val, add_mul, mul_add,
          aaSub_mul_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.j1.2 y.j1.2,
          aaSub_mul_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.j1.2 y.u12.2,
          aaSub_mul_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.j1.2 y.u21.2,
          aaSub_mul_eq_zero R (Or.inr ⟨rfl, rfl⟩) x.j2.2 y.j2.2,
          aaSub_mul_eq_zero R (Or.inr ⟨rfl, rfl⟩) x.j2.2 y.u12.2,
          aaSub_mul_eq_zero R (Or.inr ⟨rfl, rfl⟩) x.j2.2 y.u21.2,
          aaSub_mul_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.u12.2 y.j1.2,
          aaSub_mul_eq_zero R (Or.inr ⟨rfl, rfl⟩) x.u12.2 y.j2.2,
          aaSub_mul_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.u12.2 y.u12.2,
          aaSub_mul_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.u12.2 y.u21.2,
          aaSub_mul_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.u21.2 y.j1.2,
          aaSub_mul_eq_zero R (Or.inr ⟨rfl, rfl⟩) x.u21.2 y.j2.2,
          aaSub_mul_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.u21.2 y.u12.2,
          aaSub_mul_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.u21.2 y.u21.2]
        abel
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [PSAlg.add_d0, PSAlg.add_j1, PSAlg.add_j2,
        PSAlg.add_u12, PSAlg.add_u21, Submodule.coe_add]; abel
      commutes' := fun r ↦ by
        change (r • 1 + 0 + 0 + 0 + 0 : (p1AA R).A) = algebraMap R (p1AA R).A r
        rw [add_zero, add_zero, add_zero, add_zero, Algebra.algebraMap_eq_smul_one] }
  map_grading := fun _ _ hx ↦
    add_mem (add_mem (add_mem (add_mem hx.1 hx.2.1) hx.2.2.1) hx.2.2.2.1) hx.2.2.2.2
  map_d := fun x ↦ by
    let d := (p1AA R).d
    have h0 : aaProj R false false (d x.d0.1) = d x.d0.1 := by
      have h := aaProj_sum R (d x.d0.1)
      rw [aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.d0.2,
        aaProj_d_eq_zero R (Or.inr (Or.inl ⟨rfl, rfl⟩)) x.d0.2,
        aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.d0.2] at h
      simpa using h
    have h1 : aaProj R false false (d x.j1.1) + aaProj R true false (d x.j1.1) = d x.j1.1 := by
      have h := aaProj_sum R (d x.j1.1)
      rw [aaProj_d_eq_zero R (Or.inr (Or.inl ⟨rfl, rfl⟩)) x.j1.2,
        aaProj_d_eq_zero R (Or.inr (Or.inl ⟨rfl, rfl⟩)) x.j1.2] at h
      simpa using h
    have h2 : aaProj R false false (d x.j2.1) + aaProj R false true (d x.j2.1) = d x.j2.1 := by
      have h := aaProj_sum R (d x.j2.1)
      rw [aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.j2.2,
        aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.j2.2] at h
      simpa using h
    have h12 : aaProj R true false (d x.u12.1) + aaProj R false true (d x.u12.1) +
        aaProj R true true (d x.u12.1) = d x.u12.1 := by
      have h := aaProj_sum R (d x.u12.1)
      rw [aaProj_d_eq_zero R (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) x.u12.2] at h
      simpa using h
    have h21 : aaProj R true false (d x.u21.1) + aaProj R false true (d x.u21.1) +
        aaProj R true true (d x.u21.1) = d x.u21.1 := by
      have h := aaProj_sum R (d x.u21.1)
      rw [aaProj_d_eq_zero R (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) x.u21.2] at h
      simpa using h
    change aaProj R false false (d x.d0.1 + d x.j1.1 + d x.j2.1) +
      aaProj R true false (d x.j1.1 + d x.u12.1 + d x.u21.1) +
      aaProj R false true (d x.j2.1 + d x.u12.1 + d x.u21.1) +
      aaProj R true true (d x.u12.1) +
      aaProj R true true (d x.u21.1) =
      d (x.d0.1 + x.j1.1 + x.j2.1 + x.u12.1 + x.u21.1)
    simp only [map_add]
    conv_rhs => rw [← h0, ← h1, ← h2, ← h12, ← h21]
    abel

/-- Canonical projection DG algebra homomorphism `C → A ⊗ A` (summing all five components). -/
abbrev psProjAA : (puncturedSquareFD R).toDGA.Hom ((p1PinFD R).tensorFD (p1PinFD R)).toDGA :=
  psProjAAAux R

/-- The pushout square commutes: `psIncl1 ∘ (ι ⊗ id) = psInclD`. -/
lemma psIncl1_comp_inclD :
    (psIncl1 R).comp (DifferentialGradedAlgebra.tensorHomPair
      (p1ForgetHom R) (p1DiagFD R).toDGA.idHom) = psInclD R := by
  apply dgaHom_ext
  intro z
  have hcomp :
      (DifferentialGradedAlgebra.tensorHomPair (p1PinFD R).toDGA.idHom (p1ForgetHom R)).toAlgebraHom
        ((DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom R) (p1DiagFD R).toDGA.idHom).toAlgebraHom z) =
      (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom R) (p1ForgetHom R)).toAlgebraHom z := by
    let eOf := GradedTensorProduct.of R (p1DiagFD R).toDGA.grading (p1DiagFD R).toDGA.grading
    obtain ⟨t, rfl⟩ := eOf.surjective z
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y =>
      change (DifferentialGradedAlgebra.tensorHomPair _ _).toAlgebraHom
        ((DifferentialGradedAlgebra.tensorHomPair _ _).toAlgebraHom
          (x ᵍ⊗ₜ[R] y : (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) =
        (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom R) (p1ForgetHom R)).toAlgebraHom
          (x ᵍ⊗ₜ[R] y : (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)
      simp [DifferentialGradedAlgebra.tensorHomPair_tmul]
  dsimp only [psIncl1, psInclD]
  apply PSAlg.ext_val
  · exact (congrArg (aaProj R false false) hcomp).trans
      (aaProj_eq_self_of_mem R (mapD_mem_aaSubFF R z))
  · exact (congrArg (aaProj R true false) hcomp).trans
      (aaProj_eq_zero_of_ne R (by decide) (mapD_mem_aaSubFF R z))
  · rfl
  · rfl
  · rfl

/-- The pushout square commutes: `psIncl2 ∘ (id ⊗ ι) = psInclD`. -/
lemma psIncl2_comp_inclD :
    (psIncl2 R).comp (DifferentialGradedAlgebra.tensorHomPair
      (p1DiagFD R).toDGA.idHom (p1ForgetHom R)) = psInclD R := by
  apply dgaHom_ext
  intro z
  have hcomp :
      (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom R) (p1PinFD R).toDGA.idHom).toAlgebraHom
        ((DifferentialGradedAlgebra.tensorHomPair (p1DiagFD R).toDGA.idHom (p1ForgetHom R)).toAlgebraHom z) =
      (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom R) (p1ForgetHom R)).toAlgebraHom z := by
    let eOf := GradedTensorProduct.of R (p1DiagFD R).toDGA.grading (p1DiagFD R).toDGA.grading
    obtain ⟨t, rfl⟩ := eOf.surjective z
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y =>
      change (DifferentialGradedAlgebra.tensorHomPair _ _).toAlgebraHom
        ((DifferentialGradedAlgebra.tensorHomPair _ _).toAlgebraHom
          (x ᵍ⊗ₜ[R] y : (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) =
        (DifferentialGradedAlgebra.tensorHomPair (p1ForgetHom R) (p1ForgetHom R)).toAlgebraHom
          (x ᵍ⊗ₜ[R] y : (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)
      simp [DifferentialGradedAlgebra.tensorHomPair_tmul]
  dsimp only [psIncl2, psInclD]
  apply PSAlg.ext_val
  · exact (congrArg (aaProj R false false) hcomp).trans
      (aaProj_eq_self_of_mem R (mapD_mem_aaSubFF R z))
  · rfl
  · exact (congrArg (aaProj R false true) hcomp).trans
      (aaProj_eq_zero_of_ne R (by decide) (mapD_mem_aaSubFF R z))
  · rfl
  · rfl

end Maps

/-! ## Section 6: The pin elements `η₁`, `η₂` and the degree-`-2` cycle `ω = η₂ η₁ + η₁ η₂` -/

section Omega

variable (R : Type) [CommRing R]

/-- The pin arrow `η : 5 ⟶ 4` in `P1V true`. -/
def p1EtaArrow : P1V.of true 5 ⟶ P1V.of true 4 :=
  ⟨.eta, Or.inl rfl, rfl, rfl⟩

/-- The pin element `η` in `(p1PinFD R).toDGA.A`. -/
def p1Eta : (p1PinFD R).toDGA.A :=
  ofArrow (k := R) (Q := P1V true) p1EtaArrow

lemma p1Eta_mem_grading : p1Eta R ∈ (p1PinFD R).toDGA.grading (-1) :=
  ofArrow_mem_gradeBy (k := R) (p1DiagDeg (withPin := true)) p1EtaArrow

lemma p1Eta_pinProj (b : Bool) :
    pinProj R b (p1Eta R) = if b = true then p1Eta R else 0 := by
  change pathPinProj R b (ofArrow (k := R) (Q := P1V true) p1EtaArrow) =
    if b = true then ofArrow (k := R) (Q := P1V true) p1EtaArrow else 0
  rw [ofArrow_eq_ofPath, pathPinProj_ofPath]
  change (if (false || true) = b then _ else 0) = _
  cases b <;> rfl

lemma p1Eta_idem_left :
    (p1PinFD R).idem ((4 : Fin 8) : Fin (p1PinFD R).numVertices) * p1Eta R = p1Eta R :=
  vertexIdempotent_mul_ofArrow_self p1EtaArrow

lemma p1Eta_idem_right :
    p1Eta R * (p1PinFD R).idem ((5 : Fin 8) : Fin (p1PinFD R).numVertices) = p1Eta R :=
  ofArrow_mul_vertexIdempotent_self p1EtaArrow

lemma p1Eta_d :
    (p1PinFD R).toDGA.d (p1Eta R) = (p1ForgetHom R).toAlgebraHom (ag R - at_ R) := by
  have hd := liftDerivation_ofArrow R (p1DiagDeg (withPin := true)) (p1DiagBoundary R)
    (p1DiagBoundary_right R) p1EtaArrow
  change liftDerivation R (p1DiagDeg (withPin := true)) (p1DiagBoundary R)
      (ofArrow (k := R) p1EtaArrow) = _
  rw [hd]
  change ag (withPin := true) R - at_ (withPin := true) R =
    p1ForgetAlgHom R (ag (withPin := false) R - at_ (withPin := false) R)
  rw [map_sub, ag, ag, at_, at_, p1ForgetAlgHom_pA, p1ForgetAlgHom_pA]

/-- Auxiliary `η₁` in `PSAlg R`. -/
def psEta1Aux : PSAlg R :=
  ⟨0, ⟨(p1Eta R ᵍ⊗ₜ[R] (1 : (p1PinFD R).toDGA.A) :
      (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading), by
    rw [mem_aaSub_iff, aaProj_tmul, p1Eta_pinProj, pinProj_one]; rfl⟩, 0, 0, 0⟩

/-- Auxiliary `η₂` in `PSAlg R`. -/
def psEta2Aux : PSAlg R :=
  ⟨0, 0, ⟨((1 : (p1PinFD R).toDGA.A) ᵍ⊗ₜ[R] p1Eta R :
      (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading), by
    rw [mem_aaSub_iff, aaProj_tmul, pinProj_one, p1Eta_pinProj]; rfl⟩, 0, 0⟩

/-- The image `η₁ = η ⊗ 1` of the pin in the first factor of `C`. -/
abbrev psEta1 : (puncturedSquareFD R).toDGA.A := psEta1Aux R

/-- The image `η₂ = 1 ⊗ η` of the pin in the second factor of `C`. -/
abbrev psEta2 : (puncturedSquareFD R).toDGA.A := psEta2Aux R

/-- The distinguished degree-`-2` cycle `ω = η₂ η₁ + η₁ η₂` in `C` (Construction 4.1, eq. `w`). -/
def psOmega : (puncturedSquareFD R).toDGA.A :=
  psEta2 R * psEta1 R + psEta1 R * psEta2 R

lemma psIncl1_eta :
    (psIncl1 R).toAlgebraHom (p1Eta R ᵍ⊗ₜ[R] (1 : (p1DiagFD R).toDGA.A) :
      (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading) = psEta1 R := by
  dsimp only [psIncl1, psEta1]
  apply PSAlg.ext_val
  · change aaProj R false false ((DifferentialGradedAlgebra.tensorHomPair
      (p1PinFD R).toDGA.idHom (p1ForgetHom R)).toAlgebraHom
        (p1Eta R ᵍ⊗ₜ[R] (1 : (p1DiagFD R).toDGA.A) :
          (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) = 0
    rw [DifferentialGradedAlgebra.tensorHomPair_tmul, aaProj_tmul]
    change (pinProj R false (p1Eta R) ᵍ⊗ₜ[R] _ :
      (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) = 0
    rw [p1Eta_pinProj]; simp [GradedTensorProduct.tmul]
  · change aaProj R true false ((DifferentialGradedAlgebra.tensorHomPair
      (p1PinFD R).toDGA.idHom (p1ForgetHom R)).toAlgebraHom
        (p1Eta R ᵍ⊗ₜ[R] (1 : (p1DiagFD R).toDGA.A) :
          (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) = _
    rw [DifferentialGradedAlgebra.tensorHomPair_tmul, map_one, aaProj_tmul]
    change (pinProj R true (p1Eta R) ᵍ⊗ₜ[R] pinProj R false 1 :
      (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) = _
    rw [p1Eta_pinProj, pinProj_one]; rfl
  · rfl
  · rfl
  · rfl

lemma psIncl2_eta :
    (psIncl2 R).toAlgebraHom ((1 : (p1DiagFD R).toDGA.A) ᵍ⊗ₜ[R] p1Eta R :
      (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) = psEta2 R := by
  dsimp only [psIncl2, psEta2]
  apply PSAlg.ext_val
  · change aaProj R false false ((DifferentialGradedAlgebra.tensorHomPair
      (p1ForgetHom R) (p1PinFD R).toDGA.idHom).toAlgebraHom
        ((1 : (p1DiagFD R).toDGA.A) ᵍ⊗ₜ[R] p1Eta R :
          (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading)) = 0
    rw [DifferentialGradedAlgebra.tensorHomPair_tmul, aaProj_tmul]
    change (_ ᵍ⊗ₜ[R] pinProj R false (p1Eta R) :
      (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) = 0
    rw [p1Eta_pinProj]; simp [GradedTensorProduct.tmul]
  · rfl
  · change aaProj R false true ((DifferentialGradedAlgebra.tensorHomPair
      (p1ForgetHom R) (p1PinFD R).toDGA.idHom).toAlgebraHom
        ((1 : (p1DiagFD R).toDGA.A) ᵍ⊗ₜ[R] p1Eta R :
          (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading)) = _
    rw [DifferentialGradedAlgebra.tensorHomPair_tmul, map_one, aaProj_tmul]
    change (pinProj R false 1 ᵍ⊗ₜ[R] pinProj R true (p1Eta R) :
      (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) = _
    rw [pinProj_one, p1Eta_pinProj]; rfl
  · rfl
  · rfl

lemma psEta1_mem_grading : psEta1 R ∈ (puncturedSquareFD R).toDGA.grading (-1) := by
  refine ⟨zero_mem _, ?_, zero_mem _, zero_mem _, zero_mem _⟩
  exact DifferentialGradedAlgebra.tmul_mem_grading
    (p1PinFD R).toDGA (p1PinFD R).toDGA (-1) 0 (p1Eta R) 1
    (p1Eta_mem_grading R) SetLike.GradedOne.one_mem

lemma psEta2_mem_grading : psEta2 R ∈ (puncturedSquareFD R).toDGA.grading (-1) := by
  refine ⟨zero_mem _, zero_mem _, ?_, zero_mem _, zero_mem _⟩
  have h := DifferentialGradedAlgebra.tmul_mem_grading
    (p1PinFD R).toDGA (p1PinFD R).toDGA 0 (-1) 1 (p1Eta R)
    SetLike.GradedOne.one_mem (p1Eta_mem_grading R)
  rw [zero_add] at h
  exact h

private lemma psOmega_components :
    (psOmega R).d0.1 = 0 ∧ (psOmega R).j1.1 = 0 ∧ (psOmega R).j2.1 = 0 ∧
    (psOmega R).u12.1 = (p1Eta R ᵍ⊗ₜ[R] p1Eta R :
      (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) ∧
    (psOmega R).u21.1 = -(p1Eta R ᵍ⊗ₜ[R] p1Eta R :
      (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) := by
  have h12 : (p1Eta R ᵍ⊗ₜ[R] (1 : (p1PinFD R).toDGA.A) :
      (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) *
      ((1 : (p1PinFD R).toDGA.A) ᵍ⊗ₜ[R] p1Eta R) = (p1Eta R ᵍ⊗ₜ[R] p1Eta R) := by
    rw [aa_tmul_mul_deg0 R _ _ _ _ SetLike.GradedOne.one_mem, mul_one, one_mul]
  have h21 : ((1 : (p1PinFD R).toDGA.A) ᵍ⊗ₜ[R] p1Eta R :
      (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) *
      (p1Eta R ᵍ⊗ₜ[R] (1 : (p1PinFD R).toDGA.A)) = -(p1Eta R ᵍ⊗ₜ[R] p1Eta R) := by
    have hm := GradedTensorProduct.tmul_coe_mul_coe_tmul
      (p1PinFD R).toDGA.grading (p1PinFD R).toDGA.grading
      (1 : (p1PinFD R).toDGA.A) ⟨p1Eta R, p1Eta_mem_grading R⟩
      ⟨p1Eta R, p1Eta_mem_grading R⟩ (1 : (p1PinFD R).toDGA.A)
    simpa [one_mul, mul_one] using hm
  have haux : (psOmega R : PSAlg R) = psEta2Aux R * psEta1Aux R + psEta1Aux R * psEta2Aux R := rfl
  rw [haux]
  refine ⟨by simp [psEta1Aux, psEta2Aux], by simp [psEta1Aux, psEta2Aux],
    by simp [psEta1Aux, psEta2Aux], ?_, ?_⟩
  · simpa [psEta1Aux, psEta2Aux] using h12
  · simpa [psEta1Aux, psEta2Aux] using h21

lemma psOmega_mem_grading : psOmega R ∈ (puncturedSquareFD R).toDGA.grading (-2) := by
  rw [psOmega]
  exact add_mem
    (by simpa using SetLike.GradedMul.mul_mem (psEta2_mem_grading R) (psEta1_mem_grading R))
    (by simpa using SetLike.GradedMul.mul_mem (psEta1_mem_grading R) (psEta2_mem_grading R))

lemma psProjAA_psOmega : (psProjAA R).toAlgebraHom (psOmega R) = 0 := by
  obtain ⟨h0, h1, h2, h12, h21⟩ := psOmega_components R
  change (psOmega R).d0.1 + (psOmega R).j1.1 + (psOmega R).j2.1 +
    (psOmega R).u12.1 + (psOmega R).u21.1 = 0
  rw [h0, h1, h2, h12, h21]
  simp

lemma psOmega_d : (puncturedSquareFD R).toDGA.d (psOmega R) = 0 := by
  obtain ⟨h0, h1, h2, h12, h21⟩ := psOmega_components R
  have hd12 : aaProj R true true ((p1AA R).d (p1Eta R ᵍ⊗ₜ[R] p1Eta R :
      (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading)) = 0 := by
    have hd := DifferentialGradedAlgebra.tensorProductDifferential_tmul_aux
      (p1PinFD R).toDGA (p1PinFD R).toDGA (-1) ⟨p1Eta R, p1Eta_mem_grading R⟩ (p1Eta R)
    change aaProj R true true (DifferentialGradedAlgebra.tensorProductDifferential _ _
      ((⟨p1Eta R, p1Eta_mem_grading R⟩ : (p1PinFD R).toDGA.grading (-1)).1 ᵍ⊗ₜ[R] p1Eta R)) = 0
    rw [hd, map_add, map_zsmul, aaProj_tmul, aaProj_tmul, p1Eta_d]
    have hgt : pinProj R true ((p1ForgetHom R).toAlgebraHom (ag R - at_ R)) = 0 :=
      pinProj_true_p1ForgetHom R _
    rw [hgt]
    simp [GradedTensorProduct.tmul]
  apply PSAlg.ext_val
  · change aaProj R false false ((p1AA R).d (psOmega R).d0.1 +
      (p1AA R).d (psOmega R).j1.1 + (p1AA R).d (psOmega R).j2.1) = 0
    rw [h0, h1, h2]; simp
  · change aaProj R true false ((p1AA R).d (psOmega R).j1.1 +
      (p1AA R).d (psOmega R).u12.1 + (p1AA R).d (psOmega R).u21.1) = 0
    rw [h1, h12, h21, map_neg]; simp
  · change aaProj R false true ((p1AA R).d (psOmega R).j2.1 +
      (p1AA R).d (psOmega R).u12.1 + (p1AA R).d (psOmega R).u21.1) = 0
    rw [h2, h12, h21, map_neg]; simp
  · change aaProj R true true ((p1AA R).d (psOmega R).u12.1) = 0
    rw [h12]; exact hd12
  · change aaProj R true true ((p1AA R).d (psOmega R).u21.1) = 0
    rw [h21, map_neg, map_neg, hd12, neg_zero]

lemma psOmega_idem :
    (puncturedSquareFD R).idem (finProdFinEquiv ((4 : Fin 8), (4 : Fin 8)) : Fin 64) * psOmega R *
      (puncturedSquareFD R).idem (finProdFinEquiv ((5 : Fin 8), (5 : Fin 8)) : Fin 64) =
      psOmega R := by
  obtain ⟨h0, h1, h2, h12, h21⟩ := psOmega_components R
  let k44 : Fin 64 := finProdFinEquiv ((4 : Fin 8), (4 : Fin 8))
  let k55 : Fin 64 := finProdFinEquiv ((5 : Fin 8), (5 : Fin 8))
  let ee : (p1AA R).A := aaOf R (p1Eta R ⊗ₜ[R] p1Eta R)
  have hee : (psIdem R k44).d0.1 * ee * (psIdem R k55).d0.1 = ee := by
    refine (psIdem_mul_tmul_mul R 4 4 5 5 (p1Eta R) (p1Eta R)).trans ?_
    exact congrArg (aaOf R) (congrArg₂ (· ⊗ₜ[R] ·)
      (by rw [p1Eta_idem_left, p1Eta_idem_right]) (by rw [p1Eta_idem_left, p1Eta_idem_right]))
  have hz44 : (psIdem R k44).j1.1 = 0 ∧ (psIdem R k44).j2.1 = 0 ∧
      (psIdem R k44).u12.1 = 0 ∧ (psIdem R k44).u21.1 = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hz55 : (psIdem R k55).j1.1 = 0 ∧ (psIdem R k55).j2.1 = 0 ∧
      (psIdem R k55).u12.1 = 0 ∧ (psIdem R k55).u21.1 = 0 := ⟨rfl, rfl, rfl, rfl⟩
  let w : PSAlg R := psOmega R
  change psIdem R k44 * w * psIdem R k55 = w
  apply PSAlg.ext_val
  · have h0' : w.d0.1 = 0 := h0
    simp only [PSAlg.mul_d0_val, h0', mul_zero, zero_mul]
  · have h0' : w.d0.1 = 0 := h0
    have h1' : w.j1.1 = 0 := h1
    simp only [PSAlg.mul_j1_val, PSAlg.mul_d0_val, h0', h1', hz44.1, hz55.1,
      mul_zero, zero_mul, add_zero]
  · have h0' : w.d0.1 = 0 := h0
    have h2' : w.j2.1 = 0 := h2
    simp only [PSAlg.mul_j2_val, PSAlg.mul_d0_val, h0', h2', hz44.2.1, hz55.2.1,
      mul_zero, zero_mul, add_zero]
  · have h12' : w.u12.1 = ee := h12
    simp only [PSAlg.mul_u12_val, PSAlg.mul_j1_val, PSAlg.mul_d0_val,
      hz44.1, hz44.2.2.1, hz55.2.1, hz55.2.2.1, h12', zero_mul, mul_zero, add_zero, zero_add, hee]
  · have h21' : w.u21.1 = -ee := h21
    simp only [PSAlg.mul_u21_val, PSAlg.mul_j2_val, PSAlg.mul_d0_val,
      hz44.2.1, hz44.2.2.2, hz55.1, hz55.2.2.2, h21', mul_neg, neg_mul,
      zero_mul, mul_zero, add_zero, zero_add, hee]

end Omega

/-! ## Section 7: Support bound, graph modules `Y_n`, and bounded finite cell resolutions -/

section SupportAndModules

/-- `puncturedSquareFD R` is supported in cohomological degrees `[-42, 0]`. -/
instance puncturedSquareFD_isSupportedIn (R : Type) [CommRing R] :
    IsSupportedIn (puncturedSquareFD R).toDGA 42 where
  grading_eq_bot n hn := by
    have hAA : (p1AA R).grading n = ⊥ := by
      apply le_antisymm _ bot_le
      change DifferentialGradedAlgebra.tensorProductGrading _ _ n ≤ ⊥
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨p, q, a, b, ha, hb, hpq, rfl⟩
      by_cases hp : p < -21 ∨ 0 < p
      · have h0 : a = 0 := by
          have := (instP1PinFDSupported R).grading_eq_bot p hp
          rwa [this] at ha
        simp [h0, GradedTensorProduct.tmul]
      · have hq : q < -21 ∨ 0 < q := by omega
        have h0 : b = 0 := by
          have := (instP1PinFDSupported R).grading_eq_bot q hq
          rwa [this] at hb
        simp [h0, GradedTensorProduct.tmul]
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : (x : PSAlg R).d0.1 ∈ (p1AA R).grading n ∧
        (x : PSAlg R).j1.1 ∈ (p1AA R).grading n ∧
        (x : PSAlg R).j2.1 ∈ (p1AA R).grading n ∧
        (x : PSAlg R).u12.1 ∈ (p1AA R).grading n ∧
        (x : PSAlg R).u21.1 ∈ (p1AA R).grading n := hx
    rw [hAA] at hx'
    exact PSAlg.ext_val hx'.1 hx'.2.1 hx'.2.2.1 hx'.2.2.2.1 hx'.2.2.2.2

/-- The restricted graph module `Y_n` over `C` (Construction 4.1): restriction of
`L_n ⊠ L_n` along `psProjAA R : C → A ⊗ A`. -/
def psGraphMod (R : Type) [CommRing R] (n : ℕ) :
    DifferentialGradedModule.{0, 0, 0} (puncturedSquareFD R).toDGA :=
  DifferentialGradedModule.restrictScalars (psProjAA R)
    (dgExtModule (graphModPin R n) (graphModPin R n))

lemma psGraphMod_grading_eq_bot (R : Type) [CommRing R] (n : ℕ) {q : ℤ}
    (hq : q < 0 ∨ 2 < q) : (psGraphMod R n).grading q = ⊥ := by
  apply le_antisymm _ bot_le
  change dgExtGrading (graphModPin R n) (graphModPin R n) q ≤ ⊥
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, b, m₁, m₂, hm₁, hm₂, hab, rfl⟩
  by_cases ha : a ≠ 0 ∧ a ≠ 1
  · have h0 : m₁ = 0 := by
      rw [graphModPin_grading_eq_bot R n ha.1 ha.2] at hm₁; exact hm₁
    simp [h0]
  · have hb : b ≠ 0 ∧ b ≠ 1 := by omega
    have h0 : m₂ = 0 := by
      rw [graphModPin_grading_eq_bot R n hb.1 hb.2] at hm₂; exact hm₂
    simp [h0]

instance instModuleFinitePsGraphMod (R : Type) [CommRing R] (n : ℕ) :
    Module.Finite R (psGraphMod R n).M :=
  Module.Finite.tensorProduct R (graphModPin R n).M (graphModPin R n).M

private lemma hasBoundedFGCohomology_of_finite_bdd {R : Type 0} [CommRing R] [IsNoetherianRing R]
    (A : FiniteDirectedDGA R) (M : DifferentialGradedModule.{0, 0, 0} A.toDGA)
    (hfin : Module.Finite R M.M) (lo hi : ℤ)
    (hbd : ∀ q : ℤ, (q < lo ∨ hi < q) → M.grading q = ⊥) :
    A.HasBoundedFGCohomology M := by
  let _ := M.rmodule
  refine ⟨⟨lo, hi, fun i n hn ↦ ⟨fun a b ↦ ?_⟩⟩, fun i n ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    congr 1; apply Subtype.ext
    have hbot := hbd n hn
    have hx := x.2.1; rw [hbot] at hx
    have hy := y.2.1; rw [hbot] at hy
    exact hx.trans hy.symm
  · have : IsNoetherian R M.M := isNoetherian_of_isNoetherianRing_of_finite R M.M
    have : Module.Finite R (A.vertexCocycles M i n) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (A.vertexCocycles M i n))
    exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.Quotient.mk_surjective _)

private lemma quasiIso_shiftMap_of_quasiIso {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (f : M ⟶ N) (k : ℤ)
    (hf : QuasiIso ((forgetToCochainComplex A).map f)) :
    QuasiIso ((forgetToCochainComplex A).map (DifferentialGradedModule.shiftMap f k)) := by
  rw [← isIso_q_map_toHomotopyCategory_map_iff]
  change IsIso ((toDerivedCategory' A).map (DifferentialGradedModule.shiftMap f k))
  have : IsIso ((toDerivedCategory' A).map f) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr hf
  have hnat : (toDerivedCategory' A).map (DifferentialGradedModule.shiftMap f k) ≫
      ((toDerivedCategory' A).commShiftIso k).hom.app N =
      ((toDerivedCategory' A).commShiftIso k).hom.app M ≫
        (CategoryTheory.shiftFunctor (derivedCategory' A) k).map ((toDerivedCategory' A).map f) :=
    ((toDerivedCategory' A).commShiftIso k).hom.naturality f
  have heq : (toDerivedCategory' A).map (DifferentialGradedModule.shiftMap f k) =
      ((toDerivedCategory' A).commShiftIso k).hom.app M ≫
        (CategoryTheory.shiftFunctor (derivedCategory' A) k).map ((toDerivedCategory' A).map f) ≫
        ((toDerivedCategory' A).commShiftIso k).inv.app N := by
    rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  rw [heq]
  have h1 : IsIso ((CategoryTheory.shiftFunctor (derivedCategory' A) k).map ((toDerivedCategory' A).map f)) :=
    Functor.map_isIso _ _
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
    (@IsIso.comp_isIso _ _ _ _ _ _ _ h1 inferInstance)

/-- Uniformly bounded finite vertex-cell resolution of `psGraphMod ℤ n` (`Y_n` over `C_ℤ`):
lives in degrees `≤ 2` for every `n : ℕ`. -/
theorem exists_psGraphRes (n : ℕ) :
    ∃ (P : DifferentialGradedModule.{0, 0, 0} (puncturedSquareFD ℤ).toDGA)
      (q : P ⟶ psGraphMod ℤ n),
      (puncturedSquareFD ℤ).HasFiniteVertexCell P ∧
      (∀ j : ℤ, 2 < j → P.grading j = ⊥) ∧
      QuasiIso ((forgetToCochainComplex (puncturedSquareFD ℤ).toDGA).map q) := by
  let M2 := DifferentialGradedModule.shift (psGraphMod ℤ n) 2
  have hM2_fin : Module.Finite ℤ M2.M := instModuleFinitePsGraphMod ℤ n
  have hM2_nonpos : (puncturedSquareFD ℤ).IsNonposMod M2 := fun q hq ↦
    psGraphMod_grading_eq_bot ℤ n (by omega)
  have hM2_bdd : ∀ q : ℤ, (q < -2 ∨ 0 < q) → M2.grading q = ⊥ := fun q hq ↦
    psGraphMod_grading_eq_bot ℤ n (by omega)
  have hA_nonpos : ∀ q : ℤ, 0 < q → (puncturedSquareFD ℤ).toDGA.grading q = ⊥ := fun q hq ↦
    (puncturedSquareFD_isSupportedIn ℤ).grading_eq_bot q (Or.inr hq)
  obtain ⟨Y, f, hYcell, hYnp, hYq⟩ :=
    (puncturedSquareFD ℤ).exists_nonpos_finiteVertexCell_qiso hA_nonpos M2
      (hasBoundedFGCohomology_of_finite_bdd (puncturedSquareFD ℤ) M2 hM2_fin (-2) 0 hM2_bdd)
      hM2_nonpos.noPosCohom
  let P := DifferentialGradedModule.shift Y (-2)
  let e : DifferentialGradedModule.shift M2 (-2) ≅ psGraphMod ℤ n :=
    { hom :=
        { toFun := LinearMap.id
          map_smul := fun _ _ ↦ rfl
          map_grading := fun q x hx ↦ by
            have hx' : x ∈ (psGraphMod ℤ n).grading (q + -2 + 2) := hx
            rwa [show q + -2 + 2 = q by omega] at hx'
          map_d := LinearMap.ext fun x ↦ by
            change ((-2 : ℤ).negOnePow : ℤ) • ((2 : ℤ).negOnePow : ℤ) • (psGraphMod ℤ n).d x =
              (psGraphMod ℤ n).d x
            norm_num [Int.negOnePow_def] }
      inv :=
        { toFun := LinearMap.id
          map_smul := fun _ _ ↦ rfl
          map_grading := fun q x hx ↦ by
            change x ∈ (psGraphMod ℤ n).grading (q + -2 + 2)
            rwa [show q + -2 + 2 = q by omega]
          map_d := LinearMap.ext fun x ↦ by
            change (psGraphMod ℤ n).d x =
              ((-2 : ℤ).negOnePow : ℤ) • ((2 : ℤ).negOnePow : ℤ) • (psGraphMod ℤ n).d x
            norm_num [Int.negOnePow_def] }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  refine ⟨P, DifferentialGradedModule.shiftMap f (-2) ≫ e.hom, hYcell.shift (-2),
    fun j hj ↦ hYnp (j + -2) (by omega), ?_⟩
  have hq1 : QuasiIso ((forgetToCochainComplex (puncturedSquareFD ℤ).toDGA).map
      (DifferentialGradedModule.shiftMap f (-2))) :=
    quasiIso_shiftMap_of_quasiIso f (-2) hYq
  have hq2 : QuasiIso ((forgetToCochainComplex (puncturedSquareFD ℤ).toDGA).map e.hom) := by
    have : IsIso ((forgetToCochainComplex (puncturedSquareFD ℤ).toDGA).map e.hom) :=
      inferInstanceAs (IsIso ((forgetToCochainComplex (puncturedSquareFD ℤ).toDGA).mapIso e).hom)
    infer_instance
  rw [Functor.map_comp]
  exact quasiIso_comp _ _

end SupportAndModules

end IntegralARC.PuncturedSquare

