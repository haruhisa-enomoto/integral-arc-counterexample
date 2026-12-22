/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.Diagram
public import IntegralARC.ProjectiveLine.KroneckerHom
public import IntegralARC.Lift.NonposResolution
public import IntegralARC.Line.LineAlgDef

/-! # Graph modules `L_n` over the 8-vertex projective-line DG algebras `A₀` and `A`

Implements Definition 3.3 of the projective-line counterexample manuscript over an arbitrary
commutative ring `R : Type 0`:

- Section 1 establishes the nonpositive support bound `IsSupportedIn (p1DiagFD R).toDGA 21` and
  `IsSupportedIn (p1PinFD R).toDGA 21`, and defines the canonical forgetful DG algebra inclusion
  `p1ForgetHom R : (p1DiagFD R).toDGA.Hom (p1PinFD R).toDGA`.
- Section 2 builds a general zero-differential `{0, 1}`-graded representation constructor
  `P1ZeroDiffRaw` for `p1Data R withPin` (with `Module.Free`, `Module.Finite`, grading supported
  in `{0, 1}`, and automatic Leibniz verification from `∀ l, action (p1LabelBoundary R l) = 0`).
- Section 3 defines the exact finite-free pure-cohomology models `graphModPin R n` (`L_n` over `A`)
  and `graphModDiag R n` (`L_n` over `A₀`) for every `n : ℕ`, proves all 7 relations, and obtains
  uniformly bounded finite vertex-cell resolutions `graphResPin ℤ n` and `graphResDiag ℤ n`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open CategoryTheory TauCeti TauCeti.PathAlgebra DifferentialGraded DifferentialGradedAlgebra
  DifferentialGradedModule IntegralARC.Lift IntegralARC.Line
open scoped DirectSum

/-! ## Section 1: Support bounds and forgetful inclusion `A₀ → A` -/

section SupportAndForget

variable (R : Type) [CommRing R]

private lemma p1Path_weight_bounds (withPin : Bool) :
    ∀ {i j : P1V withPin} (p : Quiver.Path i j),
      (-3 : ℤ) * ((i : Fin 8).1 - (j : Fin 8).1) ≤ p.addWeight (p1DiagDeg (withPin := withPin)) ∧
      p.addWeight (p1DiagDeg (withPin := withPin)) ≤ 0 := by
  intro i j p
  induction p with
  | nil =>
    rw [Quiver.Path.addWeight_nil (p1DiagDeg (withPin := withPin)) _]
    constructor <;> omega
  | @cons j k p e ih =>
    rw [Quiver.Path.addWeight_cons]
    have hdec : (k : Fin 8).1 < (j : Fin 8).1 := by
      have h := e.1.tgt_lt_src
      rwa [e.2.2.1, e.2.2.2] at h
    have hdeg1 : -3 ≤ e.1.deg := e.1.deg_ge_neg3
    have hdeg2 : e.1.deg ≤ 0 := e.1.deg_nonpos
    change (-3 : ℤ) * ((i : Fin 8).1 - (k : Fin 8).1) ≤
        p.addWeight (p1DiagDeg (withPin := withPin)) + e.1.deg ∧
      p.addWeight (p1DiagDeg (withPin := withPin)) + e.1.deg ≤ 0
    constructor <;> omega

/-- Every path in `p1DiagQuiver withPin` has degree in `[-21, 0]`. -/
theorem p1Data_isSupportedIn (withPin : Bool) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    IsSupportedIn (p1Data R withPin).algebra 21 := by
  let _ : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  refine ⟨fun n hn ↦ ?_⟩
  apply le_antisymm _ bot_le
  change gradeBy R (p1Data R withPin).degree n ≤ ⊥
  rw [gradeBy_eq_span_image_basis]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨q, hq, rfl⟩
  change q.2.2.addWeight (p1DiagDeg (withPin := withPin)) = n at hq
  have hb := p1Path_weight_bounds withPin q.2.2
  have hi : (q.1 : Fin 8).1 ≤ 7 := Nat.lt_succ_iff.mp (q.1 : Fin 8).2
  have hj : (0 : ℤ) ≤ (q.2.1 : Fin 8).1 := Int.natCast_nonneg _
  omega

instance instP1DiagFDSupported : IsSupportedIn (p1DiagFD R).toDGA 21 :=
  p1Data_isSupportedIn R false

instance instP1PinFDSupported : IsSupportedIn (p1PinFD R).toDGA 21 :=
  p1Data_isSupportedIn R true

/-- Project `P1V withPin` back to `Fin 8` (keeps `rw` well-typed at implicit transparency). -/
def P1V.toFin {withPin : Bool} (i : P1V withPin) : Fin 8 := i

/-- Embed an arrow of `A₀` (`withPin = false`) into `A` (`withPin = true`). -/
def p1ForgetArrow {i j : P1V false} (a : i ⟶ j) : P1V.of true i.toFin ⟶ P1V.of true j.toFin :=
  ⟨a.1, Or.inl rfl, a.2.2.1, a.2.2.2⟩

/-- The canonical algebra inclusion `pathAlgebra R (P1V false) →ₐ[R] pathAlgebra R (P1V true)`. -/
def p1ForgetAlgHom :
    pathAlgebra R (P1V false) →ₐ[R] pathAlgebra R (P1V true) :=
  liftAlgHomOfArrows R
    (fun i : P1V false ↦ (vertexIdempotent R (P1V.of true i.toFin) : pathAlgebra R (P1V true)))
    { idem := fun i ↦ vertexIdempotent_mul_self (k := R) (Q := P1V true) (P1V.of true i.toFin)
      ortho := fun _ _ h ↦ vertexIdempotent_mul_vertexIdempotent_of_ne (k := R) (Q := P1V true) h
      complete := (one_def (k := R) (Q := P1V true)).symm }
    (fun a ↦ ofArrow (k := R) (Q := P1V true) (p1ForgetArrow a))
    (fun a ↦ vertexIdempotent_mul_ofArrow_self (k := R) (Q := P1V true) (p1ForgetArrow a))
    (fun a ↦ ofArrow_mul_vertexIdempotent_self (k := R) (Q := P1V true) (p1ForgetArrow a))

lemma p1ForgetAlgHom_vertexIdempotent (i : P1V false) :
    p1ForgetAlgHom R (vertexIdempotent R i) = vertexIdempotent R (P1V.of true i.toFin) := by
  unfold p1ForgetAlgHom
  rw [liftAlgHomOfArrows_vertexIdempotent]
  · intro _ _ a; exact vertexIdempotent_mul_ofArrow_self (k := R) (Q := P1V true) (p1ForgetArrow a)
  · intro _ _ a; exact ofArrow_mul_vertexIdempotent_self (k := R) (Q := P1V true) (p1ForgetArrow a)

lemma p1ForgetAlgHom_ofArrow {i j : P1V false} (a : i ⟶ j) :
    p1ForgetAlgHom R (ofArrow (k := R) a) =
      ofArrow (k := R) (Q := P1V true) (p1ForgetArrow a) := by
  rw [ofArrow_eq_ofPath]
  unfold p1ForgetAlgHom
  rw [liftAlgHomOfArrows_ofPath_toPath]
  · intro _ _ a; exact vertexIdempotent_mul_ofArrow_self (k := R) (Q := P1V true) (p1ForgetArrow a)
  · intro _ _ a; exact ofArrow_mul_vertexIdempotent_self (k := R) (Q := P1V true) (p1ForgetArrow a)

lemma p1ForgetAlgHom_pA (l : P1Label) (hl : l.isPin = false) :
    p1ForgetAlgHom R (pA (withPin := false) R l hl) = pA (withPin := true) R l hl :=
  p1ForgetAlgHom_ofArrow R (mkA (withPin := false) l hl)

lemma p1ForgetAlgHom_map_grading (n : ℤ) (x : pathAlgebra R (P1V false))
    (hx : x ∈ gradeBy R (p1DiagDeg (withPin := false)) n) :
    p1ForgetAlgHom R x ∈ gradeBy R (p1DiagDeg (withPin := true)) n := by
  rw [gradeBy_eq_span_image_basis] at hx
  refine Submodule.span_induction
    (p := fun b _ ↦ p1ForgetAlgHom R b ∈ gradeBy R (p1DiagDeg (withPin := true)) n)
    ?_ (by rw [map_zero]; exact zero_mem _)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx
  rintro _ ⟨⟨i, j, p⟩, hp, rfl⟩
  change p.addWeight (p1DiagDeg (withPin := false)) = n at hp
  rw [coe_pathAlgebraBasis]
  dsimp only
  subst hp
  clear hx
  induction p with
  | nil =>
    rw [Quiver.Path.addWeight_nil (p1DiagDeg (withPin := false)) _,
      ← vertexIdempotent_eq_ofPath, p1ForgetAlgHom_vertexIdempotent]
    exact vertexIdempotent_mem_gradeBy_zero _ _
  | @cons j k p e ih =>
    rw [Quiver.Path.addWeight_cons]
    have hsplit : (ofPath ⟨i, k, p.cons e⟩ : pathAlgebra R (P1V false)) =
        ofArrow (k := R) e * ofPath ⟨i, j, p⟩ := by
      rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl
    have hmem : ofArrow (k := R) (Q := P1V true) (p1ForgetArrow e) ∈
        gradeBy R (p1DiagDeg (withPin := true)) (p1DiagDeg e) :=
      ofArrow_mem_gradeBy (k := R) (p1DiagDeg (withPin := true)) (p1ForgetArrow e)
    rw [hsplit, map_mul, p1ForgetAlgHom_ofArrow, add_comm]
    exact SetLike.mul_mem_graded hmem ih

private lemma p1ForgetAlgHom_p1LabelBoundary (l : P1Label) (hl : l.isPin = false) :
    p1ForgetAlgHom R (p1LabelBoundary (withPin := false) R l) =
      p1LabelBoundary (withPin := true) R l := by
  have hpa0 : p1ForgetAlgHom R (pa0 (withPin := false) R) = pa0 (withPin := true) R := by
    simp [pa0, p1ForgetAlgHom_pA]
  have hpa1 : p1ForgetAlgHom R (pa1 (withPin := false) R) = pa1 (withPin := true) R := by
    simp [pa1, p1ForgetAlgHom_pA]
  have hpb0 : p1ForgetAlgHom R (pb0 (withPin := false) R) = pb0 (withPin := true) R := by
    simp [pb0, p1ForgetAlgHom_pA]
  have hpb1 : p1ForgetAlgHom R (pb1 (withPin := false) R) = pb1 (withPin := true) R := by
    simp [pb1, p1ForgetAlgHom_pA]
  have hspa0 : p1ForgetAlgHom R (spa0 (withPin := false) R) = spa0 (withPin := true) R := by
    simp [spa0, p1ForgetAlgHom_pA]
  have hspa1 : p1ForgetAlgHom R (spa1 (withPin := false) R) = spa1 (withPin := true) R := by
    simp [spa1, p1ForgetAlgHom_pA]
  have hspa2 : p1ForgetAlgHom R (spa2 (withPin := false) R) = spa2 (withPin := true) R := by
    simp [spa2, p1ForgetAlgHom_pA]
  have hspb0 : p1ForgetAlgHom R (spb0 (withPin := false) R) = spb0 (withPin := true) R := by
    simp [spb0, p1ForgetAlgHom_pA]
  have hspb1 : p1ForgetAlgHom R (spb1 (withPin := false) R) = spb1 (withPin := true) R := by
    simp [spb1, p1ForgetAlgHom_pA]
  have hspb2 : p1ForgetAlgHom R (spb2 (withPin := false) R) = spb2 (withPin := true) R := by
    simp [spb2, p1ForgetAlgHom_pA]
  cases l with
  | eta => simp [P1Label.isPin] at hl
  | abvR w k | rel1 k | rel3 k | rel4 k | rel6 k =>
    fin_cases k <;> simp [p1LabelBoundary, lhs4, hpa0, hpa1, hpb0, hpb1, p1ForgetAlgHom_pA]
  | cR k | rel6S k =>
    fin_cases k <;> simp [p1LabelBoundary, hspa0, hspa1, hspa2, p1ForgetAlgHom_pA]
  | qR w k | vzR w k | rel4S k | rel4U k =>
    fin_cases k <;> simp [p1LabelBoundary, corrS4, corrU4, hpa0, hpa1, hpb0, hpb1,
      hspa0, hspa1, hspa2, hspb0, hspb1, hspb2, p1ForgetAlgHom_pA]
  | rel1S k | rel5 k =>
    fin_cases k <;> simp [p1LabelBoundary, hpa0, hpa1, p1ForgetAlgHom_pA]
  | rel3S k =>
    fin_cases k <;> simp [p1LabelBoundary, p1ForgetAlgHom_pA]
  | rel5S k =>
    fin_cases k <;> simp [p1LabelBoundary, hspa0, hspa1, hspa2, p1ForgetAlgHom_pA]
  | mnR w isX | rel7S isX =>
    cases isX <;> simp [p1LabelBoundary, dot3, tele3, hpb0, hpb1, hspb0, hspb1, hspb2,
      p1ForgetAlgHom_pA]
  | _ =>
    simp [p1LabelBoundary, dot3, dot4, tele3, tele4, corrW4, hpb0, hpb1,
      hspa0, hspa1, hspa2, hspb0, hspb1, hspb2, p1ForgetAlgHom_pA]

/-- The canonical DG algebra inclusion `A₀ → A` (`p1DiagFD R → p1PinFD R`). -/
def p1ForgetHom : (p1DiagFD R).toDGA.Hom (p1PinFD R).toDGA where
  toAlgebraHom := p1ForgetAlgHom R
  map_grading := p1ForgetAlgHom_map_grading R
  map_d := by
    intro x
    change p1ForgetAlgHom R (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R) x) =
      liftDerivation R (p1DiagDeg (withPin := true)) (p1DiagBoundary R) (p1ForgetAlgHom R x)
    have hspan : (x : pathAlgebra R (P1V false)) ∈
        Submodule.span R (Set.range (pathAlgebraBasis R (P1V false))) := by
      rw [(pathAlgebraBasis R (P1V false)).span_eq]; trivial
    refine Submodule.span_induction
      (p := fun (b : pathAlgebra R (P1V false)) _ ↦
        p1ForgetAlgHom R (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R) b) =
          liftDerivation R (p1DiagDeg (withPin := true)) (p1DiagBoundary R) (p1ForgetAlgHom R b))
      ?_ (by simp)
      (fun a b _ _ ha hb ↦ by simp only [map_add, ha, hb])
      (fun r a _ ha ↦ by simp only [map_smul, ha]) hspan
    rintro _ ⟨⟨i, j, p⟩, rfl⟩
    rw [coe_pathAlgebraBasis]
    dsimp only
    induction p with
    | nil =>
      rw [← vertexIdempotent_eq_ofPath, p1ForgetAlgHom_vertexIdempotent,
        liftDerivation_vertexIdempotent, liftDerivation_vertexIdempotent, map_zero]
    | @cons j k p e ih =>
      have hsplit : (ofPath ⟨i, k, p.cons e⟩ : pathAlgebra R (P1V false)) =
          ofArrow (k := R) e * ofPath ⟨i, j, p⟩ := by
        rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl
      have hdege : (ofArrow (k := R) e : pathAlgebra R (P1V false)) ∈
          gradeBy R (p1DiagDeg (withPin := false)) (p1DiagDeg e) :=
        ofArrow_mem_gradeBy _ e
      have hdege' : p1ForgetAlgHom R (ofArrow (k := R) e) ∈
          gradeBy R (p1DiagDeg (withPin := true)) (p1DiagDeg e) :=
        p1ForgetAlgHom_map_grading R _ _ hdege
      have hde : liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R) (ofArrow (k := R) e) =
          p1LabelBoundary R e.1 :=
        liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R) e
      have hde' : liftDerivation R (p1DiagDeg (withPin := true)) (p1DiagBoundary R)
          (p1ForgetAlgHom R (ofArrow (k := R) e)) =
          p1LabelBoundary (withPin := true) R e.1 := by
        rw [p1ForgetAlgHom_ofArrow]
        exact liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R) (p1ForgetArrow e)
      have hlpin : e.1.isPin = false := by
        rcases e.2.1 with h | h
        · cases h
        · exact h
      rw [hsplit,
        liftDerivation_mul R _ _ (p1DiagBoundary_left R) (p1DiagBoundary_right R) hdege _,
        map_mul,
        liftDerivation_mul R _ _ (p1DiagBoundary_left R) (p1DiagBoundary_right R) hdege' _,
        map_add, map_mul, Units.smul_def, Units.smul_def, map_zsmul, map_mul, ih, hde, hde',
        p1ForgetAlgHom_p1LabelBoundary R e.1 hlpin]

end SupportAndForget

/-! ## Section 2: Zero-differential `{0, 1}`-graded representations of `p1Data R withPin` -/

section ZeroDiffRep

variable (R : Type) [CommRing R]

/-- Raw data for a zero-differential `{0, 1}`-graded right module over `p1Data R withPin`.
At each vertex `v : Fin 8`, the degree-0 part is `Fin (dim0 v) → R` and the degree-1 part is
`Fin (dim1 v) → R`. Arrows of degree `≤ -2` automatically act by `0`. -/
structure P1ZeroDiffRaw where
  dim0 : Fin 8 → ℕ
  dim1 : Fin 8 → ℕ
  act00 : ∀ l : P1Label, l.deg = 0 → (Fin (dim0 l.tgt) → R) →ₗ[R] (Fin (dim0 l.src) → R)
  act11 : ∀ l : P1Label, l.deg = 0 → (Fin (dim1 l.tgt) → R) →ₗ[R] (Fin (dim1 l.src) → R)
  act10 : ∀ l : P1Label, l.deg = -1 → (Fin (dim1 l.tgt) → R) →ₗ[R] (Fin (dim0 l.src) → R)

namespace P1ZeroDiffRaw

variable {R} (D : P1ZeroDiffRaw R)

/-- Underlying carrier `∀ v : Fin 8, (Fin (dim0 v) → R) × (Fin (dim1 v) → R)`. -/
abbrev Carrier : Type :=
  ∀ v : Fin 8, (Fin (D.dim0 v) → R) × (Fin (D.dim1 v) → R)

/-- Vertex idempotent projection onto vertex `v : Fin 8`. -/
def projV (v : Fin 8) : Module.End R D.Carrier where
  toFun x w := if h : w = v then h ▸ x v else 0
  map_add' x y := by
    funext w
    by_cases h : w = v
    · subst h; simp
    · simp [h]
  map_smul' r x := by
    funext w
    by_cases h : w = v
    · subst h; simp
    · simp [h]

lemma projV_apply_self (v : Fin 8) (x : D.Carrier) : D.projV v x v = x v := by
  simp [projV]

lemma projV_apply_ne {v w : Fin 8} (h : w ≠ v) (x : D.Carrier) : D.projV v x w = 0 := by
  simp [projV, h]

lemma projV_comp_projV (i j : Fin 8) :
    (D.projV i).comp (D.projV j) = if i = j then D.projV i else 0 := by
  apply LinearMap.ext; intro x; funext w
  by_cases hij : i = j
  · subst hij
    by_cases hw : w = i
    · subst hw; simp [projV]
    · simp [projV, hw]
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply, hij, ↓reduceIte, Pi.zero_apply]
    by_cases hw : w = i
    · subst hw; simp [projV, hij]
    · simp [projV, hw]

lemma sum_projV : ∑ v : Fin 8, D.projV v = LinearMap.id := by
  apply LinearMap.ext; intro x; funext w
  rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single w]
  · exact D.projV_apply_self w x
  · intro v _ hvw; exact D.projV_apply_ne (Ne.symm hvw) x
  · intro h; exact absurd (Finset.mem_univ w) h

/-- Action of a single arrow label `l : P1Label` on `D.Carrier` (mapping `l.tgt` to `l.src`). -/
def labelEnd (l : P1Label) : Module.End R D.Carrier where
  toFun x w :=
    if h : w = l.src then
      h ▸
        if h0 : l.deg = 0 then
          (D.act00 l h0 (x l.tgt).1, D.act11 l h0 (x l.tgt).2)
        else if h1 : l.deg = -1 then
          (D.act10 l h1 (x l.tgt).2, 0)
        else 0
    else 0
  map_add' x y := by
    funext w
    by_cases h : w = l.src
    · subst h; simp only [↓reduceDIte]
      split_ifs <;> simp
    · simp [h]
  map_smul' r x := by
    funext w
    by_cases h : w = l.src
    · subst h; simp only [↓reduceDIte]
      split_ifs <;> simp
    · simp [h]

lemma labelEnd_apply_self (l : P1Label) (x : D.Carrier) :
    D.labelEnd l x l.src =
      if h0 : l.deg = 0 then
        (D.act00 l h0 (x l.tgt).1, D.act11 l h0 (x l.tgt).2)
      else if h1 : l.deg = -1 then
        (D.act10 l h1 (x l.tgt).2, 0)
      else 0 := by
  simp [labelEnd]

lemma labelEnd_apply_ne {l : P1Label} {w : Fin 8} (h : w ≠ l.src) (x : D.Carrier) :
    D.labelEnd l x w = 0 := by
  simp [labelEnd, h]

lemma labelEnd_comp_projV_tgt (l : P1Label) :
    (D.labelEnd l).comp (D.projV l.tgt) = D.labelEnd l := by
  apply LinearMap.ext; intro x; funext w
  by_cases hw : w = l.src
  · subst hw; simp [labelEnd, projV]
  · simp [labelEnd, hw]

lemma projV_src_comp_labelEnd (l : P1Label) :
    (D.projV l.src).comp (D.labelEnd l) = D.labelEnd l := by
  apply LinearMap.ext; intro x; funext w
  by_cases hw : w = l.src
  · subst hw; simp [labelEnd, projV]
  · simp [projV, labelEnd, hw]

/-- Algebra homomorphism `pathAlgebra R (P1V withPin) →ₐ[R] (Module.End R D.Carrier)ᵐᵒᵖ`
giving the right-module action (`op (f) * op (g) = op (g ∘ f)`). -/
def action (withPin : Bool) :
    pathAlgebra R (P1V withPin) →ₐ[R] (Module.End R D.Carrier)ᵐᵒᵖ :=
  liftAlgHomOfArrows R
    (fun i : P1V withPin ↦ MulOpposite.op (D.projV i.toFin))
    { idem := fun i ↦ by
        apply MulOpposite.unop_injective
        change (D.projV i.toFin).comp (D.projV i.toFin) = D.projV i.toFin
        rw [D.projV_comp_projV, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      ortho := fun i j h ↦ by
        apply MulOpposite.unop_injective
        change (D.projV j.toFin).comp (D.projV i.toFin) = 0
        rw [D.projV_comp_projV, ite_eq_right_iff.mpr (fun h' ↦ absurd h'.symm h)]
      complete := by
        change (∑ i : P1V withPin, MulOpposite.opAddEquiv (D.projV i.toFin)) = MulOpposite.opAddEquiv 1
        rw [← map_sum]
        exact congrArg MulOpposite.opAddEquiv D.sum_projV }
    (fun {i j} a ↦ MulOpposite.op (D.labelEnd a.1))
    (fun {i j} a ↦ by
      rcases a with ⟨l, _, rfl, rfl⟩
      rw [← MulOpposite.op_mul]
      exact congrArg MulOpposite.op (D.labelEnd_comp_projV_tgt l))
    (fun {i j} a ↦ by
      rcases a with ⟨l, _, rfl, rfl⟩
      rw [← MulOpposite.op_mul]
      exact congrArg MulOpposite.op (D.projV_src_comp_labelEnd l))

lemma action_vertexIdempotent (withPin : Bool) (i : P1V withPin) :
    (D.action withPin (vertexIdempotent R i)).unop = D.projV i.toFin := by
  unfold action
  rw [liftAlgHomOfArrows_vertexIdempotent]
  rfl

lemma action_ofArrow (withPin : Bool) {i j : P1V withPin} (a : i ⟶ j) :
    (D.action withPin (ofArrow (k := R) a)).unop = D.labelEnd a.1 := by
  rw [ofArrow_eq_ofPath, action, liftAlgHomOfArrows_ofPath_toPath]
  rfl

lemma action_pA (withPin : Bool) (l : P1Label) (hl : l.isPin = false) :
    (D.action withPin (pA (withPin := withPin) R l hl)).unop = D.labelEnd l :=
  D.action_ofArrow withPin (mkA (withPin := withPin) l hl)

lemma action_mul (withPin : Bool) (a b : pathAlgebra R (P1V withPin)) :
    (D.action withPin (a * b)).unop =
      (D.action withPin b).unop.comp (D.action withPin a).unop := by
  rw [map_mul]; rfl

/-- Degree-`q` submodule of `D.Carrier`: degree 0 = `.2 = 0`, degree 1 = `.1 = 0`, else `⊥`. -/
def degSub (q : ℤ) : Submodule R D.Carrier :=
  if q = 0 then
    { carrier := {x | ∀ v, (x v).2 = 0}
      add_mem' := fun hx hy v ↦ by simp [hx v, hy v]
      zero_mem' := fun _ ↦ rfl
      smul_mem' := fun r _ hx v ↦ by simp [hx v] }
  else if q = 1 then
    { carrier := {x | ∀ v, (x v).1 = 0}
      add_mem' := fun hx hy v ↦ by simp [hx v, hy v]
      zero_mem' := fun _ ↦ rfl
      smul_mem' := fun r _ hx v ↦ by simp [hx v] }
  else ⊥

/-- Extract the degree-0 part of `x : D.Carrier`. -/
def part0 (x : D.Carrier) : D.Carrier := fun v ↦ ((x v).1, 0)

/-- Extract the degree-1 part of `x : D.Carrier`. -/
def part1 (x : D.Carrier) : D.Carrier := fun v ↦ (0, (x v).2)

lemma part0_mem (x : D.Carrier) : D.part0 x ∈ D.degSub 0 := by
  simp [degSub, part0]

lemma part1_mem (x : D.Carrier) : D.part1 x ∈ D.degSub 1 := by
  simp [degSub, part1]

lemma part0_add_part1 (x : D.Carrier) : D.part0 x + D.part1 x = x := by
  funext v; exact Prod.ext (by simp [part0, part1]) (by simp [part0, part1])

private lemma labelEnd_maps_deg (l : P1Label) (m : ℤ) (x : D.Carrier) (hx : x ∈ D.degSub m) :
    D.labelEnd l x ∈ D.degSub (m + l.deg) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [degSub, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hx
    by_cases hd0 : l.deg = 0
    · rw [hd0, add_zero]
      simp only [degSub, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      intro v
      by_cases hv : v = l.src
      · subst hv; rw [D.labelEnd_apply_self]; simp only [hd0, ↓reduceDIte]
        rw [hx l.tgt, map_zero]
      · rw [D.labelEnd_apply_ne hv]; rfl
    · have hzero : D.labelEnd l x = 0 := by
        funext v
        by_cases hv : v = l.src
        · subst hv
          rw [D.labelEnd_apply_self]; simp only [hd0, ↓reduceDIte]
          split_ifs with hd1
          · rw [hx l.tgt, map_zero]; rfl
          · rfl
        · rw [D.labelEnd_apply_ne hv]; rfl
      rw [hzero]; exact zero_mem _
  · by_cases hm1 : m = 1
    · subst hm1
      simp only [degSub, one_ne_zero, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hx
      by_cases hd0 : l.deg = 0
      · rw [hd0, add_zero]
        simp only [degSub, one_ne_zero, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
        intro v
        by_cases hv : v = l.src
        · subst hv; rw [D.labelEnd_apply_self]; simp only [hd0, ↓reduceDIte]
          rw [hx l.tgt, map_zero]
        · rw [D.labelEnd_apply_ne hv]; rfl
      · by_cases hd1 : l.deg = -1
        · rw [hd1]
          have h1 : (1 : ℤ) + -1 = 0 := by omega
          rw [h1]
          simp only [degSub, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
            AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
          intro v
          by_cases hv : v = l.src
          · subst hv
            rw [D.labelEnd_apply_self]; split_ifs; rfl
          · rw [D.labelEnd_apply_ne hv]; rfl
        · have hzero : D.labelEnd l x = 0 := by
            funext v
            by_cases hv : v = l.src
            · subst hv
              rw [D.labelEnd_apply_self]; split_ifs; rfl
            · rw [D.labelEnd_apply_ne hv]; rfl
          rw [hzero]; exact zero_mem _
    · simp only [degSub, hm0, hm1, ↓reduceIte, Submodule.mem_bot] at hx
      rw [hx, map_zero]; exact zero_mem _

private lemma projV_maps_deg (v : Fin 8) (m : ℤ) (x : D.Carrier) (hx : x ∈ D.degSub m) :
    D.projV v x ∈ D.degSub m := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [degSub, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hx ⊢
    intro w; by_cases hw : w = v
    · subst hw; rw [D.projV_apply_self]; exact hx w
    · rw [D.projV_apply_ne hw]; rfl
  · by_cases hm1 : m = 1
    · subst hm1
      simp only [degSub, one_ne_zero, ↓reduceIte, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hx ⊢
      intro w; by_cases hw : w = v
      · subst hw; rw [D.projV_apply_self]; exact hx w
      · rw [D.projV_apply_ne hw]; rfl
    · simp only [degSub, hm0, hm1, ↓reduceIte, Submodule.mem_bot] at hx
      rw [hx, map_zero]; exact zero_mem _

lemma action_maps_deg_path (withPin : Bool) :
    ∀ {i j : P1V withPin} (p : Quiver.Path i j) (m : ℤ) (y : D.Carrier),
      y ∈ D.degSub m →
      (D.action withPin (ofPath ⟨i, j, p⟩)).unop y ∈
        D.degSub (m + p.addWeight (p1DiagDeg (withPin := withPin)))
  | i, _, .nil, m, y, hy => by
    rw [Quiver.Path.addWeight_nil (p1DiagDeg (withPin := withPin)) _, add_zero,
      ← vertexIdempotent_eq_ofPath, D.action_vertexIdempotent]
    exact D.projV_maps_deg _ m y hy
  | i, k, .cons (b := j) p e, m, y, hy => by
    rw [Quiver.Path.addWeight_cons]
    have hsplit : (ofPath ⟨i, k, p.cons e⟩ : pathAlgebra R (P1V withPin)) =
        ofArrow (k := R) e * ofPath ⟨i, j, p⟩ := by
      rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl
    rw [hsplit, D.action_mul, LinearMap.comp_apply, D.action_ofArrow]
    have h1 := D.labelEnd_maps_deg e.1 m y hy
    have h2 := action_maps_deg_path withPin p (m + e.1.deg) (D.labelEnd e.1 y) h1
    rwa [show m + e.1.deg + p.addWeight (p1DiagDeg (withPin := withPin)) =
        m + (p.addWeight (p1DiagDeg (withPin := withPin)) + e.1.deg) by omega] at h2

lemma action_maps_deg (withPin : Bool) (m n : ℤ) (x : D.Carrier)
    (a : pathAlgebra R (P1V withPin)) (hx : x ∈ D.degSub m)
    (ha : a ∈ gradeBy R (p1DiagDeg (withPin := withPin)) n) :
    (D.action withPin a).unop x ∈ D.degSub (m + n) := by
  rw [gradeBy_eq_span_image_basis] at ha
  refine Submodule.span_induction
    (p := fun b _ ↦ (D.action withPin b).unop x ∈ D.degSub (m + n))
    ?_ (by simp)
    (fun a b _ _ ha hb ↦ by
      rw [map_add, MulOpposite.unop_add, LinearMap.add_apply]; exact add_mem ha hb)
    (fun r a _ ha ↦ by
      rw [map_smul, MulOpposite.unop_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha) ha
  rintro _ ⟨⟨i, j, p⟩, hp, rfl⟩
  change p.addWeight (p1DiagDeg (withPin := withPin)) = n at hp
  rw [coe_pathAlgebraBasis]
  dsimp only
  subst hp
  exact D.action_maps_deg_path withPin p m x hx

lemma action_d_eq_zero (withPin : Bool)
    (hclosed : ∀ l : P1Label, (withPin = true ∨ l.isPin = false) →
      D.action withPin (p1LabelBoundary (withPin := withPin) R l) = 0)
    (a : pathAlgebra R (P1V withPin)) :
    D.action withPin (liftDerivation R (p1DiagDeg (withPin := withPin)) (p1DiagBoundary R) a) = 0 := by
  have hspan : a ∈ Submodule.span R (Set.range (pathAlgebraBasis R (P1V withPin))) := by
    rw [(pathAlgebraBasis R (P1V withPin)).span_eq]; trivial
  refine Submodule.span_induction
    (p := fun b _ ↦ D.action withPin (liftDerivation R (p1DiagDeg (withPin := withPin)) (p1DiagBoundary R) b) = 0)
    ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [map_add, map_add, ha, hb, add_zero])
    (fun r a _ ha ↦ by rw [map_smul, map_smul, ha, smul_zero]) hspan
  rintro _ ⟨⟨i, j, p⟩, rfl⟩
  rw [coe_pathAlgebraBasis]
  dsimp only
  induction p with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath, liftDerivation_vertexIdempotent, map_zero]
  | @cons j k p e ih =>
    have hsplit : (ofPath ⟨i, k, p.cons e⟩ : pathAlgebra R (P1V withPin)) =
        ofArrow (k := R) e * ofPath ⟨i, j, p⟩ := by
      rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl
    have hdege : (ofArrow (k := R) e : pathAlgebra R (P1V withPin)) ∈
        gradeBy R (p1DiagDeg (withPin := withPin)) (p1DiagDeg e) :=
      ofArrow_mem_gradeBy _ e
    have hde : liftDerivation R (p1DiagDeg (withPin := withPin)) (p1DiagBoundary R) (ofArrow (k := R) e) =
        p1LabelBoundary (withPin := withPin) R e.1 :=
      liftDerivation_ofArrow R _ _ (p1DiagBoundary_right R) e
    have hcl : D.action withPin (p1LabelBoundary (withPin := withPin) R e.1) = 0 :=
      hclosed e.1 e.2.1
    rw [hsplit,
      liftDerivation_mul R _ _ (p1DiagBoundary_left R) (p1DiagBoundary_right R) hdege _,
      map_add, map_mul, Units.smul_def, map_zsmul, map_mul, ih, hde, hcl,
      zero_mul, mul_zero, smul_zero, add_zero]

/-- Assemble the right DG module over `(p1Data R withPin).algebra` from `P1ZeroDiffRaw`
and the arrow-boundary vanishing condition. -/
def toDGMod (withPin : Bool)
    (hclosed : ∀ l : P1Label, (withPin = true ∨ l.isPin = false) →
      D.action withPin (p1LabelBoundary (withPin := withPin) R l) = 0) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    DifferentialGradedModule.{0, 0, 0} (p1Data R withPin).algebra :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  letI : Module (MulOpposite (p1Data R withPin).algebra.A) D.Carrier :=
    { smul := fun a x ↦ (D.action withPin a.unop).unop x
      one_smul := fun x ↦ congrArg (fun φ ↦ φ.unop x) (D.action withPin).map_one
      mul_smul := fun a b x ↦ congrArg (fun φ ↦ φ.unop x) ((D.action withPin).map_mul b.unop a.unop)
      smul_zero := fun _ ↦ map_zero _
      smul_add := fun _ _ _ ↦ map_add _ _ _
      add_smul := fun a b x ↦ congrArg (fun φ ↦ φ.unop x) ((D.action withPin).map_add a.unop b.unop)
      zero_smul := fun x ↦ congrArg (fun φ ↦ φ.unop x) (D.action withPin).map_zero }
  { M := D.Carrier
    module := inferInstance
    rmodule := inferInstance
    isScalarTower := ⟨fun r a x ↦
      congrArg (fun φ ↦ φ.unop x) (map_smul (D.action withPin) r (a.unop : pathAlgebra R (P1V withPin)))⟩
    grading := D.degSub
    decomposition :=
      { decompose' := fun x ↦
          DirectSum.of (fun q : ℤ ↦ ↥(D.degSub q)) 0 ⟨D.part0 x, D.part0_mem x⟩ +
          DirectSum.of (fun q : ℤ ↦ ↥(D.degSub q)) 1 ⟨D.part1 x, D.part1_mem x⟩
        left_inv := fun x ↦ by
          simp only [map_add, DirectSum.coeAddMonoidHom_of]
          exact D.part0_add_part1 x
        right_inv := fun s ↦ by
          induction s using DirectSum.induction_on with
          | zero =>
            simp only [map_zero]
            have h0 : (⟨D.part0 0, D.part0_mem 0⟩ : ↥(D.degSub 0)) = 0 := rfl
            have h1 : (⟨D.part1 0, D.part1_mem 0⟩ : ↥(D.degSub 1)) = 0 := rfl
            rw [h0, h1, map_zero, map_zero, add_zero]
          | of q y =>
            by_cases hq0 : q = 0
            · subst hq0
              simp only [DirectSum.coeAddMonoidHom_of]
              have hp0 : (⟨D.part0 y.1, D.part0_mem y.1⟩ : ↥(D.degSub 0)) = y := by
                apply Subtype.ext; funext v
                have hy := y.2; simp only [degSub, ↓reduceIte, Submodule.mem_mk,
                  AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hy
                exact Prod.ext rfl (hy v).symm
              have hp1 : (⟨D.part1 y.1, D.part1_mem y.1⟩ : ↥(D.degSub 1)) = 0 := by
                apply Subtype.ext; funext v
                have hy := y.2; simp only [degSub, ↓reduceIte, Submodule.mem_mk,
                  AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hy
                exact Prod.ext rfl (hy v)
              rw [hp0, hp1, map_zero, add_zero]
            · by_cases hq1 : q = 1
              · subst hq1
                simp only [DirectSum.coeAddMonoidHom_of]
                have hp0 : (⟨D.part0 y.1, D.part0_mem y.1⟩ : ↥(D.degSub 0)) = 0 := by
                  apply Subtype.ext; funext v
                  have hy := y.2; simp only [degSub, one_ne_zero, ↓reduceIte, Submodule.mem_mk,
                    AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hy
                  exact Prod.ext (hy v) rfl
                have hp1 : (⟨D.part1 y.1, D.part1_mem y.1⟩ : ↥(D.degSub 1)) = y := by
                  apply Subtype.ext; funext v
                  have hy := y.2; simp only [degSub, one_ne_zero, ↓reduceIte, Submodule.mem_mk,
                    AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hy
                  exact Prod.ext (hy v).symm rfl
                rw [hp0, hp1, map_zero, zero_add]
              · have hy0 : y = 0 := Subtype.ext (by
                  have hy := y.2; simp only [degSub, hq0, hq1, ↓reduceIte, Submodule.mem_bot] at hy
                  exact hy)
                subst hy0
                simp only [map_zero]
                have h0 : (⟨D.part0 0, D.part0_mem 0⟩ : ↥(D.degSub 0)) = 0 := rfl
                have h1 : (⟨D.part1 0, D.part1_mem 0⟩ : ↥(D.degSub 1)) = 0 := rfl
                rw [h0, h1, map_zero, map_zero, add_zero]
          | add u v hu hv =>
            rw [map_add]
            dsimp only
            have h0 : (⟨D.part0 (DirectSum.coeAddMonoidHom D.degSub u + DirectSum.coeAddMonoidHom D.degSub v),
                D.part0_mem _⟩ : ↥(D.degSub 0)) =
                ⟨D.part0 (DirectSum.coeAddMonoidHom D.degSub u), D.part0_mem _⟩ +
                ⟨D.part0 (DirectSum.coeAddMonoidHom D.degSub v), D.part0_mem _⟩ := by
              apply Subtype.ext; funext w; exact Prod.ext rfl (add_zero 0).symm
            have h1 : (⟨D.part1 (DirectSum.coeAddMonoidHom D.degSub u + DirectSum.coeAddMonoidHom D.degSub v),
                D.part1_mem _⟩ : ↥(D.degSub 1)) =
                ⟨D.part1 (DirectSum.coeAddMonoidHom D.degSub u), D.part1_mem _⟩ +
                ⟨D.part1 (DirectSum.coeAddMonoidHom D.degSub v), D.part1_mem _⟩ := by
              apply Subtype.ext; funext w; exact Prod.ext (add_zero 0).symm rfl
            rw [h0, h1, map_add, map_add]
            calc _ = (DirectSum.of (fun q : ℤ ↦ ↥(D.degSub q)) 0 ⟨D.part0 (DirectSum.coeAddMonoidHom D.degSub u), D.part0_mem _⟩ +
                      DirectSum.of (fun q : ℤ ↦ ↥(D.degSub q)) 1 ⟨D.part1 (DirectSum.coeAddMonoidHom D.degSub u), D.part1_mem _⟩) +
                     (DirectSum.of (fun q : ℤ ↦ ↥(D.degSub q)) 0 ⟨D.part0 (DirectSum.coeAddMonoidHom D.degSub v), D.part0_mem _⟩ +
                      DirectSum.of (fun q : ℤ ↦ ↥(D.degSub q)) 1 ⟨D.part1 (DirectSum.coeAddMonoidHom D.degSub v), D.part1_mem _⟩) := by abel
              _ = u + v := congrArg₂ (· + ·) hu hv }
    smul_mem := fun m n x a hx ha ↦ D.action_maps_deg withPin m n x a hx ha
    d := 0
    d_comp_d := LinearMap.ext fun _ ↦ rfl
    d_mem := fun _ _ _ ↦ zero_mem _
    leibniz := fun m _ x a _ _ ↦ by
      simp only [LinearMap.zero_apply, smul_zero, zero_add]
      have hd0 := D.action_d_eq_zero withPin hclosed a
      change (0 : D.Carrier) =
        (m.negOnePow • (D.action withPin (liftDerivation R (p1DiagDeg (withPin := withPin)) (p1DiagBoundary R) a)).unop x)
      rw [hd0, MulOpposite.unop_zero, LinearMap.zero_apply, smul_zero] }

/-- `D.Carrier` is a finite free `R`-module. -/
instance instModuleFiniteCarrier : Module.Finite R D.Carrier := inferInstance

instance instModuleFreeCarrier : Module.Free R D.Carrier := inferInstance

/-- `D.degSub q = ⊥` for all `q ∉ {0, 1}`. -/
lemma degSub_eq_bot {q : ℤ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) : D.degSub q = ⊥ := by
  simp [degSub, hq0, hq1]

end P1ZeroDiffRaw

end ZeroDiffRep

/-! ## Section 3: The graph modules `L_n` (`Definition 3.3`) and finite cell resolutions -/

section GraphModules

variable (R : Type) [CommRing R]

/-- Degree-0 dimension of the `R^{(1)} = 𝒪(-n)` summand at vertex `2`. -/
@[reducible] def r1Dim0_2 : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | _ => 0

/-- Degree-0 dimension of the `R^{(1)} = 𝒪(-n)` summand at vertex `3`. -/
@[reducible] def r1Dim0_3 : ℕ → ℕ
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | _ => 0

/-- Degree-0 vertex dimensions of `L_n`. -/
@[reducible] def graphDim0 (n : ℕ) : Fin 8 → ℕ
  | 0 => match n with | 0 => 1 | _ => 0
  | 1 => match n with | 0 => 2 | 1 => 1 | _ => 0
  | 2 => r1Dim0_2 n + 3
  | 3 => r1Dim0_3 n + 4
  | 4 => 1
  | 5 => 1
  | 6 => n + 3
  | 7 => n + 4

/-- Degree-1 vertex dimensions of `L_n`. -/
@[reducible] def graphDim1 (n : ℕ) : Fin 8 → ℕ
  | 0 => match n with | 0 | 1 => 0 | m + 2 => m + 1
  | 1 => match n with | 0 | 1 => 0 | m + 2 => m
  | 2 => match n with | 0 | 1 | 2 => 0 | m + 3 => m + 1
  | 3 => match n with | 0 | 1 | 2 => 0 | m + 3 => m
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0

/-- Linear map helper from a coordinate formula on finite function spaces. -/
def mkLM {a b : ℕ} (f : (Fin a → R) → (Fin b → R))
    (hadd : ∀ u v i, f (u + v) i = f u i + f v i)
    (hsmul : ∀ r v i, f (r • v) i = r * f v i) :
    (Fin a → R) →ₗ[R] (Fin b → R) where
  toFun := f
  map_add' u v := funext (hadd u v)
  map_smul' r v := funext (hsmul r v)

local macro "dim_omega" : tactic =>
  `(tactic| (simp only [graphDim0, graphDim1, r1Dim0_2, r1Dim0_3, P1Label.src, P1Label.tgt] at *; omega))

/-- Degree-0 to degree-0 arrow actions for `L_n`. -/
def graphAct00 (n : ℕ) : ∀ l : P1Label, l.deg = 0 →
    (Fin (graphDim0 n l.tgt) → R) →ₗ[R] (Fin (graphDim0 n l.src) → R)
  | .kron 0 true, _ =>
    match n with
    | 0 => polyMulX R 1
    | _ + 1 => 0
  | .kron 0 false, _ =>
    match n with
    | 0 => polyMulY R 1
    | _ + 1 => 0
  | .kron 1 true, _ =>
    match n with
    | 0 => mkLM R (fun v j ↦
        if h : j.1 < 2 then v ⟨j.1, by dim_omega⟩
        else if h2 : 3 ≤ j.1 ∧ j.1 < 6 then v ⟨j.1 - 1, by dim_omega⟩
        else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
    | 1 => mkLM R (fun v j ↦
        if h : j.1 < 1 then v ⟨0, by dim_omega⟩
        else if h2 : 2 ≤ j.1 ∧ j.1 < 5 then v ⟨j.1 - 1, by dim_omega⟩
        else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
    | 2 => mkLM R (fun v j ↦
        if h : 1 ≤ j.1 ∧ j.1 < 4 then v ⟨j.1 - 1, by dim_omega⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
    | _ + 3 => mkLM R (fun v j ↦ if h : j.1 < 3 then v ⟨j.1, by dim_omega⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
  | .kron 1 false, _ =>
    match n with
    | 0 => mkLM R (fun v j ↦
        if h : 1 ≤ j.1 ∧ j.1 < 3 then v ⟨j.1 - 1, by have := j.2; dim_omega⟩
        else if h2 : 4 ≤ j.1 then v ⟨j.1 - 2, by have := j.2; dim_omega⟩
        else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
    | 1 => mkLM R (fun v j ↦
        if h : j.1 = 1 then v ⟨0, by have := j.2; dim_omega⟩
        else if h2 : 3 ≤ j.1 then v ⟨j.1 - 2, by have := j.2; dim_omega⟩
        else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
    | 2 => mkLM R (fun v j ↦
        if h : 2 ≤ j.1 then v ⟨j.1 - 2, by have := j.2; dim_omega⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
    | _ + 3 => mkLM R (fun v j ↦ if h : 0 < j.1 then v ⟨j.1 - 1, by have := j.2; dim_omega⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
  | .kron 2 true, _ => polyMulX R (n + 3)
  | .kron 2 false, _ => polyMulY R (n + 3)
  | .h1, _ =>
    match n with
    | 0 => mkLM R (fun v j ↦ if h : j.1 < 2 then v ⟨j.1, h⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
    | 1 => mkLM R (fun v j ↦ if h : j.1 = 0 then v ⟨0, by dim_omega⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
    | _ + 2 => 0
  | .iota01, _ =>
    match n with
    | 0 => mkLM R (fun v j ↦ if j.1 = 0 ∨ j.1 = 3 then v ⟨0, by dim_omega⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
    | _ + 1 => 0
  | .iota00, _ =>
    match n with
    | 0 => mkLM R (fun v j ↦ if j.1 = 1 ∨ j.1 = 4 then v ⟨0, by dim_omega⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
    | _ + 1 => 0
  | .iota1, _ =>
    match n with
    | 0 => mkLM R (fun v j ↦
        if j.1 = 0 ∨ j.1 = 4 then v ⟨0, by dim_omega⟩
        else if j.1 = 2 ∨ j.1 = 6 then v ⟨1, by dim_omega⟩
        else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
    | 1 => mkLM R (fun v j ↦ if j.1 = 0 ∨ j.1 = 3 then v ⟨0, by dim_omega⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
    | _ + 2 => 0
  | .abv 0 k, _ =>
    match n with
    | 0 => mkLM R (fun v _ ↦ v ⟨k.1, by dim_omega⟩) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    | 1 => mkLM R (fun v _ ↦ if h : k.1 < 2 then v ⟨k.1, by dim_omega⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
    | 2 => mkLM R (fun v _ ↦ if k.1 = 0 then v ⟨0, by dim_omega⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
    | _ + 3 => 0
  | .abv 1 k, _ =>
    match n with
    | 0 => mkLM R (fun v _ ↦ v ⟨k.1, by dim_omega⟩) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    | 1 => mkLM R (fun v _ ↦ if h : 1 ≤ k.1 then v ⟨k.1 - 1, by dim_omega⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
    | 2 => mkLM R (fun v _ ↦ if k.1 = 2 then v ⟨0, by dim_omega⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
    | _ + 3 => 0
  | .abv 2 _, _ => 0
  | .c k, _ =>
    mkLM R (fun v _ ↦ v ⟨r1Dim0_3 n + k.1, by cases n with | zero => dim_omega | succ n => cases n with | zero => dim_omega | succ n => cases n <;> dim_omega⟩)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  | .mn _, _ => 0
  | .t, _ => LinearMap.id
  | .g, _ => LinearMap.id
  | .q 0 k, _ =>
    mkLM R (fun v j ↦ if j.1 = n + k.1 then -(v ⟨0, by dim_omega⟩) else 0)
      (fun _ _ _ ↦ by split_ifs <;> simp [add_comm])
      (fun _ _ _ ↦ by split_ifs <;> simp [mul_neg])
  | .q 1 k, _ =>
    mkLM R (fun v j ↦ if j.1 = k.1 then v ⟨0, by dim_omega⟩ else 0)
      (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
  | .vz _ _, _ => 0
  | .h0, h | .iotaR0, h | .iotaRX, h | .iotaRY, h | .abvR _ _, h | .cR _, h | .mnR _ _, h
  | .eta, h | .qR _ _, h | .vzR _ _, h | .rel1 _, h | .rel1S _, h | .rel2, h | .rel2S, h
  | .rel3 _, h | .rel3S _, h | .rel4 _, h | .rel4S _, h | .rel4U _, h | .rel4W, h
  | .rel5 _, h | .rel5S _, h | .rel6 _, h | .rel6S _, h | .rel7_1, h | .rel7_0, h | .rel7S _, h =>
    (by dsimp [P1Label.deg] at h; omega)

/-- Degree-1 to degree-1 arrow actions for `L_n`. -/
def graphAct11 (n : ℕ) : ∀ l : P1Label, l.deg = 0 →
    (Fin (graphDim1 n l.tgt) → R) →ₗ[R] (Fin (graphDim1 n l.src) → R)
  | .kron 0 true, _ =>
    match n with
    | 0 | 1 => 0
    | m + 2 => dualMulX R m
  | .kron 0 false, _ =>
    match n with
    | 0 | 1 => 0
    | m + 2 => dualMulY R m
  | .kron 1 true, _ =>
    match n with
    | 0 | 1 | 2 => 0
    | m + 3 => dualMulX R m
  | .kron 1 false, _ =>
    match n with
    | 0 | 1 | 2 => 0
    | m + 3 => dualMulY R m
  | .h1, _ =>
    match n with
    | 0 | 1 | 2 => 0
    | _ + 3 => LinearMap.id
  | .iota00, _ =>
    match n with
    | 0 | 1 | 2 => 0
    | m + 3 =>
      mkLM R (fun v k ↦ if k.1 % 2 = 0 then v ⟨k.1 / 2, by dim_omega⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
  | .iota01, _ =>
    match n with
    | 0 | 1 | 2 => 0
    | m + 3 =>
      mkLM R (fun v k ↦ if k.1 % 2 = 1 then v ⟨k.1 / 2, by dim_omega⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
  | .iota1, _ =>
    match n with
    | 0 | 1 | 2 => 0
    | m + 3 =>
      mkLM R (fun v k ↦ if k.1 % 2 = 1 then v ⟨k.1 / 2, by dim_omega⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
  | .kron 2 _, _ | .abv _ _, _ | .c _, _ | .mn _, _ | .t, _ | .g, _ | .q _ _, _ | .vz _ _, _ => 0
  | .h0, h | .iotaR0, h | .iotaRX, h | .iotaRY, h | .abvR _ _, h | .cR _, h | .mnR _ _, h
  | .eta, h | .qR _ _, h | .vzR _ _, h | .rel1 _, h | .rel1S _, h | .rel2, h | .rel2S, h
  | .rel3 _, h | .rel3S _, h | .rel4 _, h | .rel4S _, h | .rel4U _, h | .rel4W, h
  | .rel5 _, h | .rel5S _, h | .rel6 _, h | .rel6S _, h | .rel7_1, h | .rel7_0, h | .rel7S _, h =>
    (by dsimp [P1Label.deg] at h; omega)

/-- Degree-1 to degree-0 (degree `-1` arrow) actions for `L_n`. -/
def graphAct10 (n : ℕ) : ∀ l : P1Label, l.deg = -1 →
    (Fin (graphDim1 n l.tgt) → R) →ₗ[R] (Fin (graphDim0 n l.src) → R)
  | .h0, _ =>
    match n with
    | 2 => mkLM R (fun v j ↦ if j.1 = 0 then v ⟨0, by dim_omega⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
    | _ => 0
  | .iotaR0, _ =>
    match n with
    | 0 | 1 => 0
    | 2 => mkLM R (fun v j ↦ if j.1 = 1 then v ⟨0, by dim_omega⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
    | _ + 3 => mkLM R (fun v j ↦ if j.1 = 0 then v ⟨0, by dim_omega⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
  | .iotaRY, _ =>
    match n with
    | 2 => mkLM R (fun v j ↦ if j.1 = 0 then -(v ⟨0, by dim_omega⟩) else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp [add_comm])
        (fun _ _ _ ↦ by split_ifs <;> simp [mul_neg])
    | _ => 0
  | .abvR 0 k, _ =>
    match n with
    | 0 | 1 | 2 => 0
    | _ + 3 =>
      if k.1 = 0 then
        mkLM R (fun v _ ↦ v ⟨0, by dim_omega⟩) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      else 0
  | .abvR 1 k, _ =>
    match n with
    | 0 | 1 | 2 => 0
    | m + 3 =>
      if k.1 = 3 then
        mkLM R (fun v _ ↦ -(v ⟨m, by dim_omega⟩))
          (fun _ _ _ ↦ neg_add _ _) (fun _ _ _ ↦ (mul_neg _ _).symm)
      else 0
  | .rel2, _ =>
    match n with
    | 0 | 1 | 2 => 0
    | m + 3 =>
      mkLM R (fun v i ↦ if h : 3 ≤ i.1 ∧ i.1 ≤ m + 2 then v ⟨m + 2 - i.1, by dim_omega⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
  | .rel7_0, _ =>
    match n with
    | 0 | 1 => 0
    | 2 => mkLM R (fun v i ↦ if i.1 = 3 then v ⟨0, by dim_omega⟩ else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
    | m + 3 =>
      mkLM R (fun v i ↦
        if h : 3 ≤ i.1 ∧ i.1 ≤ m + 5 ∧ i.1 % 2 = 1 then
          v ⟨(2 * (m + 3) - 1 - i.1) / 2, by dim_omega⟩
        else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
  | .rel7_1, _ =>
    match n with
    | 0 | 1 | 2 => 0
    | m + 3 =>
      mkLM R (fun v i ↦
        if h : 4 ≤ i.1 ∧ i.1 ≤ m + 5 ∧ i.1 % 2 = 0 then
          v ⟨(2 * (m + 3) - 2 - i.1) / 2, by dim_omega⟩
        else 0)
        (fun _ _ _ ↦ by split_ifs <;> simp) (fun _ _ _ ↦ by split_ifs <;> simp)
  | .iotaRX, _ | .abvR 2 _, _ | .cR _, _ | .mnR _ _, _ | .eta, _ | .qR _ _, _ | .vzR _ _, _
  | .rel1 _, _ | .rel3 _, _ | .rel4 _, _ | .rel5 _, _ | .rel6 _, _ => 0
  | .kron _ _, h | .h1, h | .iota1, h | .iota00, h | .iota01, h | .abv _ _, h | .c _, h
  | .mn _, h | .t, h | .g, h | .q _ _, h | .vz _ _, h
  | .rel1S _, h | .rel2S, h | .rel3S _, h | .rel4S _, h | .rel4U _, h | .rel4W, h
  | .rel5S _, h | .rel6S _, h | .rel7S _, h =>
    (by dsimp [P1Label.deg] at h; omega)

/-- The raw zero-differential data for the graph module `L_n` over `R`. -/
@[reducible] def graphRaw (n : ℕ) : P1ZeroDiffRaw R where
  dim0 := graphDim0 n
  dim1 := graphDim1 n
  act00 := graphAct00 R n
  act11 := graphAct11 R n
  act10 := graphAct10 R n

private lemma graphRaw_labelEnd_eq_zero (n : ℕ) (l : P1Label)
    (h0 : ∀ h : l.deg = 0, graphAct00 R n l h = 0 ∧ graphAct11 R n l h = 0)
    (h1 : ∀ h : l.deg = -1, graphAct10 R n l h = 0) :
    (graphRaw R n).labelEnd l = 0 := by
  apply LinearMap.ext; intro x; funext w
  by_cases hw : w = l.src
  · subst hw
    rw [(graphRaw R n).labelEnd_apply_self]
    split_ifs with hd0 hd1
    · obtain ⟨ha, hb⟩ := h0 hd0
      change ((graphAct00 R n l hd0) _, (graphAct11 R n l hd0) _) = 0
      rw [ha, hb]; rfl
    · change ((graphAct10 R n l hd1) _, 0) = 0
      rw [h1 hd1]; rfl
    · rfl
  · rw [(graphRaw R n).labelEnd_apply_ne hw]; rfl

/-- Helper: verify `action (p1LabelBoundary R l) = 0` by checking all `8` vertices and both degrees. -/
private lemma action_eq_zero_iff (D : P1ZeroDiffRaw R) (withPin : Bool)
    (a : pathAlgebra R (P1V withPin)) :
    D.action withPin a = 0 ↔ ∀ x : D.Carrier, (D.action withPin a).unop x = 0 := by
  constructor
  · intro h x; rw [h]; rfl
  · intro h; apply MulOpposite.unop_injective; exact LinearMap.ext h

private lemma labelEnd_apply_val (D : P1ZeroDiffRaw R) (l : P1Label) (x : D.Carrier) (w : Fin 8) :
    D.labelEnd l x w =
      if h : w = l.src then
        h ▸ (if hd0 : l.deg = 0 then
              (D.act00 l hd0 (x l.tgt).1, D.act11 l hd0 (x l.tgt).2)
            else if hd1 : l.deg = -1 then
              (D.act10 l hd1 (x l.tgt).2, 0)
            else 0)
      else 0 := rfl

private lemma mkLM_apply {a b : ℕ} (f : (Fin a → R) → (Fin b → R)) (h1 h2)
    (v : Fin a → R) (i : Fin b) : mkLM R f h1 h2 v i = f v i := rfl

private lemma polyMulX_apply (n : ℕ) (v : Fin n → R) (j : Fin (n + 1)) :
    polyMulX R n v j = if h : j.1 < n then v ⟨j.1, h⟩ else 0 := rfl

private lemma polyMulY_apply (n : ℕ) (v : Fin n → R) (j : Fin (n + 1)) :
    polyMulY R n v j = if h : 0 < j.1 then v ⟨j.1 - 1, by omega⟩ else 0 := rfl

private lemma dualMulX_apply (n : ℕ) (f : Fin (n + 1) → R) (i : Fin n) :
    dualMulX R n f i = f i.castSucc := rfl

private lemma dualMulY_apply (n : ℕ) (f : Fin (n + 1) → R) (i : Fin n) :
    dualMulY R n f i = f i.succ := rfl

local macro "eval_raw" : tactic =>
  `(tactic| simp only [labelEnd_apply_val, P1Label.src, P1Label.tgt, P1Label.deg,
      ↓reduceDIte, neg_eq_zero, one_ne_zero, graphAct00, graphAct11, graphAct10,
      r1Dim0_2, r1Dim0_3,
      mkLM_apply, polyMulX_apply, polyMulY_apply, dualMulX_apply, dualMulY_apply,
      LinearMap.id_apply, LinearMap.zero_apply, map_zero, Pi.zero_apply,
      Prod.fst_zero, Prod.snd_zero,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
      Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      Fin.val_castSucc, Fin.val_succ, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg,
      sub_self, dite_eq_ite, ite_self])

private lemma graphRaw_closed_kron (withPin : Bool) (n : ℕ) :
    ∀ l : P1Label, l ∈ [P1Label.h0, .iotaR0, .iotaRX, .iotaRY] →
      (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R l) = 0 := by
  have hact_pA : ∀ (m : P1Label) (hm : m.isPin = false),
      ((graphRaw R n).action withPin (pA (withPin := withPin) R m hm)).unop =
        (graphRaw R n).labelEnd m := fun m hm ↦ (graphRaw R n).action_pA withPin m hm
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · -- h0
    rw [action_eq_zero_iff]; intro x; funext w
    simp only [p1LabelBoundary, map_sub, map_mul, MulOpposite.unop_sub, MulOpposite.unop_mul,
      hact_pA, LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, Pi.zero_apply]
    by_cases hw : w = 3
    · subst hw
      rcases n with _ | _ | _ | m
      · ext i
        · fin_cases i <;> (eval_raw; simp)
        · eval_raw
      · ext i
        · fin_cases i <;> eval_raw
        · eval_raw
      · ext i <;> eval_raw
      · ext i
        · eval_raw
        · eval_raw; rw [Fin.castSucc_succ, sub_self]
    · simp [labelEnd_apply_val, P1Label.src, hw]
  · -- iotaR0
    rw [action_eq_zero_iff]; intro x; funext w
    simp only [p1LabelBoundary, map_sub, map_mul, MulOpposite.unop_sub, MulOpposite.unop_mul,
      hact_pA, LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, Pi.zero_apply]
    by_cases hw : w = 3
    · subst hw
      rcases n with _ | _ | _ | m
      · ext i
        · fin_cases i <;> (eval_raw; simp)
        · eval_raw
      · ext i <;> eval_raw
      · ext i <;> eval_raw
      · ext i
        · eval_raw
        · eval_raw
          split_ifs <;> (try omega)
          · have heq : (i.1) / 2 = (i.1 + 1) / 2 := by omega
            simp [heq]
          · simp
    · simp [labelEnd_apply_val, P1Label.src, hw]
  · -- iotaRX
    rw [action_eq_zero_iff]; intro x; funext w
    simp only [p1LabelBoundary, map_sub, map_mul, MulOpposite.unop_sub, MulOpposite.unop_mul,
      hact_pA, LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, Pi.zero_apply]
    by_cases hw : w = 3
    · subst hw
      rcases n with _ | _ | _ | m
      · ext i
        · fin_cases i <;> (eval_raw; simp)
        · eval_raw
      · ext i <;> eval_raw
      · ext i <;> eval_raw
      · ext i
        · eval_raw
        · eval_raw
          split_ifs <;> simp
    · simp [labelEnd_apply_val, P1Label.src, hw]
  · -- iotaRY
    rw [action_eq_zero_iff]; intro x; funext w
    simp only [p1LabelBoundary, map_sub, map_mul, MulOpposite.unop_sub, MulOpposite.unop_mul,
      hact_pA, LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, Pi.zero_apply]
    by_cases hw : w = 3
    · subst hw
      rcases n with _ | _ | _ | m
      · ext i
        · fin_cases i <;> (eval_raw; simp)
        · eval_raw
      · ext i <;> eval_raw
      · ext i <;> eval_raw
      · ext i
        · eval_raw
        · eval_raw
          split_ifs <;> (try omega)
          · have heq : (i.1 + 1) / 2 = i.1 / 2 + 1 := by omega
            simp [heq]
          · simp
    · simp [labelEnd_apply_val, P1Label.src, hw]

private lemma graphRaw_closed_abv_c_q (withPin : Bool) (n : ℕ) :
    (∀ w k, (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R (.abvR w k)) = 0) ∧
    (∀ k, (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R (.cR k)) = 0) ∧
    (∀ w k, (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R (.qR w k)) = 0) := by
  have hact_pA : ∀ (m : P1Label) (hm : m.isPin = false),
      ((graphRaw R n).action withPin (pA (withPin := withPin) R m hm)).unop =
        (graphRaw R n).labelEnd m := fun m hm ↦ (graphRaw R n).action_pA withPin m hm
  have hzero_av : ∀ k : Fin 3, (graphRaw R n).labelEnd (.abv 2 k) = 0 := fun k ↦
    graphRaw_labelEnd_eq_zero R n (.abv 2 k) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
  refine ⟨fun w k ↦ ?_, fun k ↦ ?_, fun w k ↦ ?_⟩
  · fin_cases w
    · fin_cases k <;>
      · rw [action_eq_zero_iff]; intro x; funext v
        simp only [p1LabelBoundary, map_sub, map_mul, MulOpposite.unop_sub, MulOpposite.unop_mul,
          hact_pA, LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, Pi.zero_apply]
        by_cases hv : v = 4
        · subst hv
          rcases n with _ | _ | _ | m <;> (ext i <;> eval_raw <;> simp)
        · simp [labelEnd_apply_val, P1Label.src, hv]
    · fin_cases k <;>
      · rw [action_eq_zero_iff]; intro x; funext v
        simp only [p1LabelBoundary, map_sub, map_mul, MulOpposite.unop_sub, MulOpposite.unop_mul,
          hact_pA, LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, Pi.zero_apply]
        by_cases hv : v = 4
        · subst hv
          rcases n with _ | _ | _ | m <;> (ext i <;> eval_raw <;> simp)
        · simp [labelEnd_apply_val, P1Label.src, hv]
    · fin_cases k <;>
      · apply MulOpposite.unop_injective
        simp only [p1LabelBoundary, map_sub, map_mul, MulOpposite.unop_sub, MulOpposite.unop_mul,
          hact_pA, show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hzero_av, zero_mul, sub_self,
          MulOpposite.unop_zero]
  · fin_cases k <;>
    · rw [action_eq_zero_iff]; intro x; funext v
      simp only [p1LabelBoundary, map_sub, map_mul, MulOpposite.unop_sub, MulOpposite.unop_mul,
        hact_pA, LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, Pi.zero_apply]
      by_cases hv : v = 4
      · subst hv
        rcases n with _ | _ | _ | m <;> (ext i <;> eval_raw <;> simp)
      · simp [labelEnd_apply_val, P1Label.src, hv]
  · fin_cases w <;> fin_cases k <;>
    · rw [action_eq_zero_iff]; intro x; funext v
      simp only [p1LabelBoundary, map_sub, map_mul, MulOpposite.unop_sub, MulOpposite.unop_mul,
        hact_pA, LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, Pi.zero_apply]
      by_cases hv : v = 7
      · subst hv
        ext i
        · eval_raw
          split_ifs <;> (try omega) <;> simp
        · eval_raw
      · simp [labelEnd_apply_val, P1Label.src, hv]

private lemma graphRaw_closed_rel2S (withPin : Bool) (n : ℕ) :
    (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R .rel2S) = 0 := by
  have hact_pA : ∀ (m : P1Label) (hm : m.isPin = false),
      ((graphRaw R n).action withPin (pA (withPin := withPin) R m hm)).unop =
        (graphRaw R n).labelEnd m := fun m hm ↦ (graphRaw R n).action_pA withPin m hm
  have hzero_qR : ∀ (w : Fin 2) (k : Fin 2), (graphRaw R n).labelEnd (.qR w k) = 0 := fun w k ↦
    graphRaw_labelEnd_eq_zero R n (.qR w k) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  have hzero_vz : ∀ (w : Fin 2) (k : Fin 4), (graphRaw R n).labelEnd (.vz w k) = 0 := fun w k ↦
    graphRaw_labelEnd_eq_zero R n (.vz w k) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
  have hzero_vzR : ∀ (w : Fin 2) (k : Fin 3), (graphRaw R n).labelEnd (.vzR w k) = 0 := fun w k ↦
    graphRaw_labelEnd_eq_zero R n (.vzR w k) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  rw [action_eq_zero_iff]; intro x; funext v
  simp only [p1LabelBoundary, tele3, tele4, map_sub, map_add, map_mul, MulOpposite.unop_sub,
    MulOpposite.unop_add, MulOpposite.unop_mul, hact_pA, hzero_qR, hzero_vz, hzero_vzR,
    zero_mul, mul_zero, add_zero, sub_zero, LinearMap.sub_apply, LinearMap.add_apply,
    mul_apply_eq_comp, Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
  by_cases hv : v = 7
  · subst hv
    rcases n with _ | _ | _ | m
    · have hz_aR : ∀ k, (graphRaw R 0).labelEnd (.abvR 0 k) = 0 := fun k ↦
        graphRaw_labelEnd_eq_zero R 0 (.abvR 0 k) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
      have hz_bR : ∀ k, (graphRaw R 0).labelEnd (.abvR 1 k) = 0 := fun k ↦
        graphRaw_labelEnd_eq_zero R 0 (.abvR 1 k) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
      have hz_r2 : (graphRaw R 0).labelEnd .rel2 = 0 :=
        graphRaw_labelEnd_eq_zero R 0 .rel2 (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
      simp [hz_aR, hz_bR, hz_r2]
    · have hz_aR : ∀ k, (graphRaw R 1).labelEnd (.abvR 0 k) = 0 := fun k ↦
        graphRaw_labelEnd_eq_zero R 1 (.abvR 0 k) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
      have hz_bR : ∀ k, (graphRaw R 1).labelEnd (.abvR 1 k) = 0 := fun k ↦
        graphRaw_labelEnd_eq_zero R 1 (.abvR 1 k) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
      have hz_r2 : (graphRaw R 1).labelEnd .rel2 = 0 :=
        graphRaw_labelEnd_eq_zero R 1 .rel2 (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
      simp [hz_aR, hz_bR, hz_r2]
    · have hz_aR : ∀ k, (graphRaw R 2).labelEnd (.abvR 0 k) = 0 := fun k ↦
        graphRaw_labelEnd_eq_zero R 2 (.abvR 0 k) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
      have hz_bR : ∀ k, (graphRaw R 2).labelEnd (.abvR 1 k) = 0 := fun k ↦
        graphRaw_labelEnd_eq_zero R 2 (.abvR 1 k) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
      have hz_r2 : (graphRaw R 2).labelEnd .rel2 = 0 :=
        graphRaw_labelEnd_eq_zero R 2 .rel2 (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
      simp [hz_aR, hz_bR, hz_r2]
    · have hz_aR : ∀ k : Fin 4, k.1 ≠ 0 → (graphRaw R (m + 1 + 1 + 1)).labelEnd (.abvR 0 k) = 0 := fun k hk ↦
        graphRaw_labelEnd_eq_zero R (m + 3) (.abvR 0 k) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
          (fun _ ↦ by dsimp [graphAct10]; simp [hk])
      have hz_bR : ∀ k : Fin 4, k.1 ≠ 3 → (graphRaw R (m + 1 + 1 + 1)).labelEnd (.abvR 1 k) = 0 := fun k hk ↦
        graphRaw_labelEnd_eq_zero R (m + 3) (.abvR 1 k) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
          (fun _ ↦ by dsimp [graphAct10]; simp [hk])
      simp only [hz_aR 1 (by decide), hz_aR 2 (by decide), hz_aR 3 (by decide),
        hz_bR 0 (by decide), hz_bR 1 (by decide), hz_bR 2 (by decide),
        LinearMap.zero_apply, map_zero, Pi.zero_apply]
      ext i
      · have hi_lt : i.1 < m + 7 := i.2
        eval_raw
        by_cases hi3 : i.1 = 3
        · rcases m with _ | m'
          · simp [hi3, mkLM_apply]
          · simp [hi3, mkLM_apply]
        · by_cases him : i.1 = m + 3
          · rcases m with _ | m'
            · omega
            · simp [him, mkLM_apply]
          · split_ifs <;> (try omega)
            · have heq : m + 2 - i.1 + 1 = m + 2 - (i.1 - 1) := by omega
              simp [heq]
            all_goals simp
      · eval_raw
  · simp [labelEnd_apply_val, P1Label.src, hv]

private lemma graphRaw_closed_rel5S (withPin : Bool) (n : ℕ) (k : Fin 6) :
    (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R (.rel5S k)) = 0 := by
  have hact_pA : ∀ (m : P1Label) (hm : m.isPin = false),
      ((graphRaw R n).action withPin (pA (withPin := withPin) R m hm)).unop =
        (graphRaw R n).labelEnd m := fun m hm ↦ (graphRaw R n).action_pA withPin m hm
  have hzero_cR : ∀ j : Fin 5, (graphRaw R n).labelEnd (.cR j) = 0 := fun j ↦
    graphRaw_labelEnd_eq_zero R n (.cR j) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  have hzero_rel5 : ∀ j : Fin 4, (graphRaw R n).labelEnd (.rel5 j) = 0 := fun j ↦
    graphRaw_labelEnd_eq_zero R n (.rel5 j) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  have hzero_iotaRX : (graphRaw R n).labelEnd .iotaRX = 0 :=
    graphRaw_labelEnd_eq_zero R n .iotaRX (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  fin_cases k <;>
  · rw [action_eq_zero_iff]; intro x; funext v
    simp only [p1LabelBoundary, spa0, spa1, spa2, map_sub, map_add, map_neg, map_mul,
      MulOpposite.unop_sub, MulOpposite.unop_add, MulOpposite.unop_neg, MulOpposite.unop_mul,
      hact_pA, hzero_rel5, hzero_cR, hzero_iotaRX, zero_mul, mul_zero, neg_zero, add_zero,
      sub_zero, zero_sub, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
      mul_apply_eq_comp, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    by_cases hv : v = 5
    · subst hv
      rcases n with _ | _ | _ | m
      · ext i <;> (eval_raw; try simp)
      · ext i <;> (eval_raw; try simp)
      · ext i <;> (eval_raw; try simp)
      · have hz_h0 : (graphRaw R (m + 1 + 1 + 1)).labelEnd .h0 = 0 :=
          graphRaw_labelEnd_eq_zero R (m + 3) .h0 (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
        have hz_iRY : (graphRaw R (m + 1 + 1 + 1)).labelEnd .iotaRY = 0 :=
          graphRaw_labelEnd_eq_zero R (m + 3) .iotaRY (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
        have hz_abv0 : ∀ j, (graphRaw R (m + 1 + 1 + 1)).labelEnd (.abv 0 j) = 0 := fun j ↦
          graphRaw_labelEnd_eq_zero R (m + 3) (.abv 0 j) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
        (try simp only [hz_h0, hz_iRY, hz_abv0, LinearMap.zero_apply, map_zero, Pi.zero_apply,
          zero_add, add_zero, sub_zero, zero_sub, neg_zero])
        all_goals (ext i <;> eval_raw <;> simp [mkLM_apply, dualMulX_apply])
    · simp [labelEnd_apply_val, P1Label.src, hv]

private lemma graphRaw_closed_rel5 (withPin : Bool) (n : ℕ) :
    (∀ k, (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R (.rel5 k)) = 0) ∧
    (∀ k, (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R (.rel5S k)) = 0) := by
  have hact_pA : ∀ (m : P1Label) (hm : m.isPin = false),
      ((graphRaw R n).action withPin (pA (withPin := withPin) R m hm)).unop =
        (graphRaw R n).labelEnd m := fun m hm ↦ (graphRaw R n).action_pA withPin m hm
  refine ⟨fun k ↦ ?_, graphRaw_closed_rel5S R withPin n⟩
  fin_cases k <;>
  · rw [action_eq_zero_iff]; intro x; funext v
    simp only [p1LabelBoundary, pa0, pa1, map_sub, map_mul, MulOpposite.unop_sub,
      MulOpposite.unop_mul, hact_pA, LinearMap.sub_apply, mul_apply_eq_comp,
      Pi.sub_apply, Pi.zero_apply]
    by_cases hv : v = 5
    · subst hv
      rcases n with _ | _ | _ | m <;> (ext i <;> eval_raw <;> simp)
    · simp [labelEnd_apply_val, P1Label.src, hv]

private lemma graphRaw_closed_rel6S (withPin : Bool) (n : ℕ) (k : Fin 5) :
    (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R (.rel6S k)) = 0 := by
  have hact_pA : ∀ (m : P1Label) (hm : m.isPin = false),
      ((graphRaw R n).action withPin (pA (withPin := withPin) R m hm)).unop =
        (graphRaw R n).labelEnd m := fun m hm ↦ (graphRaw R n).action_pA withPin m hm
  have hzero_mnR : ∀ (w : Fin 2) (b : Bool), (graphRaw R n).labelEnd (.mnR w b) = 0 := fun w b ↦
    graphRaw_labelEnd_eq_zero R n (.mnR w b) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  have hzero_av : ∀ j : Fin 3, (graphRaw R n).labelEnd (.abv 2 j) = 0 := fun j ↦
    graphRaw_labelEnd_eq_zero R n (.abv 2 j) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
  have hzero_avR : ∀ j : Fin 4, (graphRaw R n).labelEnd (.abvR 2 j) = 0 := fun j ↦
    graphRaw_labelEnd_eq_zero R n (.abvR 2 j) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  have hzero_rel6 : ∀ j : Fin 3, (graphRaw R n).labelEnd (.rel6 j) = 0 := fun j ↦
    graphRaw_labelEnd_eq_zero R n (.rel6 j) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  have hzero_iotaRX : (graphRaw R n).labelEnd .iotaRX = 0 :=
    graphRaw_labelEnd_eq_zero R n .iotaRX (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  fin_cases k <;>
  · rw [action_eq_zero_iff]; intro x; funext v
    simp only [p1LabelBoundary, spa0, spa1, spa2, map_sub, map_add, map_neg, map_mul,
      MulOpposite.unop_sub, MulOpposite.unop_add, MulOpposite.unop_neg, MulOpposite.unop_mul,
      hact_pA, hzero_rel6, hzero_av, hzero_avR, hzero_mnR, hzero_iotaRX,
      sub_zero, zero_mul, mul_zero, neg_zero, add_zero, zero_sub,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, mul_apply_eq_comp,
      Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    by_cases hv : v = 5
    · subst hv
      rcases n with _ | _ | _ | m
      · ext i <;> (eval_raw; try simp)
      · ext i <;> (eval_raw; try simp)
      · ext i <;> (eval_raw; try simp)
      · have hz_h0 : (graphRaw R (m + 1 + 1 + 1)).labelEnd .h0 = 0 :=
          graphRaw_labelEnd_eq_zero R (m + 3) .h0 (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
        have hz_iRY : (graphRaw R (m + 1 + 1 + 1)).labelEnd .iotaRY = 0 :=
          graphRaw_labelEnd_eq_zero R (m + 3) .iotaRY (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
        have hz_abv0 : ∀ j, (graphRaw R (m + 1 + 1 + 1)).labelEnd (.abv 0 j) = 0 := fun j ↦
          graphRaw_labelEnd_eq_zero R (m + 3) (.abv 0 j) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
        have hz_aR : ∀ j : Fin 4, j.1 ≠ 0 → (graphRaw R (m + 1 + 1 + 1)).labelEnd (.abvR 0 j) = 0 := fun j hj ↦
          graphRaw_labelEnd_eq_zero R (m + 3) (.abvR 0 j) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
            (fun _ ↦ by dsimp [graphAct10]; simp [hj])
        (try simp only [hz_h0, hz_iRY, hz_abv0, hz_aR 1 (by decide), hz_aR 2 (by decide), hz_aR 3 (by decide),
          LinearMap.zero_apply, map_zero, Pi.zero_apply, zero_add, add_zero, sub_zero, zero_sub, neg_zero])
        all_goals (ext i <;> eval_raw <;> simp [mkLM_apply, dualMulX_apply])
    · simp [labelEnd_apply_val, P1Label.src, hv]

private lemma graphRaw_closed_rel6 (withPin : Bool) (n : ℕ) :
    (∀ k, (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R (.rel6 k)) = 0) ∧
    (∀ k, (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R (.rel6S k)) = 0) := by
  have hact_pA : ∀ (m : P1Label) (hm : m.isPin = false),
      ((graphRaw R n).action withPin (pA (withPin := withPin) R m hm)).unop =
        (graphRaw R n).labelEnd m := fun m hm ↦ (graphRaw R n).action_pA withPin m hm
  have hzero_mn : ∀ w : Fin 2, (graphRaw R n).labelEnd (.mn w) = 0 := fun w ↦
    graphRaw_labelEnd_eq_zero R n (.mn w) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
  have hzero_av : ∀ k : Fin 3, (graphRaw R n).labelEnd (.abv 2 k) = 0 := fun k ↦
    graphRaw_labelEnd_eq_zero R n (.abv 2 k) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
  refine ⟨fun k ↦ ?_, graphRaw_closed_rel6S R withPin n⟩
  fin_cases k <;>
  · rw [action_eq_zero_iff]; intro x; funext v
    simp only [p1LabelBoundary, pa0, pa1, map_sub, map_add, map_mul, MulOpposite.unop_sub,
      MulOpposite.unop_add, MulOpposite.unop_mul, hact_pA, hzero_av, hzero_mn,
      zero_mul, mul_zero, add_zero, sub_zero, LinearMap.sub_apply, mul_apply_eq_comp,
      Pi.sub_apply, Pi.zero_apply]
    by_cases hv : v = 5
    · subst hv
      rcases n with _ | _ | _ | m <;> (ext i <;> eval_raw <;> simp)
    · simp [labelEnd_apply_val, P1Label.src, hv]

private lemma graphRaw_closed_rel1_to_6 (withPin : Bool) (n : ℕ) :
    (∀ k, (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R (.rel1 k)) = 0) ∧
    (∀ k, (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R (.rel1S k)) = 0) ∧
    (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R .rel2) = 0 ∧
    (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R .rel2S) = 0 ∧
    (∀ k, (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R (.rel5 k)) = 0) ∧
    (∀ k, (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R (.rel5S k)) = 0) ∧
    (∀ k, (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R (.rel6 k)) = 0) ∧
    (∀ k, (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R (.rel6S k)) = 0) := by
  have hact_pA : ∀ (m : P1Label) (hm : m.isPin = false),
      ((graphRaw R n).action withPin (pA (withPin := withPin) R m hm)).unop =
        (graphRaw R n).labelEnd m := fun m hm ↦ (graphRaw R n).action_pA withPin m hm
  have hzero_cR : ∀ k : Fin 5, (graphRaw R n).labelEnd (.cR k) = 0 := fun k ↦
    graphRaw_labelEnd_eq_zero R n (.cR k) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  have hzero_vz : ∀ (w : Fin 2) (k : Fin 4), (graphRaw R n).labelEnd (.vz w k) = 0 := fun w k ↦
    graphRaw_labelEnd_eq_zero R n (.vz w k) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
  have hzero_rel1 : ∀ k : Fin 3, (graphRaw R n).labelEnd (.rel1 k) = 0 := fun k ↦
    graphRaw_labelEnd_eq_zero R n (.rel1 k) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_, graphRaw_closed_rel2S R withPin n,
    (graphRaw_closed_rel5 R withPin n).1, (graphRaw_closed_rel5 R withPin n).2,
    (graphRaw_closed_rel6 R withPin n).1, (graphRaw_closed_rel6 R withPin n).2⟩
  · -- rel1
    fin_cases k <;>
    · rw [action_eq_zero_iff]; intro x; funext v
      simp only [p1LabelBoundary, map_mul, MulOpposite.unop_mul, hact_pA, mul_apply_eq_comp,
        Pi.zero_apply]
      by_cases hv : v = 4
      · subst hv
        rcases n with _ | _ | _ | m <;> (ext i <;> eval_raw <;> simp)
      · simp [labelEnd_apply_val, P1Label.src, hv]
  · -- rel1S
    fin_cases k <;>
    · rw [action_eq_zero_iff]; intro x; funext v
      simp only [p1LabelBoundary, map_sub, map_add, map_neg, map_mul, MulOpposite.unop_sub,
        MulOpposite.unop_add, MulOpposite.unop_neg, MulOpposite.unop_mul, hact_pA,
        hzero_rel1, hzero_cR, zero_mul, add_zero, sub_zero, zero_sub,
        LinearMap.neg_apply, mul_apply_eq_comp, Pi.neg_apply, Pi.zero_apply]
      by_cases hv : v = 4
      · subst hv
        rcases n with _ | _ | _ | m <;> (ext i <;> eval_raw <;> simp)
      · simp [labelEnd_apply_val, P1Label.src, hv]
  · -- rel2
    rw [action_eq_zero_iff]; intro x; funext v
    simp only [p1LabelBoundary, dot3, dot4, map_sub, map_add, map_mul, MulOpposite.unop_sub,
      MulOpposite.unop_add, MulOpposite.unop_mul, hact_pA, hzero_vz, zero_mul, add_zero, sub_zero,
      LinearMap.add_apply, mul_apply_eq_comp, Pi.add_apply, Pi.zero_apply]
    by_cases hv : v = 6
    · subst hv
      rcases n with _ | _ | _ | m
      · ext i
        · fin_cases i <;> (eval_raw; simp)
        · eval_raw
      · ext i
        · fin_cases i <;> (eval_raw; simp)
        · eval_raw
      · ext i
        · fin_cases i <;> (eval_raw; simp)
        · eval_raw
      · ext i <;> eval_raw
    · simp [labelEnd_apply_val, P1Label.src, hv]

private lemma graphRaw_closed_rel7_base (withPin : Bool) (n : ℕ) :
    (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R .rel7_1) = 0 ∧
    (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R .rel7_0) = 0 := by
  have hact_pA : ∀ (m : P1Label) (hm : m.isPin = false),
      ((graphRaw R n).action withPin (pA (withPin := withPin) R m hm)).unop =
        (graphRaw R n).labelEnd m := fun m hm ↦ (graphRaw R n).action_pA withPin m hm
  have hzero_mn : ∀ w : Fin 2, (graphRaw R n).labelEnd (.mn w) = 0 := fun w ↦
    graphRaw_labelEnd_eq_zero R n (.mn w) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
  refine ⟨?_, ?_⟩
  · -- rel7_1
    rw [action_eq_zero_iff]; intro x; funext v
    simp only [p1LabelBoundary, dot3, pb0, pb1, map_sub, map_add, map_mul, MulOpposite.unop_sub,
      MulOpposite.unop_add, MulOpposite.unop_mul, hact_pA, hzero_mn, mul_zero, sub_zero,
      LinearMap.add_apply, mul_apply_eq_comp, Pi.add_apply, Pi.zero_apply]
    by_cases hv : v = 6
    · subst hv
      rcases n with _ | _ | _ | m
      · ext i
        · fin_cases i <;> (eval_raw; simp)
        · eval_raw
      · ext i
        · fin_cases i <;> (eval_raw; simp)
        · eval_raw
      · ext i <;> eval_raw
      · ext i <;> eval_raw
    · simp [labelEnd_apply_val, P1Label.src, hv]
  · -- rel7_0
    rw [action_eq_zero_iff]; intro x; funext v
    simp only [p1LabelBoundary, dot3, pb0, map_add, map_mul, MulOpposite.unop_add,
      MulOpposite.unop_mul, hact_pA, LinearMap.add_apply, mul_apply_eq_comp,
      Pi.add_apply, Pi.zero_apply]
    by_cases hv : v = 6
    · subst hv
      rcases n with _ | _ | _ | m
      · ext i
        · fin_cases i <;> (eval_raw; simp)
        · eval_raw
      · ext i <;> eval_raw
      · ext i <;> eval_raw
      · ext i <;> eval_raw
    · simp [labelEnd_apply_val, P1Label.src, hv]

private lemma graphRaw_closed_rel7S_false (withPin : Bool) (n : ℕ) :
    (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R (.rel7S false)) = 0 := by
  have hact_pA : ∀ (m : P1Label) (hm : m.isPin = false),
      ((graphRaw R n).action withPin (pA (withPin := withPin) R m hm)).unop =
        (graphRaw R n).labelEnd m := fun m hm ↦ (graphRaw R n).action_pA withPin m hm
  have hzero_mnR : ∀ (w : Fin 2) (b : Bool), (graphRaw R n).labelEnd (.mnR w b) = 0 := fun w b ↦
    graphRaw_labelEnd_eq_zero R n (.mnR w b) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  have hzero_qR : ∀ (w : Fin 2) (k : Fin 2), (graphRaw R n).labelEnd (.qR w k) = 0 := fun w k ↦
    graphRaw_labelEnd_eq_zero R n (.qR w k) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  rw [action_eq_zero_iff]; intro x; funext v
  simp only [p1LabelBoundary, dot3, tele3, pb1, spb0, spb1, map_sub, map_add, map_neg, map_mul,
    MulOpposite.unop_sub, MulOpposite.unop_add, MulOpposite.unop_neg, MulOpposite.unop_mul,
    hact_pA, hzero_qR, hzero_mnR, zero_mul, mul_zero, add_zero,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, mul_apply_eq_comp,
    Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
  by_cases hv : v = 7
  · subst hv
    rcases n with _ | _ | _ | m
    · ext i <;> eval_raw
    · ext i <;> eval_raw
    · have hz_bR : ∀ k : Fin 4, (graphRaw R 2).labelEnd (.abvR 1 k) = 0 := fun k ↦
        graphRaw_labelEnd_eq_zero R 2 (.abvR 1 k) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
      have hz_i00 : (graphRaw R 2).labelEnd .iota00 = 0 :=
        graphRaw_labelEnd_eq_zero R 2 .iota00 (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
      have hz_r71 : (graphRaw R 2).labelEnd .rel7_1 = 0 :=
        graphRaw_labelEnd_eq_zero R 2 .rel7_1 (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
      simp only [hz_bR, hz_i00, hz_r71, LinearMap.zero_apply, map_zero, Pi.zero_apply,
        zero_add, add_zero, sub_zero, neg_zero]
      ext i
      · fin_cases i <;> (eval_raw; simp)
      · eval_raw
    · have hz_abv1 : ∀ k, (graphRaw R (m + 1 + 1 + 1)).labelEnd (.abv 1 k) = 0 := fun k ↦
        graphRaw_labelEnd_eq_zero R (m + 3) (.abv 1 k) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
      have hz_h0 : (graphRaw R (m + 1 + 1 + 1)).labelEnd .h0 = 0 :=
        graphRaw_labelEnd_eq_zero R (m + 3) .h0 (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
      have hz_iRY : (graphRaw R (m + 1 + 1 + 1)).labelEnd .iotaRY = 0 :=
        graphRaw_labelEnd_eq_zero R (m + 3) .iotaRY (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
      have hz_bR : ∀ k : Fin 4, k.1 ≠ 3 → (graphRaw R (m + 1 + 1 + 1)).labelEnd (.abvR 1 k) = 0 := fun k hk ↦
        graphRaw_labelEnd_eq_zero R (m + 3) (.abvR 1 k) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
          (fun _ ↦ by dsimp [graphAct10]; simp [hk])
      simp only [hz_abv1, hz_h0, hz_iRY, hz_bR 0 (by decide), hz_bR 1 (by decide), hz_bR 2 (by decide),
        LinearMap.zero_apply, map_zero, Pi.zero_apply, add_zero, sub_zero, zero_sub, neg_zero]
      ext i
      · have hi_lt : i.1 < m + 7 := i.2
        eval_raw
        by_cases hi : i.1 = m + 6
        · simp only [hi]
          split_ifs <;> (try omega)
          · have heq : (2 * (m + 3) - 1 - (m + 5)) / 2 = m / 2 := by omega
            have hm0 : m % 2 = 0 := by omega
            simp [heq, mkLM_apply, hm0]
          · have hm1 : ¬ m % 2 = 0 := by omega
            simp [mkLM_apply, hm1]
        · split_ifs <;> (try omega)
          · have heq : (2 * (m + 3) - 1 - (i.1 - 1)) / 2 = (2 * (m + 3) - 2 - i.1) / 2 + 1 := by omega
            simp [heq]
          · simp
          · simp
      · eval_raw
  · simp [labelEnd_apply_val, P1Label.src, hv]

private lemma graphRaw_closed_rel7S_true (withPin : Bool) (n : ℕ) :
    (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R (.rel7S true)) = 0 := by
  have hact_pA : ∀ (m : P1Label) (hm : m.isPin = false),
      ((graphRaw R n).action withPin (pA (withPin := withPin) R m hm)).unop =
        (graphRaw R n).labelEnd m := fun m hm ↦ (graphRaw R n).action_pA withPin m hm
  have hzero_mnR : ∀ (w : Fin 2) (b : Bool), (graphRaw R n).labelEnd (.mnR w b) = 0 := fun w b ↦
    graphRaw_labelEnd_eq_zero R n (.mnR w b) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  have hzero_qR : ∀ (w : Fin 2) (k : Fin 2), (graphRaw R n).labelEnd (.qR w k) = 0 := fun w k ↦
    graphRaw_labelEnd_eq_zero R n (.qR w k) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  have hzero_iotaRX : (graphRaw R n).labelEnd .iotaRX = 0 :=
    graphRaw_labelEnd_eq_zero R n .iotaRX (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  rw [action_eq_zero_iff]; intro x; funext v
  simp only [p1LabelBoundary, dot3, tele3, pb0, spb2, map_sub, map_add, map_neg, map_mul,
    MulOpposite.unop_sub, MulOpposite.unop_add, MulOpposite.unop_neg, MulOpposite.unop_mul,
    hact_pA, hzero_qR, hzero_mnR, hzero_iotaRX, zero_mul, mul_zero, neg_zero, add_zero,
    zero_sub, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
    mul_apply_eq_comp, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
  by_cases hv : v = 7
  · subst hv
    rcases n with _ | _ | _ | m
    · ext i <;> eval_raw
    · ext i <;> eval_raw
    · have hz_bR : ∀ k : Fin 4, (graphRaw R 2).labelEnd (.abvR 1 k) = 0 := fun k ↦
        graphRaw_labelEnd_eq_zero R 2 (.abvR 1 k) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
      have hz_i01 : (graphRaw R 2).labelEnd .iota01 = 0 :=
        graphRaw_labelEnd_eq_zero R 2 .iota01 (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
      have hz_r71 : (graphRaw R 2).labelEnd .rel7_1 = 0 :=
        graphRaw_labelEnd_eq_zero R 2 .rel7_1 (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
      simp only [hz_bR, hz_i01, hz_r71, LinearMap.zero_apply, map_zero, Pi.zero_apply,
        add_zero, sub_zero]
      ext i
      · fin_cases i <;> (eval_raw; simp)
      · eval_raw
    · have hz_abv1 : ∀ k, (graphRaw R (m + 1 + 1 + 1)).labelEnd (.abv 1 k) = 0 := fun k ↦
        graphRaw_labelEnd_eq_zero R (m + 3) (.abv 1 k) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
      have hz_h0 : (graphRaw R (m + 1 + 1 + 1)).labelEnd .h0 = 0 :=
        graphRaw_labelEnd_eq_zero R (m + 3) .h0 (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
      have hz_bR : ∀ k : Fin 4, k.1 ≠ 3 → (graphRaw R (m + 1 + 1 + 1)).labelEnd (.abvR 1 k) = 0 := fun k hk ↦
        graphRaw_labelEnd_eq_zero R (m + 3) (.abvR 1 k) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
          (fun _ ↦ by dsimp [graphAct10]; simp [hk])
      simp only [hz_abv1, hz_h0, hz_bR 0 (by decide), hz_bR 1 (by decide), hz_bR 2 (by decide),
        LinearMap.zero_apply, map_zero, Pi.zero_apply, zero_add, add_zero, sub_zero, zero_sub, neg_zero]
      ext i
      · have hi_lt : i.1 < m + 7 := i.2
        eval_raw
        by_cases hi3 : i.1 = 3
        · simp only [hi3]
          have heq : (2 * (m + 3) - 1 - 3) / 2 = m + 1 := by omega
          simp [heq, mkLM_apply, dualMulY_apply]
        · by_cases hi : i.1 = m + 6
          · simp only [hi]
            split_ifs <;> (try omega)
            · have heq : (2 * (m + 3) - 2 - (m + 5)) / 2 = m / 2 := by omega
              have hm1 : m % 2 = 1 := by omega
              simp [heq, mkLM_apply, hm1]
            · have hm0 : ¬ m % 2 = 1 := by omega
              simp [mkLM_apply, hm0]
          · have hlt : i.1 < m + 1 + 1 + 1 + 3 := by omega
            have hne1 : ¬ i.1 - 1 = m + 1 + 1 + 1 + (2 : Fin 3).1 := by omega
            have hne2 : ¬ i.1 - 1 = (2 : Fin 3).1 := by omega
            simp only [hlt, hne1, hne2, ↓reduceDIte, ↓reduceIte]
            by_cases hi0 : i.1 = 0
            · simp [hi0]
            · have hpos : 0 < i.1 := by omega
              simp only [hpos, ↓reduceDIte]
              split_ifs <;> (try omega)
              · have heq : (2 * (m + 3) - 1 - i.1) / 2 = (2 * (m + 3) - 2 - (i.1 - 1)) / 2 := by omega
                simp [heq]
              · simp
      · eval_raw
  · simp [labelEnd_apply_val, P1Label.src, hv]

private lemma graphRaw_closed_rel7 (withPin : Bool) (n : ℕ) :
    (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R .rel7_1) = 0 ∧
    (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R .rel7_0) = 0 ∧
    (∀ isX, (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R (.rel7S isX)) = 0) :=
  ⟨(graphRaw_closed_rel7_base R withPin n).1, (graphRaw_closed_rel7_base R withPin n).2,
    fun isX ↦ by cases isX with
      | false => exact graphRaw_closed_rel7S_false R withPin n
      | true => exact graphRaw_closed_rel7S_true R withPin n⟩

/-- Every arrow boundary of `p1Data R withPin` acts by zero on `graphRaw R n`. -/
theorem graphRaw_closed (withPin : Bool) (n : ℕ) :
    ∀ l : P1Label, (withPin = true ∨ l.isPin = false) →
      (graphRaw R n).action withPin (p1LabelBoundary (withPin := withPin) R l) = 0 := by
  intro l _
  have hact_pA : ∀ (m : P1Label) (hm : m.isPin = false),
      ((graphRaw R n).action withPin (pA (withPin := withPin) R m hm)).unop =
        (graphRaw R n).labelEnd m := fun m hm ↦ (graphRaw R n).action_pA withPin m hm
  have hzero_mn : ∀ w : Fin 2, (graphRaw R n).labelEnd (.mn w) = 0 := fun w ↦
    graphRaw_labelEnd_eq_zero R n (.mn w) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
  have hzero_mnR : ∀ (w : Fin 2) (b : Bool), (graphRaw R n).labelEnd (.mnR w b) = 0 := fun w b ↦
    graphRaw_labelEnd_eq_zero R n (.mnR w b) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  have hzero_av : ∀ k : Fin 3, (graphRaw R n).labelEnd (.abv 2 k) = 0 := fun k ↦
    graphRaw_labelEnd_eq_zero R n (.abv 2 k) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
  have hzero_avR : ∀ k : Fin 4, (graphRaw R n).labelEnd (.abvR 2 k) = 0 := fun k ↦
    graphRaw_labelEnd_eq_zero R n (.abvR 2 k) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  have hzero_vz : ∀ (w : Fin 2) (k : Fin 4), (graphRaw R n).labelEnd (.vz w k) = 0 := fun w k ↦
    graphRaw_labelEnd_eq_zero R n (.vz w k) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by dsimp [P1Label.deg] at h; omega)
  have hzero_vzR : ∀ (w : Fin 2) (k : Fin 3), (graphRaw R n).labelEnd (.vzR w k) = 0 := fun w k ↦
    graphRaw_labelEnd_eq_zero R n (.vzR w k) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  have hzero_rel3 : ∀ k : Fin 2, (graphRaw R n).labelEnd (.rel3 k) = 0 := fun k ↦
    graphRaw_labelEnd_eq_zero R n (.rel3 k) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  have hzero_rel4 : ∀ k : Fin 3, (graphRaw R n).labelEnd (.rel4 k) = 0 := fun k ↦
    graphRaw_labelEnd_eq_zero R n (.rel4 k) (fun h ↦ by dsimp [P1Label.deg] at h; omega) (fun _ ↦ rfl)
  have ht_eq_g : (graphRaw R n).labelEnd .g = (graphRaw R n).labelEnd .t := by
    apply LinearMap.ext; intro x; funext w
    by_cases hw : w = 5
    · subst hw; rfl
    · simp [P1ZeroDiffRaw.labelEnd, P1Label.src, hw]
  have hdeg_le_neg2 : ∀ a : pathAlgebra R (P1V withPin),
      a ∈ gradeBy R (p1DiagDeg (withPin := withPin)) (-2) →
      (graphRaw R n).action withPin a = 0 := fun a ha ↦ by
    rw [action_eq_zero_iff]
    intro x
    rw [← (graphRaw R n).part0_add_part1 x, map_add]
    have h0 := (graphRaw R n).action_maps_deg withPin 0 (-2) ((graphRaw R n).part0 x) a
      ((graphRaw R n).part0_mem x) ha
    have h1 := (graphRaw R n).action_maps_deg withPin 1 (-2) ((graphRaw R n).part1 x) a
      ((graphRaw R n).part1_mem x) ha
    rw [(graphRaw R n).degSub_eq_bot (by omega) (by omega), Submodule.mem_bot] at h0 h1
    rw [h0, h1, add_zero]
  cases l with
  | kron _ _ | h1 | iota1 | iota00 | iota01 | abv _ _ | c _ | mn _ | t | g | q _ _ | vz _ _ =>
    exact map_zero _
  | rel4W =>
    exact hdeg_le_neg2 _ (p1LabelBoundary_spec (withPin := withPin) R .rel4W).deg
  | eta =>
    apply MulOpposite.unop_injective
    simp only [p1LabelBoundary, map_sub, MulOpposite.unop_sub, hact_pA, ht_eq_g, sub_self,
      MulOpposite.unop_zero]
  | mnR w isX =>
    cases isX <;>
    · apply MulOpposite.unop_injective
      simp only [p1LabelBoundary, map_mul, MulOpposite.unop_mul, hact_pA, hzero_mn,
        zero_mul, MulOpposite.unop_zero]
  | vzR w k =>
    fin_cases k <;>
    · apply MulOpposite.unop_injective
      simp only [p1LabelBoundary, map_sub, map_mul, MulOpposite.unop_sub, MulOpposite.unop_mul,
        hact_pA, hzero_vz, mul_zero, sub_self, MulOpposite.unop_zero]
  | rel3 k =>
    fin_cases k <;>
    · apply MulOpposite.unop_injective
      simp only [p1LabelBoundary, map_sub, map_mul, MulOpposite.unop_sub, MulOpposite.unop_mul,
        hact_pA, hzero_av, hzero_mn, zero_mul, sub_self, MulOpposite.unop_zero]
  | rel3S k =>
    fin_cases k <;>
    · apply MulOpposite.unop_injective
      simp only [p1LabelBoundary, map_sub, map_add, map_neg, map_mul, MulOpposite.unop_sub,
        MulOpposite.unop_add, MulOpposite.unop_neg, MulOpposite.unop_mul, hact_pA,
        hzero_rel3, hzero_av, hzero_avR, hzero_mnR, zero_mul, neg_zero, add_zero,
        sub_self, MulOpposite.unop_zero]
  | rel4 k =>
    fin_cases k <;>
    · apply MulOpposite.unop_injective
      simp only [p1LabelBoundary, lhs4, map_sub, map_add, map_mul, MulOpposite.unop_sub,
        MulOpposite.unop_add, MulOpposite.unop_mul, hact_pA, hzero_mn, hzero_vz,
        zero_mul, mul_zero, add_zero, sub_self, MulOpposite.unop_zero]
  | rel4S k =>
    fin_cases k <;>
    · apply MulOpposite.unop_injective
      simp only [p1LabelBoundary, corrS4, map_sub, map_add, map_mul, MulOpposite.unop_sub,
        MulOpposite.unop_add, MulOpposite.unop_mul, hact_pA, hzero_rel4, hzero_mn, hzero_vzR,
        zero_mul, mul_zero, add_zero, sub_self, MulOpposite.unop_zero]
  | rel4U k =>
    fin_cases k <;>
    · apply MulOpposite.unop_injective
      simp only [p1LabelBoundary, corrU4, map_sub, map_add, map_mul, MulOpposite.unop_sub,
        MulOpposite.unop_add, MulOpposite.unop_mul, hact_pA, hzero_rel4, hzero_mnR, hzero_vz,
        zero_mul, mul_zero, add_zero, sub_self, MulOpposite.unop_zero]
  | h0 => exact graphRaw_closed_kron R withPin n .h0 (by simp)
  | iotaR0 => exact graphRaw_closed_kron R withPin n .iotaR0 (by simp)
  | iotaRX => exact graphRaw_closed_kron R withPin n .iotaRX (by simp)
  | iotaRY => exact graphRaw_closed_kron R withPin n .iotaRY (by simp)
  | abvR w k => exact (graphRaw_closed_abv_c_q R withPin n).1 w k
  | cR k => exact (graphRaw_closed_abv_c_q R withPin n).2.1 k
  | qR w k => exact (graphRaw_closed_abv_c_q R withPin n).2.2 w k
  | rel1 k => exact (graphRaw_closed_rel1_to_6 R withPin n).1 k
  | rel1S k => exact (graphRaw_closed_rel1_to_6 R withPin n).2.1 k
  | rel2 => exact (graphRaw_closed_rel1_to_6 R withPin n).2.2.1
  | rel2S => exact (graphRaw_closed_rel1_to_6 R withPin n).2.2.2.1
  | rel5 k => exact (graphRaw_closed_rel1_to_6 R withPin n).2.2.2.2.1 k
  | rel5S k => exact (graphRaw_closed_rel1_to_6 R withPin n).2.2.2.2.2.1 k
  | rel6 k => exact (graphRaw_closed_rel1_to_6 R withPin n).2.2.2.2.2.2.1 k
  | rel6S k => exact (graphRaw_closed_rel1_to_6 R withPin n).2.2.2.2.2.2.2 k
  | rel7_1 => exact (graphRaw_closed_rel7 R withPin n).1
  | rel7_0 => exact (graphRaw_closed_rel7 R withPin n).2.1
  | rel7S isX => exact (graphRaw_closed_rel7 R withPin n).2.2 isX

/-- The graph module `L_n` over `A = p1PinFD R` (Definition 3.3). -/
def graphModPin (n : ℕ) : DifferentialGradedModule.{0, 0, 0} (p1PinFD R).toDGA :=
  (graphRaw R n).toDGMod true (graphRaw_closed R true n)

/-- The graph module `L_n` over `A₀ = p1DiagFD R` (Definition 3.3). -/
def graphModDiag (n : ℕ) : DifferentialGradedModule.{0, 0, 0} (p1DiagFD R).toDGA :=
  (graphRaw R n).toDGMod false (graphRaw_closed R false n)

/-- `L_n` over `A` is supported in degrees `{0, 1}`. -/
lemma graphModPin_grading_eq_bot (n : ℕ) {q : ℤ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    (graphModPin R n).grading q = ⊥ :=
  (graphRaw R n).degSub_eq_bot hq0 hq1

/-- `L_n` over `A₀` is supported in degrees `{0, 1}`. -/
lemma graphModDiag_grading_eq_bot (n : ℕ) {q : ℤ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    (graphModDiag R n).grading q = ⊥ :=
  (graphRaw R n).degSub_eq_bot hq0 hq1

/-- `L_n` over `A` is finite free over `R`. -/
instance instModuleFiniteGraphModPin (n : ℕ) : Module.Finite R (graphModPin R n).M :=
  (graphRaw R n).instModuleFiniteCarrier

instance instModuleFreeGraphModPin (n : ℕ) : Module.Free R (graphModPin R n).M :=
  (graphRaw R n).instModuleFreeCarrier

instance instModuleFiniteGraphModDiag (n : ℕ) : Module.Finite R (graphModDiag R n).M :=
  (graphRaw R n).instModuleFiniteCarrier

instance instModuleFreeGraphModDiag (n : ℕ) : Module.Free R (graphModDiag R n).M :=
  (graphRaw R n).instModuleFreeCarrier

/-- Restricting `graphModPin R n` along `p1ForgetHom R : A₀ → A` is strictly isomorphic
to `graphModDiag R n`. -/
def restrictForgetGraphModIso (n : ℕ) :
    restrictScalars (p1ForgetHom R) (graphModPin R n) ≅ graphModDiag R n := by
  let idFun : (restrictScalars (p1ForgetHom R) (graphModPin R n)).M →ₗ[R] (graphModDiag R n).M :=
    LinearMap.id
  have hact : ∀ (a : pathAlgebra R (P1V false)),
      (graphRaw R n).action true (p1ForgetAlgHom R a) = (graphRaw R n).action false a := by
    intro a
    have hspan : a ∈ Submodule.span R (Set.range (pathAlgebraBasis R (P1V false))) := by
      rw [(pathAlgebraBasis R (P1V false)).span_eq]; trivial
    refine Submodule.span_induction
      (p := fun b _ ↦ (graphRaw R n).action true (p1ForgetAlgHom R b) = (graphRaw R n).action false b)
      ?_ (by simp)
      (fun u v _ _ hu hv ↦ by simp only [map_add, hu, hv])
      (fun r u _ hu ↦ by simp only [map_smul, hu]) hspan
    rintro _ ⟨⟨i, j, p⟩, rfl⟩
    rw [coe_pathAlgebraBasis]; dsimp only
    induction p with
    | nil =>
      rw [← vertexIdempotent_eq_ofPath, p1ForgetAlgHom_vertexIdempotent]
      apply MulOpposite.unop_injective
      rw [(graphRaw R n).action_vertexIdempotent, (graphRaw R n).action_vertexIdempotent]
      rfl
    | @cons j k p e ih =>
      have hsplit : (ofPath ⟨i, k, p.cons e⟩ : pathAlgebra R (P1V false)) =
          ofArrow (k := R) e * ofPath ⟨i, j, p⟩ := by
        rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl
      rw [hsplit, map_mul, map_mul, map_mul, ih]
      congr 1
      apply MulOpposite.unop_injective
      rw [p1ForgetAlgHom_ofArrow, (graphRaw R n).action_ofArrow, (graphRaw R n).action_ofArrow]
      rfl
  refine
    { hom :=
        { toFun := idFun
          map_smul := fun x a ↦ congrArg (fun φ ↦ φ.unop x) (hact a)
          map_grading := fun _ _ hx ↦ hx
          map_d := rfl }
      inv :=
        { toFun := idFun
          map_smul := fun x a ↦ congrArg (fun φ ↦ φ.unop x) (hact a).symm
          map_grading := fun _ _ hx ↦ hx
          map_d := rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }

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

/-- Uniformly bounded finite vertex-cell resolution of `graphModPin ℤ n` (`L_n` over `A_ℤ`):
lives in degrees `≤ 1` for every `n : ℕ`. -/
theorem exists_graphResPin (n : ℕ) :
    ∃ (P : DifferentialGradedModule.{0, 0, 0} (p1PinFD ℤ).toDGA)
      (q : P ⟶ graphModPin ℤ n),
      (p1PinFD ℤ).HasFiniteVertexCell P ∧
      (∀ j : ℤ, 1 < j → P.grading j = ⊥) ∧
      QuasiIso ((forgetToCochainComplex (p1PinFD ℤ).toDGA).map q) := by
  let M1 := DifferentialGradedModule.shift (graphModPin ℤ n) 1
  have hM1_fin : Module.Finite ℤ M1.M := instModuleFiniteGraphModPin ℤ n
  have hM1_nonpos : (p1PinFD ℤ).IsNonposMod M1 := fun q hq ↦
    graphModPin_grading_eq_bot ℤ n (by omega) (by omega)
  have hM1_bdd : ∀ q : ℤ, (q < -1 ∨ 0 < q) → M1.grading q = ⊥ := fun q hq ↦
    graphModPin_grading_eq_bot ℤ n (by omega) (by omega)
  have hA_nonpos : ∀ q : ℤ, 0 < q → (p1PinFD ℤ).toDGA.grading q = ⊥ := fun q hq ↦
    (instP1PinFDSupported ℤ).grading_eq_bot q (Or.inr hq)
  obtain ⟨Y, f, hYcell, hYnp, hYq⟩ :=
    (p1PinFD ℤ).exists_nonpos_finiteVertexCell_qiso hA_nonpos M1
      (hasBoundedFGCohomology_of_finite_bdd (p1PinFD ℤ) M1 hM1_fin (-1) 0 hM1_bdd)
      hM1_nonpos.noPosCohom
  let P := DifferentialGradedModule.shift Y (-1)
  let e : DifferentialGradedModule.shift M1 (-1) ≅ graphModPin ℤ n :=
    { hom :=
        { toFun := LinearMap.id
          map_smul := fun _ _ ↦ rfl
          map_grading := fun q x hx ↦ by
            have hx' : x ∈ (graphModPin ℤ n).grading (q + -1 + 1) := hx
            rwa [show q + -1 + 1 = q by omega] at hx'
          map_d := LinearMap.ext fun _ ↦ by
            change (-1 : ℤ) • ((-1 : ℤ) • (0 : (graphModPin ℤ n).M)) = 0; simp }
      inv :=
        { toFun := LinearMap.id
          map_smul := fun _ _ ↦ rfl
          map_grading := fun q x hx ↦ by
            change x ∈ (graphModPin ℤ n).grading (q + -1 + 1)
            rwa [show q + -1 + 1 = q by omega]
          map_d := LinearMap.ext fun _ ↦ by
            change (0 : (graphModPin ℤ n).M) = (-1 : ℤ) • ((-1 : ℤ) • (0 : (graphModPin ℤ n).M)); simp }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  refine ⟨P, DifferentialGradedModule.shiftMap f (-1) ≫ e.hom, hYcell.shift (-1),
    fun j hj ↦ hYnp (j + -1) (by omega), ?_⟩
  have hq1 : QuasiIso ((forgetToCochainComplex (p1PinFD ℤ).toDGA).map
      (DifferentialGradedModule.shiftMap f (-1))) :=
    quasiIso_shiftMap_of_quasiIso f (-1) hYq
  have hq2 : QuasiIso ((forgetToCochainComplex (p1PinFD ℤ).toDGA).map e.hom) := by
    have : IsIso ((forgetToCochainComplex (p1PinFD ℤ).toDGA).map e.hom) :=
      inferInstanceAs (IsIso ((forgetToCochainComplex (p1PinFD ℤ).toDGA).mapIso e).hom)
    infer_instance
  rw [Functor.map_comp]
  exact quasiIso_comp _ _

/-- Uniformly bounded finite vertex-cell resolution of `graphModDiag ℤ n` (`L_n` over `(A₀)_ℤ`):
lives in degrees `≤ 1` for every `n : ℕ`. -/
theorem exists_graphResDiag (n : ℕ) :
    ∃ (P : DifferentialGradedModule.{0, 0, 0} (p1DiagFD ℤ).toDGA)
      (q : P ⟶ graphModDiag ℤ n),
      (p1DiagFD ℤ).HasFiniteVertexCell P ∧
      (∀ j : ℤ, 1 < j → P.grading j = ⊥) ∧
      QuasiIso ((forgetToCochainComplex (p1DiagFD ℤ).toDGA).map q) := by
  let M1 := DifferentialGradedModule.shift (graphModDiag ℤ n) 1
  have hM1_fin : Module.Finite ℤ M1.M := instModuleFiniteGraphModDiag ℤ n
  have hM1_nonpos : (p1DiagFD ℤ).IsNonposMod M1 := fun q hq ↦
    graphModDiag_grading_eq_bot ℤ n (by omega) (by omega)
  have hM1_bdd : ∀ q : ℤ, (q < -1 ∨ 0 < q) → M1.grading q = ⊥ := fun q hq ↦
    graphModDiag_grading_eq_bot ℤ n (by omega) (by omega)
  have hA_nonpos : ∀ q : ℤ, 0 < q → (p1DiagFD ℤ).toDGA.grading q = ⊥ := fun q hq ↦
    (instP1DiagFDSupported ℤ).grading_eq_bot q (Or.inr hq)
  obtain ⟨Y, f, hYcell, hYnp, hYq⟩ :=
    (p1DiagFD ℤ).exists_nonpos_finiteVertexCell_qiso hA_nonpos M1
      (hasBoundedFGCohomology_of_finite_bdd (p1DiagFD ℤ) M1 hM1_fin (-1) 0 hM1_bdd)
      hM1_nonpos.noPosCohom
  let P := DifferentialGradedModule.shift Y (-1)
  let e : DifferentialGradedModule.shift M1 (-1) ≅ graphModDiag ℤ n :=
    { hom :=
        { toFun := LinearMap.id
          map_smul := fun _ _ ↦ rfl
          map_grading := fun q x hx ↦ by
            have hx' : x ∈ (graphModDiag ℤ n).grading (q + -1 + 1) := hx
            rwa [show q + -1 + 1 = q by omega] at hx'
          map_d := LinearMap.ext fun _ ↦ by
            change (-1 : ℤ) • ((-1 : ℤ) • (0 : (graphModDiag ℤ n).M)) = 0; simp }
      inv :=
        { toFun := LinearMap.id
          map_smul := fun _ _ ↦ rfl
          map_grading := fun q x hx ↦ by
            change x ∈ (graphModDiag ℤ n).grading (q + -1 + 1)
            rwa [show q + -1 + 1 = q by omega]
          map_d := LinearMap.ext fun _ ↦ by
            change (0 : (graphModDiag ℤ n).M) = (-1 : ℤ) • ((-1 : ℤ) • (0 : (graphModDiag ℤ n).M)); simp }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  refine ⟨P, DifferentialGradedModule.shiftMap f (-1) ≫ e.hom, hYcell.shift (-1),
    fun j hj ↦ hYnp (j + -1) (by omega), ?_⟩
  have hq1 : QuasiIso ((forgetToCochainComplex (p1DiagFD ℤ).toDGA).map
      (DifferentialGradedModule.shiftMap f (-1))) :=
    quasiIso_shiftMap_of_quasiIso f (-1) hYq
  have hq2 : QuasiIso ((forgetToCochainComplex (p1DiagFD ℤ).toDGA).map e.hom) := by
    have : IsIso ((forgetToCochainComplex (p1DiagFD ℤ).toDGA).map e.hom) :=
      inferInstanceAs (IsIso ((forgetToCochainComplex (p1DiagFD ℤ).toDGA).mapIso e).hom)
    infer_instance
  rw [Functor.map_comp]
  exact quasiIso_comp _ _

end GraphModules

end IntegralARC.ProjectiveLine
