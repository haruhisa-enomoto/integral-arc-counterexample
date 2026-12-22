/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.Kronecker
public import IntegralARC.Lift.KroneckerTwoArrow

/-!
# Projective resolutions and `RHom` of line bundles on `ℙ¹_R`

For any commutative ring `R : Type 0`, this module establishes:

1. Explicit 4-coordinate decomposition of `pathAlgebra R (Fin 2)` (`e₀, e₁, X, Y`)
   and DG isomorphisms `e₀ K_R ≅ 𝒪(0)` (`vertexProj0Iso`) and `e₁ K_R ≅ 𝒪(-1)` (`vertexProj1Iso`).
2. Canonical morphisms `vertexProj0ToRep`, `vertexProj1ToRep` into any degree-0 representation
   `p1KronRep R 0 actX actY`, compatible with `kronLeftMul R p1X` and `kronLeftMul R p1Y`.
3. Exactness of the 2-term projective resolutions `lineBundleRes R j ⟶ lineBundle R j`
   (`lineBundleResMap`, `lineBundleResMap_quasiIso`) for every `j : ℤ`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TauCeti TauCeti.PathAlgebra MulOpposite
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
open IntegralARC.Lift

attribute [local instance] p1Quiver
attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

local instance (priority := high) dgModModuleHighP1H {R : Type} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) dgaModuleHighP1H {R : Type} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) :
    Module R A.A := A.isAlg.toModule

/-! ## Section 1: Explicit 4-coordinate basis of `pathAlgebra R (Fin 2)` and vertex projectives -/

section Coordinates

variable (R : Type) [CommRing R]

/-- The four total paths of the Kronecker quiver `p1Quiver`. -/
def p1Path0 : TauCeti.Quiver.TotalPath (Fin 2) := ⟨0, 0, Quiver.Path.nil⟩
def p1Path1 : TauCeti.Quiver.TotalPath (Fin 2) := ⟨1, 1, Quiver.Path.nil⟩
def p1PathX : TauCeti.Quiver.TotalPath (Fin 2) := ⟨1, 0, p1X.toPath⟩
def p1PathY : TauCeti.Quiver.TotalPath (Fin 2) := ⟨1, 0, p1Y.toPath⟩

/-- Path-algebra generators typed explicitly as `pathAlgebra R (Fin 2)`. -/
abbrev pE0 : pathAlgebra R (Fin 2) := vertexIdempotent R (0 : Fin 2)
abbrev pE1 : pathAlgebra R (Fin 2) := vertexIdempotent R (1 : Fin 2)
abbrev pX : pathAlgebra R (Fin 2) := ofArrow (k := R) (Q := Fin 2) p1X
abbrev pY : pathAlgebra R (Fin 2) := ofArrow (k := R) (Q := Fin 2) p1Y

lemma p1TotalPath_cases (p : TauCeti.Quiver.TotalPath (Fin 2)) :
    p = p1Path0 ∨ p = p1Path1 ∨ p = p1PathX ∨ p = p1PathY := by
  obtain ⟨i, j, q⟩ := p
  cases q with
  | nil =>
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | cons q' e =>
    cases q' with
    | nil =>
      obtain ⟨rfl, rfl⟩ := p1Arrow_eq e
      rcases p1Arrow_cases e with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    | cons _ e' =>
      have h1 := p1Arrow_eq e
      have h2 := p1Arrow_eq e'
      omega

lemma p1Path_ne_01 : p1Path0 ≠ p1Path1 := by
  intro h; exact absurd (congrArg (fun x ↦ x.1) h) (by decide)
lemma p1Path_ne_0X : p1Path0 ≠ p1PathX := by
  intro h; exact absurd (congrArg (fun x ↦ x.1) h) (by decide)
lemma p1Path_ne_0Y : p1Path0 ≠ p1PathY := by
  intro h; exact absurd (congrArg (fun x ↦ x.1) h) (by decide)
lemma p1Path_ne_1X : p1Path1 ≠ p1PathX := by
  intro h; exact absurd (congrArg (fun x ↦ x.2.1) h) (by decide)
lemma p1Path_ne_1Y : p1Path1 ≠ p1PathY := by
  intro h; exact absurd (congrArg (fun x ↦ x.2.1) h) (by decide)
lemma p1Path_ne_XY : p1PathX ≠ p1PathY := by
  intro h
  have hp : p1X.toPath = p1Y.toPath := by
    have := congrArg (fun x : TauCeti.Quiver.TotalPath (Fin 2) ↦ (⟨x.1, x.2.1, x.2.2⟩ :
      Σ i j : Fin 2, Quiver.Path i j)) h
    simpa [p1PathX, p1PathY] using this
  cases hp

/-- Coordinate extraction on `pathAlgebra R (Fin 2)` along a basis path. -/
def p1Coord (p : TauCeti.Quiver.TotalPath (Fin 2)) : pathAlgebra R (Fin 2) →ₗ[R] R :=
  (Finsupp.lapply p).comp (pathAlgebraBasis R (Fin 2)).repr.toLinearMap

theorem p1Kron_decomp (a : pathAlgebra R (Fin 2)) :
    a = p1Coord R p1Path0 a • pE0 R + p1Coord R p1Path1 a • pE1 R +
      p1Coord R p1PathX a • pX R + p1Coord R p1PathY a • pY R := by
  classical
  have hsum : ((pathAlgebraBasis R (Fin 2)).repr a).sum
      (fun p r ↦ r • pathAlgebraBasis R (Fin 2) p) = a := by
    simpa [Finsupp.linearCombination_apply] using
      (pathAlgebraBasis R (Fin 2)).linearCombination_repr a
  have hmem : ((pathAlgebraBasis R (Fin 2)).repr a).support ⊆
      ({p1Path0, p1Path1, p1PathX, p1PathY} : Finset (TauCeti.Quiver.TotalPath (Fin 2))) := by
    intro p _
    rcases p1TotalPath_cases p with rfl | rfl | rfl | rfl <;> simp
  have h4 : ∑ p ∈ ({p1Path0, p1Path1, p1PathX, p1PathY} : Finset _),
      ((pathAlgebraBasis R (Fin 2)).repr a p) • pathAlgebraBasis R (Fin 2) p = a := by
    rw [← Finsupp.sum_of_support_subset _ hmem (fun p r ↦ r • pathAlgebraBasis R (Fin 2) p)
      (fun _ _ ↦ zero_smul R _)]
    exact hsum
  rw [Finset.sum_insert (by simp [p1Path_ne_01, p1Path_ne_0X, p1Path_ne_0Y]),
    Finset.sum_insert (by simp [p1Path_ne_1X, p1Path_ne_1Y]),
    Finset.sum_insert (by simp [p1Path_ne_XY]),
    Finset.sum_singleton] at h4
  have hb0 : pathAlgebraBasis R (Fin 2) p1Path0 = pE0 R := by
    rw [congrFun (coe_pathAlgebraBasis R (Fin 2)) p1Path0]
    exact (vertexIdempotent_eq_ofPath R (0 : Fin 2)).symm
  have hb1 : pathAlgebraBasis R (Fin 2) p1Path1 = pE1 R := by
    rw [congrFun (coe_pathAlgebraBasis R (Fin 2)) p1Path1]
    exact (vertexIdempotent_eq_ofPath R (1 : Fin 2)).symm
  have hbX : pathAlgebraBasis R (Fin 2) p1PathX = pX R := by
    rw [congrFun (coe_pathAlgebraBasis R (Fin 2)) p1PathX]
    exact (ofArrow_eq_ofPath (k := R) p1X).symm
  have hbY : pathAlgebraBasis R (Fin 2) p1PathY = pY R := by
    rw [congrFun (coe_pathAlgebraBasis R (Fin 2)) p1PathY]
    exact (ofArrow_eq_ofPath (k := R) p1Y).symm
  rw [hb0, hb1, hbX, hbY] at h4
  calc a = _ := h4.symm
    _ = _ := by abel

private lemma p1Coord_ofPath (p q : TauCeti.Quiver.TotalPath (Fin 2)) :
    p1Coord R p (ofPath q) = if q = p then 1 else 0 := by
  classical
  unfold p1Coord
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply]
  rw [← congrFun (coe_pathAlgebraBasis R (Fin 2)) q, Module.Basis.repr_self]
  exact Finsupp.single_apply

theorem p1Coord_e0_e0 : p1Coord R p1Path0 (pE0 R) = 1 := by
  dsimp only [pE0]; rw [vertexIdempotent_eq_ofPath, p1Coord_ofPath]; rfl
theorem p1Coord_e0_e1 : p1Coord R p1Path0 (pE1 R) = 0 := by
  dsimp only [pE1]; rw [vertexIdempotent_eq_ofPath, p1Coord_ofPath]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h p1Path_ne_01.symm
theorem p1Coord_e0_X : p1Coord R p1Path0 (pX R) = 0 := by
  dsimp only [pX]; rw [ofArrow_eq_ofPath, p1Coord_ofPath]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h p1Path_ne_0X.symm
theorem p1Coord_e0_Y : p1Coord R p1Path0 (pY R) = 0 := by
  dsimp only [pY]; rw [ofArrow_eq_ofPath, p1Coord_ofPath]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h p1Path_ne_0Y.symm

theorem p1Coord_e1_e0 : p1Coord R p1Path1 (pE0 R) = 0 := by
  dsimp only [pE0]; rw [vertexIdempotent_eq_ofPath, p1Coord_ofPath]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h p1Path_ne_01
theorem p1Coord_e1_e1 : p1Coord R p1Path1 (pE1 R) = 1 := by
  dsimp only [pE1]; rw [vertexIdempotent_eq_ofPath, p1Coord_ofPath]; rfl
theorem p1Coord_e1_X : p1Coord R p1Path1 (pX R) = 0 := by
  dsimp only [pX]; rw [ofArrow_eq_ofPath, p1Coord_ofPath]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h p1Path_ne_1X.symm
theorem p1Coord_e1_Y : p1Coord R p1Path1 (pY R) = 0 := by
  dsimp only [pY]; rw [ofArrow_eq_ofPath, p1Coord_ofPath]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h p1Path_ne_1Y.symm

theorem p1Coord_X_e0 : p1Coord R p1PathX (pE0 R) = 0 := by
  dsimp only [pE0]; rw [vertexIdempotent_eq_ofPath, p1Coord_ofPath]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h p1Path_ne_0X
theorem p1Coord_X_e1 : p1Coord R p1PathX (pE1 R) = 0 := by
  dsimp only [pE1]; rw [vertexIdempotent_eq_ofPath, p1Coord_ofPath]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h p1Path_ne_1X
theorem p1Coord_X_X : p1Coord R p1PathX (pX R) = 1 := by
  dsimp only [pX]; rw [ofArrow_eq_ofPath, p1Coord_ofPath]; rfl
theorem p1Coord_X_Y : p1Coord R p1PathX (pY R) = 0 := by
  dsimp only [pY]; rw [ofArrow_eq_ofPath, p1Coord_ofPath]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h p1Path_ne_XY.symm

theorem p1Coord_Y_e0 : p1Coord R p1PathY (pE0 R) = 0 := by
  dsimp only [pE0]; rw [vertexIdempotent_eq_ofPath, p1Coord_ofPath]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h p1Path_ne_0Y
theorem p1Coord_Y_e1 : p1Coord R p1PathY (pE1 R) = 0 := by
  dsimp only [pE1]; rw [vertexIdempotent_eq_ofPath, p1Coord_ofPath]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h p1Path_ne_1Y
theorem p1Coord_Y_X : p1Coord R p1PathY (pX R) = 0 := by
  dsimp only [pX]; rw [ofArrow_eq_ofPath, p1Coord_ofPath]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h p1Path_ne_XY
theorem p1Coord_Y_Y : p1Coord R p1PathY (pY R) = 1 := by
  dsimp only [pY]; rw [ofArrow_eq_ofPath, p1Coord_ofPath]; rfl

theorem p_e0_mul_e0 : pE0 R * pE0 R = pE0 R := vertexIdempotent_mul_self (k := R) (0 : Fin 2)
theorem p_e1_mul_e1 : pE1 R * pE1 R = pE1 R := vertexIdempotent_mul_self (k := R) (1 : Fin 2)
theorem p_e0_mul_e1 : pE0 R * pE1 R = 0 := by
  dsimp only [pE0, pE1]
  conv_lhs => rhs; rw [vertexIdempotent_eq_ofPath]
  exact vertexIdempotent_mul_ofPath_of_ne _ (by decide)
theorem p_e1_mul_e0 : pE1 R * pE0 R = 0 := by
  dsimp only [pE0, pE1]
  conv_lhs => rhs; rw [vertexIdempotent_eq_ofPath]
  exact vertexIdempotent_mul_ofPath_of_ne _ (by decide)
theorem p_e0_mul_X : pE0 R * pX R = pX R := vertexIdempotent_mul_ofArrow_self (k := R) p1X
theorem p_e0_mul_Y : pE0 R * pY R = pY R := vertexIdempotent_mul_ofArrow_self (k := R) p1Y
theorem p_X_mul_e1 : pX R * pE1 R = pX R := ofArrow_mul_vertexIdempotent_self (k := R) p1X
theorem p_Y_mul_e1 : pY R * pE1 R = pY R := ofArrow_mul_vertexIdempotent_self (k := R) p1Y

theorem p_e1_mul_X : pE1 R * pX R = 0 := by dsimp only [pE1, pX]; rw [vertexIdempotent_mul_ofArrow]; simp
theorem p_e1_mul_Y : pE1 R * pY R = 0 := by dsimp only [pE1, pY]; rw [vertexIdempotent_mul_ofArrow]; simp
theorem p_X_mul_e0 : pX R * pE0 R = 0 := by
  dsimp only [pX, pE0]; rw [ofArrow_eq_ofPath, ofPath_mul_vertexIdempotent_of_ne _ (by decide)]
theorem p_Y_mul_e0 : pY R * pE0 R = 0 := by
  dsimp only [pY, pE0]; rw [ofArrow_eq_ofPath, ofPath_mul_vertexIdempotent_of_ne _ (by decide)]
theorem p_X_mul_X : pX R * pX R = 0 := by
  dsimp only [pX]; rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_not_composable (by decide)]
theorem p_X_mul_Y : pX R * pY R = 0 := by
  dsimp only [pX, pY]; rw [ofArrow_eq_ofPath, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_not_composable (by decide)]
theorem p_Y_mul_X : pY R * pX R = 0 := by
  dsimp only [pY, pX]; rw [ofArrow_eq_ofPath, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_not_composable (by decide)]
theorem p_Y_mul_Y : pY R * pY R = 0 := by
  dsimp only [pY]; rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_not_composable (by decide)]

/-- Every element of `e₀ K_R` is uniquely `c₀ • e₀ + cX • X + cY • Y`. -/
theorem vertexProj0_decomp (p : ((p1KronFD R).vertexProj (p1V0 R)).M) :
    (p.1 : pathAlgebra R (Fin 2)) = p1Coord R p1Path0 p.1 • pE0 R +
      p1Coord R p1PathX p.1 • pX R + p1Coord R p1PathY p.1 • pY R := by
  let p' : pathAlgebra R (Fin 2) := p.1
  have hp : pE0 R * p' = p' := p.2
  change p' = p1Coord R p1Path0 p' • pE0 R + p1Coord R p1PathX p' • pX R + p1Coord R p1PathY p' • pY R
  conv_lhs => rw [← hp, p1Kron_decomp R p']
  simp only [mul_add, mul_smul_comm, p_e0_mul_e0, p_e0_mul_e1, p_e0_mul_X, p_e0_mul_Y,
    smul_zero, add_zero]

/-- Every element of `e₁ K_R` is uniquely `c₁ • e₁`. -/
theorem vertexProj1_decomp (p : ((p1KronFD R).vertexProj (p1V1 R)).M) :
    (p.1 : pathAlgebra R (Fin 2)) = p1Coord R p1Path1 p.1 • pE1 R := by
  let p' : pathAlgebra R (Fin 2) := p.1
  have hp : pE1 R * p' = p' := p.2
  change p' = p1Coord R p1Path1 p' • pE1 R
  conv_lhs => rw [← hp, p1Kron_decomp R p']
  simp only [mul_add, mul_smul_comm, p_e1_mul_e0, p_e1_mul_e1, p_e1_mul_X, p_e1_mul_Y,
    smul_zero, add_zero, zero_add]

/-- Explicit morphism `e₀ K_R ⟶ p1KronRep R 0 actX actY` sending `e₀ ↦ (m₀, 0)`. -/
def vertexProj0ToRep {M₀ M₁ : Type} [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁] (actX actY : M₀ →ₗ[R] M₁) (m₀ : M₀) :
    (p1KronFD R).vertexProj (p1V0 R) ⟶ p1KronRep R 0 actX actY where
  toFun :=
    { toFun := fun p ↦ (p1Coord R p1Path0 p.1 • m₀,
        p1Coord R p1PathX p.1 • actX m₀ + p1Coord R p1PathY p.1 • actY m₀)
      map_add' := fun p q ↦ by
        let p' : pathAlgebra R (Fin 2) := p.1
        let q' : pathAlgebra R (Fin 2) := q.1
        apply Prod.ext
        · change p1Coord R p1Path0 (p' + q') • m₀ = p1Coord R p1Path0 p' • m₀ + p1Coord R p1Path0 q' • m₀
          rw [map_add, add_smul]
        · change p1Coord R p1PathX (p' + q') • actX m₀ + p1Coord R p1PathY (p' + q') • actY m₀ =
            (p1Coord R p1PathX p' • actX m₀ + p1Coord R p1PathY p' • actY m₀) +
            (p1Coord R p1PathX q' • actX m₀ + p1Coord R p1PathY q' • actY m₀)
          rw [map_add, map_add, add_smul, add_smul]; abel
      map_smul' := fun r p ↦ by
        let p' : pathAlgebra R (Fin 2) := p.1
        apply Prod.ext
        · change p1Coord R p1Path0 (r • p') • m₀ = r • (p1Coord R p1Path0 p' • m₀)
          rw [map_smul, smul_eq_mul, mul_smul]
        · change p1Coord R p1PathX (r • p') • actX m₀ + p1Coord R p1PathY (r • p') • actY m₀ =
            r • (p1Coord R p1PathX p' • actX m₀ + p1Coord R p1PathY p' • actY m₀)
          rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul, ← smul_add] }
  map_smul p a := by
    let p' : pathAlgebra R (Fin 2) := p.1
    let a' : pathAlgebra R (Fin 2) := a
    let c₀ := p1Coord R p1Path0 p'
    let cX := p1Coord R p1PathX p'
    let cY := p1Coord R p1PathY p'
    let a₀ := p1Coord R p1Path0 a'
    let a₁ := p1Coord R p1Path1 a'
    let aX := p1Coord R p1PathX a'
    let aY := p1Coord R p1PathY a'
    have hpa : p' * a' = (c₀ * a₀) • pE0 R +
        (c₀ * aX + cX * a₁) • pX R + (c₀ * aY + cY * a₁) • pY R := by
      have hp' : p' = c₀ • pE0 R + cX • pX R + cY • pY R := vertexProj0_decomp R p
      conv_lhs => rw [hp', p1Kron_decomp R a']
      simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        p_e0_mul_e0, p_e0_mul_e1, p_e0_mul_X, p_e0_mul_Y,
        p_X_mul_e0, p_X_mul_e1, p_X_mul_X, p_X_mul_Y,
        p_Y_mul_e0, p_Y_mul_e1, p_Y_mul_X, p_Y_mul_Y,
        smul_zero, add_zero, zero_add, add_smul]
      change (a₀ * c₀) • pE0 R + ((a₁ * cX) • pX R + (a₁ * cY) • pY R) +
        (aX * c₀) • pX R + (aY * c₀) • pY R = _
      rw [mul_comm a₀ c₀, mul_comm aX c₀, mul_comm a₁ cX, mul_comm aY c₀, mul_comm a₁ cY]
      abel
    have hact : (p1KronAction R actX actY a').unop
        (c₀ • m₀, cX • actX m₀ + cY • actY m₀) =
        ((c₀ * a₀) • m₀, (c₀ * aX + cX * a₁) • actX m₀ + (c₀ * aY + cY * a₁) • actY m₀) := by
      conv_lhs => rw [p1Kron_decomp R a']
      simp only [map_add, map_smul, MulOpposite.unop_add, MulOpposite.unop_smul,
        LinearMap.add_apply, LinearMap.smul_apply]
      change a₀ • (p1KronAction R actX actY (kronE0 R)).unop _ +
        a₁ • (p1KronAction R actX actY (kronE1 R)).unop _ +
        aX • (p1KronAction R actX actY (kronX R)).unop _ +
        aY • (p1KronAction R actX actY (kronY R)).unop _ = _
      rw [p1KronAction_e0, p1KronAction_e1, p1KronAction_X, p1KronAction_Y,
        map_smul, map_smul]
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, smul_smul, mul_comm]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, smul_add, smul_smul, add_smul]
        rw [mul_comm a₁ cX, mul_comm a₁ cY, mul_comm aX c₀, mul_comm aY c₀]
        abel
    change (p1Coord R p1Path0 (p' * a') • m₀,
        p1Coord R p1PathX (p' * a') • actX m₀ + p1Coord R p1PathY (p' * a') • actY m₀) =
      (p1KronAction R actX actY a').unop (c₀ • m₀, cX • actX m₀ + cY • actY m₀)
    rw [hact, hpa]
    simp only [map_add, map_smul, smul_eq_mul,
      p1Coord_e0_e0, p1Coord_e0_X, p1Coord_e0_Y,
      p1Coord_X_e0, p1Coord_X_X, p1Coord_X_Y,
      p1Coord_Y_e0, p1Coord_Y_X, p1Coord_Y_Y,
      mul_one, mul_zero, add_zero, zero_add]
  map_grading n p hp := by
    by_cases hn : n = 0
    · change _ ∈ if n = 0 then (⊤ : Submodule R (M₀ × M₁)) else ⊥
      simp only [hn, ↓reduceIte]; trivial
    · have hp0 : (p.1 : pathAlgebra R (Fin 2)) = (0 : pathAlgebra R (Fin 2)) := by
        have hbot := p1Kron_grading_eq_bot R n hn
        have : p.1 ∈ (p1Kron R).grading n := hp
        rw [hbot, Submodule.mem_bot] at this
        exact this
      change (p1Coord R p1Path0 p.1 • m₀,
          p1Coord R p1PathX p.1 • actX m₀ + p1Coord R p1PathY p.1 • actY m₀) ∈
        if n = 0 then (⊤ : Submodule R (M₀ × M₁)) else ⊥
      simp only [hn, ↓reduceIte, Submodule.mem_bot]
      apply Prod.ext
      · change p1Coord R p1Path0 (p.1 : pathAlgebra R (Fin 2)) • m₀ = 0
        rw [hp0, (p1Coord R p1Path0).map_zero, zero_smul]
      · change p1Coord R p1PathX (p.1 : pathAlgebra R (Fin 2)) • actX m₀ +
          p1Coord R p1PathY (p.1 : pathAlgebra R (Fin 2)) • actY m₀ = 0
        rw [hp0, (p1Coord R p1PathX).map_zero, (p1Coord R p1PathY).map_zero,
          zero_smul, zero_smul, add_zero]
  map_d := LinearMap.ext fun p ↦ by
    have hd : ((p1KronFD R).vertexProj (p1V0 R)).d p = 0 := Subtype.ext (by
      change (p1Kron R).d p.1 = 0; rw [p1Kron_d_eq_zero]; rfl)
    dsimp only [LinearMap.comp_apply]
    rw [hd]
    apply Prod.ext
    · change p1Coord R p1Path0 (0 : pathAlgebra R (Fin 2)) • m₀ = 0
      rw [map_zero, zero_smul]
    · change p1Coord R p1PathX (0 : pathAlgebra R (Fin 2)) • actX m₀ +
        p1Coord R p1PathY (0 : pathAlgebra R (Fin 2)) • actY m₀ = 0
      rw [map_zero, map_zero, zero_smul, zero_smul, add_zero]

/-- Explicit morphism `e₁ K_R ⟶ p1KronRep R 0 actX actY` sending `e₁ ↦ (0, m₁)`. -/
def vertexProj1ToRep {M₀ M₁ : Type} [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁] (actX actY : M₀ →ₗ[R] M₁) (m₁ : M₁) :
    (p1KronFD R).vertexProj (p1V1 R) ⟶ p1KronRep R 0 actX actY where
  toFun :=
    { toFun := fun p ↦ (0, p1Coord R p1Path1 p.1 • m₁)
      map_add' := fun p q ↦ by
        let p' : pathAlgebra R (Fin 2) := p.1
        let q' : pathAlgebra R (Fin 2) := q.1
        apply Prod.ext
        · exact (add_zero 0).symm
        · change p1Coord R p1Path1 (p' + q') • m₁ = p1Coord R p1Path1 p' • m₁ + p1Coord R p1Path1 q' • m₁
          rw [map_add, add_smul]
      map_smul' := fun r p ↦ by
        let p' : pathAlgebra R (Fin 2) := p.1
        apply Prod.ext
        · exact (smul_zero r).symm
        · change p1Coord R p1Path1 (r • p') • m₁ = r • (p1Coord R p1Path1 p' • m₁)
          rw [map_smul, smul_eq_mul, mul_smul] }
  map_smul p a := by
    let p' : pathAlgebra R (Fin 2) := p.1
    let a' : pathAlgebra R (Fin 2) := a
    let c₁ := p1Coord R p1Path1 p'
    let a₀ := p1Coord R p1Path0 a'
    let a₁ := p1Coord R p1Path1 a'
    let aX := p1Coord R p1PathX a'
    let aY := p1Coord R p1PathY a'
    have hpa : p' * a' = (c₁ * a₁) • pE1 R := by
      have hp' : p' = c₁ • pE1 R := vertexProj1_decomp R p
      conv_lhs => rw [hp', p1Kron_decomp R a']
      simp only [mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        p_e1_mul_e0, p_e1_mul_e1, p_e1_mul_X, p_e1_mul_Y,
        smul_zero, add_zero, zero_add]
      rw [mul_comm]
    have hact : (p1KronAction R actX actY a').unop (0, c₁ • m₁) = (0, (c₁ * a₁) • m₁) := by
      conv_lhs => rw [p1Kron_decomp R a']
      simp only [map_add, map_smul, MulOpposite.unop_add, MulOpposite.unop_smul,
        LinearMap.add_apply, LinearMap.smul_apply]
      change a₀ • (p1KronAction R actX actY (kronE0 R)).unop _ +
        a₁ • (p1KronAction R actX actY (kronE1 R)).unop _ +
        aX • (p1KronAction R actX actY (kronX R)).unop _ +
        aY • (p1KronAction R actX actY (kronY R)).unop _ = _
      rw [p1KronAction_e0, p1KronAction_e1, p1KronAction_X, p1KronAction_Y,
        map_zero, map_zero]
      apply Prod.ext
      · simp
      · simp [smul_smul, mul_comm]
    change (0, p1Coord R p1Path1 (p' * a') • m₁) =
      (p1KronAction R actX actY a').unop (0, c₁ • m₁)
    rw [hact, hpa, map_smul, p1Coord_e1_e1, smul_eq_mul, mul_one]
  map_grading n p hp := by
    by_cases hn : n = 0
    · change _ ∈ if n = 0 then (⊤ : Submodule R (M₀ × M₁)) else ⊥
      simp only [hn, ↓reduceIte]; trivial
    · have hp0 : (p.1 : pathAlgebra R (Fin 2)) = (0 : pathAlgebra R (Fin 2)) := by
        have hbot := p1Kron_grading_eq_bot R n hn
        have : p.1 ∈ (p1Kron R).grading n := hp
        rw [hbot, Submodule.mem_bot] at this
        exact this
      change ((0 : M₀), p1Coord R p1Path1 p.1 • m₁) ∈
        if n = 0 then (⊤ : Submodule R (M₀ × M₁)) else ⊥
      simp only [hn, ↓reduceIte, Submodule.mem_bot]
      apply Prod.ext
      · rfl
      · change p1Coord R p1Path1 (p.1 : pathAlgebra R (Fin 2)) • m₁ = 0
        rw [hp0, (p1Coord R p1Path1).map_zero, zero_smul]
  map_d := LinearMap.ext fun p ↦ by
    have hd : ((p1KronFD R).vertexProj (p1V1 R)).d p = 0 := Subtype.ext (by
      change (p1Kron R).d p.1 = 0; rw [p1Kron_d_eq_zero]; rfl)
    dsimp only [LinearMap.comp_apply]
    rw [hd]
    apply Prod.ext
    · rfl
    · change p1Coord R p1Path1 (0 : pathAlgebra R (Fin 2)) • m₁ = 0
      rw [map_zero, zero_smul]

theorem kronLeftMul_comp_vertexProj0ToRep_X {M₀ M₁ : Type} [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁] (actX actY : M₀ →ₗ[R] M₁) (m₀ : M₀) :
    kronLeftMul R p1X ≫ vertexProj0ToRep R actX actY m₀ =
      vertexProj1ToRep R actX actY (actX m₀) := by
  apply DifferentialGradedModule.Hom.ext
  apply LinearMap.ext
  intro p
  let p' : pathAlgebra R (Fin 2) := p.1
  change (p1Coord R p1Path0 (pX R * p') • m₀,
    p1Coord R p1PathX (pX R * p') • actX m₀ +
    p1Coord R p1PathY (pX R * p') • actY m₀) =
    (0, p1Coord R p1Path1 p' • actX m₀)
  have hp' := vertexProj1_decomp R p
  change p' = p1Coord R p1Path1 p' • pE1 R at hp'
  conv_lhs => rw [hp']
  simp only [mul_smul_comm, p_X_mul_e1, map_smul, smul_eq_mul,
    p1Coord_e0_X, p1Coord_X_X, p1Coord_Y_X, mul_zero, mul_one, zero_smul, add_zero]

theorem kronLeftMul_comp_vertexProj0ToRep_Y {M₀ M₁ : Type} [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁] (actX actY : M₀ →ₗ[R] M₁) (m₀ : M₀) :
    kronLeftMul R p1Y ≫ vertexProj0ToRep R actX actY m₀ =
      vertexProj1ToRep R actX actY (actY m₀) := by
  apply DifferentialGradedModule.Hom.ext
  apply LinearMap.ext
  intro p
  let p' : pathAlgebra R (Fin 2) := p.1
  change (p1Coord R p1Path0 (pY R * p') • m₀,
    p1Coord R p1PathX (pY R * p') • actX m₀ +
    p1Coord R p1PathY (pY R * p') • actY m₀) =
    (0, p1Coord R p1Path1 p' • actY m₀)
  have hp' := vertexProj1_decomp R p
  change p' = p1Coord R p1Path1 p' • pE1 R at hp'
  conv_lhs => rw [hp']
  simp only [mul_smul_comm, p_Y_mul_e1, map_smul, smul_eq_mul,
    p1Coord_e0_Y, p1Coord_X_Y, p1Coord_Y_Y, mul_zero, mul_one, zero_smul, zero_add]

/-- Standard basis vector `δ_k : Fin n → R`. -/
def finStd (n : ℕ) (k : Fin n) : Fin n → R := fun i ↦ if i = k then 1 else 0

theorem polyMulX_finStd (n : ℕ) (k : Fin n) :
    polyMulX R n (finStd R n k) = finStd R (n + 1) k.castSucc := by
  ext j
  simp only [polyMulX, finStd, LinearMap.coe_mk, AddHom.coe_mk, Fin.ext_iff, Fin.val_castSucc]
  split_ifs with h1 h2 h3 <;> first | rfl | omega

theorem polyMulY_finStd (n : ℕ) (k : Fin n) :
    polyMulY R n (finStd R n k) = finStd R (n + 1) k.succ := by
  ext j
  simp only [polyMulY, finStd, LinearMap.coe_mk, AddHom.coe_mk, Fin.ext_iff, Fin.val_succ]
  split_ifs with h1 h2 h3 <;> first | rfl | omega

/-- Explicit DG isomorphism `e₀ K_R ≅ 𝒪(0)`. -/
def vertexProj0Iso :
    (p1KronFD R).vertexProj (p1V0 R) ≅ lineBundleNonneg R 0 :=
  DifferentialGradedModule.Hom.isoOfBijective
    (vertexProj0ToRep R (polyMulX R 1) (polyMulY R 1) (finStd R 1 0))
    (by
      constructor
      · intro p q h
        have h0 : p1Coord R p1Path0 p.1 = p1Coord R p1Path0 q.1 := by
          have := congrArg (fun x ↦ x.1 0) h
          change p1Coord R p1Path0 p.1 • finStd R 1 0 0 =
            p1Coord R p1Path0 q.1 • finStd R 1 0 0 at this
          simpa [finStd] using this
        have hX : p1Coord R p1PathX p.1 = p1Coord R p1PathX q.1 := by
          have := congrArg (fun x ↦ x.2 0) h
          change (p1Coord R p1PathX p.1 • polyMulX R 1 (finStd R 1 0) +
              p1Coord R p1PathY p.1 • polyMulY R 1 (finStd R 1 0)) 0 =
            (p1Coord R p1PathX q.1 • polyMulX R 1 (finStd R 1 0) +
              p1Coord R p1PathY q.1 • polyMulY R 1 (finStd R 1 0)) 0 at this
          simpa [polyMulX_finStd, polyMulY_finStd, finStd] using this
        have hY : p1Coord R p1PathY p.1 = p1Coord R p1PathY q.1 := by
          have := congrArg (fun x ↦ x.2 1) h
          change (p1Coord R p1PathX p.1 • polyMulX R 1 (finStd R 1 0) +
              p1Coord R p1PathY p.1 • polyMulY R 1 (finStd R 1 0)) 1 =
            (p1Coord R p1PathX q.1 • polyMulX R 1 (finStd R 1 0) +
              p1Coord R p1PathY q.1 • polyMulY R 1 (finStd R 1 0)) 1 at this
          simpa [polyMulX_finStd, polyMulY_finStd, finStd] using this
        apply Subtype.ext
        rw [vertexProj0_decomp R p, vertexProj0_decomp R q, h0, hX, hY]
      · rintro ⟨v₀, v₁⟩
        let a : pathAlgebra R (Fin 2) := v₀ 0 • pE0 R + v₁ 0 • pX R + v₁ 1 • pY R
        let a' : (p1Kron R).A := a
        have ha : (p1KronFD R).idem (p1V0 R) * a' = a' := by
          change pE0 R * a = a
          simp only [a, mul_add, mul_smul_comm, p_e0_mul_e0, p_e0_mul_X, p_e0_mul_Y]
        refine ⟨⟨a', ha⟩, ?_⟩
        apply Prod.ext
        · ext i; fin_cases i
          change p1Coord R p1Path0 a • finStd R 1 0 0 = v₀ 0
          simp only [a, map_add, map_smul, smul_eq_mul, p1Coord_e0_e0, p1Coord_e0_X, p1Coord_e0_Y,
            finStd, ↓reduceIte, mul_one, mul_zero, add_zero]
        · ext i; fin_cases i
          · change (p1Coord R p1PathX a • polyMulX R 1 (finStd R 1 0) +
              p1Coord R p1PathY a • polyMulY R 1 (finStd R 1 0)) 0 = v₁ 0
            rw [polyMulX_finStd, polyMulY_finStd]
            simp only [a, Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul,
              p1Coord_X_e0, p1Coord_X_X, p1Coord_X_Y, p1Coord_Y_e0, p1Coord_Y_X, p1Coord_Y_Y,
              finStd, mul_one, mul_zero, add_zero, zero_add]
            simp
          · change (p1Coord R p1PathX a • polyMulX R 1 (finStd R 1 0) +
              p1Coord R p1PathY a • polyMulY R 1 (finStd R 1 0)) 1 = v₁ 1
            rw [polyMulX_finStd, polyMulY_finStd]
            simp only [a, Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul,
              p1Coord_X_e0, p1Coord_X_X, p1Coord_X_Y, p1Coord_Y_e0, p1Coord_Y_X, p1Coord_Y_Y,
              finStd, mul_one, mul_zero, add_zero, zero_add]
            simp)

/-- Explicit DG isomorphism `e₁ K_R ≅ 𝒪(-1)`. -/
def vertexProj1Iso :
    (p1KronFD R).vertexProj (p1V1 R) ≅ lineBundleNegOne R :=
  DifferentialGradedModule.Hom.isoOfBijective
    (vertexProj1ToRep R (polyMulX R 0) (polyMulY R 0) (finStd R 1 0))
    (by
      constructor
      · intro p q h
        have h1 : p1Coord R p1Path1 p.1 = p1Coord R p1Path1 q.1 := by
          have := congrArg (fun x ↦ x.2 0) h
          change p1Coord R p1Path1 p.1 • finStd R 1 0 0 =
            p1Coord R p1Path1 q.1 • finStd R 1 0 0 at this
          simpa [finStd] using this
        apply Subtype.ext
        rw [vertexProj1_decomp R p, vertexProj1_decomp R q, h1]
      · rintro ⟨v₀, v₁⟩
        let a : pathAlgebra R (Fin 2) := v₁ 0 • pE1 R
        let a' : (p1Kron R).A := a
        have ha : (p1KronFD R).idem (p1V1 R) * a' = a' := by
          change pE1 R * a = a
          simp only [a, mul_smul_comm, p_e1_mul_e1]
        refine ⟨⟨a', ha⟩, ?_⟩
        apply Prod.ext
        · ext i; exact Fin.elim0 i
        · ext i; fin_cases i
          change p1Coord R p1Path1 a • finStd R 1 0 0 = v₁ 0
          simp only [a, map_smul, smul_eq_mul, p1Coord_e1_e1, finStd, ↓reduceIte, mul_one])

end Coordinates

/-! ## Section 2: Exactness of the 2-term projective resolutions `lineBundleRes R j ⟶ lineBundle R j` -/

section ResolutionExactness

variable (R : Type) [CommRing R]

lemma directSum_d_zero {m : ℕ}
    {F : Fin m → DifferentialGradedModule.{0, 0, 0} (p1Kron R)}
    (hF : ∀ i x, (F i).d x = 0) (x : (directSumObj F).M) : (directSumObj F).d x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => exact map_zero _
  | of i y =>
    have h := LinearMap.congr_fun (directSumInj F i).map_d y
    dsimp only [LinearMap.comp_apply] at h
    change (directSumObj F).d ((directSumInj F i).toFun y) = 0
    rw [← h, hF i y, map_zero]
  | add u v hu hv => rw [map_add, hu, hv, add_zero]

lemma vertexProj_d_zero (v : Fin (p1KronFD R).numVertices)
    (x : ((p1KronFD R).vertexProj v).M) : ((p1KronFD R).vertexProj v).d x = 0 :=
  Subtype.ext (by change (p1Kron R).d x.1 = 0; rw [p1Kron_d_eq_zero]; rfl)

/-- Surjection `(e₀ K_R)^(n+1) ⟶ 𝒪(n)` sending the `k`-th summand to the basis monomial `X^{n-k} Y^k`. -/
def resolvePosAug (n : ℕ) :
    directSumObj (fun _ : Fin (n + 1) ↦ (p1KronFD R).vertexProj (p1V0 R)) ⟶
      lineBundleNonneg R n :=
  directSumDesc _ fun k ↦
    vertexProj0ToRep R (polyMulX R (n + 1)) (polyMulY R (n + 1)) (finStd R (n + 1) k)

theorem resolvePos_comp_aug (n : ℕ) (x : (directSumObj (fun _ : Fin n ↦
    (p1KronFD R).vertexProj (p1V1 R))).M) :
    (resolvePosAug R n).toFun ((resolvePosMap R n).toFun x) = 0 := by
  let F1 : Fin n → DifferentialGradedModule.{0, 0, 0} (p1Kron R) :=
    fun _ ↦ (p1KronFD R).vertexProj (p1V1 R)
  let F0 : Fin (n + 1) → DifferentialGradedModule.{0, 0, 0} (p1Kron R) :=
    fun _ ↦ (p1KronFD R).vertexProj (p1V0 R)
  have hcomp : resolvePosMap R n ≫ resolvePosAug R n = 0 := by
    apply DifferentialGradedModule.Hom.ext
    apply LinearMap.ext
    intro y
    change (resolvePosAug R n).toFun ((resolvePosMap R n).toFun y) = 0
    induction y using DirectSum.induction_on with
    | zero => exact map_zero _
    | of i p =>
      change (directSumInj F1 i ≫ resolvePosMap R n ≫ resolvePosAug R n).toFun p = 0
      have h1 : directSumInj F1 i ≫ resolvePosMap R n =
          ∑ j : Fin (n + 1), (if j.1 = i.1 then kronLeftMul R p1Y
            else if j.1 = i.1 + 1 then -(kronLeftMul R p1X) else 0) ≫ directSumInj F0 j :=
        directSumInj_comp_directSumDesc F1 _ i
      have h2 : directSumInj F1 i ≫ resolvePosMap R n ≫ resolvePosAug R n =
          kronLeftMul R p1Y ≫ vertexProj0ToRep R (polyMulX R (n + 1)) (polyMulY R (n + 1))
            (finStd R (n + 1) i.castSucc) -
          kronLeftMul R p1X ≫ vertexProj0ToRep R (polyMulX R (n + 1)) (polyMulY R (n + 1))
            (finStd R (n + 1) i.succ) := by
        rw [← Category.assoc, h1, Preadditive.sum_comp]
        let a1 : (p1KronFD R).vertexProj (p1V1 R) ⟶ lineBundleNonneg R n :=
          kronLeftMul R p1Y ≫ vertexProj0ToRep R (polyMulX R (n + 1)) (polyMulY R (n + 1))
            (finStd R (n + 1) i.castSucc)
        let a2 : (p1KronFD R).vertexProj (p1V1 R) ⟶ lineBundleNonneg R n :=
          -(kronLeftMul R p1X ≫ vertexProj0ToRep R (polyMulX R (n + 1)) (polyMulY R (n + 1))
            (finStd R (n + 1) i.succ))
        have hsum : ∀ j : Fin (n + 1),
            ((if j.1 = i.1 then kronLeftMul R p1Y
              else if j.1 = i.1 + 1 then -(kronLeftMul R p1X) else 0) ≫
              directSumInj F0 j) ≫ resolvePosAug R n =
            (if j = i.castSucc then a1 else 0) + (if j = i.succ then a2 else 0) := by
          intro j
          rw [Category.assoc]
          have hd : directSumInj F0 j ≫ resolvePosAug R n =
              vertexProj0ToRep R (polyMulX R (n + 1)) (polyMulY R (n + 1)) (finStd R (n + 1) j) :=
            directSumInj_comp_directSumDesc F0 _ j
          rw [hd]
          have hne_cs : i.succ ≠ i.castSucc := by
            intro h; have := congrArg Fin.val h; simp at this
          by_cases hj1 : j = i.castSucc
          · subst hj1
            simp only [Fin.val_castSucc, ↓reduceIte, hne_cs.symm, add_zero, a1]
          · by_cases hj2 : j = i.succ
            · subst hj2
              have hne : ¬ ((i.succ : Fin (n + 1)).1 = i.1) := by simp
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
                ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.val_succ i) h),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hj1),
                ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
                zero_add]
              exact Preadditive.neg_comp _ _
            · have hne1 : j.1 ≠ i.1 := fun h ↦ hj1 (Fin.ext h)
              have hne2 : j.1 ≠ i.1 + 1 := fun h ↦ hj2 (Fin.ext h)
              simp only [hne1, hne2, hj1, hj2, ↓reduceIte, add_zero]
              exact Limits.zero_comp
        have htot : (∑ j : Fin (n + 1),
            ((if j.1 = i.1 then kronLeftMul R p1Y
              else if j.1 = i.1 + 1 then -(kronLeftMul R p1X) else 0) ≫
              directSumInj F0 j) ≫ resolvePosAug R n) =
            ∑ j : Fin (n + 1), ((if j = i.castSucc then a1 else 0) +
              (if j = i.succ then a2 else 0)) :=
          Finset.sum_congr rfl fun j _ ↦ hsum j
        rw [htot, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, a1, a2]
        exact (sub_eq_add_neg _ _).symm
      rw [kronLeftMul_comp_vertexProj0ToRep_Y, kronLeftMul_comp_vertexProj0ToRep_X,
        polyMulY_finStd, polyMulX_finStd] at h2
      have hcast : i.castSucc.succ = i.succ.castSucc := by ext; simp
      rw [hcast, sub_self] at h2
      exact LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun h2) p
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  exact LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun hcomp) x

/-! ### Coordinate formulas for `resolvePosMap`, `resolvePosAug`, `resolveNegMap`, `resolveNegAug` -/

/-- Extract the `i`-th component of an element of `directSumObj F`. -/
def dsComp {m : ℕ} {F : Fin m → DifferentialGradedModule.{0, 0, 0} (p1Kron R)}
    (x : (directSumObj F).M) (i : Fin m) : (F i).M :=
  DirectSum.component R (Fin m) (fun k ↦ (F k).M) i x

private lemma dsComp_inj {m : ℕ} {F : Fin m → DifferentialGradedModule.{0, 0, 0} (p1Kron R)}
    (i j : Fin m) (y : (F i).M) :
    dsComp R ((directSumInj F i).toFun y) j =
      if h : i = j then h ▸ y else 0 := by
  by_cases h : i = j
  · subst h
    simp only [↓reduceDIte]
    change DirectSum.of (fun k ↦ (F k).M) i y i = y
    exact DirectSum.of_eq_same (β := fun k ↦ (F k).M) i y
  · simp only [h, ↓reduceDIte, dsComp, directSumInj]
    exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)

private lemma p1Rep_sum_fst {ι : Type*} [DecidableEq ι] {q : ℤ}
    {M₀ M₁ : Type} [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
    {actX actY : M₀ →ₗ[R] M₁} (s : Finset ι)
    (g : ι → (p1KronRep R q actX actY).M) :
    (∑ i ∈ s, g i).1 = ∑ i ∈ s, (g i).1 := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((g a).1 + ·) ih

private lemma p1Rep_sum_snd {ι : Type*} [DecidableEq ι] {q : ℤ}
    {M₀ M₁ : Type} [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
    {actX actY : M₀ →ₗ[R] M₁} (s : Finset ι)
    (g : ι → (p1KronRep R q actX actY).M) :
    (∑ i ∈ s, g i).2 = ∑ i ∈ s, (g i).2 := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((g a).2 + ·) ih

private lemma dsComp_inj_same {m : ℕ} {F : Fin m → DifferentialGradedModule.{0, 0, 0} (p1Kron R)}
    (i : Fin m) (y : (F i).M) :
    dsComp R ((directSumInj F i).toFun y) i = y := by
  rw [dsComp_inj]; simp

private lemma dsComp_inj_ne {m : ℕ} {F : Fin m → DifferentialGradedModule.{0, 0, 0} (p1Kron R)}
    {i j : Fin m} (h : i ≠ j) (y : (F i).M) :
    dsComp R ((directSumInj F i).toFun y) j = 0 := by
  rw [dsComp_inj]; simp [h]

private lemma dgHom_sum_toFun {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {M N : DifferentialGradedModule.{0, 0, 0} (p1Kron R)} (g : ι → (M ⟶ N)) (x : M.M) :
    (∑ k ∈ s, g k).toFun x = ∑ k ∈ s, (g k).toFun x := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((g a).toFun x + ·) ih

private lemma dsComp_ext {m : ℕ} {F : Fin m → DifferentialGradedModule.{0, 0, 0} (p1Kron R)}
    {x₁ x₂ : (directSumObj F).M} (h : ∀ i, dsComp R x₁ i = dsComp R x₂ i) : x₁ = x₂ :=
  DirectSum.ext h

private lemma directSum_apply_of {m : ℕ}
    {F : Fin m → DifferentialGradedModule.{0, 0, 0} (p1Kron R)}
    (x : (directSumObj F).M) :
    x = ∑ i : Fin m, (directSumInj F i).toFun (dsComp R x i) := by
  apply dsComp_ext R
  intro j
  change dsComp R x j = DirectSum.component R (Fin m) (fun k ↦ (F k).M) j
    (∑ i : Fin m, (directSumInj F i).toFun (dsComp R x i))
  rw [map_sum, Finset.sum_eq_single j]
  · exact (dsComp_inj_same R j _).symm
  · intro i _ hij
    exact dsComp_inj_ne R hij _
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma directSumMatrix_apply {m n : ℕ}
    {F : Fin m → DifferentialGradedModule.{0, 0, 0} (p1Kron R)}
    {G : Fin n → DifferentialGradedModule.{0, 0, 0} (p1Kron R)}
    (f : ∀ (i : Fin m) (j : Fin n), F i ⟶ G j)
    (x : (directSumObj F).M) (j : Fin n) :
    dsComp R ((directSumMatrix R f).toFun x) j = ∑ i : Fin m, (f i j).toFun (dsComp R x i) := by
  conv_lhs => rw [directSum_apply_of R x]
  rw [map_sum]
  change DirectSum.component R (Fin n) (fun k ↦ (G k).M) j
    (∑ i : Fin m, (directSumInj F i ≫ directSumMatrix R f).toFun (dsComp R x i)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : directSumInj F i ≫ directSumMatrix R f = ∑ k : Fin n, f i k ≫ directSumInj G k :=
    directSumInj_comp_directSumDesc F _ i
  rw [hi, dgHom_sum_toFun]
  change DirectSum.component R (Fin n) (fun r ↦ (G r).M) j
    (∑ k : Fin n, (directSumInj G k).toFun ((f i k).toFun (dsComp R x i))) = _
  rw [map_sum, Finset.sum_eq_single j]
  · exact dsComp_inj_same R j _
  · intro k _ hkj
    exact dsComp_inj_ne R hkj _
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma resolvePosMap_coord (n : ℕ)
    (x : (directSumObj (fun _ : Fin n ↦ (p1KronFD R).vertexProj (p1V1 R))).M)
    (j : Fin (n + 1)) :
    ((dsComp R ((resolvePosMap R n).toFun x) j).1 : pathAlgebra R (Fin 2)) =
      (if h : j.1 < n then p1Coord R p1Path1 (dsComp R x ⟨j.1, h⟩).1 else 0) • pY R -
      (if h : 0 < j.1 then p1Coord R p1Path1 (dsComp R x ⟨j.1 - 1, by omega⟩).1 else 0) • pX R := by
  have h1 : dsComp R ((resolvePosMap R n).toFun x) j =
      ∑ i : Fin n, (if j.1 = i.1 then kronLeftMul R p1Y
        else if j.1 = i.1 + 1 then -(kronLeftMul R p1X) else 0).toFun (dsComp R x i) :=
    directSumMatrix_apply R (fun (i : Fin n) (k : Fin (n + 1)) ↦
      if k.1 = i.1 then kronLeftMul R p1Y
      else if k.1 = i.1 + 1 then -(kronLeftMul R p1X) else 0) x j
  rw [h1]
  have hval : ((∑ i : Fin n,
      (if j.1 = i.1 then kronLeftMul R p1Y
        else if j.1 = i.1 + 1 then -(kronLeftMul R p1X) else 0).toFun (dsComp R x i)).1 : pathAlgebra R (Fin 2)) =
      ∑ i : Fin n,
        ((if j.1 = i.1 then p1Coord R p1Path1 (dsComp R x i).1 • pY R else 0) +
         (if j.1 = i.1 + 1 then -(p1Coord R p1Path1 (dsComp R x i).1 • pX R) else 0)) := by
    have hsum_val : ∀ (s : Finset (Fin n)) (g : Fin n → ((p1KronFD R).vertexProj (p1V0 R)).M),
        ((∑ i ∈ s, g i).1 : pathAlgebra R (Fin 2)) = ∑ i ∈ s, (g i).1 := by
      intro s g; classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg ((g a).1 + ·) ih
    rw [hsum_val]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1' : j.1 = i.1
    · have h2' : ¬ (j.1 = i.1 + 1) := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1' h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h1' h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2'), add_zero]
      let xi : pathAlgebra R (Fin 2) := (dsComp R x i).1
      change pY R * xi = p1Coord R p1Path1 xi • pY R
      have hx : xi = p1Coord R p1Path1 xi • pE1 R := vertexProj1_decomp R (dsComp R x i)
      conv_lhs => rw [hx]
      rw [mul_smul_comm, p_Y_mul_e1]
    · by_cases h2' : j.1 = i.1 + 1
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1'),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2' h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1'),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2' h), zero_add]
        let xi : pathAlgebra R (Fin 2) := (dsComp R x i).1
        change -(pX R * xi) = -(p1Coord R p1Path1 xi • pX R)
        have hx : xi = p1Coord R p1Path1 xi • pE1 R := vertexProj1_decomp R (dsComp R x i)
        conv_lhs => rw [hx]
        rw [mul_smul_comm, p_X_mul_e1]
      · simp only [h1', h2', ↓reduceIte, add_zero]; rfl
  rw [hval, Finset.sum_add_distrib]
  have hs1 : (∑ i : Fin n, if j.1 = i.1 then p1Coord R p1Path1 (dsComp R x i).1 • pY R else 0) =
      (if h : j.1 < n then p1Coord R p1Path1 (dsComp R x ⟨j.1, h⟩).1 else 0) • pY R := by
    by_cases h : j.1 < n
    · simp only [h, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.1, h⟩]
      · simp
      · intro i _ hi
        have hne : j.1 ≠ i.1 := fun heq ↦ hi (Fin.ext heq.symm)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [h, ↓reduceDIte, zero_smul]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hne : j.1 ≠ i.1 := by omega
        simp [hne]
  have hs2 : (∑ i : Fin n, if j.1 = i.1 + 1 then -(p1Coord R p1Path1 (dsComp R x i).1 • pX R) else 0) =
      -((if h : 0 < j.1 then p1Coord R p1Path1 (dsComp R x ⟨j.1 - 1, by omega⟩).1 else 0) • pX R) := by
    by_cases h : 0 < j.1
    · simp only [h, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
      · have hjj : j.1 = (⟨j.1 - 1, by omega⟩ : Fin n).1 + 1 := by dsimp; omega
        rw [ite_eq_left_iff.mpr fun h' ↦ absurd hjj h']
      · intro i _ hi
        have hne : j.1 ≠ i.1 + 1 := fun heq ↦ hi (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [h, ↓reduceDIte, zero_smul, neg_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hne : j.1 ≠ i.1 + 1 := by omega
        simp [hne]
  rw [hs1, hs2, sub_eq_add_neg]

private lemma resolvePosAug_fst (n : ℕ)
    (y : (directSumObj (fun _ : Fin (n + 1) ↦ (p1KronFD R).vertexProj (p1V0 R))).M)
    (k : Fin (n + 1)) :
    ((resolvePosAug R n).toFun y).1 k = p1Coord R p1Path0 (dsComp R y k).1 := by
  let F0 : Fin (n + 1) → DifferentialGradedModule.{0, 0, 0} (p1Kron R) :=
    fun _ ↦ (p1KronFD R).vertexProj (p1V0 R)
  conv_lhs => rw [directSum_apply_of R y]
  rw [map_sum]
  change (∑ i : Fin (n + 1), (directSumInj F0 i ≫ resolvePosAug R n).toFun (dsComp R y i)).1 k = _
  erw [p1Rep_sum_fst R (q := 0) (actX := polyMulX R (n + 1)) (actY := polyMulY R (n + 1))]
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · have hd : directSumInj F0 k ≫ resolvePosAug R n =
        vertexProj0ToRep R (polyMulX R (n + 1)) (polyMulY R (n + 1)) (finStd R (n + 1) k) :=
      directSumInj_comp_directSumDesc F0 _ k
    rw [hd]
    change (p1Coord R p1Path0 (dsComp R y k).1 • finStd R (n + 1) k) k = _
    simp [finStd]
  · intro i _ hik
    have hd : directSumInj F0 i ≫ resolvePosAug R n =
        vertexProj0ToRep R (polyMulX R (n + 1)) (polyMulY R (n + 1)) (finStd R (n + 1) i) :=
      directSumInj_comp_directSumDesc F0 _ i
    rw [hd]
    change (p1Coord R p1Path0 (dsComp R y i).1 • finStd R (n + 1) i) k = 0
    simp [finStd, hik.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma resolvePosAug_snd (n : ℕ)
    (y : (directSumObj (fun _ : Fin (n + 1) ↦ (p1KronFD R).vertexProj (p1V0 R))).M)
    (k : Fin (n + 2)) :
    ((resolvePosAug R n).toFun y).2 k =
      (if h : k.1 < n + 1 then p1Coord R p1PathX (dsComp R y ⟨k.1, h⟩).1 else 0) +
      (if h : 0 < k.1 then p1Coord R p1PathY (dsComp R y ⟨k.1 - 1, by omega⟩).1 else 0) := by
  let F0 : Fin (n + 1) → DifferentialGradedModule.{0, 0, 0} (p1Kron R) :=
    fun _ ↦ (p1KronFD R).vertexProj (p1V0 R)
  conv_lhs => rw [directSum_apply_of R y]
  rw [map_sum]
  change (∑ i : Fin (n + 1), (directSumInj F0 i ≫ resolvePosAug R n).toFun (dsComp R y i)).2 k = _
  erw [p1Rep_sum_snd R (q := 0) (actX := polyMulX R (n + 1)) (actY := polyMulY R (n + 1))]
  rw [Finset.sum_apply]
  have hterm : ∀ i : Fin (n + 1),
      ((directSumInj F0 i ≫ resolvePosAug R n).toFun (dsComp R y i)).2 k =
      (if k = i.castSucc then p1Coord R p1PathX (dsComp R y i).1 else 0) +
      (if k = i.succ then p1Coord R p1PathY (dsComp R y i).1 else 0) := by
    intro i
    have hd : directSumInj F0 i ≫ resolvePosAug R n =
        vertexProj0ToRep R (polyMulX R (n + 1)) (polyMulY R (n + 1)) (finStd R (n + 1) i) :=
      directSumInj_comp_directSumDesc F0 _ i
    rw [hd]
    change (p1Coord R p1PathX (dsComp R y i).1 • polyMulX R (n + 1) (finStd R (n + 1) i) +
        p1Coord R p1PathY (dsComp R y i).1 • polyMulY R (n + 1) (finStd R (n + 1) i)) k = _
    rw [polyMulX_finStd, polyMulY_finStd]
    simp [finStd]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases h : k.1 < n + 1
    · simp only [h, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k.1, h⟩]
      · have hkeq : k = (⟨k.1, h⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
        rw [ite_eq_left_iff.mpr fun h' ↦ absurd hkeq h']
      · intro i _ hi
        have hne : k ≠ i.castSucc := fun heq ↦ hi (Fin.ext (by
          have := congrArg Fin.val heq; simp at this; exact this.symm))
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [h, ↓reduceDIte]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hne : k ≠ i.castSucc := fun heq ↦ h (by rw [heq]; exact i.2)
        simp [hne]
  · by_cases h : 0 < k.1
    · simp only [h, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k.1 - 1, by omega⟩]
      · have hkeq : k = (⟨k.1 - 1, by omega⟩ : Fin (n + 1)).succ := Fin.ext (by dsimp; omega)
        rw [ite_eq_left_iff.mpr fun h' ↦ absurd hkeq h']
      · intro i _ hi
        have hne : k ≠ i.succ := fun heq ↦ hi (Fin.ext (by have := congrArg Fin.val heq; dsimp at this ⊢; omega))
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [h, ↓reduceDIte]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hne : k ≠ i.succ := fun heq ↦ h (by rw [heq]; simp)
        simp [hne]

theorem resolvePosMap_inj (n : ℕ) : Function.Injective (resolvePosMap R n).toFun := by
  intro x₁ x₂ h
  apply dsComp_ext R
  intro i
  apply Subtype.ext
  have h1 := congrArg (fun z : (directSumObj (fun _ : Fin (n + 1) ↦
    (p1KronFD R).vertexProj (p1V0 R))).M ↦ p1Coord R p1PathY (dsComp R z i.castSucc).1) h
  have hc1 := resolvePosMap_coord R n x₁ i.castSucc
  have hc2 := resolvePosMap_coord R n x₂ i.castSucc
  rw [hc1, hc2] at h1
  simp only [Fin.val_castSucc, i.2, ↓reduceDIte, map_sub, map_smul, smul_eq_mul,
    p1Coord_Y_Y, p1Coord_Y_X, mul_one, mul_zero, sub_zero] at h1
  change ((dsComp R x₁ i).1 : pathAlgebra R (Fin 2)) = (dsComp R x₂ i).1
  rw [vertexProj1_decomp R (dsComp R x₁ i), vertexProj1_decomp R (dsComp R x₂ i), h1]

theorem resolvePosAug_surj (n : ℕ) : Function.Surjective (resolvePosAug R n).toFun := by
  rintro ⟨v₀, v₁⟩
  let F0 : Fin (n + 1) → DifferentialGradedModule.{0, 0, 0} (p1Kron R) :=
    fun _ ↦ (p1KronFD R).vertexProj (p1V0 R)
  let mk (j : Fin (n + 1)) : (F0 j).M :=
    let a : pathAlgebra R (Fin 2) :=
      v₀ j • pE0 R + v₁ j.castSucc • pX R + (if j.1 = n then v₁ (Fin.last (n + 1)) else 0) • pY R
    let a' : (p1Kron R).A := a
    ⟨a', by change pE0 R * a = a; simp only [a, mul_add, mul_smul_comm, p_e0_mul_e0, p_e0_mul_X, p_e0_mul_Y]⟩
  let y : (directSumObj F0).M := ∑ j : Fin (n + 1), (directSumInj F0 j).toFun (mk j)
  have hy : ∀ j, dsComp R y j = mk j := fun j ↦ by
    change DirectSum.component R (Fin (n + 1)) (fun r ↦ (F0 r).M) j
      (∑ i : Fin (n + 1), (directSumInj F0 i).toFun (mk i)) = mk j
    rw [map_sum, Finset.sum_eq_single j]
    · exact dsComp_inj_same R j _
    · intro i _ hij; exact dsComp_inj_ne R hij _
    · intro hj; exact absurd (Finset.mem_univ j) hj
  refine ⟨y, Prod.ext ?_ ?_⟩
  · ext k
    rw [resolvePosAug_fst, hy]
    change p1Coord R p1Path0 (v₀ k • pE0 R + v₁ k.castSucc • pX R +
      (if k.1 = n then v₁ (Fin.last (n + 1)) else 0) • pY R) = v₀ k
    simp only [map_add, map_smul, smul_eq_mul, p1Coord_e0_e0, p1Coord_e0_X, p1Coord_e0_Y,
      mul_one, mul_zero, add_zero]
  · ext k
    rw [resolvePosAug_snd]
    by_cases hk : k.1 < n + 1
    · simp only [hk, ↓reduceDIte, hy]
      have hx : p1Coord R p1PathX (mk ⟨k.1, hk⟩).1 = v₁ k := by
        change p1Coord R p1PathX (v₀ _ • pE0 R + v₁ (⟨k.1, hk⟩ : Fin (n + 1)).castSucc • pX R +
          _ • pY R) = v₁ k
        simp only [map_add, map_smul, smul_eq_mul, p1Coord_X_e0, p1Coord_X_X, p1Coord_X_Y,
          mul_zero, mul_one, zero_add, add_zero]
        rfl
      have hy0 : (if h : 0 < k.1 then p1Coord R p1PathY (mk ⟨k.1 - 1, by omega⟩).1 else 0) = 0 := by
        by_cases h0 : 0 < k.1
        · simp only [h0, ↓reduceDIte]
          have hne : k.1 - 1 ≠ n := by omega
          change p1Coord R p1PathY (v₀ _ • pE0 R + v₁ _ • pX R +
            (if k.1 - 1 = n then v₁ (Fin.last (n + 1)) else 0) • pY R) = 0
          simp only [hne, ↓reduceIte, map_add, map_smul, smul_eq_mul,
            p1Coord_Y_e0, p1Coord_Y_X, p1Coord_Y_Y, mul_zero, zero_mul, add_zero]
        · simp [h0]
      rw [hx, hy0, add_zero]
    · have hk_eq : k = Fin.last (n + 1) := Fin.ext (by simp [Fin.last]; omega)
      subst hk_eq
      have hpos : 0 < (Fin.last (n + 1) : Fin (n + 2)).1 := by simp [Fin.last]
      simp only [hk, hpos, ↓reduceDIte, zero_add, hy]
      change p1Coord R p1PathY (v₀ _ • pE0 R + v₁ _ • pX R +
        (if (Fin.last (n + 1)).1 - 1 = n then v₁ (Fin.last (n + 1)) else 0) • pY R) = _
      simp only [Fin.last, Nat.add_sub_cancel, ↓reduceIte, map_add, map_smul, smul_eq_mul,
        p1Coord_Y_e0, p1Coord_Y_X, p1Coord_Y_Y, mul_zero, mul_one, zero_add]

theorem resolvePos_exact (n : ℕ)
    (y : (directSumObj (fun _ : Fin (n + 1) ↦ (p1KronFD R).vertexProj (p1V0 R))).M)
    (hy0 : (resolvePosAug R n).toFun y = 0) :
    ∃ x : (directSumObj (fun _ : Fin n ↦ (p1KronFD R).vertexProj (p1V1 R))).M,
      (resolvePosMap R n).toFun x = y := by
  let F1 : Fin n → DifferentialGradedModule.{0, 0, 0} (p1Kron R) :=
    fun _ ↦ (p1KronFD R).vertexProj (p1V1 R)
  let mk (i : Fin n) : (F1 i).M :=
    let a : pathAlgebra R (Fin 2) := p1Coord R p1PathY (dsComp R y i.castSucc).1 • pE1 R
    let a' : (p1Kron R).A := a
    ⟨a', by change pE1 R * a = a; simp only [a, mul_smul_comm, p_e1_mul_e1]⟩
  let x : (directSumObj F1).M := ∑ i : Fin n, (directSumInj F1 i).toFun (mk i)
  have hx : ∀ i, dsComp R x i = mk i := fun i ↦ by
    change DirectSum.component R (Fin n) (fun r ↦ (F1 r).M) i
      (∑ k : Fin n, (directSumInj F1 k).toFun (mk k)) = mk i
    rw [map_sum, Finset.sum_eq_single i]
    · exact dsComp_inj_same R i _
    · intro k _ hki; exact dsComp_inj_ne R hki _
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine ⟨x, dsComp_ext R fun j ↦ Subtype.ext ?_⟩
  change ((dsComp R ((resolvePosMap R n).toFun x) j).1 : pathAlgebra R (Fin 2)) = (dsComp R y j).1
  rw [resolvePosMap_coord, vertexProj0_decomp R (dsComp R y j)]
  have hc0 : p1Coord R p1Path0 (dsComp R y j).1 = 0 := by
    have := congrArg (fun z ↦ z.1 j) hy0
    rwa [resolvePosAug_fst] at this
  have hcY : (if h : j.1 < n then p1Coord R p1Path1 (dsComp R x ⟨j.1, h⟩).1 else 0) =
      p1Coord R p1PathY (dsComp R y j).1 := by
    by_cases h : j.1 < n
    · simp only [h, ↓reduceDIte, hx]
      change p1Coord R p1Path1 (p1Coord R p1PathY (dsComp R y (⟨j.1, h⟩ : Fin n).castSucc).1 • pE1 R) = _
      simp [p1Coord_e1_e1]
    · simp only [h, ↓reduceDIte]
      have hj : j = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
      subst hj
      have := congrArg (fun z ↦ z.2 (Fin.last (n + 1))) hy0
      rw [resolvePosAug_snd] at this
      have h1 : ¬ ((Fin.last (n + 1) : Fin (n + 2)).1 < n + 1) := by simp [Fin.last]
      have h2 : 0 < (Fin.last (n + 1) : Fin (n + 2)).1 := by simp [Fin.last]
      simp only [h1, h2, ↓reduceDIte, zero_add] at this
      have heq : (⟨(Fin.last (n + 1)).1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n :=
        Fin.ext (by simp [Fin.last])
      rw [heq] at this
      exact this.symm
  have hcX : -(if h : 0 < j.1 then p1Coord R p1Path1 (dsComp R x ⟨j.1 - 1, by omega⟩).1 else 0) =
      p1Coord R p1PathX (dsComp R y j).1 := by
    have := congrArg (fun z ↦ z.2 j.castSucc) hy0
    rw [resolvePosAug_snd] at this
    simp only [Fin.val_castSucc, j.2, ↓reduceDIte] at this
    by_cases h : 0 < j.1
    · simp only [h, ↓reduceDIte, hx] at this ⊢
      change -(p1Coord R p1Path1 (p1Coord R p1PathY (dsComp R y (⟨j.1 - 1, by omega⟩ : Fin n).castSucc).1 • pE1 R)) = _
      simp only [map_smul, smul_eq_mul, p1Coord_e1_e1, mul_one]
      have hcast : (⟨j.1 - 1, by omega⟩ : Fin n).castSucc = ⟨j.1 - 1, by omega⟩ := rfl
      rw [hcast]
      exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact this)
    · simp only [h, ↓reduceDIte, add_zero, neg_zero] at this ⊢
      exact this.symm
  rw [hc0, zero_smul, zero_add, hcY, sub_eq_add_neg, ← neg_smul, hcX, add_comm]

theorem resolvePosQuasiIso (n : ℕ) :
    QuasiIso ((forgetToCochainComplex (p1Kron R)).map
      (coneToCoker (resolvePosMap R n) (resolvePosAug R n) (resolvePos_comp_aug R n))) :=
  quasiIso_coneToCoker_of_d_zero (resolvePosMap R n) (resolvePosAug R n)
    (directSum_d_zero R fun _ ↦ vertexProj_d_zero R (p1V1 R))
    (directSum_d_zero R fun _ ↦ vertexProj_d_zero R (p1V0 R))
    (fun _ ↦ rfl)
    (resolvePosMap_inj R n) (resolvePosAug_surj R n) (resolvePos_comp_aug R n)
    (resolvePos_exact R n)

/-! ### Negative line bundle resolution exactness (`𝒪(-(n + 2))`) -/

/-- Unshifted version of `lineBundleNeg R n` in degree `0`. -/
def lineBundleNegDeg0 (n : ℕ) : DifferentialGradedModule.{0, 0, 0} (p1Kron R) :=
  p1KronRep R 0 (dualMulX R n) (dualMulY R n)

/-- Surjection `(e₀ K_R)^(n+1) ⟶ lineBundleNegDeg0 R n`. -/
def resolveNegAug (n : ℕ) :
    directSumObj (fun _ : Fin (n + 1) ↦ (p1KronFD R).vertexProj (p1V0 R)) ⟶
      lineBundleNegDeg0 R n :=
  directSumDesc _ fun k ↦
    vertexProj0ToRep R (dualMulX R n) (dualMulY R n) (finStd R (n + 1) k)

theorem dualMulX_finStd (n : ℕ) (k : Fin (n + 1)) :
    dualMulX R n (finStd R (n + 1) k) =
      if h : k.1 < n then finStd R n ⟨k.1, h⟩ else 0 := by
  ext i
  by_cases h : k.1 < n
  · simp [h, dualMulX, finStd, Fin.ext_iff]
  · have hne : i.castSucc ≠ k := fun heq ↦ h (by rw [← heq]; exact i.2)
    simp [h, dualMulX, finStd, hne]

theorem dualMulY_finStd (n : ℕ) (k : Fin (n + 1)) :
    dualMulY R n (finStd R (n + 1) k) =
      if h : 0 < k.1 then finStd R n ⟨k.1 - 1, by omega⟩ else 0 := by
  ext i
  by_cases h : 0 < k.1
  · simp only [h, ↓reduceDIte]
    change finStd R (n + 1) k i.succ = finStd R n ⟨k.1 - 1, by omega⟩ i
    by_cases h1 : i.succ = k
    · have h1v : i.1 + 1 = k.1 := by simpa using congrArg Fin.val h1
      have h2 : i = ⟨k.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      dsimp only [finStd]
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd h1 h', ite_eq_left_iff.mpr fun h' ↦ absurd h2 h']
    · have h2 : i ≠ ⟨k.1 - 1, by omega⟩ := fun heq ↦ h1 (Fin.ext (by
        have := congrArg Fin.val heq; simp at this ⊢; omega))
      dsimp only [finStd]
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h1, ite_eq_right_iff.mpr fun h' ↦ absurd h' h2]
  · have hne : i.succ ≠ k := fun heq ↦ h (by rw [← heq]; simp)
    simp [h, dualMulY, finStd, hne]

private lemma resolveNegMap_coord (n : ℕ)
    (x : (directSumObj (fun _ : Fin (n + 2) ↦ (p1KronFD R).vertexProj (p1V1 R))).M)
    (j : Fin (n + 1)) :
    ((dsComp R ((resolveNegMap R n).toFun x) j).1 : pathAlgebra R (Fin 2)) =
      p1Coord R p1Path1 (dsComp R x j.succ).1 • pX R -
      p1Coord R p1Path1 (dsComp R x j.castSucc).1 • pY R := by
  have h1 : dsComp R ((resolveNegMap R n).toFun x) j =
      ∑ i : Fin (n + 2), (if i.1 = j.1 + 1 then kronLeftMul R p1X
        else if i.1 = j.1 then -(kronLeftMul R p1Y) else 0).toFun (dsComp R x i) :=
    directSumMatrix_apply R (fun (i : Fin (n + 2)) (k : Fin (n + 1)) ↦
      if i.1 = k.1 + 1 then kronLeftMul R p1X
      else if i.1 = k.1 then -(kronLeftMul R p1Y) else 0) x j
  rw [h1]
  have hval : ((∑ i : Fin (n + 2),
      (if i.1 = j.1 + 1 then kronLeftMul R p1X
        else if i.1 = j.1 then -(kronLeftMul R p1Y) else 0).toFun (dsComp R x i)).1 : pathAlgebra R (Fin 2)) =
      ∑ i : Fin (n + 2),
        ((if i = j.succ then p1Coord R p1Path1 (dsComp R x i).1 • pX R else 0) +
         (if i = j.castSucc then -(p1Coord R p1Path1 (dsComp R x i).1 • pY R) else 0)) := by
    have hsum_val : ∀ (s : Finset (Fin (n + 2))) (g : Fin (n + 2) → ((p1KronFD R).vertexProj (p1V0 R)).M),
        ((∑ i ∈ s, g i).1 : pathAlgebra R (Fin 2)) = ∑ i ∈ s, (g i).1 := by
      intro s g; classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg ((g a).1 + ·) ih
    rw [hsum_val]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne_cs : j.succ ≠ j.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
    by_cases h1' : i = j.succ
    · subst h1'
      simp only [Fin.val_succ, ↓reduceIte, hne_cs, add_zero]
      let xi : pathAlgebra R (Fin 2) := (dsComp R x j.succ).1
      change pX R * xi = p1Coord R p1Path1 xi • pX R
      have hx : xi = p1Coord R p1Path1 xi • pE1 R := vertexProj1_decomp R (dsComp R x j.succ)
      conv_lhs => rw [hx]
      rw [mul_smul_comm, p_X_mul_e1]
    · by_cases h2' : i = j.castSucc
      · subst h2'
        have hne : ¬ ((j.castSucc : Fin (n + 2)).1 = j.1 + 1) := by simp
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.val_castSucc j) h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1'),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
        let xi : pathAlgebra R (Fin 2) := (dsComp R x j.castSucc).1
        change -(pY R * xi) = -(p1Coord R p1Path1 xi • pY R)
        have hx : xi = p1Coord R p1Path1 xi • pE1 R := vertexProj1_decomp R (dsComp R x j.castSucc)
        conv_lhs => rw [hx]
        rw [mul_smul_comm, p_Y_mul_e1]
      · have hne1 : i.1 ≠ j.1 + 1 := fun h ↦ h1' (Fin.ext h)
        have hne2 : i.1 ≠ j.1 := fun h ↦ h2' (Fin.ext h)
        simp only [hne1, hne2, h1', h2', ↓reduceIte, add_zero]; rfl
  rw [hval, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  exact (sub_eq_add_neg _ _).symm

private lemma resolveNegAug_fst (n : ℕ)
    (y : (directSumObj (fun _ : Fin (n + 1) ↦ (p1KronFD R).vertexProj (p1V0 R))).M)
    (k : Fin (n + 1)) :
    ((resolveNegAug R n).toFun y).1 k = p1Coord R p1Path0 (dsComp R y k).1 := by
  let F0 : Fin (n + 1) → DifferentialGradedModule.{0, 0, 0} (p1Kron R) :=
    fun _ ↦ (p1KronFD R).vertexProj (p1V0 R)
  conv_lhs => rw [directSum_apply_of R y]
  rw [map_sum]
  change (∑ i : Fin (n + 1), (directSumInj F0 i ≫ resolveNegAug R n).toFun (dsComp R y i)).1 k = _
  erw [p1Rep_sum_fst R (q := 0) (actX := dualMulX R n) (actY := dualMulY R n)]
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · have hd : directSumInj F0 k ≫ resolveNegAug R n =
        vertexProj0ToRep R (dualMulX R n) (dualMulY R n) (finStd R (n + 1) k) :=
      directSumInj_comp_directSumDesc F0 _ k
    rw [hd]
    change (p1Coord R p1Path0 (dsComp R y k).1 • finStd R (n + 1) k) k = _
    simp [finStd]
  · intro i _ hik
    have hd : directSumInj F0 i ≫ resolveNegAug R n =
        vertexProj0ToRep R (dualMulX R n) (dualMulY R n) (finStd R (n + 1) i) :=
      directSumInj_comp_directSumDesc F0 _ i
    rw [hd]
    change (p1Coord R p1Path0 (dsComp R y i).1 • finStd R (n + 1) i) k = 0
    simp [finStd, hik.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma resolveNegAug_snd (n : ℕ)
    (y : (directSumObj (fun _ : Fin (n + 1) ↦ (p1KronFD R).vertexProj (p1V0 R))).M)
    (k : Fin n) :
    ((resolveNegAug R n).toFun y).2 k =
      p1Coord R p1PathX (dsComp R y k.castSucc).1 + p1Coord R p1PathY (dsComp R y k.succ).1 := by
  let F0 : Fin (n + 1) → DifferentialGradedModule.{0, 0, 0} (p1Kron R) :=
    fun _ ↦ (p1KronFD R).vertexProj (p1V0 R)
  conv_lhs => rw [directSum_apply_of R y]
  rw [map_sum]
  change (∑ i : Fin (n + 1), (directSumInj F0 i ≫ resolveNegAug R n).toFun (dsComp R y i)).2 k = _
  erw [p1Rep_sum_snd R (q := 0) (actX := dualMulX R n) (actY := dualMulY R n)]
  rw [Finset.sum_apply]
  have hterm : ∀ i : Fin (n + 1),
      ((directSumInj F0 i ≫ resolveNegAug R n).toFun (dsComp R y i)).2 k =
      (if i = k.castSucc then p1Coord R p1PathX (dsComp R y i).1 else 0) +
      (if i = k.succ then p1Coord R p1PathY (dsComp R y i).1 else 0) := by
    intro i
    have hd : directSumInj F0 i ≫ resolveNegAug R n =
        vertexProj0ToRep R (dualMulX R n) (dualMulY R n) (finStd R (n + 1) i) :=
      directSumInj_comp_directSumDesc F0 _ i
    rw [hd]
    change (p1Coord R p1PathX (dsComp R y i).1 • dualMulX R n (finStd R (n + 1) i) +
        p1Coord R p1PathY (dsComp R y i).1 • dualMulY R n (finStd R (n + 1) i)) k = _
    rw [dualMulX_finStd, dualMulY_finStd, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    congr 1
    · by_cases hi : i = k.castSucc
      · subst hi; simp [finStd, k.2]
      · simp only [hi, ↓reduceIte]
        by_cases hlt : i.1 < n
        · simp only [hlt, ↓reduceDIte]
          have hne : k ≠ ⟨i.1, hlt⟩ := fun h ↦ hi (Fin.ext (by
            have := congrArg Fin.val h; exact this.symm))
          simp [finStd, hne]
        · simp [hlt]
    · by_cases hi : i = k.succ
      · subst hi; simp [finStd]
      · simp only [hi, ↓reduceIte]
        by_cases hpos : 0 < i.1
        · simp only [hpos, ↓reduceDIte]
          have hne : k ≠ ⟨i.1 - 1, by omega⟩ := fun h ↦ hi (Fin.ext (by
            have := congrArg Fin.val h; dsimp at this ⊢; omega))
          simp [finStd, hne]
        · simp [hpos]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

theorem resolveNeg_comp_aug (n : ℕ)
    (x : (directSumObj (fun _ : Fin (n + 2) ↦ (p1KronFD R).vertexProj (p1V1 R))).M) :
    (resolveNegAug R n).toFun ((resolveNegMap R n).toFun x) = 0 := by
  apply Prod.ext
  · ext k
    rw [resolveNegAug_fst, resolveNegMap_coord]
    simp only [map_sub, map_smul, smul_eq_mul, p1Coord_e0_X, p1Coord_e0_Y, mul_zero, sub_self]
    rfl
  · ext k
    rw [resolveNegAug_snd, resolveNegMap_coord, resolveNegMap_coord]
    simp only [map_sub, map_smul, smul_eq_mul, p1Coord_X_X, p1Coord_X_Y, p1Coord_Y_X, p1Coord_Y_Y,
      mul_one, mul_zero, sub_zero, zero_sub]
    have hcast : k.castSucc.succ = k.succ.castSucc := Fin.ext (by simp)
    rw [hcast, add_neg_cancel]
    rfl

theorem resolveNegMap_inj (n : ℕ) : Function.Injective (resolveNegMap R n).toFun := by
  intro x₁ x₂ h
  apply dsComp_ext R
  intro i
  apply Subtype.ext
  have hc : p1Coord R p1Path1 (dsComp R x₁ i).1 = p1Coord R p1Path1 (dsComp R x₂ i).1 := by
    by_cases h0 : i.1 = 0
    · have hi0 : i = (0 : Fin (n + 1)).castSucc := Fin.ext (by simp [h0])
      subst hi0
      have hY := congrArg (fun z : (directSumObj (fun _ : Fin (n + 1) ↦
        (p1KronFD R).vertexProj (p1V0 R))).M ↦ p1Coord R p1PathY (dsComp R z 0).1) h
      rw [resolveNegMap_coord, resolveNegMap_coord] at hY
      simp only [map_sub, map_smul, smul_eq_mul, p1Coord_Y_X, p1Coord_Y_Y, mul_zero, mul_one,
        zero_sub] at hY
      exact neg_inj.mp hY
    · have hi : i = (⟨i.1 - 1, by omega⟩ : Fin (n + 1)).succ := Fin.ext (by dsimp; omega)
      rw [hi]
      have hX := congrArg (fun z : (directSumObj (fun _ : Fin (n + 1) ↦
        (p1KronFD R).vertexProj (p1V0 R))).M ↦ p1Coord R p1PathX (dsComp R z ⟨i.1 - 1, by omega⟩).1) h
      rw [resolveNegMap_coord, resolveNegMap_coord] at hX
      simp only [map_sub, map_smul, smul_eq_mul, p1Coord_X_X, p1Coord_X_Y, mul_one, mul_zero,
        sub_zero] at hX
      exact hX
  change ((dsComp R x₁ i).1 : pathAlgebra R (Fin 2)) = (dsComp R x₂ i).1
  rw [vertexProj1_decomp R (dsComp R x₁ i), vertexProj1_decomp R (dsComp R x₂ i), hc]

theorem resolveNegAug_surj (n : ℕ) : Function.Surjective (resolveNegAug R n).toFun := by
  rintro ⟨v₀, v₁⟩
  let F0 : Fin (n + 1) → DifferentialGradedModule.{0, 0, 0} (p1Kron R) :=
    fun _ ↦ (p1KronFD R).vertexProj (p1V0 R)
  let mk (j : Fin (n + 1)) : (F0 j).M :=
    let a : pathAlgebra R (Fin 2) :=
      v₀ j • pE0 R + (if h : j.1 < n then v₁ ⟨j.1, h⟩ else 0) • pX R
    let a' : (p1Kron R).A := a
    ⟨a', by change pE0 R * a = a; simp only [a, mul_add, mul_smul_comm, p_e0_mul_e0, p_e0_mul_X]⟩
  let y : (directSumObj F0).M := ∑ j : Fin (n + 1), (directSumInj F0 j).toFun (mk j)
  have hy : ∀ j, dsComp R y j = mk j := fun j ↦ by
    change DirectSum.component R (Fin (n + 1)) (fun r ↦ (F0 r).M) j
      (∑ i : Fin (n + 1), (directSumInj F0 i).toFun (mk i)) = mk j
    rw [map_sum, Finset.sum_eq_single j]
    · exact dsComp_inj_same R j _
    · intro i _ hij; exact dsComp_inj_ne R hij _
    · intro hj; exact absurd (Finset.mem_univ j) hj
  refine ⟨y, Prod.ext ?_ ?_⟩
  · ext k
    rw [resolveNegAug_fst, hy]
    change p1Coord R p1Path0 (v₀ k • pE0 R + _ • pX R) = v₀ k
    simp only [map_add, map_smul, smul_eq_mul, p1Coord_e0_e0, p1Coord_e0_X, mul_one, mul_zero,
      add_zero]
  · ext k
    rw [resolveNegAug_snd, hy, hy]
    have hx : p1Coord R p1PathX (mk k.castSucc).1 = v₁ k := by
      change p1Coord R p1PathX (v₀ _ • pE0 R + (if h : k.castSucc.1 < n then v₁ ⟨k.castSucc.1, h⟩ else 0) • pX R) = v₁ k
      simp only [Fin.val_castSucc, k.2, ↓reduceDIte, map_add, map_smul, smul_eq_mul,
        p1Coord_X_e0, p1Coord_X_X, mul_zero, mul_one, zero_add]
    have hy0 : p1Coord R p1PathY (mk k.succ).1 = 0 := by
      change p1Coord R p1PathY (v₀ _ • pE0 R + _ • pX R) = 0
      simp only [map_add, map_smul, smul_eq_mul, p1Coord_Y_e0, p1Coord_Y_X, mul_zero, add_zero]
    rw [hx, hy0, add_zero]

theorem resolveNeg_exact (n : ℕ)
    (y : (directSumObj (fun _ : Fin (n + 1) ↦ (p1KronFD R).vertexProj (p1V0 R))).M)
    (hy0 : (resolveNegAug R n).toFun y = 0) :
    ∃ x : (directSumObj (fun _ : Fin (n + 2) ↦ (p1KronFD R).vertexProj (p1V1 R))).M,
      (resolveNegMap R n).toFun x = y := by
  let F1 : Fin (n + 2) → DifferentialGradedModule.{0, 0, 0} (p1Kron R) :=
    fun _ ↦ (p1KronFD R).vertexProj (p1V1 R)
  let mk (i : Fin (n + 2)) : (F1 i).M :=
    let c : R := if h : i.1 = 0 then -(p1Coord R p1PathY (dsComp R y 0).1)
      else p1Coord R p1PathX (dsComp R y ⟨i.1 - 1, by omega⟩).1
    let a : pathAlgebra R (Fin 2) := c • pE1 R
    let a' : (p1Kron R).A := a
    ⟨a', by change pE1 R * a = a; simp only [a, mul_smul_comm, p_e1_mul_e1]⟩
  let x : (directSumObj F1).M := ∑ i : Fin (n + 2), (directSumInj F1 i).toFun (mk i)
  have hx : ∀ i, dsComp R x i = mk i := fun i ↦ by
    change DirectSum.component R (Fin (n + 2)) (fun r ↦ (F1 r).M) i
      (∑ k : Fin (n + 2), (directSumInj F1 k).toFun (mk k)) = mk i
    rw [map_sum, Finset.sum_eq_single i]
    · exact dsComp_inj_same R i _
    · intro k _ hki; exact dsComp_inj_ne R hki _
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine ⟨x, dsComp_ext R fun j ↦ Subtype.ext ?_⟩
  change ((dsComp R ((resolveNegMap R n).toFun x) j).1 : pathAlgebra R (Fin 2)) = (dsComp R y j).1
  rw [resolveNegMap_coord, vertexProj0_decomp R (dsComp R y j)]
  have hc0 : p1Coord R p1Path0 (dsComp R y j).1 = 0 := by
    have := congrArg (fun z ↦ z.1 j) hy0
    rwa [resolveNegAug_fst] at this
  have hcX : p1Coord R p1Path1 (dsComp R x j.succ).1 = p1Coord R p1PathX (dsComp R y j).1 := by
    rw [hx]
    change p1Coord R p1Path1 ((if h : j.succ.1 = 0 then _ else
      p1Coord R p1PathX (dsComp R y ⟨j.succ.1 - 1, by omega⟩).1) • pE1 R) = _
    simp [p1Coord_e1_e1]
  have hcY : -(p1Coord R p1Path1 (dsComp R x j.castSucc).1) = p1Coord R p1PathY (dsComp R y j).1 := by
    rw [hx]
    by_cases h0 : j.1 = 0
    · have hj0 : j = 0 := Fin.ext h0
      subst hj0
      change -(p1Coord R p1Path1 ((if h : (0 : Fin (n + 2)).1 = 0 then
        -(p1Coord R p1PathY (dsComp R y 0).1) else _) • pE1 R)) = _
      simp [p1Coord_e1_e1]
    · have hne : ¬ (j.castSucc.1 = 0) := by simpa using h0
      change -(p1Coord R p1Path1 ((if h : j.castSucc.1 = 0 then _ else
        p1Coord R p1PathX (dsComp R y ⟨j.castSucc.1 - 1, by omega⟩).1) • pE1 R)) = _
      simp only [hne, ↓reduceDIte, map_smul, smul_eq_mul, p1Coord_e1_e1, mul_one]
      let k : Fin n := ⟨j.1 - 1, by omega⟩
      have h1 := congrArg (fun z ↦ z.2 k) hy0
      rw [resolveNegAug_snd] at h1
      have hk1 : k.castSucc = ⟨j.castSucc.1 - 1, by omega⟩ := Fin.ext (by simp [k])
      have hk2 : k.succ = j := Fin.ext (by dsimp [k]; omega)
      rw [hk1, hk2] at h1
      exact neg_eq_iff_add_eq_zero.mpr h1
  rw [hc0, zero_smul, zero_add, hcX, sub_eq_add_neg, ← neg_smul, hcY]

theorem resolveNegQuasiIso (n : ℕ) :
    QuasiIso ((forgetToCochainComplex (p1Kron R)).map
      (coneToCoker (resolveNegMap R n) (resolveNegAug R n) (resolveNeg_comp_aug R n))) :=
  quasiIso_coneToCoker_of_d_zero (resolveNegMap R n) (resolveNegAug R n)
    (directSum_d_zero R fun _ ↦ vertexProj_d_zero R (p1V1 R))
    (directSum_d_zero R fun _ ↦ vertexProj_d_zero R (p1V0 R))
    (fun _ ↦ rfl)
    (resolveNegMap_inj R n) (resolveNegAug_surj R n) (resolveNeg_comp_aug R n)
    (resolveNeg_exact R n)

/-- Degree-shift isomorphism `shift (lineBundleNegDeg0 R n) (-1) ≅ lineBundleNeg R n`. -/
def shiftNegDeg0Iso (n : ℕ) :
    DifferentialGradedModule.shift (lineBundleNegDeg0 R n) (-1) ≅ lineBundleNeg R n where
  hom :=
    { toFun := LinearMap.id
      map_smul := fun _ _ ↦ rfl
      map_grading := fun m x hx ↦ by
        change x ∈ if m + (-1 : ℤ) = 0 then
          (⊤ : Submodule R ((Fin (n + 1) → R) × (Fin n → R))) else ⊥ at hx
        change x ∈ if m = 1 then
          (⊤ : Submodule R ((Fin (n + 1) → R) × (Fin n → R))) else ⊥
        by_cases hm : m = 1
        · simp only [hm, ↓reduceIte]; trivial
        · have hne : m + (-1 : ℤ) ≠ 0 := by omega
          simp only [hne, ↓reduceIte] at hx
          simp only [hm, ↓reduceIte]
          exact hx
      map_d := LinearMap.ext fun _ ↦ by
        change (-1 : ℤ).negOnePow • (0 : (Fin (n + 1) → R) × (Fin n → R)) = 0
        exact smul_zero _ }
  inv :=
    { toFun := LinearMap.id
      map_smul := fun _ _ ↦ rfl
      map_grading := fun m x hx ↦ by
        change x ∈ if m = 1 then
          (⊤ : Submodule R ((Fin (n + 1) → R) × (Fin n → R))) else ⊥ at hx
        change x ∈ if m + (-1 : ℤ) = 0 then
          (⊤ : Submodule R ((Fin (n + 1) → R) × (Fin n → R))) else ⊥
        by_cases hm : m = 1
        · subst hm
          have h0 : (1 : ℤ) + (-1 : ℤ) = 0 := by omega
          simp only [h0, ↓reduceIte]; trivial
        · have hne : m + (-1 : ℤ) ≠ 0 := by omega
          simp only [hm, ↓reduceIte] at hx
          simp only [hne, ↓reduceIte]
          exact hx
      map_d := LinearMap.ext fun _ ↦ by
        change (0 : (Fin (n + 1) → R) × (Fin n → R)) = (-1 : ℤ).negOnePow • 0
        exact (smul_zero _).symm }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The canonical quasi-isomorphism `lineBundleRes R j ⟶ lineBundle R j` for every `j : ℤ`. -/
def lineBundleResMap (j : ℤ) : lineBundleRes R j ⟶ lineBundle R j :=
  match j with
  | Int.ofNat 0 => (vertexProj0Iso R).hom
  | Int.ofNat (n + 1) =>
    coneToCoker (resolvePosMap R (n + 1)) (resolvePosAug R (n + 1)) (resolvePos_comp_aug R (n + 1))
  | Int.negSucc 0 => (vertexProj1Iso R).hom
  | Int.negSucc (n + 1) =>
    DifferentialGradedModule.shiftMap
      (coneToCoker (resolveNegMap R n) (resolveNegAug R n) (resolveNeg_comp_aug R n)) (-1) ≫
      (shiftNegDeg0Iso R n).hom

private lemma isIso_toDerivedCategory_shiftMap {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (f : M ⟶ N) (k : ℤ)
    (hf : QuasiIso ((forgetToCochainComplex A).map f)) :
    IsIso ((toDerivedCategory' A).map (DifferentialGradedModule.shiftMap f k)) := by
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

theorem lineBundleResMap_quasiIso (j : ℤ) :
    QuasiIso ((forgetToCochainComplex (p1Kron R)).map (lineBundleResMap R j)) := by
  cases j with
  | ofNat m =>
    cases m with
    | zero =>
      change QuasiIso ((forgetToCochainComplex (p1Kron R)).map (vertexProj0Iso R).hom)
      have : IsIso ((forgetToCochainComplex (p1Kron R)).map (vertexProj0Iso R).hom) :=
        Functor.map_isIso _ _
      infer_instance
    | succ n =>
      exact resolvePosQuasiIso R (n + 1)
  | negSucc m =>
    cases m with
    | zero =>
      change QuasiIso ((forgetToCochainComplex (p1Kron R)).map (vertexProj1Iso R).hom)
      have : IsIso ((forgetToCochainComplex (p1Kron R)).map (vertexProj1Iso R).hom) :=
        Functor.map_isIso _ _
      infer_instance
    | succ n =>
      dsimp only [lineBundleResMap]
      have h1 : IsIso ((toDerivedCategory' (p1Kron R)).map
          (DifferentialGradedModule.shiftMap
            (coneToCoker (resolveNegMap R n) (resolveNegAug R n) (resolveNeg_comp_aug R n)) (-1))) :=
        isIso_toDerivedCategory_shiftMap R _ (-1) (resolveNegQuasiIso R n)
      have h2 : IsIso ((toDerivedCategory' (p1Kron R)).map (shiftNegDeg0Iso R n).hom) :=
        Functor.map_isIso _ _
      have h3 : IsIso ((toDerivedCategory' (p1Kron R)).map
          (DifferentialGradedModule.shiftMap
            (coneToCoker (resolveNegMap R n) (resolveNegAug R n) (resolveNeg_comp_aug R n)) (-1) ≫
            (shiftNegDeg0Iso R n).hom)) := by
        rw [Functor.map_comp]; infer_instance
      exact (isIso_q_map_toHomotopyCategory_map_iff _ _).mp h3

end ResolutionExactness

end IntegralARC.ProjectiveLine
