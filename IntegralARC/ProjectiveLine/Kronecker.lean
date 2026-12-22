module

public import IntegralARC.Lift.OrderedQuiver
public import IntegralARC.Lift.KroneckerTwoArrow
public import IntegralARC.Line.LineAlgDef
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.OfArrows

/-! # The ordinary Kronecker algebra of the projective line and its line bundles

Under Beilinson's equivalence `D(ℙ¹_R) ≃ D(K_R)`, the projective line is modeled by the
ordinary degree-0 Kronecker algebra `p1Kron R` on two vertices `0` (representing `𝒪`) and
`1` (representing `𝒪(-1)`), with two degree-0 arrows `X, Y : 1 ⟶ 0` and zero differential.

In right `p1Kron R`-modules, an arrow `a : 1 ⟶ 0` acts as a linear map `M₀ → M₁`, so a
right module is a covariant representation `M₀ ⇉ M₁` (`RHom(𝒪, U) ⇉ RHom(𝒪(-1), U)`).

This file constructs:
* `p1KronData R : OrderedQuiverDGData R (n := 2)` and `p1KronFD R : FiniteDirectedDGA R`,
  supported in degree `0`;
* `p1KronRep R q M₀ M₁ actX actY`, building a single-degree right `p1Kron R`-module from
  two `R`-modules and two linear maps `M₀ →ₗ[R] M₁`;
* the line bundles `lineBundle R (j : ℤ)` (`𝒪(j)`) for every integer `j : ℤ`;
* explicit two-term finite vertex-cell resolutions `lineBundleRes R j` over any commutative ring `R`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open CategoryTheory DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
open MulOpposite TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Line
open scoped DirectSum

section Quiver

/-- Arrows of the ordinary projective-line Kronecker quiver on `Fin 2`:
two arrows `true` (`X`) and `false` (`Y`) from `1` to `0`, and no other arrows. -/
abbrev P1Arrow (i j : Fin 2) : Type :=
  if i = 1 ∧ j = 0 then Bool else PEmpty

/-- The projective-line Kronecker quiver instance on `Fin 2`. -/
@[instance_reducible]
def p1Quiver : Quiver.{0} (Fin 2) := ⟨P1Arrow⟩

attribute [local instance] p1Quiver

/-- The arrow `X : 1 ⟶ 0`. -/
abbrev p1X : (1 : Fin 2) ⟶ (0 : Fin 2) :=
  show P1Arrow 1 0 from by
    dsimp [P1Arrow]; exact true

/-- The arrow `Y : 1 ⟶ 0`. -/
abbrev p1Y : (1 : Fin 2) ⟶ (0 : Fin 2) :=
  show P1Arrow 1 0 from by
    dsimp [P1Arrow]; exact false

instance (i j : Fin 2) : Finite (i ⟶ j) := by
  change Finite (P1Arrow i j)
  dsimp [P1Arrow]
  split_ifs <;> infer_instance

instance (i j : Fin 2) : DecidableEq (i ⟶ j) := by
  change DecidableEq (P1Arrow i j)
  dsimp [P1Arrow]
  split_ifs <;> infer_instance

lemma p1Arrow_eq {i j : Fin 2} (a : i ⟶ j) : i = 1 ∧ j = 0 := by
  change P1Arrow i j at a
  dsimp [P1Arrow] at a
  split_ifs at a with h
  · exact h
  · exact a.elim

variable (R : Type) [CommRing R]

/-- The ordered quiver DG data for the ordinary degree-0 Kronecker algebra `K_R`. -/
def p1KronData : OrderedQuiverDGData R (n := 2) :=
  OrderedQuiverDGData.ofTwoDegrees R
    (decreases := fun {i j} a ↦ by
      obtain ⟨rfl, rfl⟩ := p1Arrow_eq a
      decide)
    (degree := fun _ ↦ 0)
    (degree_bound := fun _ ↦ ⟨by omega, le_refl 0⟩)
    (boundary := fun _ ↦ 0)
    (left := fun _ ↦ mul_zero _)
    (right := fun _ ↦ zero_mul _)
    (homogeneous := fun _ ↦ zero_mem _)

/-- The finite directed DG algebra `K_R` on `Fin 2`. -/
abbrev p1KronFD : FiniteDirectedDGA R := (p1KronData R).finiteDirectedDGA

/-- The two vertices of `p1KronFD R`. -/
abbrev p1V0 : Fin (p1KronFD R).numVertices := (0 : Fin 2)
abbrev p1V1 : Fin (p1KronFD R).numVertices := (1 : Fin 2)

/-- The underlying DG algebra `K_R`. -/
abbrev p1Kron : DifferentialGradedAlgebra.{0, 0} R := (p1KronFD R).toDGA

/-- The two degree-0 arrow elements `X, Y` and vertex idempotents `e₀, e₁` in `p1Kron R`. -/
abbrev kronX : (p1Kron R).A := ofArrow (k := R) (Q := Fin 2) p1X
abbrev kronY : (p1Kron R).A := ofArrow (k := R) (Q := Fin 2) p1Y
abbrev kronE0 : (p1Kron R).A := vertexIdempotent R (0 : Fin 2)
abbrev kronE1 : (p1Kron R).A := vertexIdempotent R (1 : Fin 2)

theorem p1Kron_grading_eq_bot (n : ℤ) (hn : n ≠ 0) : (p1Kron R).grading n = ⊥ := by
  apply le_antisymm _ bot_le
  change gradeBy R (p1KronData R).degree n ≤ ⊥
  rw [gradeBy_eq_span_image_basis]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨i, j, p⟩, hp, rfl⟩
  have hw : p.addWeight (p1KronData R).degree = 0 := by
    clear hp
    induction p with
    | nil => exact Quiver.Path.addWeight_nil (p1KronData R).degree _
    | cons q e ih =>
      rw [Quiver.Path.addWeight_cons, ih]
      change (0 : ℤ) + 0 = 0
      rfl
  exact False.elim (hn (hw.symm.trans hp).symm)

instance p1Kron_supported : IsSupportedIn (p1Kron R) 0 where
  grading_eq_bot n hn := p1Kron_grading_eq_bot R n (by omega)

theorem p1Kron_d_eq_zero : (p1Kron R).d = 0 := by
  apply LinearMap.ext
  intro a
  change liftDerivation R (p1KronData R).degree (p1KronData R).boundary a = 0
  have hspan : a ∈ Submodule.span R (Set.range (pathAlgebraBasis R (Fin 2))) := by
    rw [(pathAlgebraBasis R (Fin 2)).span_eq]; trivial
  refine Submodule.span_induction (p := fun x _ ↦
      liftDerivation R (p1KronData R).degree (p1KronData R).boundary x = 0)
    ?_ (map_zero _) (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun r x _ hx ↦ by rw [map_smul, hx, smul_zero]) hspan
  rintro _ ⟨⟨i, j, p⟩, rfl⟩
  rw [coe_pathAlgebraBasis]
  cases p with
  | nil =>
    change liftDerivation R (p1KronData R).degree (p1KronData R).boundary
      (ofPath ⟨i, i, Quiver.Path.nil⟩) = 0
    rw [← vertexIdempotent_eq_ofPath]
    exact liftDerivation_vertexIdempotent R _ _ i
  | cons q e =>
    cases q with
    | nil =>
      change liftDerivation R (p1KronData R).degree (p1KronData R).boundary
        (ofPath ⟨_, _, e.toPath⟩) = 0
      rw [← ofArrow_eq_ofPath,
        liftDerivation_ofArrow R (p1KronData R).degree (p1KronData R).boundary (fun _ ↦ zero_mul _) e]
      rfl
    | cons q' e' =>
      have h1 := p1Arrow_eq e
      have h2 := p1Arrow_eq e'
      omega

end Quiver

section Representation

attribute [local instance] p1Quiver

variable (R : Type) [CommRing R]

lemma p1Arrow_cases (e : (1 : Fin 2) ⟶ (0 : Fin 2)) : e = p1X ∨ e = p1Y := by
  change P1Arrow 1 0 at e
  dsimp [P1Arrow] at e
  cases e
  · exact Or.inr rfl
  · exact Or.inl rfl

def p1KronE0 {M₀ M₁ : Type} [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁] : Module.End R (M₀ × M₁) where
  toFun x := (x.1, 0)
  map_add' _ _ := Prod.ext rfl (add_zero 0).symm
  map_smul' _ _ := Prod.ext rfl (smul_zero _).symm

def p1KronE1 {M₀ M₁ : Type} [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁] : Module.End R (M₀ × M₁) where
  toFun x := (0, x.2)
  map_add' _ _ := Prod.ext (add_zero 0).symm rfl
  map_smul' _ _ := Prod.ext (smul_zero _).symm rfl

def p1KronMkArr {M₀ M₁ : Type} [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁] (φ : M₀ →ₗ[R] M₁) : Module.End R (M₀ × M₁) where
  toFun x := (0, φ x.1)
  map_add' _ _ := Prod.ext (add_zero 0).symm (map_add φ _ _)
  map_smul' r _ := Prod.ext (smul_zero r).symm (map_smul φ r _)

/-- Build a right `p1Kron R`-action on `M₀ × M₁` from two `R`-linear maps `actX, actY : M₀ →ₗ[R] M₁`. -/
def p1KronAction {M₀ M₁ : Type} [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁] (actX actY : M₀ →ₗ[R] M₁) :
    pathAlgebra R (Fin 2) →ₐ[R] (Module.End R (M₀ × M₁))ᵐᵒᵖ :=
  let e : Fin 2 → (Module.End R (M₀ × M₁))ᵐᵒᵖ := fun i ↦
    if i = 0 then op (p1KronE0 R) else op (p1KronE1 R)
  let f : ∀ {i j : Fin 2}, (i ⟶ j) → (Module.End R (M₀ × M₁))ᵐᵒᵖ := fun {i j} a ↦ by
    change P1Arrow i j at a
    dsimp [P1Arrow] at a
    split_ifs at a with h
    · exact if a then op (p1KronMkArr R actX) else op (p1KronMkArr R actY)
    · exact a.elim
  let he : CompleteOrthogonalIdempotents e :=
    { idem := fun i ↦ by
        fin_cases i <;>
        (apply unop_injective; apply LinearMap.ext; rintro ⟨x, y⟩; simp [e, p1KronE0, p1KronE1])
      ortho := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · apply unop_injective; apply LinearMap.ext; rintro ⟨x, y⟩; simp [e, p1KronE0, p1KronE1]
        · apply unop_injective; apply LinearMap.ext; rintro ⟨x, y⟩; simp [e, p1KronE0, p1KronE1]
        · exact False.elim (hij rfl)
      complete := by
        apply unop_injective
        apply LinearMap.ext; rintro ⟨x, y⟩; simp [Fin.sum_univ_two, e, p1KronE0, p1KronE1] }
  let hl : ∀ {i j : Fin 2} (a : i ⟶ j), e j * f a = f a := fun {i j} a ↦ by
    obtain ⟨rfl, rfl⟩ := p1Arrow_eq a
    rcases p1Arrow_cases a with rfl | rfl <;>
    (apply unop_injective; apply LinearMap.ext; rintro ⟨x, y⟩;
     simp [f, e, p1KronE0, p1KronMkArr, p1X, p1Y])
  let hr : ∀ {i j : Fin 2} (a : i ⟶ j), f a * e i = f a := fun {i j} a ↦ by
    obtain ⟨rfl, rfl⟩ := p1Arrow_eq a
    rcases p1Arrow_cases a with rfl | rfl <;>
    (apply unop_injective; apply LinearMap.ext; rintro ⟨x, y⟩;
     simp [f, e, p1KronE1, p1KronMkArr, p1X, p1Y])
  liftAlgHomOfArrows (k := R) (Q := Fin 2) e he f hl hr

/-- A right DG module over `p1Kron R` concentrated in a single degree `q : ℤ`. -/
def p1KronRep (q : ℤ) {M₀ M₁ : Type} [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁] (actX actY : M₀ →ₗ[R] M₁) :
    DifferentialGradedModule.{0, 0, 0} (p1Kron R) :=
  letI : Module (p1Kron R).Aᵐᵒᵖ (M₀ × M₁) :=
    { smul := fun a x ↦ (p1KronAction R actX actY a.unop).unop x
      one_smul := fun x ↦ by
        exact congrArg (fun φ ↦ φ.unop x) ((p1KronAction R actX actY).map_one)
      mul_smul := fun a b x ↦ by
        exact congrArg (fun φ ↦ φ.unop x) ((p1KronAction R actX actY).map_mul b.unop a.unop)
      smul_zero := fun a ↦ map_zero _
      smul_add := fun a x y ↦ map_add _ x y
      add_smul := fun a b x ↦ by
        exact congrArg (fun φ ↦ φ.unop x) ((p1KronAction R actX actY).map_add a.unop b.unop)
      zero_smul := fun x ↦ by
        exact congrArg (fun φ ↦ φ.unop x) ((p1KronAction R actX actY).map_zero) }
  { M := M₀ × M₁
    module := inferInstance
    rmodule := inferInstance
    isScalarTower := ⟨fun r a x ↦ by
      exact congrArg (fun φ ↦ φ.unop x) (map_smul (p1KronAction R actX actY) r (a.unop : pathAlgebra R (Fin 2)))⟩
    grading := fun n ↦ if n = q then ⊤ else ⊥
    decomposition :=
      { decompose' := fun x ↦ DirectSum.of
            (fun n : ℤ ↦ ↥(if n = q then (⊤ : Submodule R (M₀ × M₁)) else ⊥)) q ⟨x, by simp⟩
        left_inv := fun x ↦ by simp [DirectSum.coeAddMonoidHom]
        right_inv := fun s ↦ by
          induction s using DirectSum.induction_on with
          | zero =>
            simp only [map_zero]
            exact map_zero _
          | of k y =>
            by_cases hk : k = q
            · subst hk
              simp [DirectSum.coeAddMonoidHom_of]
            · have hy0 : y = 0 := Subtype.ext (by
                have := y.2; simp only [hk, ↓reduceIte, Submodule.mem_bot] at this; exact this)
              simp only [hy0, map_zero]
              exact map_zero _
          | add u v hu hv =>
            rw [map_add]
            dsimp only
            have hadd : (⟨DirectSum.coeAddMonoidHom (fun n : ℤ ↦
                  if n = q then (⊤ : Submodule R (M₀ × M₁)) else ⊥) u +
                DirectSum.coeAddMonoidHom (fun n : ℤ ↦
                  if n = q then (⊤ : Submodule R (M₀ × M₁)) else ⊥) v, by simp⟩ :
                  ↥(if q = q then (⊤ : Submodule R (M₀ × M₁)) else ⊥)) =
              ⟨DirectSum.coeAddMonoidHom _ u, by simp⟩ +
              ⟨DirectSum.coeAddMonoidHom _ v, by simp⟩ := rfl
            rw [hadd, map_add]
            exact congrArg₂ (· + ·) hu hv }
    smul_mem := fun m n x a hx ha ↦ by
      by_cases hn : n = 0
      · subst hn
        rw [add_zero]
        by_cases hm : m = q
        · simp [hm]
        · simp only [hm, ↓reduceIte, Submodule.mem_bot] at hx ⊢
          rw [hx, smul_zero]
      · rw [p1Kron_grading_eq_bot R n hn, Submodule.mem_bot] at ha
        rw [ha, MulOpposite.op_zero, zero_smul]
        exact zero_mem _
    d := 0
    d_comp_d := LinearMap.ext fun _ ↦ rfl
    d_mem := fun _ _ _ ↦ zero_mem _
    leibniz := fun _ _ _ _ _ _ ↦ by
      simp [p1Kron_d_eq_zero] }

theorem p1KronAction_e0 {M₀ M₁ : Type} [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁] (actX actY : M₀ →ₗ[R] M₁) (x : M₀ × M₁) :
    (p1KronAction R actX actY (kronE0 R)).unop x = (x.1, 0) := by
  dsimp only [p1KronAction, kronE0]
  rw [liftAlgHomOfArrows_vertexIdempotent]
  rfl

theorem p1KronAction_e1 {M₀ M₁ : Type} [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁] (actX actY : M₀ →ₗ[R] M₁) (x : M₀ × M₁) :
    (p1KronAction R actX actY (kronE1 R)).unop x = (0, x.2) := by
  dsimp only [p1KronAction, kronE1]
  rw [liftAlgHomOfArrows_vertexIdempotent]
  rfl

theorem p1KronAction_X {M₀ M₁ : Type} [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁] (actX actY : M₀ →ₗ[R] M₁) (x : M₀ × M₁) :
    (p1KronAction R actX actY (kronX R)).unop x = (0, actX x.1) := by
  dsimp only [p1KronAction, kronX]
  rw [ofArrow_eq_ofPath, liftAlgHomOfArrows_ofPath_toPath]
  rfl

theorem p1KronAction_Y {M₀ M₁ : Type} [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁] (actX actY : M₀ →ₗ[R] M₁) (x : M₀ × M₁) :
    (p1KronAction R actX actY (kronY R)).unop x = (0, actY x.1) := by
  dsimp only [p1KronAction, kronY]
  rw [ofArrow_eq_ofPath, liftAlgHomOfArrows_ofPath_toPath]
  rfl

/-- Construct a DG morphism between two `p1KronRep`s in the same degree from commuting maps
`f₀ : M₀ →ₗ[R] N₀` and `f₁ : M₁ →ₗ[R] N₁`. -/
def p1KronRepHom (q : ℤ) {M₀ M₁ N₀ N₁ : Type}
    [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup N₀] [Module R N₀] [AddCommGroup N₁] [Module R N₁]
    {actX actY : M₀ →ₗ[R] M₁} {actX' actY' : N₀ →ₗ[R] N₁}
    (f₀ : M₀ →ₗ[R] N₀) (f₁ : M₁ →ₗ[R] N₁)
    (hX : ∀ m, f₁ (actX m) = actX' (f₀ m)) (hY : ∀ m, f₁ (actY m) = actY' (f₀ m)) :
    p1KronRep R q actX actY ⟶ p1KronRep R q actX' actY' where
  toFun := f₀.prodMap f₁
  map_smul x a := by
    let x' : M₀ × M₁ := x
    change f₀.prodMap f₁ ((p1KronAction R actX actY a).unop x') =
      (p1KronAction R actX' actY' a).unop (f₀.prodMap f₁ x')
    have hspan : a ∈ Submodule.span R (Set.range (pathAlgebraBasis R (Fin 2))) := by
      rw [(pathAlgebraBasis R (Fin 2)).span_eq]; trivial
    refine Submodule.span_induction (p := fun b _ ↦
        f₀.prodMap f₁ ((p1KronAction R actX actY b).unop x') =
        (p1KronAction R actX' actY' b).unop (f₀.prodMap f₁ x'))
      ?_ (by simp only [map_zero, MulOpposite.unop_zero, LinearMap.zero_apply])
      (fun b₁ b₂ _ _ h₁ h₂ ↦ by
        rw [map_add, MulOpposite.unop_add, LinearMap.add_apply, map_add, h₁, h₂,
          map_add, MulOpposite.unop_add, LinearMap.add_apply])
      (fun r b _ hb ↦ by
        rw [map_smul, MulOpposite.unop_smul, LinearMap.smul_apply, map_smul, hb,
          map_smul, MulOpposite.unop_smul, LinearMap.smul_apply])
      hspan
    rintro _ ⟨⟨i, j, p⟩, rfl⟩
    rw [coe_pathAlgebraBasis]
    cases p with
    | nil =>
      change f₀.prodMap f₁ ((p1KronAction R actX actY (ofPath ⟨i, i, Quiver.Path.nil⟩)).unop x') =
        (p1KronAction R actX' actY' (ofPath ⟨i, i, Quiver.Path.nil⟩)).unop (f₀.prodMap f₁ x')
      rw [← vertexIdempotent_eq_ofPath]
      fin_cases i
      · change f₀.prodMap f₁ ((p1KronAction R actX actY (kronE0 R)).unop x') =
          (p1KronAction R actX' actY' (kronE0 R)).unop (f₀.prodMap f₁ x')
        rw [p1KronAction_e0, p1KronAction_e0]
        exact Prod.ext rfl (map_zero f₁)
      · change f₀.prodMap f₁ ((p1KronAction R actX actY (kronE1 R)).unop x') =
          (p1KronAction R actX' actY' (kronE1 R)).unop (f₀.prodMap f₁ x')
        rw [p1KronAction_e1, p1KronAction_e1]
        exact Prod.ext (map_zero f₀) rfl
    | cons q' e =>
      cases q' with
      | nil =>
        obtain ⟨rfl, rfl⟩ := p1Arrow_eq e
        have hb : e = p1X ∨ e = p1Y := by
          change P1Arrow 1 0 at e
          dsimp [P1Arrow] at e
          cases e
          · exact Or.inr rfl
          · exact Or.inl rfl
        rcases hb with rfl | rfl
        · change f₀.prodMap f₁ ((p1KronAction R actX actY (ofPath ⟨1, 0, p1X.toPath⟩)).unop x') =
            (p1KronAction R actX' actY' (ofPath ⟨1, 0, p1X.toPath⟩)).unop (f₀.prodMap f₁ x')
          rw [← ofArrow_eq_ofPath]
          change f₀.prodMap f₁ ((p1KronAction R actX actY (kronX R)).unop x') =
            (p1KronAction R actX' actY' (kronX R)).unop (f₀.prodMap f₁ x')
          rw [p1KronAction_X, p1KronAction_X]
          exact Prod.ext (map_zero f₀) (hX x'.1)
        · change f₀.prodMap f₁ ((p1KronAction R actX actY (ofPath ⟨1, 0, p1Y.toPath⟩)).unop x') =
            (p1KronAction R actX' actY' (ofPath ⟨1, 0, p1Y.toPath⟩)).unop (f₀.prodMap f₁ x')
          rw [← ofArrow_eq_ofPath]
          change f₀.prodMap f₁ ((p1KronAction R actX actY (kronY R)).unop x') =
            (p1KronAction R actX' actY' (kronY R)).unop (f₀.prodMap f₁ x')
          rw [p1KronAction_Y, p1KronAction_Y]
          exact Prod.ext (map_zero f₀) (hY x'.1)
      | cons _ e' =>
        have h1 := p1Arrow_eq e
        have h2 := p1Arrow_eq e'
        omega
  map_grading n x hx := by
    by_cases hn : n = q
    · change (f₀.prodMap f₁) x ∈ if n = q then (⊤ : Submodule R (N₀ × N₁)) else ⊥
      simp [hn]
    · change x ∈ if n = q then (⊤ : Submodule R (M₀ × M₁)) else ⊥ at hx
      change (f₀.prodMap f₁) x ∈ if n = q then (⊤ : Submodule R (N₀ × N₁)) else ⊥
      simp only [hn, ↓reduceIte, Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]
  map_d := LinearMap.ext fun _ ↦ (f₀.prodMap f₁).map_zero

end Representation

section LineBundles

attribute [local instance] p1Quiver

variable (R : Type) [CommRing R]

/-- Multiplication by `X` from degree `n` polynomials to degree `n + 1` polynomials:
`X^{n-k} Y^k ↦ X^{n+1-k} Y^k` (index `k ↦ k.castSucc`). -/
def polyMulX (n : ℕ) : (Fin n → R) →ₗ[R] (Fin (n + 1) → R) where
  toFun v j := if h : j.1 < n then v ⟨j.1, h⟩ else 0
  map_add' u v := by ext j; dsimp; split_ifs <;> simp
  map_smul' r v := by ext j; dsimp; split_ifs <;> simp

/-- Multiplication by `Y` from degree `n` polynomials to degree `n + 1` polynomials:
`X^{n-k} Y^k ↦ X^{n-k} Y^{k+1}` (index `k ↦ k.succ`). -/
def polyMulY (n : ℕ) : (Fin n → R) →ₗ[R] (Fin (n + 1) → R) where
  toFun v j := if h : 0 < j.1 then v ⟨j.1 - 1, by omega⟩ else 0
  map_add' u v := by ext j; dsimp; split_ifs <;> simp
  map_smul' r v := by ext j; dsimp; split_ifs <;> simp

/-- Dual of multiplication by `X`: drops the last coordinate (`Fin (n + 1) → R` to `Fin n → R`). -/
def dualMulX (n : ℕ) : (Fin (n + 1) → R) →ₗ[R] (Fin n → R) where
  toFun f i := f i.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dual of multiplication by `Y`: drops the first coordinate (`Fin (n + 1) → R` to `Fin n → R`). -/
def dualMulY (n : ℕ) : (Fin (n + 1) → R) →ₗ[R] (Fin n → R) where
  toFun f i := f i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The line bundle `𝒪(n)` for `n ≥ 0` in degree `0`:
`M₀ = R[X, Y]_n ≃ Fin (n + 1) → R`, `M₁ = R[X, Y]_{n+1} ≃ Fin (n + 2) → R`. -/
def lineBundleNonneg (n : ℕ) : DifferentialGradedModule.{0, 0, 0} (p1Kron R) :=
  p1KronRep R 0 (polyMulX R (n + 1)) (polyMulY R (n + 1))

/-- The line bundle `𝒪(-1)` in degree `0`: `M₀ = 0`, `M₁ = R`. -/
def lineBundleNegOne : DifferentialGradedModule.{0, 0, 0} (p1Kron R) :=
  p1KronRep R 0 (polyMulX R 0) (polyMulY R 0)

/-- The line bundle `𝒪(-(n + 2))` for `n ≥ 0`, concentrated in degree `+1`:
`M₀ = (R[X, Y]_n)^∨ ≃ Fin (n + 1) → R`, `M₁ = (R[X, Y]_{n-1})^∨ ≃ Fin n → R`. -/
def lineBundleNeg (n : ℕ) : DifferentialGradedModule.{0, 0, 0} (p1Kron R) :=
  p1KronRep R 1 (dualMulX R n) (dualMulY R n)

/-- The line bundle `𝒪(j)` on `ℙ¹_R` for any integer `j : ℤ`. -/
def lineBundle (j : ℤ) : DifferentialGradedModule.{0, 0, 0} (p1Kron R) :=
  match j with
  | Int.ofNat n => lineBundleNonneg R n
  | Int.negSucc 0 => lineBundleNegOne R
  | Int.negSucc (n + 1) => lineBundleNeg R n

end LineBundles

section Resolutions

attribute [local instance] p1Quiver

variable (R : Type) [CommRing R]

/-- Left multiplication by `X` or `Y` gives a DG morphism `e₁ K_R ⟶ e₀ K_R` (`𝒪(-1) ⟶ 𝒪`). -/
def kronLeftMul (a : (1 : Fin 2) ⟶ (0 : Fin 2)) :
    (p1KronFD R).vertexProj (p1V1 R) ⟶ (p1KronFD R).vertexProj (p1V0 R) :=
  let a' : (p1Kron R).A := ofArrow (k := R) a
  { toFun :=
      { toFun := fun p ↦ ⟨a' * p.1, by
          change kronE0 R * (a' * p.1) = a' * p.1
          rw [← mul_assoc]
          exact congrArg (· * p.1) (vertexIdempotent_mul_ofArrow_self (k := R) (Q := Fin 2) a)⟩
        map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (mul_smul_comm _ _ _) }
    map_smul := fun p b ↦ Subtype.ext (mul_assoc _ _ _).symm
    map_grading := fun n p hp ↦ by
      have ha : a' ∈ (p1Kron R).grading 0 :=
        ofArrow_mem_gradeBy (k := R) (p1KronData R).degree a
      have hm := SetLike.mul_mem_graded ha hp
      rwa [zero_add] at hm
    map_d := LinearMap.ext fun p ↦ Subtype.ext (by
      change a' * (p1Kron R).d p.1 = (p1Kron R).d (a' * p.1)
      rw [p1Kron_d_eq_zero]; simp) }

/-- Helper: build a morphism `directSumObj F ⟶ directSumObj G` from a matrix of morphisms
`f : Fin m → Fin n → (F i ⟶ G j)`. -/
def directSumMatrix {m n : ℕ} {F : Fin m → DifferentialGradedModule.{0, 0, 0} (p1Kron R)}
    {G : Fin n → DifferentialGradedModule.{0, 0, 0} (p1Kron R)}
    (f : ∀ (i : Fin m) (j : Fin n), F i ⟶ G j) :
    directSumObj F ⟶ directSumObj G :=
  directSumDesc F fun i ↦ ∑ j : Fin n, f i j ≫ directSumInj G j

/-- The bidiagonal map `(e₁ K_R)^n ⟶ (e₀ K_R)^(n+1)` resolving `𝒪(n)` for `n ≥ 1`:
`e₁^{(k)} ↦ Y · e₀^{(k)} - X · e₀^{(k+1)}`. -/
def resolvePosMap (n : ℕ) :
    directSumObj (fun _ : Fin n ↦ (p1KronFD R).vertexProj (p1V1 R)) ⟶
      directSumObj (fun _ : Fin (n + 1) ↦ (p1KronFD R).vertexProj (p1V0 R)) :=
  directSumMatrix R fun i j ↦
    if j.1 = i.1 then kronLeftMul R p1Y
    else if j.1 = i.1 + 1 then -(kronLeftMul R p1X)
    else 0

/-- The bidiagonal map `(e₁ K_R)^(n+2) ⟶ (e₀ K_R)^(n+1)` resolving `𝒪(-(n+2))` (`n ≥ 0`):
row `j` sends `v ↦ X · v_{j+1} - Y · v_j`. -/
def resolveNegMap (n : ℕ) :
    directSumObj (fun _ : Fin (n + 2) ↦ (p1KronFD R).vertexProj (p1V1 R)) ⟶
      directSumObj (fun _ : Fin (n + 1) ↦ (p1KronFD R).vertexProj (p1V0 R)) :=
  directSumMatrix R fun i j ↦
    if i.1 = j.1 + 1 then kronLeftMul R p1X
    else if i.1 = j.1 then -(kronLeftMul R p1Y)
    else 0

/-- Explicit finite vertex-cell resolution of `𝒪(j)` over `p1KronFD R` for every `j : ℤ`. -/
def lineBundleRes (j : ℤ) : DifferentialGradedModule.{0, 0, 0} (p1Kron R) :=
  match j with
  | Int.ofNat 0 => (p1KronFD R).vertexProj (p1V0 R)
  | Int.ofNat (n + 1) => coneModule (resolvePosMap R (n + 1))
  | Int.negSucc 0 => (p1KronFD R).vertexProj (p1V1 R)
  | Int.negSucc (n + 1) => DifferentialGradedModule.shift (coneModule (resolveNegMap R n)) (-1)

/-- Every `lineBundleRes R j` is a finite vertex-cell module over `p1KronFD R`. -/
theorem lineBundleRes_cell (j : ℤ) : (p1KronFD R).HasFiniteVertexCell (lineBundleRes R j) := by
  cases j with
  | ofNat n =>
    cases n with
    | zero => exact .vertexProj (p1V0 R)
    | succ m =>
      exact .cone (resolvePosMap R (m + 1))
        (.directSumFin fun _ ↦ .vertexProj (p1V1 R))
        (.directSumFin fun _ ↦ .vertexProj (p1V0 R))
  | negSucc n =>
    cases n with
    | zero => exact .vertexProj (p1V1 R)
    | succ m =>
      exact (FiniteDirectedDGA.HasFiniteVertexCell.cone (resolveNegMap R m)
        (.directSumFin fun _ ↦ .vertexProj (p1V1 R))
        (.directSumFin fun _ ↦ .vertexProj (p1V0 R))).shift (-1)

end Resolutions

end IntegralARC.ProjectiveLine
