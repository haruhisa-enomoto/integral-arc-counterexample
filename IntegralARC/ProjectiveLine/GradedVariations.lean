/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.Graphs
public import IntegralARC.Lift.QuiverDiagonalGraded
public import IntegralARC.Lift.QuiverMarkDerived

/-! # Graded variations complex and pin fiber sequence on the 8-vertex diagram

This module sets up the general graded hom-complex machinery for zero-differential `{0, 1}`-graded
representations `P1ZeroDiffRaw R` over `p1Data R withPin` (`A₀` and `A`):

1. **Nonpositive rank theorem (`nonpos_d_mem_rankSpan`)**: for any `QuiverDGData R` whose arrows
   all have nonpositive degree, `d(ofArrow b)` lies in `rankSpan R (fun c ↦ (-deg c).toNat < (-deg b).toNat)`.
2. **Homotopical projectivity (`p1RightDiagonal_leftOrthogonal`)**: for any `D : P1ZeroDiffRaw R`,
   the small diagonal cone `(p1Data R withPin).rightDiagonalResolution (D.toDGMod withPin hD)`
   is homotopically projective (`leftOrthogonal` to `acyclic'`), so its hom-complex computes
   derived morphisms in `derivedCategory'`.
3. **Graded coordinate API (`vVal`, `aVal`, `mkDiagHom`, `diagHom_ext`, `aVal_mul`, `vVal_d`, `aVal_d`)**:
   explicit vertex and arrow coordinates for `HomogeneousMap D.algebra (D.rightDiagonalResolution X) Y s`
   when `X.d = 0` and `Y.d = 0`.
4. **Specialized `P1Var` wrapper & Pin fiber sequence (`forgetVarMap`, `aVal_d_pin`)**: clean
   `P1V withPin`-typed coordinate API and the exact degreewise-surjective cochain map forgetting `η`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra MulOpposite
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
open IntegralARC.Lift IntegralARC.Lift.QuiverDGData

set_option backward.isDefEq.respectTransparency false

/-- Shorthand for the arrow-boundary vanishing condition of a `P1ZeroDiffRaw R`. -/
abbrev P1ZeroDiffRaw.IsClosed {R : Type} [CommRing R] (D : P1ZeroDiffRaw R) (withPin : Bool) : Prop :=
  ∀ l : P1Label, (withPin = true ∨ l.isPin = false) →
    D.action withPin (p1LabelBoundary (withPin := withPin) R l) = 0

/-! ## Section 1: Universal nonpositive rank and `{0, 1}`-graded `NullHom` -/

section HomotopicalProjective

open CategoryTheory

variable {R : Type} [CommRing R] {n : ℕ} [Quiver (Fin n)] [∀ i j : Fin n, DecidableEq (i ⟶ j)]

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] in
/-- In a nonpositively graded quiver DG algebra, every non-empty path of total weight `> w` lies in
`NonUnitalAlgebra.adjoin R (arrowsOf (fun c ↦ (-D.degree c).toNat < (-w).toNat))`. -/
private lemma ofPath_mem_adjoin_of_nonpos (D : QuiverDGData R (n := n))
    (hnonpos : ∀ {i j : Fin n} (e : i ⟶ j), D.degree e ≤ 0)
    (w : ℤ) {i j : Fin n} (p : Quiver.Path i j) (hlen : p.length ≠ 0)
    (hw : w < p.addWeight D.degree) :
    (ofPath ⟨i, j, p⟩ : pathAlgebra R (Fin n)) ∈
      NonUnitalAlgebra.adjoin R
        (arrowsOf (R := R) (fun c : (Σ u v : Fin n, u ⟶ v) ↦
          (-D.degree c.2.2).toNat < (-w).toNat)) := by
  induction p with
  | nil => exact absurd rfl hlen
  | @cons j k p e ih =>
    have hsplit : (ofPath ⟨i, k, p.cons e⟩ : pathAlgebra R (Fin n)) =
        ofArrow (k := R) e * ofPath ⟨i, j, p⟩ := by
      rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl
    rw [Quiver.Path.addWeight_cons] at hw
    have hp_le : p.addWeight D.degree ≤ 0 := by
      clear hw ih hsplit e k hlen
      induction p with
      | nil => rw [Quiver.Path.addWeight_nil]
      | @cons j k p e ih' =>
        rw [Quiver.Path.addWeight_cons]
        have := hnonpos e
        omega
    have he_le : D.degree e ≤ 0 := hnonpos e
    have he_rank : (-D.degree e).toNat < (-w).toNat := by omega
    have he_in : (ofArrow (k := R) e : pathAlgebra R (Fin n)) ∈
        arrowsOf (R := R) (fun c : (Σ u v : Fin n, u ⟶ v) ↦
          (-D.degree c.2.2).toNat < (-w).toNat) := ⟨⟨j, k, e⟩, he_rank, rfl⟩
    have he_mem : (ofArrow (k := R) e : pathAlgebra R (Fin n)) ∈
        NonUnitalAlgebra.adjoin R
          (arrowsOf (R := R) (fun c : (Σ u v : Fin n, u ⟶ v) ↦
            (-D.degree c.2.2).toNat < (-w).toNat)) :=
      NonUnitalAlgebra.subset_adjoin (R := R) he_in
    rw [hsplit]
    cases p with
    | nil =>
      rw [← vertexIdempotent_eq_ofPath, ofArrow_mul_vertexIdempotent_self]
      exact he_mem
    | cons p' e' =>
      exact mul_mem he_mem (ih (by simp) (by omega))

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] in
/-- In a nonpositively graded quiver DG algebra, every path of total weight `> w` lies in
`rankSpan R (fun c ↦ (-D.degree c).toNat < (-w).toNat)`. -/
private lemma ofPath_mem_rankSpan_of_nonpos (D : QuiverDGData R (n := n))
    (hnonpos : ∀ {i j : Fin n} (e : i ⟶ j), D.degree e ≤ 0)
    (w : ℤ) {i j : Fin n} (p : Quiver.Path i j) (hw : w < p.addWeight D.degree) :
    (ofPath ⟨i, j, p⟩ : pathAlgebra R (Fin n)) ∈
      rankSpan R (fun c : (Σ u v : Fin n, u ⟶ v) ↦ (-D.degree c.2.2).toNat < (-w).toNat) := by
  cases p with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  | cons p' e =>
    exact Submodule.mem_sup_left (ofPath_mem_adjoin_of_nonpos D hnonpos w (p'.cons e) (by simp) hw)

omit [∀ i j : Fin n, DecidableEq (i ⟶ j)] in
/-- In any nonpositively graded `QuiverDGData R`, the differential of every arrow `b` lies in
`rankSpan` of strictly lower `(-deg).toNat`. -/
theorem nonpos_d_mem_rankSpan (D : QuiverDGData R (n := n))
    (hnonpos : ∀ {i j : Fin n} (e : i ⟶ j), D.degree e ≤ 0)
    (b : Σ i j : Fin n, i ⟶ j) :
    D.algebra.d (ofArrow b.2.2) ∈
      rankSpan R (fun c : (Σ u v : Fin n, u ⟶ v) ↦
        (-D.degree c.2.2).toNat < (-D.degree b.2.2).toNat) := by
  have hmem : D.algebra.d (ofArrow b.2.2) ∈ gradeBy R D.degree (D.degree b.2.2 + 1) := by
    have h1 := ofArrow_mem_gradeBy (k := R) D.degree b.2.2
    exact D.algebra.d_mem _ _ h1
  rw [gradeBy_eq_span_image_basis] at hmem
  refine Submodule.span_induction
    (p := fun x _ ↦ x ∈ rankSpan R (fun c : (Σ u v : Fin n, u ⟶ v) ↦
      (-D.degree c.2.2).toNat < (-D.degree b.2.2).toNat))
    ?_ (zero_mem _) (fun _ _ _ _ ha hb ↦ add_mem ha hb)
    (fun r _ _ ha ↦ Submodule.smul_mem _ r ha) hmem
  rintro _ ⟨q, hq, rfl⟩
  rw [coe_pathAlgebraBasis]
  exact ofPath_mem_rankSpan_of_nonpos D hnonpos (D.degree b.2.2) q.2.2 (by dsimp at hq; omega)

/-- Any zero-differential `{0, 1}`-graded `P1ZeroDiffRaw R` module satisfies `NullHom` into every
acyclic DG module over `p1Data R withPin`. -/
theorem p1Raw_nullHom {withPin : Bool} (X : P1ZeroDiffRaw R) (hX : X.IsClosed withPin) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    ∀ (Y : DifferentialGradedModule.{0, 0, 0} (p1Data R withPin).algebra),
      Y.toCochainComplex.Acyclic →
      (p1Data R withPin).NullHom
        ((p1Data R withPin).diagonalBimoduleOfRight (X.toDGMod withPin hX)) Y := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  intro Y hY k ε u hu hc
  let Xm := X.toDGMod withPin hX
  let V0 := ∀ v : Fin 8, Fin (X.dim0 v) → R
  let V1 := ∀ v : Fin 8, Fin (X.dim1 v) → R
  let in0 : V0 →ₗ[R] X.Carrier :=
    { toFun := fun f v ↦ (f v, 0)
      map_add' := fun _ _ ↦ funext fun _ ↦ Prod.ext rfl (add_zero 0).symm
      map_smul' := fun r _ ↦ funext fun _ ↦ Prod.ext rfl (smul_zero r).symm }
  let in1 : V1 →ₗ[R] X.Carrier :=
    { toFun := fun f v ↦ (0, f v)
      map_add' := fun _ _ ↦ funext fun _ ↦ Prod.ext (add_zero 0).symm rfl
      map_smul' := fun r _ ↦ funext fun _ ↦ Prod.ext (smul_zero r).symm rfl }
  let pr0 : X.Carrier →ₗ[R] V0 :=
    { toFun := fun x v ↦ (x v).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let pr1 : X.Carrier →ₗ[R] V1 :=
    { toFun := fun x v ↦ (x v).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrecon : ∀ x : X.Carrier, in0 (pr0 x) + in1 (pr1 x) = x := fun x ↦
    funext fun v ↦ Prod.ext (add_zero _) (zero_add _)
  have hmem0 : ∀ f : V0, in0 f ∈ Xm.grading 0 := fun _ ↦ by
    change ∀ v, (in0 _ v).2 = 0; intro _; rfl
  have hmem1 : ∀ f : V1, in1 f ∈ Xm.grading 1 := fun _ ↦ by
    change ∀ v, (in1 _ v).1 = 0; intro _; rfl
  have hd0 : ∀ x : X.Carrier, ((p1Data R withPin).diagonalBimoduleOfRight Xm).differential x = 0 :=
    fun _ ↦ rfl
  have huc : ∀ x, Y.d (u x) = 0 := fun x ↦ by
    rw [hc x, hd0, map_zero, smul_zero]
  obtain ⟨H0, hH0g, hH0d⟩ := exists_linear_primitive hY (0 + k) (u.comp in0)
    (fun f ↦ hu 0 (in0 f) (hmem0 f)) (fun f ↦ huc (in0 f))
  obtain ⟨H1, hH1g, hH1d⟩ := exists_linear_primitive hY (1 + k) (u.comp in1)
    (fun f ↦ hu 1 (in1 f) (hmem1 f)) (fun f ↦ huc (in1 f))
  let H : X.Carrier →ₗ[R] Y.M := H0.comp pr0 + H1.comp pr1
  refine ⟨H, ?_, ?_⟩
  · intro m x hx
    by_cases hm0 : m = 0
    · subst hm0
      have hx1 : pr1 x = 0 := funext fun v ↦ hx v
      change H0 (pr0 x) + H1 (pr1 x) ∈ Y.grading (0 + (k - 1))
      rw [hx1, map_zero, add_zero, show (0 : ℤ) + (k - 1) = 0 + k - 1 by omega]
      exact hH0g (pr0 x)
    · by_cases hm1 : m = 1
      · subst hm1
        have hx0 : pr0 x = 0 := funext fun v ↦ by
          change (x v).1 = 0
          have hx' : x ∈ X.degSub 1 := hx
          simp only [P1ZeroDiffRaw.degSub, one_ne_zero, ↓reduceIte] at hx'
          exact hx' v
        change H0 (pr0 x) + H1 (pr1 x) ∈ Y.grading (1 + (k - 1))
        rw [hx0, map_zero, zero_add, show (1 : ℤ) + (k - 1) = 1 + k - 1 by omega]
        exact hH1g (pr1 x)
      · have hxbot : x = 0 := by
          have hx' : x ∈ X.degSub m := hx
          rw [X.degSub_eq_bot hm0 hm1] at hx'
          exact hx'
        rw [hxbot, map_zero]
        exact zero_mem _
  · intro x
    rw [hd0, map_zero, smul_zero, add_zero]
    change u x = Y.d (H0 (pr0 x) + H1 (pr1 x))
    rw [map_add, hH0d, hH1d, LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]
    exact congrArg u (hrecon x).symm

/-- The small diagonal resolution of any `P1ZeroDiffRaw R` module over `p1Data R withPin`
is homotopically projective (`leftOrthogonal` to `acyclic'`). -/
theorem p1RightDiagonal_leftOrthogonal {withPin : Bool} (X : P1ZeroDiffRaw R)
    (hX : X.IsClosed withPin) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
      fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin i j))
    (acyclic' (p1Data R withPin).algebra).leftOrthogonal
      ((toHomotopyCategory (p1Data R withPin).algebra).obj
        ((p1Data R withPin).rightDiagonalResolution (X.toDGMod withPin hX))) := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin i j))
  have hnonpos : ∀ {i j : Fin 8} (e : i ⟶ j), (p1Data R withPin).degree e ≤ 0 :=
    fun e ↦ e.1.deg_nonpos
  exact (p1Data R withPin).tensorDiagonal_leftOrthogonal_of_nullHom
    ((p1Data R withPin).diagonalBimoduleOfRight (X.toDGMod withPin hX))
    (fun Y hY ↦ p1Raw_nullHom X hX Y hY)
    (fun b ↦ (-(p1Data R withPin).degree b.2.2).toNat)
    (fun b ↦ nonpos_d_mem_rankSpan (p1Data R withPin).toQuiverDGData hnonpos b)
    4 (fun b ↦ by
      have hge := b.2.2.1.deg_ge_neg3
      have hle := b.2.2.1.deg_nonpos
      change (-b.2.2.1.deg).toNat < 4
      omega)

/-- Derived-category morphisms from `X` to `Y⟦s⟧` are computed by the cohomology of
`General.homComplex (p1Data R withPin).algebra (rightDiagonalResolution X) Y`. -/
def p1DerivedHomEquiv {withPin : Bool} (X Y : P1ZeroDiffRaw R)
    (hX : X.IsClosed withPin) (hY : Y.IsClosed withPin) (s : ℤ) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
      fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin i j))
    ↥((General.homComplex (p1Data R withPin).algebra
        ((p1Data R withPin).rightDiagonalResolution (X.toDGMod withPin hX))
        (Y.toDGMod withPin hY)).homology s) ≃
      ((toDerivedCategory' (p1Data R withPin).algebra).obj (X.toDGMod withPin hX) ⟶
        ((toDerivedCategory' (p1Data R withPin).algebra).obj (Y.toDGMod withPin hY))⟦s⟧) := by
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin i j))
  let D := (p1Data R withPin).toQuiverDGData
  let XM := X.toDGMod withPin hX
  let YM := Y.toDGMod withPin hY
  let H := toHomotopyCategory D.algebra
  let Q := (quasiIsomorphisms' D.algebra).Q
  let hP := p1RightDiagonal_leftOrthogonal X hX
  letI : IsIso ((toDerivedCategory' D.algebra).map (D.rightDiagonalAugmentation XM)) :=
    isIso_q_map_toHomotopyCategory_map (D.rightDiagonalAugmentation XM)
      (D.rightDiagonalAugmentation_quasiIso XM)
  let resIso : (toDerivedCategory' D.algebra).obj (D.rightDiagonalResolution XM) ≅
      (toDerivedCategory' D.algebra).obj XM :=
    asIso ((toDerivedCategory' D.algebra).map (D.rightDiagonalAugmentation XM))
  have h := bijective_q_map_of_leftOrthogonal hP ((H.obj YM)⟦s⟧)
  exact (General.homComplexHomologyEquiv D.algebra (D.rightDiagonalResolution XM) YM s).toEquiv.trans
    ((Equiv.ofBijective (Q.map : (H.obj (D.rightDiagonalResolution XM) ⟶ (H.obj YM)⟦s⟧) → _) h).trans
      (Iso.homCongr resIso ((Q.commShiftIso s).app (H.obj YM))))

end HomotopicalProjective

/-! ## Section 2: General graded coordinate API for `Hom(rightDiagonalResolution X, Y)` -/

section GradedCoords

variable {R : Type} [CommRing R] {n : ℕ} [Quiver (Fin n)] [∀ i j : Fin n, DecidableEq (i ⟶ j)]
  (D : QuiverDGData R (n := n))
  (X Y : DifferentialGradedModule.{0, 0, 0} D.algebra)

local notation "A" => pathAlgebra R (Fin n)
local notation "B" => (Σ i j : Fin n, i ⟶ j)
local notation "XB" => D.diagonalBimoduleOfRight X
local notation "Res" => D.rightDiagonalResolution X

local instance : Module Aᵐᵒᵖ X.M := X.rmodule
local instance : IsScalarTower R Aᵐᵒᵖ X.M := X.isScalarTower
local instance : Module Aᵐᵒᵖ Y.M := Y.rmodule
local instance : IsScalarTower R Aᵐᵒᵖ Y.M := Y.isScalarTower

/-- Shorthand for degree-`s` homogeneous maps out of `D.rightDiagonalResolution X`. -/
abbrev DiagHom (s : ℤ) := HomogeneousMap D.algebra (D.rightDiagonalResolution X) Y s

/-- Vertex evaluation `X.M →ₗ[R] Y.M` of a homogeneous map out of `D.rightDiagonalResolution X`. -/
def vVal {s : ℤ} (f : DiagHom D X Y s) : X.M →ₗ[R] Y.M :=
  f.val.comp (D.coneVertexInput XB)

/-- Arrow evaluation `X.M →ₗ[R] Y.M` along a path-algebra element `a : A`. -/
def aVal {s : ℤ} (f : DiagHom D X Y s) (a : A) : X.M →ₗ[R] Y.M :=
  f.val.comp (D.coneArrowInput XB a)

lemma vVal_apply {s : ℤ} (f : DiagHom D X Y s) (x : X.M) :
    vVal D X Y f x = f.val (D.coneVertexInput XB x) := rfl

lemma aVal_apply {s : ℤ} (f : DiagHom D X Y s) (a : A) (x : X.M) :
    aVal D X Y f a x = f.val (D.coneArrowInput XB a x) := rfl

lemma vVal_hasDeg {s : ℤ} (f : DiagHom D X Y s) :
    D.HasDeg XB Y s (vVal D X Y f) := fun m _ hx ↦
  f.2.1 m _ (D.coneVertexInput_mem' XB hx)

lemma aVal_ofArrow_hasDeg {s : ℤ} (f : DiagHom D X Y s) {i j : Fin n} (e : i ⟶ j) :
    D.HasDeg XB Y (D.degree e + (s - 1)) (aVal D X Y f (ofArrow e)) := fun m _ hx ↦ by
  have h := f.2.1 _ _ (D.coneArrowInput_mem' XB hx e)
  rwa [show m + (D.degree e - 1) + s = m + (D.degree e + (s - 1)) by ring] at h

lemma vVal_idem {s : ℤ} (f : DiagHom D X Y s) (i : Fin n) (x : X.M) :
    vVal D X Y f (op (vertexIdempotent R i) • x) =
      op (vertexIdempotent R i) • vVal D X Y f x := by
  rw [vVal_apply, vVal_apply, D.coneVertexInput_idem]
  exact f.2.2 (vertexIdempotent R i) _

lemma aVal_ofArrow_target {s : ℤ} (f : DiagHom D X Y s) {i j : Fin n} (e : i ⟶ j) (x : X.M) :
    aVal D X Y f (ofArrow e) (op (vertexIdempotent R j) • x) =
      aVal D X Y f (ofArrow e) x := by
  rw [aVal_apply, aVal_apply]
  exact congrArg f.val (D.coneArrowInput_target XB e x)

lemma aVal_ofArrow_source {s : ℤ} (f : DiagHom D X Y s) {i j : Fin n} (e : i ⟶ j) (x : X.M) :
    op (vertexIdempotent R i) • aVal D X Y f (ofArrow e) x =
      aVal D X Y f (ofArrow e) x := by
  rw [aVal_apply]
  have h := f.2.2 (vertexIdempotent R i) (D.coneArrowInput XB (ofArrow e) x)
  rw [← h]
  exact congrArg f.val (D.coneArrowInput_source XB e x)

lemma aVal_zero {s : ℤ} (f : DiagHom D X Y s) (x : X.M) :
    aVal D X Y f 0 x = 0 := by
  rw [aVal_apply, D.coneArrowInput_zero, map_zero]

lemma aVal_vertex {s : ℤ} (f : DiagHom D X Y s) (i : Fin n) (x : X.M) :
    aVal D X Y f (vertexIdempotent R i) x = 0 := by
  rw [aVal_apply, D.coneArrowInput_vertex, map_zero]

lemma aVal_add {s : ℤ} (f : DiagHom D X Y s) (a b : A) (x : X.M) :
    aVal D X Y f (a + b) x = aVal D X Y f a x + aVal D X Y f b x := by
  rw [aVal_apply, aVal_apply, aVal_apply, ← map_add]
  congr 1
  rw [D.coneArrowInput_apply, D.coneArrowInput_apply, D.coneArrowInput_apply]
  apply Prod.ext
  · exact (add_zero _).symm
  · unfold QuiverDGData.tensorArrowGenerator
    rw [map_add, BalancedTensorProduct.tmul_add]
    rfl

lemma aVal_sub {s : ℤ} (f : DiagHom D X Y s) (a b : A) (x : X.M) :
    aVal D X Y f (a - b) x = aVal D X Y f a x - aVal D X Y f b x := by
  have h := aVal_add D X Y f (a - b) b x
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma aVal_neg {s : ℤ} (f : DiagHom D X Y s) (a : A) (x : X.M) :
    aVal D X Y f (-a) x = -aVal D X Y f a x := by
  have h := aVal_sub D X Y f 0 a x
  rw [zero_sub, aVal_zero, zero_sub] at h
  exact h

lemma aVal_smul {s : ℤ} (f : DiagHom D X Y s) (c : R) (a : A) (x : X.M) :
    aVal D X Y f (c • a) x = c • aVal D X Y f a x := by
  rw [aVal_apply, aVal_apply, ← map_smul]
  congr 1
  rw [D.coneArrowInput_apply, D.coneArrowInput_apply]
  apply Prod.ext
  · exact (smul_zero c).symm
  · unfold QuiverDGData.tensorArrowGenerator
    rw [map_smul, BalancedTensorProduct.tmul_smul]
    rfl

/-- Product derivation rule for `aVal`:
`aVal f (a * b) x = aVal f b (op a • x) + op b • aVal f a x`. -/
theorem aVal_mul {s : ℤ} (f : DiagHom D X Y s) (a b : A) (x : X.M) :
    aVal D X Y f (a * b) x =
      aVal D X Y f b (op a • x) + op b • aVal D X Y f a x := by
  rw [aVal_apply, D.coneArrowInput_mul, map_add]
  congr 1
  exact f.2.2 b _

/-- Extensionality for maps out of `D.rightDiagonalResolution X`: determined by `vVal` and `aVal`
on all arrows. -/
theorem diagHom_ext {s : ℤ} {f g : DiagHom D X Y s}
    (hv : vVal D X Y f = vVal D X Y g)
    (ha : ∀ (i j : Fin n) (e : i ⟶ j), aVal D X Y f (ofArrow e) = aVal D X Y g (ofArrow e)) :
    f = g := by
  apply sub_eq_zero.mp
  apply D.tensorDiagonal_homogeneousMap_eq_zero XB Y
  · intro x
    change (f.val - g.val) (D.coneVertexInput XB x) = 0
    rw [LinearMap.sub_apply]
    exact sub_eq_zero.mpr (LinearMap.congr_fun hv x)
  · intro i j e x
    change (f.val - g.val) (D.coneArrowInput XB (ofArrow e) x) = 0
    rw [LinearMap.sub_apply]
    exact sub_eq_zero.mpr (LinearMap.congr_fun (ha i j e) x)

/-- Construct a `DiagHom D X Y s` from vertex and arrow maps of the right degrees. -/
def mkDiagHom (s : ℤ) (fV : X.M →ₗ[R] Y.M) (fA : B → X.M →ₗ[R] Y.M)
    (hfV : D.HasDeg XB Y s fV)
    (hfA : ∀ b : B, D.HasDeg XB Y (D.degree b.2.2 + (s - 1)) (fA b)) :
    DiagHom D X Y s :=
  D.extendTensorDiagonal' XB Y s fV fA hfV hfA

lemma vVal_mkDiagHom (s : ℤ) (fV : X.M →ₗ[R] Y.M) (fA : B → X.M →ₗ[R] Y.M)
    (hfV : D.HasDeg XB Y s fV)
    (hfA : ∀ b : B, D.HasDeg XB Y (D.degree b.2.2 + (s - 1)) (fA b))
    (hcomm : ∀ (i : Fin n) (x : X.M),
      fV (op (vertexIdempotent R i) • x) = op (vertexIdempotent R i) • fV x) (x : X.M) :
    vVal D X Y (mkDiagHom D X Y s fV fA hfV hfA) x = fV x := by
  rw [vVal_apply, mkDiagHom, D.coneVertexInput_apply, D.extendTensorDiagonal'_vertex,
    tensorVertexGenerator, D.extendTensorVertex_generator]
  have h1 : ∑ i : Fin n, op (vertexIdempotent R i) • fV (op (vertexIdempotent R i) • x) =
      (∑ i : Fin n, op (vertexIdempotent R i)) • fV x := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcomm i x, smul_smul, ← op_mul, vertexIdempotent_mul_self]
  change ∑ i : Fin n, op (vertexIdempotent R i) • fV (op (vertexIdempotent R i) • x) = fV x
  rw [h1]
  have hone : (∑ i : Fin n, op (vertexIdempotent R i)) = (1 : Aᵐᵒᵖ) := by
    have := (map_sum (opLinearEquiv R : A ≃ₗ[R] Aᵐᵒᵖ) (vertexIdempotent R) Finset.univ).symm
    change ∑ i : Fin n, op (vertexIdempotent R i) = op (∑ i : Fin n, vertexIdempotent R i) at this
    rw [this, ← one_def, op_one]
  rw [hone, one_smul]

lemma aVal_mkDiagHom (s : ℤ) (fV : X.M →ₗ[R] Y.M) (fA : B → X.M →ₗ[R] Y.M)
    (hfV : D.HasDeg XB Y s fV)
    (hfA : ∀ b : B, D.HasDeg XB Y (D.degree b.2.2 + (s - 1)) (fA b))
    {i j : Fin n} (e : i ⟶ j) (x : X.M) :
    aVal D X Y (mkDiagHom D X Y s fV fA hfV hfA) (ofArrow e) x =
      op (vertexIdempotent R i) • fA ⟨i, j, e⟩ (op (vertexIdempotent R j) • x) := by
  rw [aVal_apply, mkDiagHom, D.coneArrowInput_apply, D.extendTensorDiagonal'_arrow,
    tensorArrowGenerator, D.extendTensorArrow_generator]

/-- Vertex differential when `X.d = 0` and `Y.d = 0`: identically zero. -/
theorem vVal_d {s : ℤ} (hXd : X.d = 0) (hYd : Y.d = 0) (f : DiagHom D X Y s) :
    vVal D X Y (homogeneousMapDifferential D.algebra f) = 0 := by
  apply LinearMap.ext; intro x
  rw [vVal_apply, homogeneousMapDifferential_val, hYd]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, zero_sub]
  rw [D.d_coneVertexInput XB]
  have hx0 : (XB).differential x = 0 := by change X.d x = 0; rw [hXd]; rfl
  rw [hx0, map_zero, map_zero, smul_zero, neg_zero]

/-- Arrow differential when `X.d = 0` and `Y.d = 0`, evaluated on a homogeneous element
`x ∈ X.grading m`:
`aVal (δ f) a x = gradedSign R s • (op a • vVal f x - vVal f (op a • x) + m.negOnePow • aVal f (d a) x)`. -/
theorem aVal_d {s m : ℤ} (hXd : X.d = 0) (hYd : Y.d = 0) (f : DiagHom D X Y s) (a : A)
    {x : X.M} (hx : x ∈ X.grading m) :
    aVal D X Y (homogeneousMapDifferential D.algebra f) a x =
      DifferentialGraded.gradedSign R s •
        (op a • vVal D X Y f x - vVal D X Y f (op a • x) +
          m.negOnePow • aVal D X Y f (D.algebra.d a) x) := by
  rw [aVal_apply, homogeneousMapDifferential_val, hYd]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, zero_sub]
  have hdx : (XB).differential x = 0 := by change X.d x = 0; rw [hXd]; rfl
  rw [D.d_coneArrowInput_of_mem XB hx a, hdx]
  have h0 : D.tensorArrowGenerator XB 0 a = 0 := by
    unfold QuiverDGData.tensorArrowGenerator; rw [BalancedTensorProduct.zero_tmul]
  rw [h0, neg_zero, zero_sub]
  have hsplit : ∀ (v : DGBimoduleCat.tensorObj XB D.diagonalVertex)
      (u : DGBimoduleCat.tensorObj XB D.diagonalArrow),
      f.val (v, -u) = f.val (v, 0) - f.val (0, u) := fun v u ↦ by
    rw [← map_sub]; congr 1; exact Prod.ext (sub_zero v).symm (zero_sub u).symm
  rw [hsplit, D.tensorDiagonalBoundary_generator XB x a]
  have hsub : (D.tensorVertexGenerator XB (op a • x) -
      D.tensorRightAction XB D.diagonalVertex (op a) (D.tensorVertexGenerator XB x),
      (0 : DGBimoduleCat.tensorObj XB D.diagonalArrow)) =
      D.coneVertexInput XB (op a • x) -
      (Res).rmodule.smul (op a) (D.coneVertexInput XB x) := by
    apply Prod.ext
    · rfl
    · change 0 = 0 - D.tensorRightAction XB D.diagonalArrow (op a) 0
      let : Module Aᵐᵒᵖ (DGBimoduleCat.tensorObj XB D.diagonalArrow) :=
        (DGBimoduleCat.tensorObj XB D.diagonalArrow).moduleOp
      rw [show D.tensorRightAction XB D.diagonalArrow (op a) 0 = 0 from smul_zero (op a), sub_zero]
  rw [hsub, map_sub]
  have hf2 : f.val ((Res).rmodule.smul (op a) (D.coneVertexInput XB x)) =
      op a • f.val (D.coneVertexInput XB x) := f.2.2 a _
  rw [hf2]
  have hsmul : ((0 : DGBimoduleCat.tensorObj XB D.diagonalVertex),
      m.negOnePow • D.tensorArrowGenerator XB x (D.algebra.d a)) =
      m.negOnePow • D.coneArrowInput XB (D.algebra.d a) x := by
    apply Prod.ext
    · exact (smul_zero _).symm
    · rfl
  rw [hsmul, Units.smul_def, map_zsmul, ← Units.smul_def]
  change -(DifferentialGraded.gradedSign R s •
    (vVal D X Y f (op a • x) - op a • vVal D X Y f x -
      m.negOnePow • aVal D X Y f (D.algebra.d a) x)) = _
  rw [← smul_neg]
  congr 1
  abel

end GradedCoords

/-! ## Section 3: Specialized `P1Var` wrapper and the Pin Fiber Sequence -/

section PinFiber

variable {R : Type} [CommRing R]

/-- Degree-`s` homogeneous maps in the variations complex of two `P1ZeroDiffRaw R` modules over
`p1Data R withPin` (`withPin = false` for `A₀`, `withPin = true` for `A`). -/
abbrev P1Var (withPin : Bool) (X Y : P1ZeroDiffRaw R)
    (hX : X.IsClosed withPin) (hY : Y.IsClosed withPin) (s : ℤ) : Type :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin i j))
  DiagHom (p1Data R withPin).toQuiverDGData (X.toDGMod withPin hX) (Y.toDGMod withPin hY) s

/-- Differential `δ : P1Var ... s → P1Var ... (s + 1)`. -/
def p1VarD {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    (f : P1Var withPin X Y hX hY s) : P1Var withPin X Y hX hY (s + 1) :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin i j))
  homogeneousMapDifferential (p1Data R withPin).algebra f

/-- Vertex value `X.Carrier →ₗ[R] Y.Carrier` of `f : P1Var withPin X Y hX hY s`. -/
def p1VVal {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    (f : P1Var withPin X Y hX hY s) : X.Carrier →ₗ[R] Y.Carrier :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin i j))
  vVal (p1Data R withPin).toQuiverDGData (X.toDGMod withPin hX) (Y.toDGMod withPin hY) f

/-- Arrow value `X.Carrier →ₗ[R] Y.Carrier` along `a : pathAlgebra R (P1V withPin)`. -/
def p1AVal {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    (f : P1Var withPin X Y hX hY s) (a : pathAlgebra R (P1V withPin)) :
    X.Carrier →ₗ[R] Y.Carrier :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin i j))
  aVal (p1Data R withPin).toQuiverDGData (X.toDGMod withPin hX) (Y.toDGMod withPin hY) f a

/-- The pin arrow `η : 5 ⟶ 4` in `P1V true`. -/
def pinArrow : P1V.of true 5 ⟶ P1V.of true 4 := ⟨.eta, Or.inl rfl, rfl, rfl⟩

/-- Path-algebra element `ofArrow pinArrow` in `pathAlgebra R (P1V true)`. -/
def aeta (R : Type) [CommRing R] : pathAlgebra R (P1V true) :=
  ofArrow (k := R) (Q := P1V true) pinArrow

/-- Build a `P1Var` from vertex and arrow maps. -/
def mkP1Var {withPin : Bool} (X Y : P1ZeroDiffRaw R)
    (hX : X.IsClosed withPin) (hY : Y.IsClosed withPin) (s : ℤ)
    (fV : X.Carrier →ₗ[R] Y.Carrier)
    (fA : (Σ i j : Fin 8, P1DiagHom withPin i j) → X.Carrier →ₗ[R] Y.Carrier)
    (hfV : ∀ (m : ℤ) (x : X.Carrier), x ∈ X.degSub m → fV x ∈ Y.degSub (m + s))
    (hfA : ∀ b (m : ℤ) (x : X.Carrier), x ∈ X.degSub m →
      fA b x ∈ Y.degSub (m + (b.2.2.1.deg + (s - 1)))) :
    P1Var withPin X Y hX hY s :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin i j))
  mkDiagHom (p1Data R withPin).toQuiverDGData (X.toDGMod withPin hX) (Y.toDGMod withPin hY)
    s fV fA hfV hfA

lemma p1Var_ext {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    {f g : P1Var withPin X Y hX hY s}
    (hv : p1VVal f = p1VVal g)
    (ha : ∀ (i j : P1V withPin) (e : i ⟶ j),
      p1AVal f (ofArrow (k := R) e) = p1AVal g (ofArrow (k := R) e)) :
    f = g := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
    fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin i j))
  exact diagHom_ext (p1Data R withPin).toQuiverDGData (X.toDGMod withPin hX)
    (Y.toDGMod withPin hY) hv ha

-- Clean `P1V`-typed bridge lemmas (eliminating any `P1V` vs `Fin 8` friction downstream)

lemma p1VVal_add {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    (f g : P1Var withPin X Y hX hY s) (x : X.Carrier) :
    p1VVal (f + g) x = p1VVal f x + p1VVal g x := rfl

lemma p1VVal_smul {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    (c : R) (f : P1Var withPin X Y hX hY s) (x : X.Carrier) :
    p1VVal (c • f) x = c • p1VVal f x := rfl

lemma p1AVal_add_map {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    (f g : P1Var withPin X Y hX hY s) (a : pathAlgebra R (P1V withPin)) (x : X.Carrier) :
    p1AVal (f + g) a x = p1AVal f a x + p1AVal g a x := rfl

lemma p1AVal_smul_map {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    (c : R) (f : P1Var withPin X Y hX hY s) (a : pathAlgebra R (P1V withPin)) (x : X.Carrier) :
    p1AVal (c • f) a x = c • p1AVal f a x := rfl

lemma p1VVal_projV {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    (f : P1Var withPin X Y hX hY s) (i : Fin 8) (x : X.Carrier) :
    p1VVal f (X.projV i x) = Y.projV i (p1VVal f x) := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  have h := vVal_idem (p1Data R withPin).toQuiverDGData (X.toDGMod withPin hX)
    (Y.toDGMod withPin hY) f i x
  have hX' : (X.action withPin (vertexIdempotent R (P1V.of withPin i))).unop x = X.projV i x := by
    rw [X.action_vertexIdempotent withPin]; rfl
  have hY' : (Y.action withPin (vertexIdempotent R (P1V.of withPin i))).unop (p1VVal f x) =
      Y.projV i (p1VVal f x) := by
    rw [Y.action_vertexIdempotent withPin]; rfl
  exact (congrArg (p1VVal f) hX'.symm).trans (h.trans hY')

lemma p1AVal_target {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    (f : P1Var withPin X Y hX hY s) {i j : P1V withPin} (e : i ⟶ j) (x : X.Carrier) :
    p1AVal f (ofArrow (k := R) e) (X.projV j.toFin x) = p1AVal f (ofArrow (k := R) e) x := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  have h := aVal_ofArrow_target (p1Data R withPin).toQuiverDGData (X.toDGMod withPin hX)
    (Y.toDGMod withPin hY) f (i := i.toFin) (j := j.toFin) e x
  have hX' : (X.action withPin (vertexIdempotent R j)).unop x = X.projV j.toFin x := by
    rw [X.action_vertexIdempotent withPin]
  exact (congrArg (p1AVal f (ofArrow (k := R) e)) hX'.symm).trans h

lemma p1AVal_source {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    (f : P1Var withPin X Y hX hY s) {i j : P1V withPin} (e : i ⟶ j) (x : X.Carrier) :
    Y.projV i.toFin (p1AVal f (ofArrow (k := R) e) x) = p1AVal f (ofArrow (k := R) e) x := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  have h := aVal_ofArrow_source (p1Data R withPin).toQuiverDGData (X.toDGMod withPin hX)
    (Y.toDGMod withPin hY) f (i := i.toFin) (j := j.toFin) e x
  have hY' : (Y.action withPin (vertexIdempotent R i)).unop (p1AVal f (ofArrow (k := R) e) x) =
      Y.projV i.toFin (p1AVal f (ofArrow (k := R) e) x) := by
    rw [Y.action_vertexIdempotent withPin]
  exact hY'.symm.trans h

lemma p1VVal_mkP1Var {withPin : Bool} (X Y : P1ZeroDiffRaw R)
    (hX : X.IsClosed withPin) (hY : Y.IsClosed withPin) (s : ℤ)
    (fV : X.Carrier →ₗ[R] Y.Carrier)
    (fA : (Σ i j : Fin 8, P1DiagHom withPin i j) → X.Carrier →ₗ[R] Y.Carrier)
    (hfV : ∀ (m : ℤ) (x : X.Carrier), x ∈ X.degSub m → fV x ∈ Y.degSub (m + s))
    (hfA : ∀ b (m : ℤ) (x : X.Carrier), x ∈ X.degSub m →
      fA b x ∈ Y.degSub (m + (b.2.2.1.deg + (s - 1))))
    (hcomm : ∀ (i : Fin 8) (x : X.Carrier), fV (X.projV i x) = Y.projV i (fV x)) (x : X.Carrier) :
    p1VVal (mkP1Var X Y hX hY s fV fA hfV hfA) x = fV x := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  refine vVal_mkDiagHom (p1Data R withPin).toQuiverDGData (X.toDGMod withPin hX)
    (Y.toDGMod withPin hY) s fV fA hfV hfA (fun i x ↦ ?_) x
  have hX' : (X.action withPin (vertexIdempotent R (P1V.of withPin i))).unop x = X.projV i x := by
    rw [X.action_vertexIdempotent withPin]; rfl
  have hY' : (Y.action withPin (vertexIdempotent R (P1V.of withPin i))).unop (fV x) =
      Y.projV i (fV x) := by
    rw [Y.action_vertexIdempotent withPin]; rfl
  exact (congrArg fV hX').trans ((hcomm i x).trans hY'.symm)

lemma p1AVal_mkP1Var {withPin : Bool} (X Y : P1ZeroDiffRaw R)
    (hX : X.IsClosed withPin) (hY : Y.IsClosed withPin) (s : ℤ)
    (fV : X.Carrier →ₗ[R] Y.Carrier)
    (fA : (Σ i j : Fin 8, P1DiagHom withPin i j) → X.Carrier →ₗ[R] Y.Carrier)
    (hfV : ∀ (m : ℤ) (x : X.Carrier), x ∈ X.degSub m → fV x ∈ Y.degSub (m + s))
    (hfA : ∀ b (m : ℤ) (x : X.Carrier), x ∈ X.degSub m →
      fA b x ∈ Y.degSub (m + (b.2.2.1.deg + (s - 1))))
    {i j : P1V withPin} (e : i ⟶ j) (x : X.Carrier) :
    p1AVal (mkP1Var X Y hX hY s fV fA hfV hfA) (ofArrow (k := R) e) x =
      Y.projV i.toFin (fA ⟨i.toFin, j.toFin, e⟩ (X.projV j.toFin x)) := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  have h := aVal_mkDiagHom (p1Data R withPin).toQuiverDGData (X.toDGMod withPin hX)
    (Y.toDGMod withPin hY) s fV fA hfV hfA (i := i.toFin) (j := j.toFin) e x
  have hX' : (X.action withPin (vertexIdempotent R j)).unop x = X.projV j.toFin x := by
    rw [X.action_vertexIdempotent withPin]
  have hY' : ∀ y, (Y.action withPin (vertexIdempotent R i)).unop y = Y.projV i.toFin y := fun y ↦ by
    rw [Y.action_vertexIdempotent withPin]
  exact h.trans ((hY' _).trans (congrArg (Y.projV i.toFin) (congrArg (fA ⟨i.toFin, j.toFin, e⟩) hX')))

lemma p1AVal_zero {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    (f : P1Var withPin X Y hX hY s) (x : X.Carrier) :
    p1AVal f 0 x = 0 := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  exact aVal_zero (p1Data R withPin).toQuiverDGData (X.toDGMod withPin hX)
    (Y.toDGMod withPin hY) f x

lemma p1AVal_vertex {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    (f : P1Var withPin X Y hX hY s) (i : P1V withPin) (x : X.Carrier) :
    p1AVal f (vertexIdempotent R i) x = 0 := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  exact aVal_vertex (p1Data R withPin).toQuiverDGData (X.toDGMod withPin hX)
    (Y.toDGMod withPin hY) f i.toFin x

lemma p1AVal_add {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    (f : P1Var withPin X Y hX hY s) (a b : pathAlgebra R (P1V withPin)) (x : X.Carrier) :
    p1AVal f (a + b) x = p1AVal f a x + p1AVal f b x := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  exact aVal_add (p1Data R withPin).toQuiverDGData (X.toDGMod withPin hX)
    (Y.toDGMod withPin hY) f a b x

lemma p1AVal_sub {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    (f : P1Var withPin X Y hX hY s) (a b : pathAlgebra R (P1V withPin)) (x : X.Carrier) :
    p1AVal f (a - b) x = p1AVal f a x - p1AVal f b x := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  exact aVal_sub (p1Data R withPin).toQuiverDGData (X.toDGMod withPin hX)
    (Y.toDGMod withPin hY) f a b x

lemma p1AVal_neg {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    (f : P1Var withPin X Y hX hY s) (a : pathAlgebra R (P1V withPin)) (x : X.Carrier) :
    p1AVal f (-a) x = -p1AVal f a x := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  exact aVal_neg (p1Data R withPin).toQuiverDGData (X.toDGMod withPin hX)
    (Y.toDGMod withPin hY) f a x

lemma p1AVal_smul {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    (f : P1Var withPin X Y hX hY s) (c : R) (a : pathAlgebra R (P1V withPin)) (x : X.Carrier) :
    p1AVal f (c • a) x = c • p1AVal f a x := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  exact aVal_smul (p1Data R withPin).toQuiverDGData (X.toDGMod withPin hX)
    (Y.toDGMod withPin hY) f c a x

lemma p1AVal_mul {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    (f : P1Var withPin X Y hX hY s) (a b : pathAlgebra R (P1V withPin)) (x : X.Carrier) :
    p1AVal f (a * b) x =
      p1AVal f b ((X.action withPin a).unop x) +
        (Y.action withPin b).unop (p1AVal f a x) := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  exact aVal_mul (p1Data R withPin).toQuiverDGData (X.toDGMod withPin hX)
    (Y.toDGMod withPin hY) f a b x

lemma p1VVal_d {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    (f : P1Var withPin X Y hX hY s) :
    p1VVal (p1VarD f) = 0 := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  exact vVal_d (p1Data R withPin).toQuiverDGData (X.toDGMod withPin hX)
    (Y.toDGMod withPin hY) rfl rfl f

lemma p1AVal_d {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s m : ℤ}
    (f : P1Var withPin X Y hX hY s) (a : pathAlgebra R (P1V withPin))
    {x : X.Carrier} (hx : x ∈ X.degSub m) :
    p1AVal (p1VarD f) a x =
      DifferentialGraded.gradedSign R s •
        ((Y.action withPin a).unop (p1VVal f x) -
          p1VVal f ((X.action withPin a).unop x) +
          m.negOnePow • p1AVal f
            (liftDerivation R (p1DiagDeg (withPin := withPin)) (p1DiagBoundary R) a) x) := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  exact aVal_d (p1Data R withPin).toQuiverDGData (X.toDGMod withPin hX)
    (Y.toDGMod withPin hY) rfl rfl f a hx

/-- Forget the pin coordinate `η` from `P1Var true X Y` to `P1Var false X Y`. -/
def forgetVarMap (X Y : P1ZeroDiffRaw R) (hX : X.IsClosed true) (hY : Y.IsClosed true)
    (hX0 : X.IsClosed false) (hY0 : Y.IsClosed false) (s : ℤ) :
    P1Var true X Y hX hY s →ₗ[R] P1Var false X Y hX0 hY0 s where
  toFun f :=
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
    letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) :=
      fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
    mkP1Var X Y hX0 hY0 s (p1VVal f)
      (fun b ↦ p1AVal f (ofArrow (k := R) (Q := P1V true)
        (⟨b.2.2.1, Or.inl rfl, b.2.2.2.2.1, b.2.2.2.2.2⟩ : P1V.of true b.1 ⟶ P1V.of true b.2.1)))
      (vVal_hasDeg (p1Data R true).toQuiverDGData (X.toDGMod true hX) (Y.toDGMod true hY) f)
      (fun b ↦ aVal_ofArrow_hasDeg (p1Data R true).toQuiverDGData
        (X.toDGMod true hX) (Y.toDGMod true hY) f
        (⟨b.2.2.1, Or.inl rfl, b.2.2.2.2.1, b.2.2.2.2.2⟩ : P1DiagHom true b.1 b.2.1))
  map_add' f g := by
    apply p1Var_ext
    · apply LinearMap.ext; intro x
      rw [p1VVal_add, p1VVal_mkP1Var _ _ _ _ _ _ _ _ _ (p1VVal_projV (f + g)) x,
        p1VVal_mkP1Var _ _ _ _ _ _ _ _ _ (p1VVal_projV f) x,
        p1VVal_mkP1Var _ _ _ _ _ _ _ _ _ (p1VVal_projV g) x, p1VVal_add]
    · intro i j e
      apply LinearMap.ext; intro x
      rw [p1AVal_add_map, p1AVal_mkP1Var, p1AVal_mkP1Var, p1AVal_mkP1Var,
        p1AVal_add_map, map_add]
  map_smul' c f := by
    apply p1Var_ext
    · apply LinearMap.ext; intro x
      change p1VVal _ x = c • p1VVal _ x
      rw [p1VVal_mkP1Var _ _ _ _ _ _ _ _ _ (p1VVal_projV (c • f)) x,
        p1VVal_mkP1Var _ _ _ _ _ _ _ _ _ (p1VVal_projV f) x, p1VVal_smul]
    · intro i j e
      apply LinearMap.ext; intro x
      change p1AVal _ _ x = c • p1AVal _ _ x
      rw [p1AVal_mkP1Var, p1AVal_mkP1Var, p1AVal_smul_map, map_smul]

lemma forgetVarMap_vVal (X Y : P1ZeroDiffRaw R) (hX : X.IsClosed true) (hY : Y.IsClosed true)
    (hX0 : X.IsClosed false) (hY0 : Y.IsClosed false) (s : ℤ)
    (f : P1Var true X Y hX hY s) :
    p1VVal (forgetVarMap X Y hX hY hX0 hY0 s f) = p1VVal f := by
  apply LinearMap.ext; intro x
  exact p1VVal_mkP1Var X Y hX0 hY0 s _ _ _ _ (p1VVal_projV f) x

lemma forgetVarMap_aVal_ofArrow (X Y : P1ZeroDiffRaw R) (hX : X.IsClosed true) (hY : Y.IsClosed true)
    (hX0 : X.IsClosed false) (hY0 : Y.IsClosed false) (s : ℤ)
    (f : P1Var true X Y hX hY s) {i j : P1V false} (e : i ⟶ j) :
    p1AVal (forgetVarMap X Y hX hY hX0 hY0 s f) (ofArrow (k := R) e) =
      p1AVal f (ofArrow (k := R) (Q := P1V true) (p1ForgetArrow e)) := by
  apply LinearMap.ext; intro x
  rw [show p1AVal (forgetVarMap X Y hX hY hX0 hY0 s f) (ofArrow (k := R) e) x =
      Y.projV i.toFin (p1AVal f (ofArrow (k := R) (Q := P1V true) (p1ForgetArrow e))
        (X.projV j.toFin x)) from p1AVal_mkP1Var X Y hX0 hY0 s _ _ _ _ e x]
  exact (congrArg (Y.projV i.toFin) (p1AVal_target f (p1ForgetArrow e) x)).trans
    (p1AVal_source f (p1ForgetArrow e) x)

lemma forgetVarMap_aVal (X Y : P1ZeroDiffRaw R) (hX : X.IsClosed true) (hY : Y.IsClosed true)
    (hX0 : X.IsClosed false) (hY0 : Y.IsClosed false) (s : ℤ)
    (f : P1Var true X Y hX hY s) (a : pathAlgebra R (P1V false)) :
    p1AVal (forgetVarMap X Y hX hY hX0 hY0 s f) a = p1AVal f (p1ForgetAlgHom R a) := by
  have hspan : a ∈ Submodule.span R (Set.range (pathAlgebraBasis R (P1V false))) := by
    rw [(pathAlgebraBasis R (P1V false)).span_eq]; trivial
  refine Submodule.span_induction
    (p := fun b _ ↦ p1AVal (forgetVarMap X Y hX hY hX0 hY0 s f) b = p1AVal f (p1ForgetAlgHom R b))
    ?_
    (by apply LinearMap.ext; intro x; rw [map_zero, p1AVal_zero, p1AVal_zero])
    (fun a₁ a₂ _ _ h₁ h₂ ↦ by
      apply LinearMap.ext; intro x; rw [map_add, p1AVal_add, p1AVal_add, h₁, h₂])
    (fun c a₁ _ h₁ ↦ by
      apply LinearMap.ext; intro x; rw [map_smul, p1AVal_smul, p1AVal_smul, h₁]) hspan
  rintro _ ⟨⟨i, j, p⟩, rfl⟩
  rw [coe_pathAlgebraBasis]
  dsimp only
  induction p with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath, p1ForgetAlgHom_vertexIdempotent]
    apply LinearMap.ext; intro x
    rw [p1AVal_vertex, p1AVal_vertex]
  | @cons j k p e ih =>
    have hsplit : (ofPath ⟨i, k, p.cons e⟩ : pathAlgebra R (P1V false)) =
        ofArrow (k := R) e * ofPath ⟨i, j, p⟩ := by
      rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl
    rw [hsplit, map_mul, p1ForgetAlgHom_ofArrow]
    apply LinearMap.ext; intro x
    rw [p1AVal_mul, p1AVal_mul, ih, forgetVarMap_aVal_ofArrow]
    have hactX : (X.action false (ofArrow (k := R) e)).unop x =
        (X.action true (ofArrow (k := R) (Q := P1V true) (p1ForgetArrow e))).unop x := by
      rw [X.action_ofArrow false, X.action_ofArrow true]; rfl
    have hactY : ∀ y, (Y.action false (ofPath ⟨i, j, p⟩)).unop y =
        (Y.action true (p1ForgetAlgHom R (ofPath ⟨i, j, p⟩))).unop y := by
      intro y
      clear ih hactX hsplit e k
      induction p generalizing y with
      | nil =>
        rw [← vertexIdempotent_eq_ofPath, p1ForgetAlgHom_vertexIdempotent,
          Y.action_vertexIdempotent false, Y.action_vertexIdempotent true]; rfl
      | @cons j k p e ihp =>
        have hsp : (ofPath ⟨i, k, p.cons e⟩ : pathAlgebra R (P1V false)) =
            ofArrow (k := R) e * ofPath ⟨i, j, p⟩ := by
          rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl
        rw [hsp, map_mul, map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul,
          mul_apply_eq_comp, mul_apply_eq_comp,
          p1ForgetAlgHom_ofArrow, Y.action_ofArrow false, Y.action_ofArrow true]
        exact ihp _
    rw [hactX, hactY]

/-- `forgetVarMap` commutes with the hom-complex differential `p1VarD`. -/
theorem forgetVarMap_d (X Y : P1ZeroDiffRaw R) (hX : X.IsClosed true) (hY : Y.IsClosed true)
    (hX0 : X.IsClosed false) (hY0 : Y.IsClosed false) (s : ℤ)
    (f : P1Var true X Y hX hY s) :
    forgetVarMap X Y hX hY hX0 hY0 (s + 1) (p1VarD f) =
      p1VarD (forgetVarMap X Y hX hY hX0 hY0 s f) := by
  apply p1Var_ext
  · rw [forgetVarMap_vVal, p1VVal_d, p1VVal_d]
  · intro i j e
    apply LinearMap.ext; intro x
    have hstep : ∀ (m : ℤ) (y : X.Carrier) (hy : y ∈ X.degSub m),
        p1AVal (forgetVarMap X Y hX hY hX0 hY0 (s + 1) (p1VarD f)) (ofArrow (k := R) e) y =
        p1AVal (p1VarD (forgetVarMap X Y hX hY hX0 hY0 s f)) (ofArrow (k := R) e) y := by
      intro m y hy
      rw [LinearMap.congr_fun (forgetVarMap_aVal_ofArrow X Y hX hY hX0 hY0 (s + 1) (p1VarD f) e) y,
        p1AVal_d f _ hy, p1AVal_d (forgetVarMap X Y hX hY hX0 hY0 s f) _ hy, forgetVarMap_vVal]
      have hdm : liftDerivation R (p1DiagDeg (withPin := true)) (p1DiagBoundary R)
          (ofArrow (k := R) (Q := P1V true) (p1ForgetArrow e)) =
          p1ForgetAlgHom R (liftDerivation R (p1DiagDeg (withPin := false)) (p1DiagBoundary R)
            (ofArrow (k := R) e)) := by
        have hmap : p1ForgetAlgHom R (liftDerivation R (p1DiagDeg (withPin := false))
            (p1DiagBoundary R) (ofArrow (k := R) e)) =
            liftDerivation R (p1DiagDeg (withPin := true)) (p1DiagBoundary R)
              (p1ForgetAlgHom R (ofArrow (k := R) e)) :=
          (p1ForgetHom R).map_d (ofArrow (k := R) (Q := P1V false) e)
        rw [p1ForgetAlgHom_ofArrow] at hmap
        exact hmap.symm
      rw [hdm, ← forgetVarMap_aVal X Y hX hY hX0 hY0 s f]
      have hactX : (X.action true (ofArrow (k := R) (Q := P1V true) (p1ForgetArrow e))).unop y =
          (X.action false (ofArrow (k := R) e)).unop y := by
        rw [X.action_ofArrow true, X.action_ofArrow false]; rfl
      have hactY : ∀ z, (Y.action true (ofArrow (k := R) (Q := P1V true) (p1ForgetArrow e))).unop z =
          (Y.action false (ofArrow (k := R) e)).unop z := fun z ↦ by
        rw [Y.action_ofArrow true, Y.action_ofArrow false]; rfl
      rw [hactX, hactY]
    rw [← X.part0_add_part1 x, map_add, map_add,
      hstep 0 (X.part0 x) (X.part0_mem x), hstep 1 (X.part1 x) (X.part1_mem x)]

/-- `forgetVarMap` is surjective in every degree `s` (by extending with `0` on `η`). -/
theorem forgetVarMap_surjective (X Y : P1ZeroDiffRaw R) (hX : X.IsClosed true) (hY : Y.IsClosed true)
    (hX0 : X.IsClosed false) (hY0 : Y.IsClosed false) (s : ℤ) :
    Function.Surjective (forgetVarMap X Y hX hY hX0 hY0 s) := by
  intro g
  let fA : (Σ i j : Fin 8, P1DiagHom true i j) → X.Carrier →ₗ[R] Y.Carrier := fun b ↦
    if h : b.2.2.1.isPin = false then
      p1AVal g (ofArrow (k := R) (Q := P1V false)
        (⟨b.2.2.1, Or.inr h, b.2.2.2.2.1, b.2.2.2.2.2⟩ : P1V.of false b.1 ⟶ P1V.of false b.2.1))
    else 0
  let f : P1Var true X Y hX hY s :=
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver false
    letI : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
      fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom false u v))
    mkP1Var X Y hX hY s (p1VVal g) fA
      (vVal_hasDeg (p1Data R false).toQuiverDGData (X.toDGMod false hX0) (Y.toDGMod false hY0) g)
      (fun b m x hx ↦ by
        dsimp only [fA]
        split_ifs with h
        · exact aVal_ofArrow_hasDeg (p1Data R false).toQuiverDGData
            (X.toDGMod false hX0) (Y.toDGMod false hY0) g
            (⟨b.2.2.1, Or.inr h, b.2.2.2.2.1, b.2.2.2.2.2⟩ : P1DiagHom false b.1 b.2.1) m x hx
        · exact zero_mem _)
  refine ⟨f, ?_⟩
  apply p1Var_ext
  · rw [forgetVarMap_vVal]
    apply LinearMap.ext; intro x
    exact p1VVal_mkP1Var X Y hX hY s _ _ _ _ (p1VVal_projV g) x
  · intro i j e
    rw [forgetVarMap_aVal_ofArrow]
    have hpin : e.1.isPin = false := by rcases e.2.1 with h | h; cases h; exact h
    apply LinearMap.ext; intro x
    rw [show p1AVal f (ofArrow (k := R) (Q := P1V true) (p1ForgetArrow e)) x =
        Y.projV i.toFin (fA ⟨i.toFin, j.toFin, p1ForgetArrow e⟩ (X.projV j.toFin x)) from
      p1AVal_mkP1Var X Y hX hY s _ _ _ _ (p1ForgetArrow e) x]
    have hval : fA ⟨i.toFin, j.toFin, p1ForgetArrow e⟩ = p1AVal g (ofArrow (k := R) e) := by
      dsimp only [fA, p1ForgetArrow]
      rw [dite_eq_left_of_eq_true (eq_true hpin)]
      congr 1
    rw [hval, p1AVal_target g e x, p1AVal_source g e x]

/-- The connecting formula on the pin arrow `η : 5 ⟶ 4`:
for `x ∈ X.degSub m`, `p1AVal (p1VarD f) aeta x = gradedSign R s • m.negOnePow • (p1AVal f ag x - p1AVal f at_ x)`
when `η` acts by `0` on `X` and `Y`. -/
theorem aVal_d_pin (X Y : P1ZeroDiffRaw R) (hX : X.IsClosed true) (hY : Y.IsClosed true)
    (hXη : X.labelEnd .eta = 0) (hYη : Y.labelEnd .eta = 0)
    (s m : ℤ) (f : P1Var true X Y hX hY s) {x : X.Carrier} (hx : x ∈ X.degSub m) :
    p1AVal (p1VarD f) (aeta R) x =
      DifferentialGraded.gradedSign R s • m.negOnePow •
        (p1AVal f (ag R) x - p1AVal f (at_ R) x) := by
  rw [p1AVal_d f (aeta R) hx]
  have hactX : (X.action true (aeta R)).unop x = 0 := by
    change (X.action true (ofArrow (k := R) (Q := P1V true) pinArrow)).unop x = 0
    rw [X.action_ofArrow true]
    exact congrArg (fun φ : Module.End R X.Carrier ↦ φ x) hXη
  have hactY : ∀ y, (Y.action true (aeta R)).unop y = 0 := fun y ↦ by
    change (Y.action true (ofArrow (k := R) (Q := P1V true) pinArrow)).unop y = 0
    rw [Y.action_ofArrow true]
    exact congrArg (fun φ : Module.End R Y.Carrier ↦ φ y) hYη
  have hd : liftDerivation R (p1DiagDeg (withPin := true)) (p1DiagBoundary R) (aeta R) =
      ag (withPin := true) R - at_ (withPin := true) R :=
    liftDerivation_ofArrow R (p1DiagDeg (withPin := true)) (p1DiagBoundary R)
      (p1DiagBoundary_right R) pinArrow
  rw [hactX, hactY, map_zero, sub_self, zero_add, hd, p1AVal_sub]

/-- Basis vector at vertex `v : Fin 8` (degree `0`, coordinate `0`) when `D.dim0 v = 1`. -/
def unitVec0 (D : P1ZeroDiffRaw R) (v : Fin 8) (_hv : D.dim0 v = 1) : D.Carrier :=
  fun w ↦ if h : w = v then h ▸ (fun _ ↦ (1 : R), 0) else 0

lemma unitVec0_mem_deg0 (D : P1ZeroDiffRaw R) (v : Fin 8) (hv : D.dim0 v = 1) :
    unitVec0 D v hv ∈ D.degSub 0 := by
  intro w; dsimp only [unitVec0]; split_ifs with h
  · rcases h with rfl; rfl
  · rfl

lemma projV_unitVec0_self (D : P1ZeroDiffRaw R) (v : Fin 8) (hv : D.dim0 v = 1) :
    D.projV v (unitVec0 D v hv) = unitVec0 D v hv := by
  funext w
  by_cases h : w = v
  · subst h; exact D.projV_apply_self w _
  · rw [D.projV_apply_ne h]; simp [unitVec0, h]

/-- If `D.dim0 v = 1` and `D.dim1 v = 0`, every vector supported at vertex `v` is a scalar multiple
of `unitVec0 D v hv`. -/
lemma projV_eq_smul_unitVec0 (D : P1ZeroDiffRaw R) (v : Fin 8)
    (hv0 : D.dim0 v = 1) (hv1 : D.dim1 v = 0) (x : D.Carrier) :
    D.projV v x = ((x v).1 ⟨0, by omega⟩) • unitVec0 D v hv0 := by
  funext w
  by_cases h : w = v
  · subst h
    rw [D.projV_apply_self]
    refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ (Nat.not_lt_zero k.1 (hv1 ▸ k.2)).elim)
    have hk : k = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hk
    simp [unitVec0]
  · rw [D.projV_apply_ne h]
    simp [unitVec0, h]

/-- Evaluate the pin coordinate `η : 5 ⟶ 4` of `f : P1Var true X Y hX hY 2` as a scalar in `R`. -/
def evPin {X Y : P1ZeroDiffRaw R} {hX : X.IsClosed true} {hY : Y.IsClosed true}
    (hX4 : X.dim0 4 = 1) (hY5 : Y.dim0 5 = 1) (f : P1Var true X Y hX hY 2) : R :=
  ((p1AVal f (aeta R) (unitVec0 X 4 hX4)) 5).1 ⟨0, by omega⟩

/-- Evaluate the `(g - t)` coordinate of `g : P1Var false X Y hX0 hY0 1` as a scalar in `R`. -/
def evGT {X Y : P1ZeroDiffRaw R} {hX0 : X.IsClosed false} {hY0 : Y.IsClosed false}
    (hX4 : X.dim0 4 = 1) (hY5 : Y.dim0 5 = 1) (g : P1Var false X Y hX0 hY0 1) : R :=
  ((p1AVal g (ag R) (unitVec0 X 4 hX4)) 5).1 ⟨0, by omega⟩ -
  ((p1AVal g (at_ R) (unitVec0 X 4 hX4)) 5).1 ⟨0, by omega⟩

/-- The canonical degree-2 pin cocycle `mkPinCocycle c ∈ P1Var true X Y hX hY 2` supported solely
on `η : 5 ⟶ 4` with scalar value `c : R`. -/
def mkPinCocycle {X Y : P1ZeroDiffRaw R} (hX : X.IsClosed true) (hY : Y.IsClosed true)
    (hX4 : X.dim0 4 = 1) (hY5 : Y.dim0 5 = 1) (c : R) : P1Var true X Y hX hY 2 :=
  let fη : X.Carrier →ₗ[R] Y.Carrier :=
    { toFun := fun x ↦ (c * (x 4).1 ⟨0, by omega⟩) • unitVec0 Y 5 hY5
      map_add' := fun x y ↦ by
        change (c * ((x 4).1 ⟨0, by omega⟩ + (y 4).1 ⟨0, by omega⟩)) • unitVec0 Y 5 hY5 = _
        rw [mul_add, add_smul]
      map_smul' := fun r x ↦ by
        change (c * (r * (x 4).1 ⟨0, by omega⟩)) • unitVec0 Y 5 hY5 =
          r • ((c * (x 4).1 ⟨0, by omega⟩) • unitVec0 Y 5 hY5)
        rw [smul_smul, mul_left_comm] }
  mkP1Var X Y hX hY 2 0
    (fun b ↦ if b.2.2.1 = .eta then fη else 0)
    (fun _ _ _ ↦ zero_mem _)
    (fun b m x hx ↦ by
      split_ifs with hb
      · have hdeg : b.2.2.1.deg = -1 := by rw [hb]
        rw [hdeg]
        by_cases hm0 : m = 0
        · subst hm0
          change (c * (x 4).1 ⟨0, by omega⟩) • unitVec0 Y 5 hY5 ∈ Y.degSub (0 + (-1 + (2 - 1)))
          rw [show (0 : ℤ) + (-1 + (2 - 1)) = 0 by omega]
          exact Submodule.smul_mem _ _ (unitVec0_mem_deg0 Y 5 hY5)
        · by_cases hm1 : m = 1
          · subst hm1
            have hx4 : (x 4).1 = 0 := by
              have hx' : x ∈ X.degSub 1 := hx
              simp only [P1ZeroDiffRaw.degSub, one_ne_zero, ↓reduceIte] at hx'
              exact hx' 4
            change (c * (x 4).1 ⟨0, by omega⟩) • unitVec0 Y 5 hY5 ∈ _
            rw [hx4, Pi.zero_apply, mul_zero, zero_smul]
            exact zero_mem _
          · have hxbot : x = 0 := by rw [X.degSub_eq_bot hm0 hm1] at hx; exact hx
            subst hxbot; simp [fη]
      · exact zero_mem _)

lemma mkPinCocycle_vVal {X Y : P1ZeroDiffRaw R} (hX : X.IsClosed true) (hY : Y.IsClosed true)
    (hX4 : X.dim0 4 = 1) (hY5 : Y.dim0 5 = 1) (c : R) :
    p1VVal (mkPinCocycle hX hY hX4 hY5 c) = 0 := by
  apply LinearMap.ext; intro x
  exact p1VVal_mkP1Var X Y hX hY 2 0 _ _ _ (fun _ _ ↦ by simp) x

lemma mkPinCocycle_aVal_ne {X Y : P1ZeroDiffRaw R} (hX : X.IsClosed true) (hY : Y.IsClosed true)
    (hX4 : X.dim0 4 = 1) (hY5 : Y.dim0 5 = 1) (c : R)
    {i j : P1V true} (e : i ⟶ j) (he : e.1 ≠ .eta) :
    p1AVal (mkPinCocycle hX hY hX4 hY5 c) (ofArrow (k := R) e) = 0 := by
  apply LinearMap.ext; intro x
  dsimp only [mkPinCocycle]
  rw [p1AVal_mkP1Var X Y hX hY 2 0 _ _ _ e x]
  simp [he]

lemma forgetVarMap_mkPinCocycle {X Y : P1ZeroDiffRaw R}
    (hX : X.IsClosed true) (hY : Y.IsClosed true)
    (hX0 : X.IsClosed false) (hY0 : Y.IsClosed false)
    (hX4 : X.dim0 4 = 1) (hY5 : Y.dim0 5 = 1) (c : R) :
    forgetVarMap X Y hX hY hX0 hY0 2 (mkPinCocycle hX hY hX4 hY5 c) = 0 := by
  apply p1Var_ext
  · rw [forgetVarMap_vVal, mkPinCocycle_vVal]; rfl
  · intro i j e
    rw [forgetVarMap_aVal_ofArrow]
    have hne : (p1ForgetArrow e).1 ≠ .eta := by
      intro h
      rcases e.2.1 with h1 | h1
      · cases h1
      · change e.1 = .eta at h; rw [h] at h1; cases h1
    rw [mkPinCocycle_aVal_ne hX hY hX4 hY5 c _ hne]; rfl

lemma evPin_mkPinCocycle {X Y : P1ZeroDiffRaw R} (hX : X.IsClosed true) (hY : Y.IsClosed true)
    (hX4 : X.dim0 4 = 1) (hY5 : Y.dim0 5 = 1) (c : R) :
    evPin hX4 hY5 (mkPinCocycle hX hY hX4 hY5 c) = c := by
  dsimp only [evPin, aeta, mkPinCocycle]
  rw [p1AVal_mkP1Var X Y hX hY 2 0 _ _ _ pinArrow (unitVec0 X 4 hX4)]
  simp only [pinArrow, ↓reduceIte]
  change ((Y.projV 5 ((c * ((unitVec0 X 4 hX4) 4).1 ⟨0, by omega⟩) • unitVec0 Y 5 hY5)) 5).1
    ⟨0, by omega⟩ = c
  rw [map_smul, projV_unitVec0_self]
  simp [unitVec0]

/-- Kernel characterization of `forgetVarMap`:
- For `s ≠ 2`: `forgetVarMap` is injective (hence bijective).
- For `s = 2`: `forgetVarMap f = 0 → f = mkPinCocycle (evPin f)`. -/
theorem forgetVarMap_ker_ne {X Y : P1ZeroDiffRaw R}
    (hX : X.IsClosed true) (hY : Y.IsClosed true)
    (hX0 : X.IsClosed false) (hY0 : Y.IsClosed false)
    (hX41 : X.dim1 4 = 0) (hY51 : Y.dim1 5 = 0)
    {s : ℤ} (hs : s ≠ 2) {f : P1Var true X Y hX hY s}
    (hf : forgetVarMap X Y hX hY hX0 hY0 s f = 0) : f = 0 := by
  apply p1Var_ext
  · have hv := congrArg p1VVal hf; rw [forgetVarMap_vVal] at hv; exact hv
  · intro i j e
    by_cases hpin : e.1.isPin = false
    · let e0 : P1V.of false i.toFin ⟶ P1V.of false j.toFin := ⟨e.1, Or.inr hpin, e.2.2.1, e.2.2.2⟩
      have ha := congrArg (fun g ↦ p1AVal g (ofArrow (k := R) e0)) hf
      rw [forgetVarMap_aVal_ofArrow] at ha
      have heq : p1ForgetArrow e0 = e := Subtype.ext rfl
      rw [heq] at ha
      exact ha
    · have heta : e.1 = .eta := by cases h : e.1 <;> simp_all [P1Label.isPin]
      have hi5 : i.toFin = 5 := by have := e.2.2.1; rw [heta] at this; exact this.symm
      have hj4 : j.toFin = 4 := by have := e.2.2.2; rw [heta] at this; exact this.symm
      apply LinearMap.ext; intro x
      rw [← p1AVal_target f e x, hj4]
      have hdeg0 : X.projV 4 x ∈ X.degSub 0 := by
        intro w
        by_cases hw : w = 4
        · subst hw; funext k; exact (Nat.not_lt_zero k.1 (hX41 ▸ k.2)).elim
        · rw [X.projV_apply_ne hw]; rfl
      have hmem : p1AVal f (ofArrow (k := R) e) (X.projV 4 x) ∈ Y.degSub (0 + (e.1.deg + (s - 1))) := by
        let : Quiver.{0} (Fin 8) := p1DiagQuiver true
        let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
          fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom true u v))
        exact aVal_ofArrow_hasDeg (p1Data R true).toQuiverDGData (X.toDGMod true hX)
          (Y.toDGMod true hY) f (i := i.toFin) (j := j.toFin) e 0 (X.projV 4 x) hdeg0
      have hdeg_eq : (0 : ℤ) + (e.1.deg + (s - 1)) = s - 2 := by rw [heta]; change 0 + (-1 + (s - 1)) = _; omega
      rw [hdeg_eq] at hmem
      by_cases hs3 : s = 3
      · subst hs3
        rw [← p1AVal_source f e (X.projV 4 x), hi5]
        have h1 : p1AVal f (ofArrow (k := R) e) (X.projV 4 x) ∈ Y.degSub 1 := by
          simpa using hmem
        simp only [P1ZeroDiffRaw.degSub, one_ne_zero, ↓reduceIte, Submodule.mem_mk,
          AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at h1
        funext w
        by_cases hw : w = 5
        · subst hw; rw [Y.projV_apply_self]
          exact Prod.ext (h1 5) (funext fun k ↦ (Nat.not_lt_zero k.1 (hY51 ▸ k.2)).elim)
        · rw [Y.projV_apply_ne hw]; rfl
      · have hbot := Y.degSub_eq_bot (q := s - 2) (by omega) (by omega)
        rw [hbot] at hmem
        exact hmem

theorem forgetVarMap_ker_two {X Y : P1ZeroDiffRaw R}
    (hX : X.IsClosed true) (hY : Y.IsClosed true)
    (hX0 : X.IsClosed false) (hY0 : Y.IsClosed false)
    (hX4 : X.dim0 4 = 1) (hX41 : X.dim1 4 = 0)
    (hY5 : Y.dim0 5 = 1) (hY51 : Y.dim1 5 = 0)
    {f : P1Var true X Y hX hY 2}
    (hf : forgetVarMap X Y hX hY hX0 hY0 2 f = 0) :
    f = mkPinCocycle hX hY hX4 hY5 (evPin hX4 hY5 f) := by
  apply p1Var_ext
  · have hv := congrArg p1VVal hf; rw [forgetVarMap_vVal] at hv
    rw [mkPinCocycle_vVal]; exact hv
  · intro i j e
    by_cases hpin : e.1.isPin = false
    · let e0 : P1V.of false i.toFin ⟶ P1V.of false j.toFin := ⟨e.1, Or.inr hpin, e.2.2.1, e.2.2.2⟩
      have ha := congrArg (fun g ↦ p1AVal g (ofArrow (k := R) e0)) hf
      rw [forgetVarMap_aVal_ofArrow] at ha
      have heq : p1ForgetArrow e0 = e := Subtype.ext rfl
      have hne : e.1 ≠ .eta := by intro h; rw [h] at hpin; cases hpin
      rw [heq] at ha
      rw [mkPinCocycle_aVal_ne hX hY hX4 hY5 _ e hne]
      exact ha
    · have heta : e.1 = .eta := by cases h : e.1 <;> simp_all [P1Label.isPin]
      have hi5 : i = P1V.of true 5 := by
        have := e.2.2.1; rw [heta] at this; exact this.symm
      have hj4 : j = P1V.of true 4 := by
        have := e.2.2.2; rw [heta] at this; exact this.symm
      subst hi5; subst hj4
      have he_eq : e = pinArrow := Subtype.ext heta
      subst he_eq
      apply LinearMap.ext; intro x
      rw [← p1AVal_target f pinArrow x, show (P1V.of true 4).toFin = 4 from rfl,
        projV_eq_smul_unitVec0 X 4 hX4 hX41 x, map_smul,
        ← p1AVal_source f pinArrow (unitVec0 X 4 hX4), show (P1V.of true 5).toFin = 5 from rfl,
        projV_eq_smul_unitVec0 Y 5 hY5 hY51]
      dsimp only [mkPinCocycle]
      rw [p1AVal_mkP1Var X Y hX hY 2 0 _ _ _ pinArrow x]
      change (x 4).1 ⟨0, by omega⟩ • evPin hX4 hY5 f • unitVec0 Y 5 hY5 =
        Y.projV 5 ((evPin hX4 hY5 f * ((X.projV 4 x) 4).1 ⟨0, by omega⟩) • unitVec0 Y 5 hY5)
      rw [X.projV_apply_self, map_smul, projV_unitVec0_self, smul_smul, mul_comm]

/-- Degree cast on `P1Var` for provably equal integer degrees (`s = t`). -/
def p1VarCast {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s t : ℤ} (h : s = t)
    (f : P1Var withPin X Y hX hY s) : P1Var withPin X Y hX hY t :=
  h ▸ f

lemma p1VarCast_val {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s t : ℤ} (h : s = t)
    (f : P1Var withPin X Y hX hY s) :
    (p1VarCast h f).val = f.val := by
  subst h; rfl

lemma forgetVarMap_cast {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed true} {hY : Y.IsClosed true}
    {hX0 : X.IsClosed false} {hY0 : Y.IsClosed false}
    {s t : ℤ} (h : s = t) (f : P1Var true X Y hX hY s) :
    forgetVarMap X Y hX hY hX0 hY0 t (p1VarCast h f) =
      p1VarCast h (forgetVarMap X Y hX hY hX0 hY0 s f) := by
  subst h; rfl

lemma p1VarD_zero {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ} :
    p1VarD (0 : P1Var withPin X Y hX hY s) = 0 := by
  apply Subtype.ext; apply LinearMap.ext; intro z
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  change (homogeneousMapDifferential (p1Data R withPin).algebra
    (0 : P1Var withPin X Y hX hY s)).val z = 0
  rw [homogeneousMapDifferential_val]
  simp

lemma p1VarD_add {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    (f g : P1Var withPin X Y hX hY s) :
    p1VarD (f + g) = p1VarD f + p1VarD g := by
  apply Subtype.ext; apply LinearMap.ext; intro z
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  change (homogeneousMapDifferential (p1Data R withPin).algebra (f + g)).val z =
    (homogeneousMapDifferential (p1Data R withPin).algebra f).val z +
      (homogeneousMapDifferential (p1Data R withPin).algebra g).val z
  rw [homogeneousMapDifferential_val, homogeneousMapDifferential_val,
    homogeneousMapDifferential_val]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  have hadd : ∀ w, (f + g).val w = f.val w + g.val w := fun _ ↦ rfl
  rw [hadd, hadd, map_add, smul_add]
  abel

lemma p1VarD_comp_p1VarD {withPin : Bool} {X Y : P1ZeroDiffRaw R}
    {hX : X.IsClosed withPin} {hY : Y.IsClosed withPin} {s : ℤ}
    (f : P1Var withPin X Y hX hY s) :
    p1VarD (p1VarD f) = 0 := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let : ∀ u v : Fin 8, DecidableEq (u ⟶ v) :=
    fun u v ↦ inferInstanceAs (DecidableEq (P1DiagHom withPin u v))
  apply Subtype.ext
  apply LinearMap.ext; intro z
  change ((homogeneousMapDifferential (p1Data R withPin).algebra
    (homogeneousMapDifferential (p1Data R withPin).algebra f)).val z) = 0
  rw [homogeneousMapDifferential_val, homogeneousMapDifferential_val]
  have hYd : (Y.toDGMod withPin hY).d = 0 := rfl
  rw [hYd]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, zero_sub, map_neg, map_smul]
  have hdd : ((p1Data R withPin).rightDiagonalResolution (X.toDGMod withPin hX)).d
      (((p1Data R withPin).rightDiagonalResolution (X.toDGMod withPin hX)).d z) = 0 :=
    LinearMap.congr_fun ((p1Data R withPin).rightDiagonalResolution (X.toDGMod withPin hX)).d_comp_d z
  rw [hdd, map_zero, smul_zero, neg_zero, smul_zero, sub_self]

/-- Off-diagonal pin transfer: if `Var_{A₀}(X, Y)` is acyclic in every degree, then `Var_A(X, Y)`
has `H^s = 0` for `s ≠ 2` and `H^2 ≃ R` via `mkPinCocycle` / `evPin`. -/
theorem pin_cohom_off_diag {X Y : P1ZeroDiffRaw R}
    (hX : X.IsClosed true) (hY : Y.IsClosed true)
    (hX0 : X.IsClosed false) (hY0 : Y.IsClosed false)
    (hX4 : X.dim0 4 = 1) (hX41 : X.dim1 4 = 0)
    (hY5 : Y.dim0 5 = 1) (hY51 : Y.dim1 5 = 0)
    (hacyc : ∀ (s : ℤ) (g : P1Var false X Y hX0 hY0 s), p1VarD g = 0 →
      ∃ h : P1Var false X Y hX0 hY0 (s - 1),
        (p1VarD h).val = g.val) :
    (∀ (s : ℤ), s ≠ 2 → ∀ f : P1Var true X Y hX hY s, p1VarD f = 0 →
      ∃ h : P1Var true X Y hX hY (s - 1), (p1VarD h).val = f.val) ∧
    (∀ f : P1Var true X Y hX hY 2, p1VarD f = 0 →
      ∃ (h : P1Var true X Y hX hY 1) (c : R),
        p1VarCast (by omega : (1 : ℤ) + 1 = 2) (p1VarD h) + mkPinCocycle hX hY hX4 hY5 c = f) ∧
    (∀ c : R, (∃ h : P1Var true X Y hX hY 1,
        p1VarCast (by omega : (1 : ℤ) + 1 = 2) (p1VarD h) = mkPinCocycle hX hY hX4 hY5 c) → c = 0) ∧
    (∀ c : R, p1VarD (mkPinCocycle hX hY hX4 hY5 c) = 0) := by
  have hmk_closed : ∀ c : R, p1VarD (mkPinCocycle hX hY hX4 hY5 c) = 0 := fun c ↦ by
    apply forgetVarMap_ker_ne hX hY hX0 hY0 hX41 hY51 (by omega : (2 : ℤ) + 1 ≠ 2)
    rw [forgetVarMap_d, forgetVarMap_mkPinCocycle, p1VarD_zero]
  refine ⟨?_, ?_, ?_, hmk_closed⟩
  · intro s hs f hf
    have hfg : p1VarD (forgetVarMap X Y hX hY hX0 hY0 s f) = 0 := by
      rw [← forgetVarMap_d, hf, map_zero]
    obtain ⟨g, hg⟩ := hacyc s (forgetVarMap X Y hX hY hX0 hY0 s f) hfg
    obtain ⟨h, hh⟩ := forgetVarMap_surjective X Y hX hY hX0 hY0 (s - 1) g
    refine ⟨h, ?_⟩
    have hst : (s - 1) + 1 = s := by omega
    have hdiff : forgetVarMap X Y hX hY hX0 hY0 s (p1VarCast hst (p1VarD h) - f) = 0 := by
      rw [map_sub, forgetVarMap_cast, forgetVarMap_d, hh]
      apply sub_eq_zero.mpr; apply Subtype.ext
      rw [p1VarCast_val]; exact hg
    have heq := sub_eq_zero.mp (forgetVarMap_ker_ne hX hY hX0 hY0 hX41 hY51 hs hdiff)
    rw [← p1VarCast_val hst (p1VarD h), heq]
  · intro f hf
    have hfg : p1VarD (forgetVarMap X Y hX hY hX0 hY0 2 f) = 0 := by
      rw [← forgetVarMap_d, hf, map_zero]
    obtain ⟨g, hg⟩ := hacyc 2 (forgetVarMap X Y hX hY hX0 hY0 2 f) hfg
    have h1 : (2 : ℤ) - 1 = 1 := by omega
    obtain ⟨h, hh⟩ := forgetVarMap_surjective X Y hX hY hX0 hY0 1 (p1VarCast h1 g)
    have h12 : (1 : ℤ) + 1 = 2 := by omega
    have hdiff : forgetVarMap X Y hX hY hX0 hY0 2 (f - p1VarCast h12 (p1VarD h)) = 0 := by
      rw [map_sub, forgetVarMap_cast, forgetVarMap_d, hh]
      apply sub_eq_zero.mpr; apply Subtype.ext
      rw [p1VarCast_val]
      have hcast_d : (p1VarD (p1VarCast h1 g)).val = (p1VarD g).val := by
        cases h1; rfl
      rw [hcast_d]; exact hg.symm
    have hker := forgetVarMap_ker_two hX hY hX0 hY0 hX4 hX41 hY5 hY51 hdiff
    refine ⟨h, evPin hX4 hY5 (f - p1VarCast h12 (p1VarD h)), ?_⟩
    rw [← hker]; abel
  · rintro c ⟨h, hh⟩
    have h12 : (1 : ℤ) + 1 = 2 := by omega
    have hfg : p1VarD (forgetVarMap X Y hX hY hX0 hY0 1 h) = 0 := by
      rw [← forgetVarMap_d]
      have hcast : forgetVarMap X Y hX hY hX0 hY0 2 (p1VarCast h12 (p1VarD h)) = 0 := by
        rw [hh, forgetVarMap_mkPinCocycle]
      rw [forgetVarMap_cast] at hcast
      apply Subtype.ext
      have := congrArg Subtype.val hcast
      rwa [p1VarCast_val] at this
    obtain ⟨k0, hk0⟩ := hacyc 1 (forgetVarMap X Y hX hY hX0 hY0 1 h) hfg
    have h0 : (1 : ℤ) - 1 = 0 := by omega
    obtain ⟨k, hk⟩ := forgetVarMap_surjective X Y hX hY hX0 hY0 0 (p1VarCast h0 k0)
    have h01 : (0 : ℤ) + 1 = 1 := by omega
    have hdiff : forgetVarMap X Y hX hY hX0 hY0 1 (h - p1VarCast h01 (p1VarD k)) = 0 := by
      rw [map_sub, forgetVarMap_cast, forgetVarMap_d, hk]
      apply sub_eq_zero.mpr; apply Subtype.ext
      rw [p1VarCast_val]
      have hcast_d : (p1VarD (p1VarCast h0 k0)).val = (p1VarD k0).val := by cases h0; rfl
      rw [hcast_d]; exact hk0.symm
    have heq : h = p1VarCast h01 (p1VarD k) := sub_eq_zero.mp
      (forgetVarMap_ker_ne hX hY hX0 hY0 hX41 hY51 (by omega : (1 : ℤ) ≠ 2) hdiff)
    have h0eq : mkPinCocycle hX hY hX4 hY5 c = 0 := by
      rw [← hh, heq]
      apply Subtype.ext
      rw [p1VarCast_val]
      have hd0 : (p1VarD (p1VarCast h01 (p1VarD k))).val = (p1VarD (p1VarD k)).val := by
        cases h01; rfl
      rw [hd0, p1VarD_comp_p1VarD]
    have hc := congrArg (evPin hX4 hY5) h0eq
    rw [evPin_mkPinCocycle] at hc
    exact hc

/-- Diagonal pin transfer: if `Var_{A₀}(X, Y)` has `H^s = 0` for `s ∉ {0, 1}` and `evGT` induces
an isomorphism `H^1(Var_{A₀}) ≃ R`, then `Var_A(X, Y)` has `H^s = 0` for all `s ≠ 0` and
`forgetVarMap` identifies `H^0(Var_A)` with `H^0(Var_{A₀})`. -/
theorem pin_cohom_diag {X Y : P1ZeroDiffRaw R}
    (hX : X.IsClosed true) (hY : Y.IsClosed true)
    (hX0 : X.IsClosed false) (hY0 : Y.IsClosed false)
    (hXη : X.labelEnd .eta = 0) (hYη : Y.labelEnd .eta = 0)
    (hX4 : X.dim0 4 = 1) (hX41 : X.dim1 4 = 0)
    (hY5 : Y.dim0 5 = 1) (hY51 : Y.dim1 5 = 0)
    (hacyc_other : ∀ (s : ℤ), s ≠ 0 → s ≠ 1 → ∀ g : P1Var false X Y hX0 hY0 s, p1VarD g = 0 →
      ∃ h : P1Var false X Y hX0 hY0 (s - 1), (p1VarD h).val = g.val)
    (hH1_ker : ∀ g : P1Var false X Y hX0 hY0 1, p1VarD g = 0 → evGT hX4 hY5 g = 0 →
      ∃ h : P1Var false X Y hX0 hY0 0, (p1VarD h).val = g.val)
    (hH1_surj : ∀ c : R, ∃ g : P1Var false X Y hX0 hY0 1, p1VarD g = 0 ∧ evGT hX4 hY5 g = c) :
    ∀ (s : ℤ), s ≠ 0 → ∀ f : P1Var true X Y hX hY s, p1VarD f = 0 →
      ∃ h : P1Var true X Y hX hY (s - 1), (p1VarD h).val = f.val := by
  intro s hs f hf
  by_cases hs1 : s = 1
  · subst hs1
    have hfg : p1VarD (forgetVarMap X Y hX hY hX0 hY0 1 f) = 0 := by
      rw [← forgetVarMap_d, hf, map_zero]
    have hgt : evGT hX4 hY5 (forgetVarMap X Y hX hY hX0 hY0 1 f) = 0 := by
      have hpin0 := congrArg (fun u ↦ ((p1AVal u (aeta R) (unitVec0 X 4 hX4)) 5).1 ⟨0, by omega⟩) hf
      rw [aVal_d_pin X Y hX hY hXη hYη 1 0 f (unitVec0_mem_deg0 X 4 hX4)] at hpin0
      have hsign : DifferentialGraded.gradedSign R 1 = (-1 : R) := by simp [DifferentialGraded.gradedSign]
      have hgt_eq : evGT hX4 hY5 (forgetVarMap X Y hX hY hX0 hY0 1 f) =
          ((p1AVal f (ag R) (unitVec0 X 4 hX4)) 5).1 ⟨0, by omega⟩ -
          ((p1AVal f (at_ R) (unitVec0 X 4 hX4)) 5).1 ⟨0, by omega⟩ := by
        dsimp only [evGT]
        have hg := LinearMap.congr_fun
          (forgetVarMap_aVal_ofArrow X Y hX hY hX0 hY0 1 f (mkA (withPin := false) .g rfl))
          (unitVec0 X 4 hX4)
        have ht := LinearMap.congr_fun
          (forgetVarMap_aVal_ofArrow X Y hX hY hX0 hY0 1 f (mkA (withPin := false) .t rfl))
          (unitVec0 X 4 hX4)
        change ((p1AVal (forgetVarMap X Y hX hY hX0 hY0 1 f)
            (ofArrow (k := R) (mkA (withPin := false) .g rfl)) _) 5).1 _ -
          ((p1AVal (forgetVarMap X Y hX hY hX0 hY0 1 f)
            (ofArrow (k := R) (mkA (withPin := false) .t rfl)) _) 5).1 _ = _
        rw [hg, ht]; rfl
      rw [hgt_eq]
      simp only [hsign, Int.negOnePow_zero, one_smul, neg_one_smul] at hpin0
      change -(((p1AVal f (ag R) (unitVec0 X 4 hX4)) 5).1 ⟨0, by omega⟩ -
        ((p1AVal f (at_ R) (unitVec0 X 4 hX4)) 5).1 ⟨0, by omega⟩) = 0 at hpin0
      exact neg_eq_zero.mp hpin0
    obtain ⟨g0, hg0⟩ := hH1_ker (forgetVarMap X Y hX hY hX0 hY0 1 f) hfg hgt
    obtain ⟨h, hh⟩ := forgetVarMap_surjective X Y hX hY hX0 hY0 0 g0
    have h01 : (0 : ℤ) + 1 = 1 := by omega
    refine ⟨p1VarCast (by omega : (0 : ℤ) = 1 - 1) h, ?_⟩
    have hdiff : forgetVarMap X Y hX hY hX0 hY0 1 (p1VarCast h01 (p1VarD h) - f) = 0 := by
      rw [map_sub, forgetVarMap_cast, forgetVarMap_d, hh]
      apply sub_eq_zero.mpr; apply Subtype.ext
      rw [p1VarCast_val]; exact hg0
    have heq := sub_eq_zero.mp
      (forgetVarMap_ker_ne hX hY hX0 hY0 hX41 hY51 (by omega : (1 : ℤ) ≠ 2) hdiff)
    have hcast_d : (p1VarD (p1VarCast (by omega : (0 : ℤ) = 1 - 1) h)).val = (p1VarD h).val := by
      cases (by omega : (0 : ℤ) = 1 - 1); rfl
    rw [hcast_d, ← p1VarCast_val h01 (p1VarD h), heq]
  · by_cases hs2 : s = 2
    · subst hs2
      have hfg : p1VarD (forgetVarMap X Y hX hY hX0 hY0 2 f) = 0 := by
        rw [← forgetVarMap_d, hf, map_zero]
      obtain ⟨g1, hg1⟩ := hacyc_other 2 (by omega) (by omega)
        (forgetVarMap X Y hX hY hX0 hY0 2 f) hfg
      have h21 : (2 : ℤ) - 1 = 1 := by omega
      have h12 : (1 : ℤ) + 1 = 2 := by omega
      obtain ⟨h1, hh1⟩ := forgetVarMap_surjective X Y hX hY hX0 hY0 1 (p1VarCast h21 g1)
      have hdiff1 : forgetVarMap X Y hX hY hX0 hY0 2 (f - p1VarCast h12 (p1VarD h1)) = 0 := by
        rw [map_sub, forgetVarMap_cast, forgetVarMap_d, hh1]
        apply sub_eq_zero.mpr; apply Subtype.ext
        rw [p1VarCast_val]
        have hcast_d : (p1VarD (p1VarCast h21 g1)).val = (p1VarD g1).val := by cases h21; rfl
        rw [hcast_d]; exact hg1.symm
      set c := evPin hX4 hY5 (f - p1VarCast h12 (p1VarD h1))
      have hker1 : f - p1VarCast h12 (p1VarD h1) = mkPinCocycle hX hY hX4 hY5 c :=
        forgetVarMap_ker_two hX hY hX0 hY0 hX4 hX41 hY5 hY51 hdiff1
      obtain ⟨u0, hu0d, hu0gt⟩ := hH1_surj (-c)
      obtain ⟨u, hu⟩ := forgetVarMap_surjective X Y hX hY hX0 hY0 1 u0
      have hdu0 : forgetVarMap X Y hX hY hX0 hY0 2 (p1VarCast h12 (p1VarD u)) = 0 := by
        rw [forgetVarMap_cast, forgetVarMap_d, hu, hu0d]; rfl
      have hdu_pin : evPin hX4 hY5 (p1VarCast h12 (p1VarD u)) = c := by
        dsimp only [evPin]
        have hval_u : p1AVal (p1VarCast h12 (p1VarD u)) (aeta R) (unitVec0 X 4 hX4) =
            p1AVal (p1VarD u) (aeta R) (unitVec0 X 4 hX4) := by cases h12; rfl
        rw [hval_u, aVal_d_pin X Y hX hY hXη hYη 1 0 u (unitVec0_mem_deg0 X 4 hX4)]
        have hsign : DifferentialGraded.gradedSign R 1 = (-1 : R) := by simp [DifferentialGraded.gradedSign]
        simp only [hsign, Int.negOnePow_zero, one_smul, neg_one_smul]
        have hg := LinearMap.congr_fun
          (forgetVarMap_aVal_ofArrow X Y hX hY hX0 hY0 1 u (mkA (withPin := false) .g rfl))
          (unitVec0 X 4 hX4)
        have ht := LinearMap.congr_fun
          (forgetVarMap_aVal_ofArrow X Y hX hY hX0 hY0 1 u (mkA (withPin := false) .t rfl))
          (unitVec0 X 4 hX4)
        have hgt_eq : ((p1AVal u (ag R) (unitVec0 X 4 hX4)) 5).1 ⟨0, by omega⟩ -
            ((p1AVal u (at_ R) (unitVec0 X 4 hX4)) 5).1 ⟨0, by omega⟩ = evGT hX4 hY5 u0 := by
          rw [← hu]; dsimp only [evGT]
          change _ = ((p1AVal (forgetVarMap X Y hX hY hX0 hY0 1 u)
              (ofArrow (k := R) (mkA (withPin := false) .g rfl)) _) 5).1 _ -
            ((p1AVal (forgetVarMap X Y hX hY hX0 hY0 1 u)
              (ofArrow (k := R) (mkA (withPin := false) .t rfl)) _) 5).1 _
          rw [hg, ht]; rfl
        change -(((p1AVal u (ag R) (unitVec0 X 4 hX4)) 5).1 ⟨0, by omega⟩ -
          ((p1AVal u (at_ R) (unitVec0 X 4 hX4)) 5).1 ⟨0, by omega⟩) = c
        rw [hgt_eq, hu0gt, neg_neg]
      have hdu_eq : p1VarCast h12 (p1VarD u) = mkPinCocycle hX hY hX4 hY5 c := by
        have h := forgetVarMap_ker_two hX hY hX0 hY0 hX4 hX41 hY5 hY51 hdu0
        rwa [hdu_pin] at h
      refine ⟨p1VarCast h21.symm (h1 + u), ?_⟩
      have hcast_d : (p1VarD (p1VarCast h21.symm (h1 + u))).val = (p1VarD (h1 + u)).val := by
        cases h21; rfl
      have hsum : p1VarCast h12 (p1VarD (h1 + u)) = f := by
        rw [p1VarD_add]
        have hcast_add : p1VarCast h12 (p1VarD h1 + p1VarD u) =
            p1VarCast h12 (p1VarD h1) + p1VarCast h12 (p1VarD u) := by cases h12; rfl
        rw [hcast_add, hdu_eq, ← hker1]; abel
      rw [hcast_d, ← p1VarCast_val h12 (p1VarD (h1 + u)), hsum]
    · have hfg : p1VarD (forgetVarMap X Y hX hY hX0 hY0 s f) = 0 := by
        rw [← forgetVarMap_d, hf, map_zero]
      obtain ⟨g, hg⟩ := hacyc_other s hs hs1 (forgetVarMap X Y hX hY hX0 hY0 s f) hfg
      obtain ⟨h, hh⟩ := forgetVarMap_surjective X Y hX hY hX0 hY0 (s - 1) g
      refine ⟨h, ?_⟩
      have hst : (s - 1) + 1 = s := by omega
      have hdiff : forgetVarMap X Y hX hY hX0 hY0 s (p1VarCast hst (p1VarD h) - f) = 0 := by
        rw [map_sub, forgetVarMap_cast, forgetVarMap_d, hh]
        apply sub_eq_zero.mpr; apply Subtype.ext
        rw [p1VarCast_val]; exact hg
      have heq := sub_eq_zero.mp (forgetVarMap_ker_ne hX hY hX0 hY0 hX41 hY51 hs2 hdiff)
      rw [← p1VarCast_val hst (p1VarD h), heq]

end PinFiber

end IntegralARC.ProjectiveLine
