module

public import IntegralARC.Line.SquareZeroExt
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorPlainIso
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorUnit
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionShift
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestrictionTriangulated

/-!
# Degree-Gap Orbit Theorem for Square-Zero Extensions (Claim 115 §3)

Let `k` be a field, `B` a nonpositive DG `k`-algebra supported in `[-d, 0]`, `J` a finite-dimensional
DG `(B, B)`-bimodule supported in `[-d, supJ]` (`supJ ≤ 0`), and `T := squareZeroExt B J`.
Let `P` be a finite-dimensional graded-split projective right DG `B`-module, left-orthogonal to
acyclics, supported in `[infP, supP] ⊆ [-d, 0]` with `supJ ≤ infP` and `supJ + supP < -d`.

Given an orbit `E : ℕ → derivedCategory' B` with `E 0 ≅ P`, `E (n + 1) ≅ E n ⊗_B^L J`, each `E n`
nonpositive, `Hom_{D(B)}(P, P[k]) = 0` (`k > 0`), `Hom_{D(B)}(E n, P[k]) = 0` (`n > 0`, all `k`),
`- ⊗_B^L J` bijective on `Hom_{D(B)}(E n, B[k]) → Hom_{D(B)}(E n ⊗_B^L J, B[k] ⊗_B^L J)` for all
`n, k`, and `E (d + 1)` having nonzero cohomology in some degree `≤ 0`:

1. `hom_inflate_inflate_pos_eq_zero`: `Hom_{D(T)}(I P, (I P)[k]) = 0` for all `k > 0`.
2. `hom_inflate_regular_pos_eq_zero`: `Hom_{D(T)}(I P, T[k]) = 0` for all `k > 0`.
3. `not_projective_ofDG_inflate`: `M := LineAlg.ofDG (inflate B J P)` is NOT projective over
   `Γ := LineAlg T d`.
4. `degreeGapOrbit_arc_counterexample`: combining (1)–(3) with `ext_one_acyclic_of_degreeGap` and
   `extComparisonHolds_of_ext_one_acyclic`, `(Γ, M)` is a finite-dimensional counterexample to the
   Auslander–Reiten conjecture over `k`.
-/

@[expose] public section

namespace IntegralARC.Line

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Triangulated CategoryTheory.Pretriangulated
open DifferentialGradedModule DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

universe u

/-! ## Section 1: Square-zero tensor adjunction on DG modules, `K`, and `D` -/

section SquareZeroAdjunction

variable {R : Type u} [CommRing R]
variable (B : DifferentialGradedAlgebra.{u, u} R) (J : DifferentialGraded.Bimodule B B)

/-- On DG modules, `M ⊗_B (B ⋉ J) ⊣ restrictScalars (incl B J)`. -/
noncomputable def tensorInclAdj :
    tensorCompFunctor (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) ⊣
      restrictScalarsFunctor (SquareZeroExt.incl B J) :=
  (tensorCompFunctor_adj_homModuleFunctor
      (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J))).ofNatIsoRight
    (homModuleFunctorRegularIso (SquareZeroExt.incl B J))

/-- On homotopy categories, `M ⊗_B (B ⋉ J) ⊣ restrictScalars (incl B J)`. -/
noncomputable def tensorInclHomotopyAdj :
    tensorHomotopyFunctor (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) ⊣
      restrictScalarsHomotopyFunctor (SquareZeroExt.incl B J) :=
  Adjunction.ofNatIsoRight
    (tensorHomotopyFunctor_adj_homHomotopyCategoryFunctor
      (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)))
    (homHomotopyFunctorRegularIso (SquareZeroExt.incl B J))

/-- Forward adjunction map on DG modules: `(squareZeroTensor B J M ⟶ W) → (M ⟶ W_B)`,
sending `f` to `x ↦ f (x, 0)`. -/
noncomputable def sqZeroRestrict {M : DifferentialGradedModule.{u, u, u} B}
    {W : DifferentialGradedModule.{u, u, u} (squareZeroExt B J)}
    (f : squareZeroTensor B J M ⟶ W) :
    M ⟶ restrictScalars (SquareZeroExt.incl B J) W where
  toFun :=
    { toFun := fun x ↦ f.toFun ⟨x, 0⟩
      map_add' := fun x₁ x₂ ↦ by
        have h : (⟨x₁ + x₂, 0⟩ : SquareZeroTensorCarrier B J M) = ⟨x₁, 0⟩ + ⟨x₂, 0⟩ := by
          ext <;> simp
        rw [h, map_add]
      map_smul' := fun r x ↦ by
        have h : (⟨r • x, 0⟩ : SquareZeroTensorCarrier B J M) = r • ⟨x, 0⟩ := by
          ext <;> simp
        rw [h, map_smul]; rfl }
  map_smul x b := by
    have h := f.map_smul ⟨x, 0⟩ (⟨b, 0⟩ : SquareZeroExtCarrier B J)
    have hpair : MulOpposite.op (⟨b, 0⟩ : (squareZeroExt B J).A) •
        (⟨x, 0⟩ : (squareZeroTensor B J M).M) = ⟨MulOpposite.op b • x, 0⟩ := by
      change (⟨MulOpposite.op b • x, (tensorPure J M).toLinearMap x 0 +
        MulOpposite.op b • (0 : (tensorObj J M).M)⟩ : SquareZeroTensorCarrier B J M) = _
      ext <;> simp
    rw [hpair] at h
    exact h
  map_grading n x hx := f.map_grading n ⟨x, 0⟩ ⟨hx, zero_mem _⟩
  map_d := LinearMap.ext fun x ↦ by
    have h := LinearMap.congr_fun f.map_d ⟨x, 0⟩
    change f.toFun ⟨M.d x, (tensorObj J M).d 0⟩ = W.d (f.toFun ⟨x, 0⟩) at h
    rw [map_zero] at h
    exact h

@[simp] lemma sqZeroRestrict_apply {M : DifferentialGradedModule.{u, u, u} B}
    {W : DifferentialGradedModule.{u, u, u} (squareZeroExt B J)}
    (f : squareZeroTensor B J M ⟶ W) (x : M.M) :
    (sqZeroRestrict B J f).toFun x = f.toFun ⟨x, 0⟩ := rfl

/-- Every morphism in `K(A)` between images of DG modules is represented by a DG morphism. -/
lemma exists_hom_of_homotopy {A : DifferentialGradedAlgebra.{u, u} R}
    {X Y : DifferentialGradedModule.{u, u, u} A}
    (u : (toHomotopyCategory A).obj X ⟶ (toHomotopyCategory A).obj Y) :
    ∃ f : X ⟶ Y, (toHomotopyCategory A).map f = u :=
  Quot.exists_rep u

/-- Balanced bilinear map `(x, j) ↦ op (0, j) • g(x)` from `M × J` to `W_B`. -/
noncomputable def sqZeroExtendBalanced {M : DifferentialGradedModule.{u, u, u} B}
    {W : DifferentialGradedModule.{u, u, u} (squareZeroExt B J)}
    (g : M ⟶ restrictScalars (SquareZeroExt.incl B J) W) :
    BalancedBilinearMap M J (restrictScalars (SquareZeroExt.incl B J) W) :=
  letI : Module (MulOpposite (squareZeroExt B J).A) W.M := W.rmodule
  letI : IsScalarTower R (MulOpposite (squareZeroExt B J).A) W.M := W.isScalarTower
  let gw : M.M → W.M := fun x ↦ g.toFun x
  { toLinearMap :=
      { toFun := fun x ↦
          { toFun := fun j ↦
              MulOpposite.op (⟨0, j⟩ : (squareZeroExt B J).A) • gw x
            map_add' := fun j₁ j₂ ↦ by
              have h : (⟨0, j₁ + j₂⟩ : (squareZeroExt B J).A) =
                  (⟨0, j₁⟩ : (squareZeroExt B J).A) + ⟨0, j₂⟩ := by
                apply SquareZeroExtCarrier.ext <;> simp
              change MulOpposite.op (⟨0, j₁ + j₂⟩ : (squareZeroExt B J).A) • gw x =
                MulOpposite.op (⟨0, j₁⟩ : (squareZeroExt B J).A) • gw x +
                MulOpposite.op (⟨0, j₂⟩ : (squareZeroExt B J).A) • gw x
              rw [h, MulOpposite.op_add, add_smul]
            map_smul' := fun r j ↦ by
              have h : (⟨0, r • j⟩ : (squareZeroExt B J).A) =
                  r • (⟨0, j⟩ : (squareZeroExt B J).A) := by
                apply SquareZeroExtCarrier.ext <;> simp
              change MulOpposite.op (⟨0, r • j⟩ : (squareZeroExt B J).A) • gw x =
                r • (MulOpposite.op (⟨0, j⟩ : (squareZeroExt B J).A) • gw x)
              rw [h, MulOpposite.op_smul, smul_assoc] }
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun j ↦ by
          change MulOpposite.op (⟨0, j⟩ : (squareZeroExt B J).A) • gw (x₁ + x₂) =
            MulOpposite.op (⟨0, j⟩ : (squareZeroExt B J).A) • gw x₁ +
            MulOpposite.op (⟨0, j⟩ : (squareZeroExt B J).A) • gw x₂
          have hadd : gw (x₁ + x₂) = gw x₁ + gw x₂ := map_add g.toFun x₁ x₂
          rw [hadd, smul_add]
        map_smul' := fun r x ↦ LinearMap.ext fun j ↦ by
          change MulOpposite.op (⟨0, j⟩ : (squareZeroExt B J).A) • gw (r • x) =
            r • (MulOpposite.op (⟨0, j⟩ : (squareZeroExt B J).A) • gw x)
          have hsm : gw (r • x) = r • gw x := map_smul g.toFun r x
          rw [hsm, smul_comm] }
    map_grading := fun p q x j ↦
      W.smul_mem p q (gw x.1) (⟨0, j.1⟩ : (squareZeroExt B J).A)
        (g.map_grading p x.1 x.2) ⟨zero_mem _, j.2⟩
    map_d := fun p x j ↦ by
      induction j using DirectSum.Decomposition.inductionOn J.rightModule.grading with
      | zero =>
        change W.d (MulOpposite.op (0 : (squareZeroExt B J).A) • gw x.1) =
          MulOpposite.op (0 : (squareZeroExt B J).A) • gw (M.d x.1) +
            (p.negOnePow : ℤ) •
              (MulOpposite.op (⟨0, J.rightModule.d 0⟩ : (squareZeroExt B J).A) • gw x.1)
        have hd0 : (⟨0, J.rightModule.d 0⟩ : (squareZeroExt B J).A) = 0 := by
          apply SquareZeroExtCarrier.ext <;> simp
        rw [hd0, MulOpposite.op_zero, zero_smul, zero_smul, map_zero, smul_zero, add_zero]
      | add j₁ j₂ h₁ h₂ =>
        have hpair : ∀ u v : J.rightModule.M,
            (⟨0, u + v⟩ : (squareZeroExt B J).A) = (⟨0, u⟩ : (squareZeroExt B J).A) + ⟨0, v⟩ :=
          fun u v ↦ by apply SquareZeroExtCarrier.ext <;> simp
        change W.d (MulOpposite.op (⟨0, j₁⟩ : (squareZeroExt B J).A) • gw x.1) =
          MulOpposite.op (⟨0, j₁⟩ : (squareZeroExt B J).A) • gw (M.d x.1) +
            (p.negOnePow : ℤ) • (MulOpposite.op (⟨0, J.rightModule.d j₁⟩ : (squareZeroExt B J).A) • gw x.1) at h₁
        change W.d (MulOpposite.op (⟨0, j₂⟩ : (squareZeroExt B J).A) • gw x.1) =
          MulOpposite.op (⟨0, j₂⟩ : (squareZeroExt B J).A) • gw (M.d x.1) +
            (p.negOnePow : ℤ) • (MulOpposite.op (⟨0, J.rightModule.d j₂⟩ : (squareZeroExt B J).A) • gw x.1) at h₂
        change W.d (MulOpposite.op (⟨0, j₁ + j₂⟩ : (squareZeroExt B J).A) • gw x.1) =
          MulOpposite.op (⟨0, j₁ + j₂⟩ : (squareZeroExt B J).A) • gw (M.d x.1) +
            (p.negOnePow : ℤ) • (MulOpposite.op (⟨0, J.rightModule.d (j₁ + j₂)⟩ : (squareZeroExt B J).A) • gw x.1)
        rw [hpair, map_add, hpair, MulOpposite.op_add, MulOpposite.op_add, add_smul, add_smul,
          add_smul, map_add, smul_add]
        change W.d (MulOpposite.op (⟨0, j₁⟩ : (squareZeroExt B J).A) • gw x.1) +
            W.d (MulOpposite.op (⟨0, j₂⟩ : (squareZeroExt B J).A) • gw x.1) = _
        rw [h₁, h₂]
        abel
      | @homogeneous q j =>
        have hgd : W.d (gw x.1) = gw (M.d x.1) :=
          (LinearMap.congr_fun g.map_d x.1).symm
        have hleib := W.leibniz p q (gw x.1) (⟨0, j.1⟩ : (squareZeroExt B J).A)
          (g.map_grading p x.1 x.2) ⟨zero_mem _, j.2⟩
        change W.d (MulOpposite.op (⟨0, j.1⟩ : (squareZeroExt B J).A) • gw x.1) =
          MulOpposite.op (⟨0, j.1⟩ : (squareZeroExt B J).A) • W.d (gw x.1) +
            (p.negOnePow : ℤ) • (MulOpposite.op (⟨B.d 0, J.rightModule.d j.1⟩ : (squareZeroExt B J).A) • gw x.1) at hleib
        rw [hgd, map_zero] at hleib
        exact hleib
    map_right := fun x j b ↦ by
      have hmul : (⟨0, MulOpposite.op b • j⟩ : (squareZeroExt B J).A) =
          (⟨0, j⟩ : (squareZeroExt B J).A) * ⟨b, 0⟩ := by
        apply SquareZeroExtCarrier.ext
        · change (0 : B.A) = 0 * b; simp
        · change MulOpposite.op b • j = SquareZeroExtCarrier.leftAct (0 : B.A) 0 + MulOpposite.op b • j
          rw [SquareZeroExtCarrier.leftAct_zero_left, zero_add]
      change MulOpposite.op (⟨0, MulOpposite.op b • j⟩ : (squareZeroExt B J).A) • gw x =
        MulOpposite.op (⟨b, 0⟩ : (squareZeroExt B J).A) •
          (MulOpposite.op (⟨0, j⟩ : (squareZeroExt B J).A) • gw x)
      rw [hmul, MulOpposite.op_mul, mul_smul]
    balance := fun p q n x j a ↦ by
      have hgb : gw (MulOpposite.op a.1 • x.1) =
          MulOpposite.op (⟨a.1, 0⟩ : (squareZeroExt B J).A) • gw x.1 :=
        g.map_smul x.1 a.1
      have hact : ((show J.rightModule.grading (q + n) from
          (J.leftAction.val.action n a).v q (q + n) (by omega) j) : J.rightModule.M) =
          SquareZeroExtCarrier.leftAct a.1 j.1 :=
        (SquareZeroExtCarrier.leftAct_homogeneous_eq a j).symm
      have hmul : (⟨0, SquareZeroExtCarrier.leftAct a.1 j.1⟩ : (squareZeroExt B J).A) =
          (⟨a.1, 0⟩ : (squareZeroExt B J).A) * ⟨0, j.1⟩ := by
        apply SquareZeroExtCarrier.ext
        · change (0 : B.A) = a.1 * 0; simp
        · change SquareZeroExtCarrier.leftAct a.1 j.1 =
            SquareZeroExtCarrier.leftAct a.1 j.1 + MulOpposite.op (0 : B.A) • (0 : J.rightModule.M)
          simp
      change MulOpposite.op (⟨0, j.1⟩ : (squareZeroExt B J).A) • gw (MulOpposite.op a.1 • x.1) =
        MulOpposite.op (⟨0, _⟩ : (squareZeroExt B J).A) • gw x.1
      rw [hgb, ← mul_smul, ← MulOpposite.op_mul, hact, hmul] }

/-- Induced DG `B`-module morphism `M ⊗_B J ⟶ W_B` sending `x ⊗ j ↦ op (0, j) • g(x)`. -/
noncomputable def sqZeroExtendJ {M : DifferentialGradedModule.{u, u, u} B}
    {W : DifferentialGradedModule.{u, u, u} (squareZeroExt B J)}
    (g : M ⟶ restrictScalars (SquareZeroExt.incl B J) W) :
    tensorObj J M ⟶ restrictScalars (SquareZeroExt.incl B J) W :=
  ((tensorDGFunctor J).universal M (restrictScalars (SquareZeroExt.incl B J) W)
    (sqZeroExtendBalanced B J g)).choose

lemma sqZeroExtendJ_pure {M : DifferentialGradedModule.{u, u, u} B}
    {W : DifferentialGradedModule.{u, u, u} (squareZeroExt B J)}
    (g : M ⟶ restrictScalars (SquareZeroExt.incl B J) W)
    (x : M.M) (j : J.rightModule.M) :
    let _ : Module (MulOpposite (squareZeroExt B J).A) W.M := W.rmodule
    let gx : W.M := g.toFun x
    let y : W.M := (sqZeroExtendJ B J g).toFun ((tensorPure J M).toLinearMap x j)
    y = MulOpposite.op (⟨0, j⟩ : (squareZeroExt B J).A) • gx :=
  ((tensorDGFunctor J).universal M (restrictScalars (SquareZeroExt.incl B J) W)
    (sqZeroExtendBalanced B J g)).choose_spec.1 x j

/-- Backward adjunction map on DG modules: `(M ⟶ W_B) → (squareZeroTensor B J M ⟶ W)`,
sending `(x, y) ↦ g(x) + sqZeroExtendJ(g)(y)`. -/
noncomputable def sqZeroExtend {M : DifferentialGradedModule.{u, u, u} B}
    {W : DifferentialGradedModule.{u, u, u} (squareZeroExt B J)}
    (g : M ⟶ restrictScalars (SquareZeroExt.incl B J) W) :
    squareZeroTensor B J M ⟶ W :=
  letI : Module (MulOpposite (squareZeroExt B J).A) W.M := W.rmodule
  letI : IsScalarTower R (MulOpposite (squareZeroExt B J).A) W.M := W.isScalarTower
  let gw : M.M → W.M := fun x ↦ g.toFun x
  let jw : (tensorObj J M).M → W.M := fun y ↦ (sqZeroExtendJ B J g).toFun y
  { toFun :=
      { toFun := fun z ↦ gw z.fst + jw z.snd
        map_add' := fun z₁ z₂ ↦ by
          change gw (z₁.fst + z₂.fst) + jw (z₁.snd + z₂.snd) =
            (gw z₁.fst + jw z₁.snd) + (gw z₂.fst + jw z₂.snd)
          have h1 : gw (z₁.fst + z₂.fst) = gw z₁.fst + gw z₂.fst := map_add g.toFun z₁.fst z₂.fst
          have h2 : jw (z₁.snd + z₂.snd) = jw z₁.snd + jw z₂.snd :=
            map_add (sqZeroExtendJ B J g).toFun z₁.snd z₂.snd
          rw [h1, h2]; abel
        map_smul' := fun r z ↦ by
          change gw (r • z.fst) + jw (r • z.snd) = r • (gw z.fst + jw z.snd)
          have h1 : gw (r • z.fst) = r • gw z.fst := map_smul g.toFun r z.fst
          have h2 : jw (r • z.snd) = r • jw z.snd := map_smul (sqZeroExtendJ B J g).toFun r z.snd
          rw [h1, h2, smul_add] }
    map_smul := fun z t ↦ by
      let t' : (squareZeroExt B J).A := t
      change gw (MulOpposite.op t'.fst • z.fst) +
          jw ((tensorPure J M).toLinearMap z.fst t'.snd + MulOpposite.op t'.fst • z.snd) =
        MulOpposite.op t' • (gw z.fst + jw z.snd)
      have hgb : gw (MulOpposite.op t'.fst • z.fst) =
          MulOpposite.op (⟨t'.fst, 0⟩ : (squareZeroExt B J).A) • gw z.fst :=
        g.map_smul z.fst t'.fst
      have hJb : jw (MulOpposite.op t'.fst • z.snd) =
          MulOpposite.op (⟨t'.fst, 0⟩ : (squareZeroExt B J).A) • jw z.snd :=
        (sqZeroExtendJ B J g).map_smul z.snd t'.fst
      have hJkill : MulOpposite.op (⟨0, t'.snd⟩ : (squareZeroExt B J).A) • jw z.snd = 0 := by
        let φ₁ : (tensorObj J M).M →ₗ[R] W.M :=
          (DistribSMul.toLinearMap R W.M (MulOpposite.op (⟨0, t'.snd⟩ : (squareZeroExt B J).A))).comp
            (sqZeroExtendJ B J g).toFun
        have h0 : φ₁ = 0 := tensorObj_linearMap_ext J M φ₁ 0 fun x j ↦ by
          change MulOpposite.op (⟨0, t'.snd⟩ : (squareZeroExt B J).A) •
            jw ((tensorPure J M).toLinearMap x j) = 0
          have hpure : jw ((tensorPure J M).toLinearMap x j) =
              MulOpposite.op (⟨0, j⟩ : (squareZeroExt B J).A) • gw x :=
            sqZeroExtendJ_pure B J g x j
          rw [hpure, ← mul_smul, ← MulOpposite.op_mul]
          have hmul : (⟨0, j⟩ : (squareZeroExt B J).A) * ⟨0, t'.snd⟩ = 0 := by
            apply SquareZeroExtCarrier.ext
            · change (0 : B.A) * 0 = 0; simp
            · change SquareZeroExtCarrier.leftAct (0 : B.A) t'.snd +
                MulOpposite.op (0 : B.A) • j = 0
              rw [SquareZeroExtCarrier.leftAct_zero_left, MulOpposite.op_zero, zero_smul, add_zero]
          rw [hmul, MulOpposite.op_zero, zero_smul]
        exact LinearMap.congr_fun h0 z.snd
      have htdecomp : t' = (⟨t'.fst, 0⟩ : (squareZeroExt B J).A) + ⟨0, t'.snd⟩ := by
        apply SquareZeroExtCarrier.ext <;> simp
      have hjadd : jw ((tensorPure J M).toLinearMap z.fst t'.snd + MulOpposite.op t'.fst • z.snd) =
          jw ((tensorPure J M).toLinearMap z.fst t'.snd) + jw (MulOpposite.op t'.fst • z.snd) :=
        map_add (sqZeroExtendJ B J g).toFun _ _
      have hpure2 : jw ((tensorPure J M).toLinearMap z.fst t'.snd) =
          MulOpposite.op (⟨0, t'.snd⟩ : (squareZeroExt B J).A) • gw z.fst :=
        sqZeroExtendJ_pure B J g z.fst t'.snd
      rw [hjadd, hpure2, hgb, hJb]
      conv_rhs => rw [htdecomp, MulOpposite.op_add, add_smul, smul_add, smul_add, hJkill, add_zero]
      abel
    map_grading := fun n z hz ↦
      add_mem (g.map_grading n z.fst hz.1) ((sqZeroExtendJ B J g).map_grading n z.snd hz.2)
    map_d := LinearMap.ext fun z ↦ by
      have hg1 : gw (M.d z.fst) = W.d (gw z.fst) := LinearMap.congr_fun g.map_d z.fst
      have hg2 : jw ((tensorObj J M).d z.snd) = W.d (jw z.snd) :=
        LinearMap.congr_fun (sqZeroExtendJ B J g).map_d z.snd
      change gw (M.d z.fst) + jw ((tensorObj J M).d z.snd) = W.d (gw z.fst + jw z.snd)
      rw [map_add, hg1, hg2] }

lemma sqZeroRestrict_sqZeroExtend {M : DifferentialGradedModule.{u, u, u} B}
    {W : DifferentialGradedModule.{u, u, u} (squareZeroExt B J)}
    (g : M ⟶ restrictScalars (SquareZeroExt.incl B J) W) :
    sqZeroRestrict B J (sqZeroExtend B J g) = g := by
  apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
  let gw : M.M → W.M := fun u ↦ g.toFun u
  let jw : (tensorObj J M).M → W.M := fun y ↦ (sqZeroExtendJ B J g).toFun y
  change gw x + jw 0 = gw x
  have hj0 : jw 0 = 0 := map_zero (sqZeroExtendJ B J g).toFun
  rw [hj0, add_zero]

lemma sqZeroExtend_sqZeroRestrict {M : DifferentialGradedModule.{u, u, u} B}
    {W : DifferentialGradedModule.{u, u, u} (squareZeroExt B J)}
    (f : squareZeroTensor B J M ⟶ W) :
    sqZeroExtend B J (sqZeroRestrict B J f) = f := by
  let _ : Module (MulOpposite (squareZeroExt B J).A) W.M := W.rmodule
  let jw : (tensorObj J M).M → W.M := fun y ↦ (sqZeroExtendJ B J (sqZeroRestrict B J f)).toFun y
  apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro z
  change f.toFun ⟨z.fst, 0⟩ + jw z.snd = f.toFun z
  have h2 : jw z.snd = f.toFun ⟨0, z.snd⟩ := by
    let φ₁ : (tensorObj J M).M →ₗ[R] W.M := (sqZeroExtendJ B J (sqZeroRestrict B J f)).toFun
    let φ₂ : (tensorObj J M).M →ₗ[R] W.M := f.toFun.comp (SquareZeroTensor.idealIncl B J M).toFun
    have heq : φ₁ = φ₂ := tensorObj_linearMap_ext J M φ₁ φ₂ fun x j ↦ by
      change jw ((tensorPure J M).toLinearMap x j) = f.toFun ⟨0, (tensorPure J M).toLinearMap x j⟩
      have hpure : jw ((tensorPure J M).toLinearMap x j) =
          MulOpposite.op (⟨0, j⟩ : (squareZeroExt B J).A) • f.toFun ⟨x, 0⟩ :=
        sqZeroExtendJ_pure B J (sqZeroRestrict B J f) x j
      rw [hpure]
      have hsm := f.map_smul ⟨x, 0⟩ (⟨0, j⟩ : (squareZeroExt B J).A)
      have hpair : MulOpposite.op (⟨0, j⟩ : (squareZeroExt B J).A) •
          (⟨x, 0⟩ : (squareZeroTensor B J M).M) = ⟨0, (tensorPure J M).toLinearMap x j⟩ := by
        change (⟨MulOpposite.op (0 : B.A) • x, (tensorPure J M).toLinearMap x j +
          MulOpposite.op (0 : B.A) • (0 : (tensorObj J M).M)⟩ : SquareZeroTensorCarrier B J M) = _
        ext <;> simp
      rw [hpair] at hsm
      exact hsm.symm
    exact LinearMap.congr_fun heq z.snd
  rw [h2, ← map_add]
  congr 1
  ext <;> simp

/-- `fromTensor ≫ sqZeroExtend g` equals the StacksFrontier tensor–Hom adjunction inverse
applied to `g` (transported along `homModuleRegularIso`). -/
lemma fromTensor_comp_sqZeroExtend {M : DifferentialGradedModule.{u, u, u} B}
    {W : DifferentialGradedModule.{u, u, u} (squareZeroExt B J)}
    (g : M ⟶ restrictScalars (SquareZeroExt.incl B J) W) :
    SquareZeroTensor.fromTensor B J M ≫ sqZeroExtend B J g =
      ((tensorInclAdj B J).homEquiv M W).symm g := by
  let _ : Module (MulOpposite (squareZeroExt B J).A) W.M := W.rmodule
  let gw : M.M → W.M := fun u ↦ g.toFun u
  let jw : (tensorObj J M).M → W.M := fun y ↦ (sqZeroExtendJ B J g).toFun y
  apply tensorObj_hom_ext
  intro x t
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero =>
    rw [map_zero, LinearMap.zero_apply, map_zero, map_zero]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, hx₁, hx₂]
  | @homogeneous p x =>
    let t' : (squareZeroExt B J).A := t
    have hlhs : (SquareZeroTensor.fromTensor B J M ≫ sqZeroExtend B J g).toFun
        ((tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap x.1 t) =
        MulOpposite.op t' • gw x.1 := by
      change (sqZeroExtend B J g).toFun ((SquareZeroTensor.fromTensor B J M).toFun
        ((tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap x.1 t)) = _
      have hfp := SquareZeroTensor.fromTensor_pure B J M x.1 t'
      change (SquareZeroTensor.fromTensor B J M).toFun
        ((tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap x.1 t) =
        ⟨MulOpposite.op t'.fst • x.1, (tensorPure J M).toLinearMap x.1 t'.snd⟩ at hfp
      rw [hfp]
      change gw (MulOpposite.op t'.fst • x.1) + jw ((tensorPure J M).toLinearMap x.1 t'.snd) = _
      have hgb : gw (MulOpposite.op t'.fst • x.1) =
          MulOpposite.op (⟨t'.fst, 0⟩ : (squareZeroExt B J).A) • gw x.1 :=
        g.map_smul x.1 t'.fst
      have hpure : jw ((tensorPure J M).toLinearMap x.1 t'.snd) =
          MulOpposite.op (⟨0, t'.snd⟩ : (squareZeroExt B J).A) • gw x.1 :=
        sqZeroExtendJ_pure B J g x.1 t'.snd
      rw [hgb, hpure]
      have htdecomp : t' = (⟨t'.fst, 0⟩ : (squareZeroExt B J).A) + ⟨0, t'.snd⟩ := by
        apply SquareZeroExtCarrier.ext <;> simp
      conv_rhs => rw [htdecomp, MulOpposite.op_add, add_smul]
    have hrhs : (((tensorInclAdj B J).homEquiv M W).symm g).toFun
        ((tensorPure (DifferentialGraded.Bimodule.regular (SquareZeroExt.incl B J)) M).toLinearMap x.1 t) =
        MulOpposite.op t' • gw x.1 := by
      let φ := SquareZeroExt.incl B J
      let g' : M ⟶ (restrictScalarsFunctor φ).obj W := g
      let ψ : M ⟶ (homModuleFunctor B (squareZeroExt B J)
          (DifferentialGraded.Bimodule.regular φ).rightModule
          (DifferentialGraded.Bimodule.regular φ).leftAction).obj W :=
        g' ≫ (homModuleFunctorRegularIso φ).inv.app W
      have hsymm : ((tensorInclAdj B J).homEquiv M W).symm g' =
          (tensorHomEquiv (DifferentialGraded.Bimodule.regular φ) M W).symm ψ := by
        rw [Adjunction.homEquiv_symm_apply, tensorHomEquiv, Adjunction.homEquiv_symm_apply]
        change (tensorCompFunctor (DifferentialGraded.Bimodule.regular φ)).map g' ≫
            (tensorCompFunctor (DifferentialGraded.Bimodule.regular φ)).map
              ((homModuleFunctorRegularIso φ).inv.app W) ≫
            (tensorCompFunctor_adj_homModuleFunctor (DifferentialGraded.Bimodule.regular φ)).counit.app W =
          (tensorCompFunctor (DifferentialGraded.Bimodule.regular φ)).map
              (g' ≫ (homModuleFunctorRegularIso φ).inv.app W) ≫
            (tensorCompFunctor_adj_homModuleFunctor (DifferentialGraded.Bimodule.regular φ)).counit.app W
        rw [CategoryTheory.Functor.map_comp]
        exact (Category.assoc _ _ _).symm
      have hval_pure : ((tensorHomEquiv (DifferentialGraded.Bimodule.regular φ) M W).symm ψ).toFun
          ((tensorPure (DifferentialGraded.Bimodule.regular φ) M).toLinearMap x.1 t) =
          ((homPresentation (DifferentialGraded.Bimodule.regular φ) W).homogeneousEquiv p
            ⟨ψ.toFun x.1, ψ.map_grading p x.1 x.2⟩).val t :=
        tensorHomEquiv_symm_pure (DifferentialGraded.Bimodule.regular φ) M ψ p x t
      have hstep1 : (((tensorInclAdj B J).homEquiv M W).symm g).toFun
          ((tensorPure (DifferentialGraded.Bimodule.regular φ) M).toLinearMap x.1 t) =
          ((regularHomPresentation φ W).homogeneousEquiv p
            ⟨ψ.toFun x.1, ψ.map_grading p x.1 x.2⟩).val t :=
        (congrArg (fun f : tensorObj (DifferentialGraded.Bimodule.regular φ) M ⟶ W ↦
          f.toFun ((tensorPure (DifferentialGraded.Bimodule.regular φ) M).toLinearMap x.1 t))
          hsymm).trans hval_pure
      rw [hstep1]
      have hev := homModuleRegularIso_hom_apply φ W p ⟨ψ.toFun x.1, ψ.map_grading p x.1 x.2⟩
      have hval : (homModuleRegularIso φ W).hom.toFun (ψ.toFun x.1) = g.toFun x.1 := by
        have h1 : ψ ≫ (homModuleFunctorRegularIso φ).hom.app W = g' := by
          change (g' ≫ (homModuleFunctorRegularIso φ).inv.app W) ≫
            (homModuleFunctorRegularIso φ).hom.app W = g'
          rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
        exact congrArg (fun u : M ⟶ (restrictScalarsFunctor φ).obj W ↦ u.toFun x.1) h1
      have h1 : ((regularHomPresentation φ W).homogeneousEquiv p
          ⟨ψ.toFun x.1, ψ.map_grading p x.1 x.2⟩).val 1 = gw x.1 := hev.trans hval
      have hsm := ((regularHomPresentation φ W).homogeneousEquiv p
        ⟨ψ.toFun x.1, ψ.map_grading p x.1 x.2⟩).property.2 t' 1
      have h1t : (MulOpposite.op t' • (1 : (regularModule (squareZeroExt B J)).M)) = t' := by
        change (1 : SquareZeroExtCarrier B J) * t' = t'; exact one_mul t'
      rw [h1t] at hsm
      exact hsm.trans (congrArg (MulOpposite.op t' • ·) h1)
    exact hlhs.trans hrhs.symm

/-- If `M` is left-orthogonal to acyclics in `K(B)`, then `squareZeroTensor B J M` is
left-orthogonal to acyclics in `K(B ⋉ J)`. -/
lemma squareZeroTensor_leftOrthogonal (M : DifferentialGradedModule.{u, u, u} B)
    (hM : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj M)) :
    (acyclic' (squareZeroExt B J)).leftOrthogonal
      ((toHomotopyCategory (squareZeroExt B J)).obj (squareZeroTensor B J M)) := by
  intro Y f hY
  let φ := SquareZeroExt.incl B J
  let e : (tensorHomotopyFunctor (DifferentialGraded.Bimodule.regular φ)).obj
      ((toHomotopyCategory B).obj M) ≅
      (toHomotopyCategory (squareZeroExt B J)).obj (squareZeroTensor B J M) :=
    ((tensorCompFunctor_quotient (DifferentialGraded.Bimodule.regular φ)).app M).symm ≪≫
      (toHomotopyCategory (squareZeroExt B J)).mapIso (SquareZeroTensor.isoTensor B J M)
  have hY_B : acyclic' B ((restrictScalarsHomotopyFunctor φ).obj Y) := by
    obtain ⟨W, rfl⟩ : ∃ W : DifferentialGradedModule.{u, u, u} (squareZeroExt B J),
        (toHomotopyCategory (squareZeroExt B J)).obj W = Y := ⟨Y.as, rfl⟩
    exact hY
  have h0 : (tensorInclHomotopyAdj B J).homEquiv ((toHomotopyCategory B).obj M) Y (e.hom ≫ f) = 0 :=
    hM _ hY_B
  have h1 : e.hom ≫ f = 0 := by
    apply ((tensorInclHomotopyAdj B J).homEquiv ((toHomotopyCategory B).obj M) Y).injective
    rw [h0]
    exact ((tensorInclHomotopyAdj B J).homEquiv _ _).symm.injective (by simp)
  rw [← Category.id_comp f, ← e.inv_hom_id, Category.assoc, h1, comp_zero]

/-- On homotopy classes, `sqZeroRestrict` induces an isomorphism
`Hom_{K(T)}(squareZeroTensor B J M, W) ≃ Hom_{K(B)}(M, W_B)` whose inverse is induced by
`sqZeroExtend`. -/
lemma toHomotopy_sqZeroRestrict_eq_iff {M : DifferentialGradedModule.{u, u, u} B}
    {W : DifferentialGradedModule.{u, u, u} (squareZeroExt B J)}
    (f₁ f₂ : squareZeroTensor B J M ⟶ W) :
    (toHomotopyCategory (squareZeroExt B J)).map f₁ =
      (toHomotopyCategory (squareZeroExt B J)).map f₂ ↔
    (toHomotopyCategory B).map (sqZeroRestrict B J f₁) =
      (toHomotopyCategory B).map (sqZeroRestrict B J f₂) := by
  let φ := SquareZeroExt.incl B J
  let adj := tensorInclAdj B J
  have hcompat : ∀ g₁ g₂ : M ⟶ restrictScalars φ W,
      (toHomotopyCategory (squareZeroExt B J)).map (SquareZeroTensor.fromTensor B J M ≫ sqZeroExtend B J g₁) =
        (toHomotopyCategory (squareZeroExt B J)).map (SquareZeroTensor.fromTensor B J M ≫ sqZeroExtend B J g₂) ↔
      (toHomotopyCategory B).map g₁ = (toHomotopyCategory B).map g₂ := by
    intro g₁ g₂
    rw [fromTensor_comp_sqZeroExtend, fromTensor_comp_sqZeroExtend]
    let eT := tensorCompFunctor_quotient (DifferentialGraded.Bimodule.regular φ)
    let eR := restrictScalarsHomotopyFunctorIso φ
    have hL : ∀ (X Y : DifferentialGradedModule.{u, u, u} B) (u₁ u₂ : X ⟶ Y),
        homotopyRel B u₁ u₂ →
        (tensorCompFunctor (DifferentialGraded.Bimodule.regular φ) ⋙
          toHomotopyCategory (squareZeroExt B J)).map u₁ =
        (tensorCompFunctor (DifferentialGraded.Bimodule.regular φ) ⋙
          toHomotopyCategory (squareZeroExt B J)).map u₂ := by
      intro X Y u₁ u₂ h
      rw [← NatIso.naturality_2 eT u₁, ← NatIso.naturality_2 eT u₂, Functor.comp_map,
        Functor.comp_map, CategoryTheory.Quotient.sound (homotopyRel B) h]
    have hR : ∀ (X Y : DifferentialGradedModule.{u, u, u} (squareZeroExt B J)) (u₁ u₂ : X ⟶ Y),
        homotopyRel (squareZeroExt B J) u₁ u₂ →
        (restrictScalarsFunctor φ ⋙ toHomotopyCategory B).map u₁ =
        (restrictScalarsFunctor φ ⋙ toHomotopyCategory B).map u₂ := by
      intro X Y u₁ u₂ h
      rw [← NatIso.naturality_2 eR.symm u₁, ← NatIso.naturality_2 eR.symm u₂, Functor.comp_map,
        Functor.comp_map, CategoryTheory.Quotient.sound (homotopyRel (squareZeroExt B J)) h]
    let adjK := CategoryTheory.Quotient.adjunctionLift (homotopyRel B)
      (homotopyRel (squareZeroExt B J)) adj hL hR
    have heq : ∀ g : M ⟶ (restrictScalarsFunctor φ).obj W,
        (adjK.homEquiv ((toHomotopyCategory B).obj M)
          ((toHomotopyCategory (squareZeroExt B J)).obj W)).symm
          ((toHomotopyCategory B).map g) =
        (toHomotopyCategory (squareZeroExt B J)).map ((adj.homEquiv M W).symm g) := by
      intro g
      rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply]
      change (toHomotopyCategory (squareZeroExt B J)).map
          ((tensorCompFunctor (DifferentialGraded.Bimodule.regular φ)).map g) ≫
        (toHomotopyCategory (squareZeroExt B J)).map (adj.counit.app W) = _
      rw [← CategoryTheory.Functor.map_comp]
    let g₁' : M ⟶ (restrictScalarsFunctor φ).obj W := g₁
    let g₂' : M ⟶ (restrictScalarsFunctor φ).obj W := g₂
    change (toHomotopyCategory (squareZeroExt B J)).map ((adj.homEquiv M W).symm g₁') =
        (toHomotopyCategory (squareZeroExt B J)).map ((adj.homEquiv M W).symm g₂') ↔
      (toHomotopyCategory B).map g₁' = (toHomotopyCategory B).map g₂'
    constructor
    · intro h
      have h' : (adjK.homEquiv ((toHomotopyCategory B).obj M)
          ((toHomotopyCategory (squareZeroExt B J)).obj W)).symm ((toHomotopyCategory B).map g₁') =
        (adjK.homEquiv ((toHomotopyCategory B).obj M)
          ((toHomotopyCategory (squareZeroExt B J)).obj W)).symm ((toHomotopyCategory B).map g₂') := by
        rw [heq g₁', heq g₂', h]
      exact (adjK.homEquiv _ _).symm.injective h'
    · intro h
      rw [← heq g₁', ← heq g₂', h]
  have h1 := hcompat (sqZeroRestrict B J f₁) (sqZeroRestrict B J f₂)
  rw [sqZeroExtend_sqZeroRestrict, sqZeroExtend_sqZeroRestrict] at h1
  rw [← h1]
  have hiso : IsIso ((toHomotopyCategory (squareZeroExt B J)).map (SquareZeroTensor.fromTensor B J M)) := by
    have : IsIso (SquareZeroTensor.fromTensor B J M) :=
      inferInstanceAs (IsIso (SquareZeroTensor.isoTensor B J M).hom)
    infer_instance
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact ⟨fun h ↦ by rw [h], fun h ↦ (cancel_epi _).mp h⟩

/-- Concrete adjunction equivalence on `D(T)` for a cofibrant `M`:
`Hom_{D(T)}(squareZeroTensor B J M, W) ≃+ Hom_{D(B)}(M, W_B)`. -/
noncomputable def sqZeroDerivedHomEquiv (M : DifferentialGradedModule.{u, u, u} B)
    (hM : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj M))
    (W : DifferentialGradedModule.{u, u, u} (squareZeroExt B J)) :
    ((toDerivedCategory' (squareZeroExt B J)).obj (squareZeroTensor B J M) ⟶
      (toDerivedCategory' (squareZeroExt B J)).obj W) ≃+
    ((toDerivedCategory' B).obj M ⟶
      (toDerivedCategory' B).obj (restrictScalars (SquareZeroExt.incl B J) W)) := by
  let eT_Q : ((toHomotopyCategory (squareZeroExt B J)).obj (squareZeroTensor B J M) ⟶
      (toHomotopyCategory (squareZeroExt B J)).obj W) ≃
      ((toDerivedCategory' (squareZeroExt B J)).obj (squareZeroTensor B J M) ⟶
      (toDerivedCategory' (squareZeroExt B J)).obj W) :=
    Equiv.ofBijective _ (bijective_q_map_of_leftOrthogonal (squareZeroTensor_leftOrthogonal B J M hM) _)
  let eB_Q : ((toHomotopyCategory B).obj M ⟶
      (toHomotopyCategory B).obj (restrictScalars (SquareZeroExt.incl B J) W)) ≃
      ((toDerivedCategory' B).obj M ⟶
      (toDerivedCategory' B).obj (restrictScalars (SquareZeroExt.incl B J) W)) :=
    Equiv.ofBijective _ (bijective_q_map_of_leftOrthogonal hM _)
  let toK : ((toHomotopyCategory (squareZeroExt B J)).obj (squareZeroTensor B J M) ⟶
      (toHomotopyCategory (squareZeroExt B J)).obj W) →
      ((toHomotopyCategory B).obj M ⟶
      (toHomotopyCategory B).obj (restrictScalars (SquareZeroExt.incl B J) W)) :=
    Quot.lift (fun f ↦ (toHomotopyCategory B).map (sqZeroRestrict B J f)) fun f₁ f₂ h ↦
      (toHomotopy_sqZeroRestrict_eq_iff B J f₁ f₂).mp (Quot.sound h)
  let invK : ((toHomotopyCategory B).obj M ⟶
      (toHomotopyCategory B).obj (restrictScalars (SquareZeroExt.incl B J) W)) →
      ((toHomotopyCategory (squareZeroExt B J)).obj (squareZeroTensor B J M) ⟶
      (toHomotopyCategory (squareZeroExt B J)).obj W) :=
    Quot.lift (fun g ↦ (toHomotopyCategory (squareZeroExt B J)).map (sqZeroExtend B J g)) fun g₁ g₂ h ↦ by
      rw [toHomotopy_sqZeroRestrict_eq_iff, sqZeroRestrict_sqZeroExtend, sqZeroRestrict_sqZeroExtend]
      exact Quot.sound h
  have hleft : Function.LeftInverse invK toK := fun u ↦ by
    obtain ⟨f, rfl⟩ := exists_hom_of_homotopy u
    change (toHomotopyCategory (squareZeroExt B J)).map (sqZeroExtend B J (sqZeroRestrict B J f)) = _
    rw [sqZeroExtend_sqZeroRestrict]
  have hright : Function.RightInverse invK toK := fun v ↦ by
    obtain ⟨g, rfl⟩ := exists_hom_of_homotopy v
    change (toHomotopyCategory B).map (sqZeroRestrict B J (sqZeroExtend B J g)) = _
    rw [sqZeroRestrict_sqZeroExtend]
  let eK : ((toHomotopyCategory (squareZeroExt B J)).obj (squareZeroTensor B J M) ⟶
      (toHomotopyCategory (squareZeroExt B J)).obj W) ≃
      ((toHomotopyCategory B).obj M ⟶
      (toHomotopyCategory B).obj (restrictScalars (SquareZeroExt.incl B J) W)) :=
    ⟨toK, invK, hleft, hright⟩
  let e : ((toDerivedCategory' (squareZeroExt B J)).obj (squareZeroTensor B J M) ⟶
      (toDerivedCategory' (squareZeroExt B J)).obj W) ≃
      ((toDerivedCategory' B).obj M ⟶
      (toDerivedCategory' B).obj (restrictScalars (SquareZeroExt.incl B J) W)) :=
    eT_Q.symm.trans (eK.trans eB_Q)
  refine AddEquiv.mk e fun u₁ u₂ ↦ ?_
  obtain ⟨k₁, hk₁⟩ := eT_Q.surjective u₁
  obtain ⟨k₂, hk₂⟩ := eT_Q.surjective u₂
  obtain ⟨f₁, rfl⟩ := exists_hom_of_homotopy k₁
  obtain ⟨f₂, rfl⟩ := exists_hom_of_homotopy k₂
  subst hk₁; subst hk₂
  have hsum : eT_Q ((toHomotopyCategory (squareZeroExt B J)).map f₁) +
      eT_Q ((toHomotopyCategory (squareZeroExt B J)).map f₂) =
      eT_Q ((toHomotopyCategory (squareZeroExt B J)).map (f₁ + f₂)) := by
    change (quasiIsomorphisms' (squareZeroExt B J)).Q.map ((toHomotopyCategory (squareZeroExt B J)).map f₁) +
        (quasiIsomorphisms' (squareZeroExt B J)).Q.map ((toHomotopyCategory (squareZeroExt B J)).map f₂) =
      (quasiIsomorphisms' (squareZeroExt B J)).Q.map ((toHomotopyCategory (squareZeroExt B J)).map (f₁ + f₂))
    rw [Functor.map_add, Functor.map_add]
  change e (eT_Q ((toHomotopyCategory (squareZeroExt B J)).map f₁) +
      eT_Q ((toHomotopyCategory (squareZeroExt B J)).map f₂)) =
    e (eT_Q ((toHomotopyCategory (squareZeroExt B J)).map f₁)) +
    e (eT_Q ((toHomotopyCategory (squareZeroExt B J)).map f₂))
  rw [hsum]
  simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
  change (quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map (sqZeroRestrict B J (f₁ + f₂))) =
    (quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map (sqZeroRestrict B J f₁)) +
    (quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map (sqZeroRestrict B J f₂))
  have hr : sqZeroRestrict B J (f₁ + f₂) = sqZeroRestrict B J f₁ + sqZeroRestrict B J f₂ := by
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x; rfl
  rw [hr, CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_add]

lemma sqZeroDerivedHomEquiv_apply_map (M : DifferentialGradedModule.{u, u, u} B)
    (hM : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj M))
    {W : DifferentialGradedModule.{u, u, u} (squareZeroExt B J)}
    (f : squareZeroTensor B J M ⟶ W) :
    sqZeroDerivedHomEquiv B J M hM W ((toDerivedCategory' (squareZeroExt B J)).map f) =
      (toDerivedCategory' B).map (sqZeroRestrict B J f) := by
  dsimp only [sqZeroDerivedHomEquiv, AddEquiv.coe_mk, Equiv.trans_apply]
  have h : (Equiv.ofBijective _ (bijective_q_map_of_leftOrthogonal
      (squareZeroTensor_leftOrthogonal B J M hM) ((toHomotopyCategory (squareZeroExt B J)).obj W))).symm
      ((quasiIsomorphisms' (squareZeroExt B J)).Q.map ((toHomotopyCategory (squareZeroExt B J)).map f)) =
      (toHomotopyCategory (squareZeroExt B J)).map f :=
    Equiv.symm_apply_apply _ _
  exact congrArg (fun u ↦ (quasiIsomorphisms' B).Q.map
    (Quot.lift (fun g ↦ (toHomotopyCategory B).map (sqZeroRestrict B J g)) _ u)) h

lemma sqZeroDerivedHomEquiv_symm_apply_map (M : DifferentialGradedModule.{u, u, u} B)
    (hM : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj M))
    {W : DifferentialGradedModule.{u, u, u} (squareZeroExt B J)}
    (g : M ⟶ restrictScalars (SquareZeroExt.incl B J) W) :
    (sqZeroDerivedHomEquiv B J M hM W).symm ((toDerivedCategory' B).map g) =
      (toDerivedCategory' (squareZeroExt B J)).map (sqZeroExtend B J g) := by
  apply (sqZeroDerivedHomEquiv B J M hM W).injective
  rw [AddEquiv.apply_symm_apply, sqZeroDerivedHomEquiv_apply_map, sqZeroRestrict_sqZeroExtend]

/-- Restriction of `(regularModule (squareZeroExt B J)).shift k` to `B` splits into
`(regularModule B).shift k` and `J.rightModule.shift k`. -/
noncomputable def restrictRegShiftProjB (k : ℤ) :
    restrictScalars (SquareZeroExt.incl B J) (shift (regularModule (squareZeroExt B J)) k) ⟶
      shift (regularModule B) k where
  toFun :=
    { toFun := fun t ↦ t.fst
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_smul _ _ := rfl
  map_grading _ _ ht := ht.1
  map_d := LinearMap.ext fun t ↦ rfl

noncomputable def restrictRegShiftProjJ (k : ℤ) :
    restrictScalars (SquareZeroExt.incl B J) (shift (regularModule (squareZeroExt B J)) k) ⟶
      shift J.rightModule k where
  toFun :=
    { toFun := fun t ↦ t.snd
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_smul t b := by
    change SquareZeroExtCarrier.leftAct t.fst (0 : J.rightModule.M) +
      MulOpposite.op b • t.snd = MulOpposite.op b • t.snd
    rw [SquareZeroExtCarrier.leftAct_zero_right, zero_add]
  map_grading _ _ ht := ht.2
  map_d := LinearMap.ext fun t ↦ rfl

noncomputable def restrictRegShiftInclB (k : ℤ) :
    shift (regularModule B) k ⟶
      restrictScalars (SquareZeroExt.incl B J) (shift (regularModule (squareZeroExt B J)) k) where
  toFun :=
    { toFun := fun b ↦ ⟨b, 0⟩
      map_add' := fun _ _ ↦ SquareZeroExtCarrier.ext rfl (add_zero (0 : J.rightModule.M)).symm
      map_smul' := fun r _ ↦ SquareZeroExtCarrier.ext rfl (smul_zero r).symm }
  map_smul b₁ b₂ := by
    apply SquareZeroExtCarrier.ext
    · rfl
    · change (0 : J.rightModule.M) = SquareZeroExtCarrier.leftAct b₁ 0 +
        MulOpposite.op b₂ • (0 : J.rightModule.M)
      rw [SquareZeroExtCarrier.leftAct_zero_right, smul_zero, add_zero]
  map_grading _ _ hb := ⟨hb, zero_mem _⟩
  map_d := LinearMap.ext fun b ↦ by
    change (⟨k.negOnePow • B.d b, 0⟩ : SquareZeroExtCarrier B J) =
      k.negOnePow • (⟨B.d b, J.rightModule.d 0⟩ : SquareZeroExtCarrier B J)
    rw [map_zero]
    apply SquareZeroExtCarrier.ext
    · rfl
    · change (0 : J.rightModule.M) = k.negOnePow • (0 : J.rightModule.M)
      rw [smul_zero]

noncomputable def restrictRegShiftInclJ (k : ℤ) :
    shift J.rightModule k ⟶
      restrictScalars (SquareZeroExt.incl B J) (shift (regularModule (squareZeroExt B J)) k) where
  toFun :=
    { toFun := fun j ↦ ⟨0, j⟩
      map_add' := fun _ _ ↦ SquareZeroExtCarrier.ext (add_zero (0 : B.A)).symm rfl
      map_smul' := fun r _ ↦ SquareZeroExtCarrier.ext (smul_zero r).symm rfl }
  map_smul j b := by
    let j' : J.rightModule.M := j
    apply SquareZeroExtCarrier.ext
    · change (0 : B.A) = 0 * b; simp
    · change MulOpposite.op b • j' = SquareZeroExtCarrier.leftAct (0 : B.A) 0 +
        MulOpposite.op b • j'
      rw [SquareZeroExtCarrier.leftAct_zero_left, zero_add]
  map_grading _ _ hj := ⟨zero_mem _, hj⟩
  map_d := LinearMap.ext fun j ↦ by
    change (⟨0, k.negOnePow • J.rightModule.d j⟩ : SquareZeroExtCarrier B J) =
      k.negOnePow • (⟨B.d 0, J.rightModule.d j⟩ : SquareZeroExtCarrier B J)
    rw [map_zero]
    apply SquareZeroExtCarrier.ext
    · change (0 : B.A) = k.negOnePow • (0 : B.A)
      rw [smul_zero]
    · rfl

/-- Direct-sum decomposition `Hom_{D(B)}(M, (T[k])_B) ≃+ Hom_{D(B)}(M, B[k]) × Hom_{D(B)}(M, J[k])`. -/
noncomputable def homRestrictRegShiftEquiv (X : derivedCategory' B) (k : ℤ) :
    (X ⟶ (toDerivedCategory' B).obj
      (restrictScalars (SquareZeroExt.incl B J) (shift (regularModule (squareZeroExt B J)) k))) ≃+
    (X ⟶ (toDerivedCategory' B).obj (shift (regularModule B) k)) ×
    (X ⟶ (toDerivedCategory' B).obj (shift J.rightModule k)) where
  toFun u :=
    (u ≫ (toDerivedCategory' B).map (restrictRegShiftProjB B J k),
     u ≫ (toDerivedCategory' B).map (restrictRegShiftProjJ B J k))
  invFun p :=
    p.1 ≫ (toDerivedCategory' B).map (restrictRegShiftInclB B J k) +
    p.2 ≫ (toDerivedCategory' B).map (restrictRegShiftInclJ B J k)
  left_inv u := by
    dsimp only
    have hsum : restrictRegShiftProjB B J k ≫ restrictRegShiftInclB B J k +
        restrictRegShiftProjJ B J k ≫ restrictRegShiftInclJ B J k = 𝟙 _ := by
      apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro t
      change (⟨t.fst, 0⟩ : SquareZeroExtCarrier B J) + ⟨0, t.snd⟩ = t
      apply SquareZeroExtCarrier.ext <;> simp
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_add, hsum,
      CategoryTheory.Functor.map_id, Category.comp_id]
  right_inv p := by
    dsimp only
    have hBB : restrictRegShiftInclB B J k ≫ restrictRegShiftProjB B J k = 𝟙 _ := by
      apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro b; rfl
    have hBJ : restrictRegShiftInclB B J k ≫ restrictRegShiftProjJ B J k = 0 := by
      apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro b; rfl
    have hJB : restrictRegShiftInclJ B J k ≫ restrictRegShiftProjB B J k = 0 := by
      apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro j; rfl
    have hJJ : restrictRegShiftInclJ B J k ≫ restrictRegShiftProjJ B J k = 𝟙 _ := by
      apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro j; rfl
    ext
    · simp only [Preadditive.add_comp, Category.assoc, ← CategoryTheory.Functor.map_comp, hBB, hJB,
        CategoryTheory.Functor.map_zero, comp_zero, add_zero]
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    · simp only [Preadditive.add_comp, Category.assoc, ← CategoryTheory.Functor.map_comp, hBJ, hJJ,
        CategoryTheory.Functor.map_zero, comp_zero, zero_add]
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
  map_add' u₁ u₂ := by
    ext <;> simp [Preadditive.add_comp]

/-- The key **Identity 2** on DG modules: given `(g, h) : M ⟶ B[k] ⊕ J[k]`, pulling back
`sqZeroExtend (g, h) : squareZeroTensor B J M ⟶ T[k]` along `idealIncl : inflate (M ⊗_B J) ⟶ squareZeroTensor B J M`
equals `inflate ((g ⊗_B J) ≫ tensorShiftRegularIso J k) ≫ (idealIncl_T)[k]`. -/
lemma idealIncl_comp_sqZeroExtend_regShift {M : DifferentialGradedModule.{u, u, u} B} {k : ℤ}
    (g : M ⟶ shift (regularModule B) k) (h : M ⟶ shift J.rightModule k) :
    SquareZeroTensor.idealIncl B J M ≫
        sqZeroExtend B J (g ≫ restrictRegShiftInclB B J k + h ≫ restrictRegShiftInclJ B J k) =
      (SquareZeroExt.inflateFunctor B J).map
          ((tensorCompFunctor J).map g ≫ (tensorShiftRegularIso J k).hom) ≫
        ((DifferentialGradedModule.shiftFunctor (squareZeroExt B J) k).map
          (SquareZeroExt.idealIncl B J)) := by
  let _ : Module (MulOpposite (squareZeroExt B J).A) (shift (regularModule (squareZeroExt B J)) k).M :=
    (shift (regularModule (squareZeroExt B J)) k).rmodule
  apply DifferentialGradedModule.Hom.ext
  let f₁ : (tensorObj J M).M →ₗ[R] (squareZeroExt B J).A :=
    (SquareZeroTensor.idealIncl B J M ≫
      sqZeroExtend B J (g ≫ restrictRegShiftInclB B J k + h ≫ restrictRegShiftInclJ B J k)).toFun
  let f₂ : (tensorObj J M).M →ₗ[R] (squareZeroExt B J).A :=
    ((SquareZeroExt.inflateFunctor B J).map
        ((tensorCompFunctor J).map g ≫ (tensorShiftRegularIso J k).hom) ≫
      ((DifferentialGradedModule.shiftFunctor (squareZeroExt B J) k).map
        (SquareZeroExt.idealIncl B J))).toFun
  exact tensorObj_linearMap_ext J M f₁ f₂ fun x j ↦ by
    change ((g ≫ restrictRegShiftInclB B J k + h ≫ restrictRegShiftInclJ B J k).toFun 0 : (squareZeroExt B J).A) +
        ((sqZeroExtendJ B J (g ≫ restrictRegShiftInclB B J k + h ≫ restrictRegShiftInclJ B J k)).toFun
          ((tensorPure J M).toLinearMap x j) : (squareZeroExt B J).A) =
      ⟨0, (tensorShiftRegularIso J k).hom.toFun
        (((tensorCompFunctor J).map g).toFun ((tensorPure J M).toLinearMap x j))⟩
    rw [map_zero, zero_add, sqZeroExtendJ_pure]
    have hmap : ((tensorCompFunctor J).map g).toFun ((tensorPure J M).toLinearMap x j) =
        ((tensorDGFunctor J).pure (shift (regularModule B) k)).toLinearMap (g.toFun x) j :=
      tensorCompFunctor_map_pure J g x j
    rw [hmap, tensorShiftRegularIso_hom_pure]
    let gx : B.A := g.toFun x
    let hx : J.rightModule.M := h.toFun x
    have hpair : ((g ≫ restrictRegShiftInclB B J k + h ≫ restrictRegShiftInclJ B J k).toFun x :
        (squareZeroExt B J).A) = ⟨gx, hx⟩ := by
      change (⟨gx, 0⟩ : SquareZeroExtCarrier B J) + ⟨0, hx⟩ = ⟨gx, hx⟩
      apply SquareZeroExtCarrier.ext <;> simp
    rw [hpair]
    change (⟨gx, hx⟩ : SquareZeroExtCarrier B J) * ⟨0, j⟩ =
      ⟨0, DifferentialGraded.leftActionTotal B B J.rightModule J.leftAction.val gx j⟩
    apply SquareZeroExtCarrier.ext
    · change gx * 0 = 0; simp
    · change SquareZeroExtCarrier.leftAct gx j + MulOpposite.op (0 : B.A) • hx =
        DifferentialGraded.leftActionTotal B B J.rightModule J.leftAction.val gx j
      rw [MulOpposite.op_zero, zero_smul, add_zero]
      rfl

/-- The key **Identity 1** on DG modules: `sqZeroRestrict (proj ≫ inflate c ≫ idealIncl_T[k])`
equals `c ≫ restrictRegShiftInclJ`. -/
lemma sqZeroRestrict_proj_comp_inflate_idealIncl {M : DifferentialGradedModule.{u, u, u} B} {k : ℤ}
    (c : M ⟶ shift J.rightModule k) :
    sqZeroRestrict B J
      (SquareZeroTensor.proj B J M ≫
        (SquareZeroExt.inflateFunctor B J).map c ≫
        (DifferentialGradedModule.shiftFunctor (squareZeroExt B J) k).map
          (SquareZeroExt.idealIncl B J)) =
      c ≫ restrictRegShiftInclJ B J k := by
  apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x; rfl

end SquareZeroAdjunction

/-! ## Section 2: Pure algebraic chase lemma for `Hom_{D(T)}(I P, T[k]) = 0` -/

section AlgebraicChase

/-- Pure 8-line algebraic chase underlying Claim 115 §3 for `Hom_{D(T)}(I P, T[k]) = 0`. -/
lemma zero_of_exact_orbit_chase
    {L A C : ℕ → ℤ → Type*}
    [∀ n k, AddCommGroup (L n k)] [∀ n k, AddCommGroup (A n k)] [∀ n k, AddCommGroup (C n k)]
    (ι : ∀ n k, C n k →+ L n k)
    (α : ∀ n k, L n k →+ A n k × C n k)
    (β : ∀ n k, A n k × C n k →+ L (n + 1) k)
    (γ : ∀ n k, L (n + 1) (k - 1) →+ L n k)
    (V : ∀ n k, A n k ≃+ C (n + 1) k)
    -- Exactness of `L(n+1, k-1) --γ--> L(n, k) --α--> A(n, k) × C(n, k) --β--> L(n+1, k)`
    (h_ker_α : ∀ n k x, α n k x = 0 → ∃ y, γ n k y = x)
    (h_βα : ∀ n k x, β n k (α n k x) = 0)
    (h_γβ : ∀ n k p, γ n k (β n (k - 1) p) = 0)
    -- Identity 1 and Identity 2
    (h_αι : ∀ n k c, α n k (ι n k c) = (0, c))
    (h_β : ∀ n k a c, β n k (a, c) = ι (n + 1) k (V n k a))
    -- Vanishing at negative degrees and at `(0, k)` for `C`
    (h_L_neg : ∀ n k, ∃ m : ℕ, ∀ x : L (n + m) (k - m), x = 0)
    (k : ℤ) (hC0 : ∀ c : C 0 k, c = 0) :
    ∀ x : L 0 k, x = 0 := by
  have hι_inj : ∀ n j, Function.Injective (ι n j) := fun n j c₁ c₂ h ↦ by
    have := congrArg (fun u ↦ (α n j u).2) h
    simpa [h_αι] using this
  have h_a_zero : ∀ n j (x : L n j), (α n j x).1 = 0 := fun n j x ↦ by
    have h1 : β n j (α n j x) = 0 := h_βα n j x
    rw [show α n j x = ((α n j x).1, (α n j x).2) from rfl, h_β] at h1
    have h2 : V n j (α n j x).1 = 0 := hι_inj (n + 1) j (h1.trans (map_zero _).symm)
    exact (V n j).injective (h2.trans (map_zero _).symm)
  have hstep : ∀ n j,
      (∀ y : L (n + 1) (j - 1), α (n + 1) (j - 1) y = 0 → y = 0) →
      (∀ x : L n j, α n j x = 0 → x = 0) := by
    intro n j ih x hx
    obtain ⟨y, rfl⟩ := h_ker_α n j x hx
    have ha : (α (n + 1) (j - 1) y).1 = 0 := h_a_zero (n + 1) (j - 1) y
    set c : C (n + 1) (j - 1) := (α (n + 1) (j - 1) y).2
    let a₀ : A n (j - 1) := (V n (j - 1)).symm c
    have hιc : ι (n + 1) (j - 1) c = β n (j - 1) (a₀, 0) := by
      rw [h_β, AddEquiv.apply_symm_apply]
    let y' : L (n + 1) (j - 1) := y - ι (n + 1) (j - 1) c
    have hαy' : α (n + 1) (j - 1) y' = 0 := by
      rw [map_sub, h_αι]
      ext
      · change (α (n + 1) (j - 1) y).1 - 0 = 0; rw [ha, sub_zero]
      · change c - c = 0; exact sub_self c
    have hy'0 : y' = 0 := ih y' hαy'
    have hγy' : γ n j y' = γ n j y := by
      rw [map_sub, hιc, h_γβ, sub_zero]
    rw [← hγy', hy'0, map_zero]
  have htrans : ∀ {n₁ n₂ : ℕ} {j₁ j₂ : ℤ}, n₁ = n₂ → j₁ = j₂ →
      (∀ y : L n₁ j₁, α n₁ j₁ y = 0 → y = 0) →
      (∀ y : L n₂ j₂, α n₂ j₂ y = 0 → y = 0) := by
    rintro _ _ _ _ rfl rfl h; exact h
  have hker : ∀ m n j,
      (∀ y : L (n + m) (j - m), α (n + m) (j - m) y = 0 → y = 0) →
      (∀ x : L n j, α n j x = 0 → x = 0) := by
    intro m
    induction m with
    | zero => intro n j h; exact htrans (add_zero n) (by simp) h
    | succ m ih =>
      intro n j h
      apply hstep n j
      apply ih (n + 1) (j - 1)
      exact htrans (by omega) (by push_cast; ring) h
  obtain ⟨m, hm⟩ := h_L_neg 0 k
  have hker0 : ∀ x : L 0 k, α 0 k x = 0 → x = 0 :=
    hker m 0 k fun y _ ↦ hm y
  intro x
  apply hker0 x
  ext
  · exact h_a_zero 0 k x
  · exact hC0 (α 0 k x).2

end AlgebraicChase

/-! ## Section 3: Pretriangulated retract lemma and non-projectivity -/

section PretriangulatedRetracts

/-- In any pretriangulated category, if `X --f--> Y --g--> Z --h--> X⟦1⟧` is a distinguished
triangle and `g` admits a retraction `r : Z ⟶ Y` (`g ≫ r = 𝟙 Y`), then `X⟦1⟧` is a retract of `Z`. -/
lemma exists_retract_shift_of_retract_second
    {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
    {T : Triangle C} (hT : T ∈ distTriang C)
    {r : T.obj₃ ⟶ T.obj₂} (hr : T.mor₂ ≫ r = 𝟙 T.obj₂) :
    ∃ s : T.obj₁⟦(1 : ℤ)⟧ ⟶ T.obj₃, s ≫ T.mor₃ = 𝟙 (T.obj₁⟦(1 : ℤ)⟧) := by
  have hf0 : T.mor₁ = 0 := by
    calc T.mor₁ = T.mor₁ ≫ 𝟙 T.obj₂ := (Category.comp_id _).symm
      _ = T.mor₁ ≫ (T.mor₂ ≫ r) := by rw [hr]
      _ = (T.mor₁ ≫ T.mor₂) ≫ r := (Category.assoc _ _ _).symm
      _ = 0 ≫ r := by rw [comp_distTriang_mor_zero₁₂ T hT]
      _ = 0 := zero_comp
  have hex := Triangle.coyoneda_exact₁ T hT (𝟙 (T.obj₁⟦(1 : ℤ)⟧)) (by
    rw [Category.id_comp, hf0, Functor.map_zero])
  obtain ⟨s, hs⟩ := hex
  exact ⟨s, hs.symm⟩

/-- Maps from the regular DG module into the (i)-th shift vanish if the target
has zero graded piece in degree (i). -/
lemma hom_regular_shift_subsingleton_of_grading_eq_bot
    {R : Type u} [CommRing R] (B : DifferentialGradedAlgebra.{u, u} R)
    (Y : DifferentialGradedModule.{u, u, u} B) (i : ℤ) (hi : Y.grading i = ⊥) :
    Subsingleton ((toDerivedCategory' B).obj (regularModule B) ⟶
      ((toDerivedCategory' B).obj Y)⟦i⟧) := by
  let eShift : ((toDerivedCategory' B).obj Y)⟦i⟧ ≅
      (toDerivedCategory' B).obj (shift Y i) :=
    ((toDerivedCategory' B).commShiftIso i).symm.app Y
  have hsub : Subsingleton ((toDerivedCategory' B).obj (regularModule B) ⟶
      (toDerivedCategory' B).obj (shift Y i)) := by
    have hbij := bijective_q_map_of_leftOrthogonal
      (leftOrthogonal_acyclic_toHomotopyCategory_regularModule B)
      ((toHomotopyCategory B).obj (shift Y i))
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨ku, rfl⟩ := hbij.2 u
    obtain ⟨kv, rfl⟩ := hbij.2 v
    obtain ⟨fu, rfl⟩ := exists_hom_of_homotopy ku
    obtain ⟨fv, rfl⟩ := exists_hom_of_homotopy kv
    have hzero : ∀ f : regularModule B ⟶ shift Y i, f = 0 := by
      intro f
      apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro b
      have h1 : f.toFun (1 : B.A) ∈ (shift Y i).grading 0 :=
        f.map_grading 0 1 (SetLike.one_mem_graded B.grading)
      have hbot : (shift Y i).grading 0 = ⊥ := by
        change Y.grading (0 + i) = ⊥
        simpa only [zero_add] using hi
      rw [hbot] at h1
      have hf1 : f.toFun (1 : B.A) = 0 := h1
      have hfb := f.map_smul (1 : B.A) b
      have h1b : MulOpposite.op b • (1 : (regularModule B).M) = b := by
        change (1 : B.A) * b = b; exact one_mul b
      rw [h1b, hf1, smul_zero] at hfb
      exact hfb
    rw [hzero fu, hzero fv]
  refine ⟨fun u v ↦ ?_⟩
  have h := @Subsingleton.elim _ hsub (u ≫ eShift.hom) (v ≫ eShift.hom)
  exact (cancel_mono eShift.hom).mp h

/-- A bounded DG algebra has no regular-module maps in degrees below its support. -/
lemma hom_regular_shift_eq_zero_of_lt_neg_d
    {R : Type u} [CommRing R] (B : DifferentialGradedAlgebra.{u, u} R) (d : ℕ) [IsSupportedIn B d]
    (i : ℤ) (hi : i < -(d : ℤ)) :
    Subsingleton ((toDerivedCategory' B).obj (regularModule B) ⟶
      ((toDerivedCategory' B).obj (regularModule B))⟦i⟧) :=
  hom_regular_shift_subsingleton_of_grading_eq_bot B (regularModule B) i
    (IsSupportedIn.grading_eq_bot (T := B) (d := d) i (Or.inl hi))

/-- For a DG `B`-module `M`, the derived tensor product `(I M) ⊗_T^L B` admits a retraction to `M`
whose composition with `(M ⊗_B^L T) ⊗_T^L B ⟶ (I M) ⊗_T^L B` is an isomorphism `M ≅ M`.
Specifically, on a cofibrant `M`, applying `- ⊗_T^L B` to `SquareZeroTensor.proj : M ⊗_B T ⟶ I M`
gives a split monomorphism! -/
lemma squareZeroTensor_proj_tensor_splitMono
    {R : Type u} [CommRing R] (B : DifferentialGradedAlgebra.{u, u} R)
    (J : DifferentialGraded.Bimodule B B)
    (M : DifferentialGradedModule.{u, u, u} B)
    (hM : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj M)) :
    let T := squareZeroExt B J
    let L := derivedTensorFunctor (DifferentialGraded.Bimodule.regular (SquareZeroExt.proj B J))
    ∃ r : L.obj ((toDerivedCategory' T).obj (SquareZeroExt.inflate B J M)) ⟶
        L.obj ((toDerivedCategory' T).obj (squareZeroTensor B J M)),
      L.map ((toDerivedCategory' T).map (SquareZeroTensor.proj B J M)) ≫ r = 𝟙 _ ∧
      Nonempty (L.obj ((toDerivedCategory' T).obj (squareZeroTensor B J M)) ≅
        (toDerivedCategory' B).obj M) := by
  intro T L
  have hMT_orth := squareZeroTensor_leftOrthogonal B J M hM
  let ePlain : L.obj ((toDerivedCategory' T).obj (squareZeroTensor B J M)) ≅
      (toDerivedCategory' B).obj
        (tensorObj (DifferentialGraded.Bimodule.regular (SquareZeroExt.proj B J))
          (squareZeroTensor B J M)) :=
    derivedTensorObjIsoPlain (DifferentialGraded.Bimodule.regular (SquareZeroExt.proj B J))
      (squareZeroTensor B J M) hMT_orth
  -- Construct an explicit DG `B`-module isomorphism `(squareZeroTensor B J M) ⊗_T B ≅ M`!
  let N := DifferentialGraded.Bimodule.regular (SquareZeroExt.proj B J)
  let toB : N.rightModule.M → B.A := fun b ↦ b
  let bal : BalancedBilinearMap (squareZeroTensor B J M) N M :=
    { toLinearMap :=
        { toFun := fun z ↦
            { toFun := fun b ↦ MulOpposite.op (toB b) • z.fst
              map_add' := fun b₁ b₂ ↦ by
                change MulOpposite.op (toB b₁ + toB b₂) • z.fst = _
                rw [MulOpposite.op_add, add_smul]
              map_smul' := fun r b ↦ by
                change MulOpposite.op (r • toB b) • z.fst = _
                rw [MulOpposite.op_smul, smul_assoc]; rfl }
          map_add' := fun z₁ z₂ ↦ LinearMap.ext fun b ↦ smul_add (MulOpposite.op (toB b)) z₁.fst z₂.fst
          map_smul' := fun r z ↦ LinearMap.ext fun b ↦ smul_comm (MulOpposite.op (toB b)) r z.fst }
      map_grading := fun p q z b ↦ M.smul_mem p q z.1.fst (toB b.1) z.2.1 b.2
      map_d := fun p z b ↦ by
        induction b using DirectSum.Decomposition.inductionOn B.grading with
        | zero =>
          change M.d (MulOpposite.op (0 : B.A) • z.1.fst) =
            MulOpposite.op (0 : B.A) • M.d z.1.fst +
              (p.negOnePow : ℤ) • (MulOpposite.op (B.d 0) • z.1.fst)
          simp
        | add b₁ b₂ h₁ h₂ =>
          change M.d (MulOpposite.op b₁ • z.1.fst) =
            MulOpposite.op b₁ • M.d z.1.fst + (p.negOnePow : ℤ) • (MulOpposite.op (B.d b₁) • z.1.fst) at h₁
          change M.d (MulOpposite.op b₂ • z.1.fst) =
            MulOpposite.op b₂ • M.d z.1.fst + (p.negOnePow : ℤ) • (MulOpposite.op (B.d b₂) • z.1.fst) at h₂
          change M.d (MulOpposite.op (b₁ + b₂) • z.1.fst) =
            MulOpposite.op (b₁ + b₂) • M.d z.1.fst +
              (p.negOnePow : ℤ) • (MulOpposite.op (B.d (b₁ + b₂)) • z.1.fst)
          rw [MulOpposite.op_add, add_smul, add_smul, map_add, map_add, MulOpposite.op_add,
            add_smul, smul_add]
          change M.d (MulOpposite.op b₁ • z.1.fst) + M.d (MulOpposite.op b₂ • z.1.fst) = _
          rw [h₁, h₂]; abel
        | @homogeneous q b =>
          exact M.leibniz p q z.1.fst b.1 z.2.1 b.2
      map_right := fun z b c ↦ by
        change MulOpposite.op (toB b * c) • z.fst =
          MulOpposite.op c • (MulOpposite.op (toB b) • z.fst)
        rw [MulOpposite.op_mul, mul_smul]
      balance := fun p q n z b t ↦ by
        have hact := regularBimoduleStructure_action (SquareZeroExt.proj B J) n q t b
        change MulOpposite.op (toB b.1) • (MulOpposite.op t.1.fst • z.1.fst) =
          MulOpposite.op (toB _) • z.1.fst
        have hact' : toB ((show (regularModule B).grading (q + n) from
            (N.leftAction.val.action n t).v q (q + n) (by omega) b).1) =
            t.1.fst * toB b.1 := hact
        rw [hact', MulOpposite.op_mul, mul_smul] }
  let toM : tensorObj N (squareZeroTensor B J M) ⟶ M :=
    ((tensorDGFunctor N).universal (squareZeroTensor B J M) M bal).choose
  have htoM_pure : ∀ (z : (squareZeroTensor B J M).M) (b : B.A),
      toM.toFun ((tensorPure N (squareZeroTensor B J M)).toLinearMap z b) =
        MulOpposite.op b • z.fst :=
    ((tensorDGFunctor N).universal (squareZeroTensor B J M) M bal).choose_spec.1
  let oneB : N.rightModule.M := (1 : B.A)
  have h1B_mem : oneB ∈ N.rightModule.grading 0 := SetLike.one_mem_graded B.grading
  let fromM : M ⟶ tensorObj N (squareZeroTensor B J M) :=
    { toFun :=
        { toFun := fun x ↦ (tensorPure N (squareZeroTensor B J M)).toLinearMap ⟨x, 0⟩ oneB
          map_add' := fun x₁ x₂ ↦ by
            have h : (⟨x₁ + x₂, 0⟩ : SquareZeroTensorCarrier B J M) = ⟨x₁, 0⟩ + ⟨x₂, 0⟩ := by
              ext <;> simp
            rw [h, map_add, LinearMap.add_apply]
          map_smul' := fun r x ↦ by
            have h : (⟨r • x, 0⟩ : SquareZeroTensorCarrier B J M) = r • ⟨x, 0⟩ := by
              ext <;> simp
            rw [h, map_smul, LinearMap.smul_apply]; rfl }
      map_smul := fun x b ↦ by
        let mk0 : M.M → (squareZeroTensor B J M).M := fun u ↦ ⟨u, 0⟩
        change (tensorPure N (squareZeroTensor B J M)).toLinearMap (mk0 (MulOpposite.op b • x)) oneB =
          MulOpposite.op b • (tensorPure N (squareZeroTensor B J M)).toLinearMap (mk0 x) oneB
        have hpair : mk0 (MulOpposite.op b • x) =
            MulOpposite.op (⟨b, 0⟩ : T.A) • mk0 x := by
          change (⟨MulOpposite.op b • x, 0⟩ : SquareZeroTensorCarrier B J M) =
            ⟨MulOpposite.op b • x, (tensorPure J M).toLinearMap x 0 +
              MulOpposite.op b • (0 : (tensorObj J M).M)⟩
          ext <;> simp
        rw [hpair]
        clear hpair
        induction x using DirectSum.Decomposition.inductionOn M.grading with
        | zero =>
          change (tensorPure N _).toLinearMap
              (MulOpposite.op (⟨b, 0⟩ : T.A) • (0 : (squareZeroTensor B J M).M)) oneB =
            MulOpposite.op b • (tensorPure N _).toLinearMap (0 : (squareZeroTensor B J M).M) oneB
          rw [smul_zero, map_zero, LinearMap.zero_apply, smul_zero]
        | add x₁ x₂ h₁ h₂ =>
          have hp : mk0 (x₁ + x₂) = mk0 x₁ + mk0 x₂ := by
            change (⟨x₁ + x₂, 0⟩ : SquareZeroTensorCarrier B J M) = ⟨x₁, 0⟩ + ⟨x₂, 0⟩
            ext <;> simp
          rw [hp, smul_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, smul_add]
          exact congrArg₂ (· + ·) h₁ h₂
        | @homogeneous p x =>
          induction b using DirectSum.Decomposition.inductionOn B.grading with
          | zero =>
            have h0 : (⟨(0 : B.A), 0⟩ : T.A) = 0 := rfl
            rw [h0, MulOpposite.op_zero, zero_smul, MulOpposite.op_zero, zero_smul,
              map_zero, LinearMap.zero_apply]
          | add b₁ b₂ h₁ h₂ =>
            have hp : (⟨b₁ + b₂, 0⟩ : T.A) = (⟨b₁, 0⟩ : T.A) + ⟨b₂, 0⟩ := by
              apply SquareZeroExtCarrier.ext <;> simp
            rw [hp, MulOpposite.op_add, MulOpposite.op_add, add_smul, add_smul, map_add,
              LinearMap.add_apply]
            exact congrArg₂ (· + ·) h₁ h₂
          | @homogeneous n b =>
            have hbal := (tensorPure N (squareZeroTensor B J M)).balance p 0 n
              ⟨mk0 x.1, ⟨x.2, zero_mem _⟩⟩ ⟨oneB, h1B_mem⟩ ⟨⟨b.1, 0⟩, ⟨b.2, zero_mem _⟩⟩
            have hact := regularBimoduleStructure_action (SquareZeroExt.proj B J) n 0
              ⟨⟨b.1, 0⟩, ⟨b.2, zero_mem _⟩⟩ ⟨oneB, h1B_mem⟩
            have hmul : ((show (regularModule B).grading (0 + n) from
                (N.leftAction.val.action n ⟨⟨b.1, 0⟩, ⟨b.2, zero_mem _⟩⟩).v 0 (0 + n) (by omega)
                  ⟨oneB, h1B_mem⟩) : B.A) = b.1 := hact.trans (mul_one b.1)
            have hright := (tensorPure N (squareZeroTensor B J M)).map_right (mk0 x.1) oneB b.1
            have h1b : MulOpposite.op b.1 • oneB = b.1 := by
              change (1 : B.A) * b.1 = b.1; exact one_mul b.1
            rw [h1b] at hright
            exact hbal.trans ((congrArg _ hmul).trans hright)
      map_grading := fun n x hx ↦ by
        have h := (tensorPure N (squareZeroTensor B J M)).map_grading n 0
          ⟨⟨x, 0⟩, ⟨hx, zero_mem _⟩⟩ ⟨oneB, h1B_mem⟩
        simpa using h
      map_d := LinearMap.ext fun x ↦ by
        let mk0 : M.M → (squareZeroTensor B J M).M := fun u ↦ ⟨u, 0⟩
        change (tensorPure N (squareZeroTensor B J M)).toLinearMap (mk0 (M.d x)) oneB =
          (tensorObj N (squareZeroTensor B J M)).d
            ((tensorPure N (squareZeroTensor B J M)).toLinearMap (mk0 x) oneB)
        induction x using DirectSum.Decomposition.inductionOn M.grading with
        | zero =>
          have h0 : mk0 0 = 0 := rfl
          rw [map_zero, h0, map_zero, LinearMap.zero_apply, map_zero]
        | add x₁ x₂ h₁ h₂ =>
          have hp : ∀ u v : M.M, mk0 (u + v) = mk0 u + mk0 v := fun u v ↦ by
            change (⟨u + v, 0⟩ : SquareZeroTensorCarrier B J M) = ⟨u, 0⟩ + ⟨v, 0⟩
            ext <;> simp
          rw [map_add, hp, hp, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
            map_add, h₁, h₂]
        | @homogeneous p x =>
          have h := (tensorPure N (squareZeroTensor B J M)).map_d p
            ⟨mk0 x.1, ⟨x.2, zero_mem _⟩⟩ oneB
          have hd1 : B.d oneB = 0 := DifferentialGradedAlgebra.d_one B
          have hdmk : (squareZeroTensor B J M).d (mk0 x.1) = mk0 (M.d x.1) := by
            change (⟨M.d x.1, (tensorObj J M).d 0⟩ : SquareZeroTensorCarrier B J M) = ⟨M.d x.1, 0⟩
            rw [map_zero]
          have h' : (tensorObj N (squareZeroTensor B J M)).d
              ((tensorPure N (squareZeroTensor B J M)).toLinearMap (mk0 x.1) oneB) =
            (tensorPure N (squareZeroTensor B J M)).toLinearMap ((squareZeroTensor B J M).d (mk0 x.1)) oneB +
              (p.negOnePow : ℤ) • (tensorPure N (squareZeroTensor B J M)).toLinearMap (mk0 x.1) (B.d oneB) := h
          have hd1' : (tensorPure N (squareZeroTensor B J M)).toLinearMap (mk0 x.1) (B.d oneB) = 0 :=
            (congrArg ((tensorPure N (squareZeroTensor B J M)).toLinearMap (mk0 x.1)) hd1).trans
              (map_zero _)
          have h'' : (tensorObj N (squareZeroTensor B J M)).d
              ((tensorPure N (squareZeroTensor B J M)).toLinearMap (mk0 x.1) oneB) =
            (tensorPure N (squareZeroTensor B J M)).toLinearMap (mk0 (M.d x.1)) oneB := by
            calc (tensorObj N (squareZeroTensor B J M)).d
                  ((tensorPure N (squareZeroTensor B J M)).toLinearMap (mk0 x.1) oneB)
                = (tensorPure N (squareZeroTensor B J M)).toLinearMap
                    ((squareZeroTensor B J M).d (mk0 x.1)) oneB +
                  (p.negOnePow : ℤ) • (tensorPure N (squareZeroTensor B J M)).toLinearMap (mk0 x.1) (B.d oneB) := h'
              _ = (tensorPure N (squareZeroTensor B J M)).toLinearMap (mk0 (M.d x.1)) oneB +
                  (p.negOnePow : ℤ) • 0 := by
                    exact congrArg₂ (· + ·) (congrArg (fun u ↦ (tensorPure N (squareZeroTensor B J M)).toLinearMap u oneB) hdmk)
                      (congrArg ((p.negOnePow : ℤ) • ·) hd1')
              _ = (tensorPure N (squareZeroTensor B J M)).toLinearMap (mk0 (M.d x.1)) oneB := by
                    rw [smul_zero, add_zero]
          exact h''.symm }
  have hcomp₁ : fromM ≫ toM = 𝟙 M := by
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
    change toM.toFun ((tensorPure N (squareZeroTensor B J M)).toLinearMap ⟨x, 0⟩ oneB) = x
    exact (htoM_pure ⟨x, 0⟩ 1).trans (one_smul _ _)
  have hcomp₂ : toM ≫ fromM = 𝟙 _ := by
    apply tensorObj_hom_ext; intro z b
    have h0' : toM.toFun ((tensorPure N (squareZeroTensor B J M)).toLinearMap z (toB b)) =
        MulOpposite.op (toB b) • z.fst := htoM_pure z (toB b)
    have hstep1 : (toM ≫ fromM).toFun ((tensorPure N (squareZeroTensor B J M)).toLinearMap z b) =
        (tensorPure N (squareZeroTensor B J M)).toLinearMap ⟨MulOpposite.op (toB b) • z.fst, 0⟩ oneB :=
      congrArg (fun u ↦ (tensorPure N (squareZeroTensor B J M)).toLinearMap ⟨u, 0⟩ oneB) h0'
    rw [hstep1]
    have h1 : (tensorPure N (squareZeroTensor B J M)).toLinearMap
          ⟨MulOpposite.op (toB b) • z.fst, 0⟩ oneB =
        (tensorPure N (squareZeroTensor B J M)).toLinearMap ⟨z.fst, 0⟩ b := by
      have hsm := fromM.map_smul z.fst (toB b)
      have hright := (tensorPure N (squareZeroTensor B J M)).map_right ⟨z.fst, 0⟩ oneB (toB b)
      have h1b : MulOpposite.op (toB b) • oneB = b := by
        change (1 : B.A) * toB b = toB b; exact one_mul (toB b)
      exact hsm.trans (hright.symm.trans (congrArg _ h1b))
    rw [h1]
    have h0 : (tensorPure N (squareZeroTensor B J M)).toLinearMap ⟨0, z.snd⟩ b = 0 := by
      let ψ : (tensorObj J M).M →ₗ[R] (tensorObj N (squareZeroTensor B J M)).M :=
        { toFun := fun y ↦ (tensorPure N (squareZeroTensor B J M)).toLinearMap ⟨0, y⟩ b
          map_add' := fun y₁ y₂ ↦ by
            have hp : (⟨0, y₁ + y₂⟩ : SquareZeroTensorCarrier B J M) = ⟨0, y₁⟩ + ⟨0, y₂⟩ := by
              ext <;> simp
            rw [hp, map_add, LinearMap.add_apply]
          map_smul' := fun r y ↦ by
            have hp : (⟨0, r • y⟩ : SquareZeroTensorCarrier B J M) = r • ⟨0, y⟩ := by
              ext <;> simp
            rw [hp, map_smul, LinearMap.smul_apply]; rfl }
      have hall : ∀ (x : M.M) (j : J.rightModule.M) (b' : N.rightModule.M),
          (tensorPure N (squareZeroTensor B J M)).toLinearMap
            ⟨0, (tensorPure J M).toLinearMap x j⟩ b' = 0 := by
        intro x j b'
        have hz0 : (⟨0, (0 : (tensorObj J M).M)⟩ : SquareZeroTensorCarrier B J M) = 0 := rfl
        induction x using DirectSum.Decomposition.inductionOn M.grading with
        | zero =>
          rw [map_zero, LinearMap.zero_apply, hz0, map_zero, LinearMap.zero_apply]
        | add x₁ x₂ h₁ h₂ =>
          have hp : (⟨0, (tensorPure J M).toLinearMap (x₁ + x₂) j⟩ : SquareZeroTensorCarrier B J M) =
              ⟨0, (tensorPure J M).toLinearMap x₁ j⟩ + ⟨0, (tensorPure J M).toLinearMap x₂ j⟩ := by
            rw [map_add, LinearMap.add_apply]; ext <;> simp
          rw [hp, map_add, LinearMap.add_apply, h₁, h₂, add_zero]
        | @homogeneous p x =>
          induction j using DirectSum.Decomposition.inductionOn J.rightModule.grading with
          | zero =>
            rw [map_zero, hz0, map_zero, LinearMap.zero_apply]
          | add j₁ j₂ h₁ h₂ =>
            have hp : (⟨0, (tensorPure J M).toLinearMap x.1 (j₁ + j₂)⟩ : SquareZeroTensorCarrier B J M) =
                ⟨0, (tensorPure J M).toLinearMap x.1 j₁⟩ + ⟨0, (tensorPure J M).toLinearMap x.1 j₂⟩ := by
              rw [map_add]; ext <;> simp
            rw [hp, map_add, LinearMap.add_apply, h₁, h₂, add_zero]
          | @homogeneous n j =>
            induction b' using DirectSum.Decomposition.inductionOn N.rightModule.grading with
            | zero => exact map_zero _
            | add b₁ b₂ h₁ h₂ =>
              exact (map_add _ b₁ b₂).trans ((congrArg₂ (· + ·) h₁ h₂).trans (add_zero 0))
            | @homogeneous q b' =>
              have hpair : (⟨0, (tensorPure J M).toLinearMap x.1 j.1⟩ : SquareZeroTensorCarrier B J M) =
                  MulOpposite.op (⟨0, j.1⟩ : T.A) • (⟨x.1, 0⟩ : (squareZeroTensor B J M).M) := by
                change (⟨0, (tensorPure J M).toLinearMap x.1 j.1⟩ : SquareZeroTensorCarrier B J M) =
                  ⟨MulOpposite.op (0 : B.A) • x.1, (tensorPure J M).toLinearMap x.1 j.1 +
                    MulOpposite.op (0 : B.A) • (0 : (tensorObj J M).M)⟩
                ext <;> simp
              rw [hpair]
              have hbal := (tensorPure N (squareZeroTensor B J M)).balance p q n
                ⟨⟨x.1, 0⟩, ⟨x.2, zero_mem _⟩⟩ b' ⟨⟨0, j.1⟩, ⟨zero_mem _, j.2⟩⟩
              have hact := regularBimoduleStructure_action (SquareZeroExt.proj B J) n q
                ⟨⟨0, j.1⟩, ⟨zero_mem _, j.2⟩⟩ b'
              have hzero : ((show (regularModule B).grading (q + n) from
                  (N.leftAction.val.action n ⟨⟨0, j.1⟩, ⟨zero_mem _, j.2⟩⟩).v q (q + n) (by omega)
                    b').1 : N.rightModule.M) = 0 := hact.trans (zero_mul (toB b'.1))
              exact hbal.trans ((congrArg _ hzero).trans (map_zero _))
      have hψ0 : ψ = 0 := tensorObj_linearMap_ext J M ψ 0 fun x j ↦ hall x j b
      exact LinearMap.congr_fun hψ0 z.snd
    have hdecomp : z = ⟨z.fst, 0⟩ + ⟨0, z.snd⟩ := by ext <;> simp
    have hsplit : (tensorPure N (squareZeroTensor B J M)).toLinearMap z b =
        (tensorPure N (squareZeroTensor B J M)).toLinearMap ⟨z.fst, 0⟩ b := by
      conv_lhs => rw [hdecomp, map_add, LinearMap.add_apply, h0, add_zero]
    exact hsplit.symm
  -- Build the natural map `μ : (inflate B J M) ⊗_T B ⟶ M`, `x ⊗ b ↦ x • b`.
  let toM_c : (SquareZeroExt.inflate B J M).M → M.M := fun x ↦ x
  let balInfl : BalancedBilinearMap (SquareZeroExt.inflate B J M) N M :=
    { toLinearMap :=
        { toFun := fun x ↦
            { toFun := fun b ↦ MulOpposite.op (toB b) • toM_c x
              map_add' := fun b₁ b₂ ↦ by
                change MulOpposite.op (toB b₁ + toB b₂) • toM_c x = _
                rw [MulOpposite.op_add, add_smul]
              map_smul' := fun r b ↦ by
                change MulOpposite.op (r • toB b) • toM_c x = _
                rw [MulOpposite.op_smul, smul_assoc]; rfl }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun b ↦
            smul_add (MulOpposite.op (toB b)) (toM_c x₁) (toM_c x₂)
          map_smul' := fun r x ↦ LinearMap.ext fun b ↦
            smul_comm (MulOpposite.op (toB b)) r (toM_c x) }
      map_grading := fun p q x b ↦ M.smul_mem p q (toM_c x.1) (toB b.1) x.2 b.2
      map_d := fun p x b ↦ by
        induction b using DirectSum.Decomposition.inductionOn B.grading with
        | zero =>
          change M.d (MulOpposite.op (0 : B.A) • toM_c x.1) =
            MulOpposite.op (0 : B.A) • M.d (toM_c x.1) +
              (p.negOnePow : ℤ) • (MulOpposite.op (B.d 0) • toM_c x.1)
          simp
        | add b₁ b₂ h₁ h₂ =>
          change M.d (MulOpposite.op b₁ • toM_c x.1) =
            MulOpposite.op b₁ • M.d (toM_c x.1) +
              (p.negOnePow : ℤ) • (MulOpposite.op (B.d b₁) • toM_c x.1) at h₁
          change M.d (MulOpposite.op b₂ • toM_c x.1) =
            MulOpposite.op b₂ • M.d (toM_c x.1) +
              (p.negOnePow : ℤ) • (MulOpposite.op (B.d b₂) • toM_c x.1) at h₂
          change M.d (MulOpposite.op (b₁ + b₂) • toM_c x.1) =
            MulOpposite.op (b₁ + b₂) • M.d (toM_c x.1) +
              (p.negOnePow : ℤ) • (MulOpposite.op (B.d (b₁ + b₂)) • toM_c x.1)
          rw [MulOpposite.op_add, add_smul, add_smul, map_add, map_add, MulOpposite.op_add,
            add_smul, smul_add]
          change M.d (MulOpposite.op b₁ • toM_c x.1) + M.d (MulOpposite.op b₂ • toM_c x.1) = _
          rw [h₁, h₂]; abel
        | @homogeneous q b => exact M.leibniz p q (toM_c x.1) b.1 x.2 b.2
      map_right := fun x b c ↦ by
        change MulOpposite.op (toB b * c) • toM_c x =
          MulOpposite.op c • (MulOpposite.op (toB b) • toM_c x)
        rw [MulOpposite.op_mul, mul_smul]
      balance := fun p q n x b t ↦ by
        have hact := regularBimoduleStructure_action (SquareZeroExt.proj B J) n q t b
        change MulOpposite.op (toB b.1) • (MulOpposite.op t.1.fst • toM_c x.1) =
          MulOpposite.op (toB _) • toM_c x.1
        have hact' : toB ((show (regularModule B).grading (q + n) from
            (N.leftAction.val.action n t).v q (q + n) (by omega) b).1) =
            t.1.fst * toB b.1 := hact
        rw [hact', MulOpposite.op_mul, mul_smul] }
  let μ : tensorObj N (SquareZeroExt.inflate B J M) ⟶ M :=
    ((tensorDGFunctor N).universal (SquareZeroExt.inflate B J M) M balInfl).choose
  have hμ_pure : ∀ (x : M.M) (b : B.A),
      μ.toFun ((tensorPure N (SquareZeroExt.inflate B J M)).toLinearMap x b) =
        MulOpposite.op b • x :=
    ((tensorDGFunctor N).universal (SquareZeroExt.inflate B J M) M balInfl).choose_spec.1
  have hproj_μ : (tensorCompFunctor N).map (SquareZeroTensor.proj B J M) ≫ μ = toM := by
    apply tensorObj_hom_ext; intro z b
    have h1 : ((tensorCompFunctor N).map (SquareZeroTensor.proj B J M)).toFun
        ((tensorPure N (squareZeroTensor B J M)).toLinearMap z (toB b)) =
        (tensorPure N (SquareZeroExt.inflate B J M)).toLinearMap z.fst (toB b) :=
      tensorCompFunctor_map_pure N (SquareZeroTensor.proj B J M) z (toB b)
    exact (congrArg μ.toFun h1).trans ((hμ_pure z.fst (toB b)).trans (htoM_pure z (toB b)).symm)
  -- Take a cofibrant resolution `q : Q ⟶ inflate B J M` in `Mod^{dg}_T`.
  obtain ⟨Q, q, hq_qi, hQ_orth⟩ := exists_quasiIso_leftOrthogonal_acyclic T (SquareZeroExt.inflate B J M)
  have hq_w : quasiIsomorphisms' T ((toHomotopyCategory T).map q) :=
    (quasiIsomorphisms_map_iff' T q).2 hq_qi
  have : IsIso ((toDerivedCategory' T).map q) :=
    Localization.inverts (quasiIsomorphisms' T).Q (quasiIsomorphisms' T) _ hq_w
  -- Lift `proj` through `q` in `K(T)` using `hMT_orth`.
  have hbij := bijective_q_map_of_leftOrthogonal hMT_orth ((toHomotopyCategory T).obj Q)
  obtain ⟨uK, huK⟩ := hbij.2 ((toDerivedCategory' T).map (SquareZeroTensor.proj B J M) ≫
    inv ((toDerivedCategory' T).map q))
  obtain ⟨u, rfl⟩ := exists_hom_of_homotopy uK
  have huq_D : (toDerivedCategory' T).map (u ≫ q) =
      (toDerivedCategory' T).map (SquareZeroTensor.proj B J M) := by
    rw [CategoryTheory.Functor.map_comp]
    change (quasiIsomorphisms' T).Q.map ((toHomotopyCategory T).map u) ≫
      (toDerivedCategory' T).map q = _
    rw [huK, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hbijI := bijective_q_map_of_leftOrthogonal hMT_orth
    ((toHomotopyCategory T).obj (SquareZeroExt.inflate B J M))
  have huq_K : (toHomotopyCategory T).map (u ≫ q) =
      (toHomotopyCategory T).map (SquareZeroTensor.proj B J M) :=
    hbijI.1 huq_D
  -- Naturality of `derivedTensorObjIsoPlain` at `u : squareZeroTensor B J M ⟶ Q`:
  let ePlainQ : L.obj ((toDerivedCategory' T).obj Q) ≅ (toDerivedCategory' B).obj (tensorObj N Q) :=
    derivedTensorObjIsoPlain N Q hQ_orth
  have hnat_u : L.map ((toDerivedCategory' T).map u) ≫ ePlainQ.hom =
      ePlain.hom ≫ (toDerivedCategory' B).map ((tensorCompFunctor N).map u) := by
    have h1 : L.map ((quasiIsomorphisms' T).Q.map ((toHomotopyCategory T).map u)) ≫
        (derivedTensorFunctorCounit N).app ((toHomotopyCategory T).obj Q) =
        (derivedTensorFunctorCounit N).app ((toHomotopyCategory T).obj (squareZeroTensor B J M)) ≫
        (quasiIsomorphisms' B).Q.map ((tensorHomotopyFunctor N).map ((toHomotopyCategory T).map u)) :=
      (derivedTensorFunctorCounit N).naturality ((toHomotopyCategory T).map u)
    have h2 : (tensorHomotopyFunctor N).map ((toHomotopyCategory T).map u) ≫
        (tensorCompFunctor_quotient N).inv.app Q =
        (tensorCompFunctor_quotient N).inv.app (squareZeroTensor B J M) ≫
        (toHomotopyCategory B).map ((tensorCompFunctor N).map u) :=
      (tensorCompFunctor_quotient N).inv.naturality u
    have h2' : (quasiIsomorphisms' B).Q.map ((tensorHomotopyFunctor N).map ((toHomotopyCategory T).map u) ≫
        (tensorCompFunctor_quotient N).inv.app Q) =
        (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N).inv.app (squareZeroTensor B J M) ≫
          (toHomotopyCategory B).map ((tensorCompFunctor N).map u)) :=
      congrArg (quasiIsomorphisms' B).Q.map h2
    have s1 : L.map ((toDerivedCategory' T).map u) ≫ ePlainQ.hom =
        (L.map ((quasiIsomorphisms' T).Q.map ((toHomotopyCategory T).map u)) ≫
          (derivedTensorFunctorCounit N).app ((toHomotopyCategory T).obj Q)) ≫
          (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N).inv.app Q) :=
      (Category.assoc _ _ _).symm
    have s2 : (L.map ((quasiIsomorphisms' T).Q.map ((toHomotopyCategory T).map u)) ≫
          (derivedTensorFunctorCounit N).app ((toHomotopyCategory T).obj Q)) ≫
          (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N).inv.app Q) =
        ((derivedTensorFunctorCounit N).app ((toHomotopyCategory T).obj (squareZeroTensor B J M)) ≫
          (quasiIsomorphisms' B).Q.map ((tensorHomotopyFunctor N).map ((toHomotopyCategory T).map u))) ≫
          (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N).inv.app Q) :=
      congrArg (· ≫ _) h1
    have s3 : ((derivedTensorFunctorCounit N).app ((toHomotopyCategory T).obj (squareZeroTensor B J M)) ≫
          (quasiIsomorphisms' B).Q.map ((tensorHomotopyFunctor N).map ((toHomotopyCategory T).map u))) ≫
          (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N).inv.app Q) =
        (derivedTensorFunctorCounit N).app ((toHomotopyCategory T).obj (squareZeroTensor B J M)) ≫
          (quasiIsomorphisms' B).Q.map ((tensorHomotopyFunctor N).map ((toHomotopyCategory T).map u) ≫
            (tensorCompFunctor_quotient N).inv.app Q) :=
      (Category.assoc _ _ _).trans (congrArg _ ((quasiIsomorphisms' B).Q.map_comp _ _).symm)
    have s4 : (derivedTensorFunctorCounit N).app ((toHomotopyCategory T).obj (squareZeroTensor B J M)) ≫
          (quasiIsomorphisms' B).Q.map ((tensorHomotopyFunctor N).map ((toHomotopyCategory T).map u) ≫
            (tensorCompFunctor_quotient N).inv.app Q) =
        (derivedTensorFunctorCounit N).app ((toHomotopyCategory T).obj (squareZeroTensor B J M)) ≫
          (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N).inv.app (squareZeroTensor B J M) ≫
            (toHomotopyCategory B).map ((tensorCompFunctor N).map u)) :=
      congrArg _ h2'
    have s5 : (derivedTensorFunctorCounit N).app ((toHomotopyCategory T).obj (squareZeroTensor B J M)) ≫
          (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N).inv.app (squareZeroTensor B J M) ≫
            (toHomotopyCategory B).map ((tensorCompFunctor N).map u)) =
        ePlain.hom ≫ (toDerivedCategory' B).map ((tensorCompFunctor N).map u) :=
      (congrArg _ ((quasiIsomorphisms' B).Q.map_comp _ _)).trans (Category.assoc _ _ _).symm
    exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
  -- Apply `tensorHomotopyFunctor N` to `huq_K` to get `(u ⊗ B) ≫ (q ⊗ B) = (proj ⊗ B)` in `D(B)`.
  have huq_tensor : (toDerivedCategory' B).map ((tensorCompFunctor N).map u) ≫
      (toDerivedCategory' B).map ((tensorCompFunctor N).map q) =
      (toDerivedCategory' B).map ((tensorCompFunctor N).map (SquareZeroTensor.proj B J M)) := by
    have hK := congrArg (fun f ↦ (quasiIsomorphisms' B).Q.map ((tensorHomotopyFunctor N).map f)) huq_K
    have hcomp_t : ∀ {X Y : DifferentialGradedModule.{u, u, u} T} (f : X ⟶ Y),
        (quasiIsomorphisms' B).Q.map ((tensorHomotopyFunctor N).map ((toHomotopyCategory T).map f)) =
          (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N).inv.app X) ≫
          (toDerivedCategory' B).map ((tensorCompFunctor N).map f) ≫
          (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N).hom.app Y) := by
      intro X Y f
      have hn := (tensorCompFunctor_quotient N).hom.naturality f
      have h' : (tensorCompFunctor_quotient N).inv.app X ≫
            (toHomotopyCategory B).map ((tensorCompFunctor N).map f) ≫
            (tensorCompFunctor_quotient N).hom.app Y =
          (tensorHomotopyFunctor N).map ((toHomotopyCategory T).map f) := by
        calc (tensorCompFunctor_quotient N).inv.app X ≫
              (toHomotopyCategory B).map ((tensorCompFunctor N).map f) ≫
              (tensorCompFunctor_quotient N).hom.app Y
            = (tensorCompFunctor_quotient N).inv.app X ≫
              (tensorCompFunctor_quotient N).hom.app X ≫
              (tensorHomotopyFunctor N).map ((toHomotopyCategory T).map f) :=
              congrArg _ hn
          _ = (tensorHomotopyFunctor N).map ((toHomotopyCategory T).map f) := by
                rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
      exact (congrArg (quasiIsomorphisms' B).Q.map h').symm.trans
        (((quasiIsomorphisms' B).Q.map_comp _ _).trans
          (congrArg _ ((quasiIsomorphisms' B).Q.map_comp _ _)))
    have hK' : (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N).inv.app (squareZeroTensor B J M)) ≫
          (toDerivedCategory' B).map ((tensorCompFunctor N).map (u ≫ q)) ≫
          (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N).hom.app (SquareZeroExt.inflate B J M)) =
        (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N).inv.app (squareZeroTensor B J M)) ≫
          (toDerivedCategory' B).map ((tensorCompFunctor N).map (SquareZeroTensor.proj B J M)) ≫
          (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient N).hom.app (SquareZeroExt.inflate B J M)) :=
      (hcomp_t (u ≫ q)).symm.trans (hK.trans (hcomp_t (SquareZeroTensor.proj B J M)))
    have h1 := (cancel_epi ((quasiIsomorphisms' B).Q.map
      ((tensorCompFunctor_quotient N).inv.app (squareZeroTensor B J M)))).mp hK'
    have h2 := (cancel_mono ((quasiIsomorphisms' B).Q.map
      ((tensorCompFunctor_quotient N).hom.app (SquareZeroExt.inflate B J M)))).mp h1
    exact ((toDerivedCategory' B).map_comp _ _).symm.trans
      ((congrArg (toDerivedCategory' B).map ((tensorCompFunctor N).map_comp u q)).symm.trans h2)
  -- Define the retraction `r` explicitly!
  let r : L.obj ((toDerivedCategory' T).obj (SquareZeroExt.inflate B J M)) ⟶
      L.obj ((toDerivedCategory' T).obj (squareZeroTensor B J M)) :=
    inv (L.map ((toDerivedCategory' T).map q)) ≫ ePlainQ.hom ≫
      (toDerivedCategory' B).map ((tensorCompFunctor N).map q ≫ μ ≫ fromM) ≫ ePlain.inv
  refine ⟨r, ?_, ⟨ePlain ≪≫ (toDerivedCategory' B).mapIso ⟨toM, fromM, hcomp₂, hcomp₁⟩⟩⟩
  have hproj_eq : L.map ((toDerivedCategory' T).map (SquareZeroTensor.proj B J M)) =
      L.map ((toDerivedCategory' T).map u) ≫ L.map ((toDerivedCategory' T).map q) :=
    (congrArg L.map huq_D).symm.trans
      ((congrArg L.map ((toDerivedCategory' T).map_comp u q)).trans (L.map_comp _ _))
  have hstep_toM : ((toDerivedCategory' B).map ((tensorCompFunctor N).map u) ≫
        (toDerivedCategory' B).map ((tensorCompFunctor N).map q)) ≫
        (toDerivedCategory' B).map (μ ≫ fromM) =
      (toDerivedCategory' B).map (toM ≫ fromM) :=
    (congrArg (· ≫ _) huq_tensor).trans
      (((toDerivedCategory' B).map_comp _ _).symm.trans
        (congrArg (toDerivedCategory' B).map ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fromM) hproj_μ))))
  have hmc : (toDerivedCategory' B).map ((tensorCompFunctor N).map q ≫ μ ≫ fromM) =
      (toDerivedCategory' B).map ((tensorCompFunctor N).map q) ≫
      (toDerivedCategory' B).map (μ ≫ fromM) := (toDerivedCategory' B).map_comp _ _
  have hid : (toDerivedCategory' B).map (toM ≫ fromM) = 𝟙 _ :=
    (congrArg (toDerivedCategory' B).map hcomp₂).trans ((toDerivedCategory' B).map_id _)
  calc L.map ((toDerivedCategory' T).map (SquareZeroTensor.proj B J M)) ≫ r
      = (L.map ((toDerivedCategory' T).map u) ≫ L.map ((toDerivedCategory' T).map q)) ≫
          inv (L.map ((toDerivedCategory' T).map q)) ≫ ePlainQ.hom ≫
          (toDerivedCategory' B).map ((tensorCompFunctor N).map q ≫ μ ≫ fromM) ≫ ePlain.inv :=
          congrArg (· ≫ r) hproj_eq
    _ = L.map ((toDerivedCategory' T).map u) ≫
          (L.map ((toDerivedCategory' T).map q) ≫ inv (L.map ((toDerivedCategory' T).map q))) ≫
          ePlainQ.hom ≫ (toDerivedCategory' B).map ((tensorCompFunctor N).map q ≫ μ ≫ fromM) ≫ ePlain.inv := by
            simp only [Category.assoc]
    _ = L.map ((toDerivedCategory' T).map u) ≫ ePlainQ.hom ≫
          (toDerivedCategory' B).map ((tensorCompFunctor N).map q ≫ μ ≫ fromM) ≫ ePlain.inv := by
            rw [IsIso.hom_inv_id, Category.id_comp]
    _ = (L.map ((toDerivedCategory' T).map u) ≫ ePlainQ.hom) ≫
          (toDerivedCategory' B).map ((tensorCompFunctor N).map q ≫ μ ≫ fromM) ≫ ePlain.inv :=
            (Category.assoc _ _ _).symm
    _ = (ePlain.hom ≫ (toDerivedCategory' B).map ((tensorCompFunctor N).map u)) ≫
          (toDerivedCategory' B).map ((tensorCompFunctor N).map q ≫ μ ≫ fromM) ≫ ePlain.inv :=
            congrArg (· ≫ _) hnat_u
    _ = (ePlain.hom ≫ (toDerivedCategory' B).map ((tensorCompFunctor N).map u)) ≫
          ((toDerivedCategory' B).map ((tensorCompFunctor N).map q) ≫
            (toDerivedCategory' B).map (μ ≫ fromM)) ≫ ePlain.inv :=
            congrArg (_ ≫ ·) (congrArg (· ≫ ePlain.inv) hmc)
    _ = ePlain.hom ≫ (((toDerivedCategory' B).map ((tensorCompFunctor N).map u) ≫
          (toDerivedCategory' B).map ((tensorCompFunctor N).map q)) ≫
          (toDerivedCategory' B).map (μ ≫ fromM)) ≫ ePlain.inv := by
            simp only [Category.assoc]
    _ = ePlain.hom ≫ (toDerivedCategory' B).map (toM ≫ fromM) ≫ ePlain.inv :=
            congrArg (ePlain.hom ≫ ·) (congrArg (· ≫ ePlain.inv) hstep_toM)
    _ = 𝟙 _ :=
            (congrArg (ePlain.hom ≫ ·) (congrArg (· ≫ ePlain.inv) hid)).trans
              ((congrArg (ePlain.hom ≫ ·) (Category.id_comp _)).trans ePlain.hom_inv_id)

end PretriangulatedRetracts

/-! ## Section 4: Claim 115 §3 — Degree-gap orbit theorem over a field `k` -/

section DegreeGapOrbit

variable {k : Type u} [Field k]
variable {B : DifferentialGradedAlgebra.{u, u} k} {J : DifferentialGraded.Bimodule B B} {d : ℕ}

/-- Canonical isomorphism `derivedRestriction (proj B J) (toDerivedCategory' B M) ≅
toDerivedCategory' (squareZeroExt B J) (inflate B J M)`. -/
noncomputable def derivedInflateIso (B : DifferentialGradedAlgebra.{u, u} k)
    (J : DifferentialGraded.Bimodule B B) (M : DifferentialGradedModule.{u, u, u} B) :
    (derivedRestriction (SquareZeroExt.proj B J)).obj ((toDerivedCategory' B).obj M) ≅
      (toDerivedCategory' (squareZeroExt B J)).obj (SquareZeroExt.inflate B J M) :=
  (derivedRestrictionFactorization (SquareZeroExt.proj B J)).app ((toHomotopyCategory B).obj M) ≪≫
    (quasiIsomorphisms' (squareZeroExt B J)).Q.mapIso
      ((restrictScalarsHomotopyFunctorIso (SquareZeroExt.proj B J)).app M)

lemma derivedInflateIso_naturality (B : DifferentialGradedAlgebra.{u, u} k)
    (J : DifferentialGraded.Bimodule B B) {M N : DifferentialGradedModule.{u, u, u} B} (f : M ⟶ N) :
    (derivedRestriction (SquareZeroExt.proj B J)).map ((toDerivedCategory' B).map f) ≫
        (derivedInflateIso B J N).hom =
      (derivedInflateIso B J M).hom ≫
        (toDerivedCategory' (squareZeroExt B J)).map ((SquareZeroExt.inflateFunctor B J).map f) := by
  let φ := SquareZeroExt.proj B J
  have h1 := (derivedRestrictionFactorization φ).hom.naturality ((toHomotopyCategory B).map f)
  have h2 := (restrictScalarsHomotopyFunctorIso φ).hom.naturality f
  have h2' := congrArg (quasiIsomorphisms' (squareZeroExt B J)).Q.map h2
  dsimp only [derivedInflateIso, Iso.trans_hom, Functor.mapIso_hom]
  calc (derivedRestriction φ).map ((toDerivedCategory' B).map f) ≫
        (derivedRestrictionFactorization φ).hom.app ((toHomotopyCategory B).obj N) ≫
        (quasiIsomorphisms' (squareZeroExt B J)).Q.map ((restrictScalarsHomotopyFunctorIso φ).hom.app N)
      = ((derivedRestriction φ).map ((quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map f)) ≫
          (derivedRestrictionFactorization φ).hom.app ((toHomotopyCategory B).obj N)) ≫
          (quasiIsomorphisms' (squareZeroExt B J)).Q.map ((restrictScalarsHomotopyFunctorIso φ).hom.app N) :=
          (Category.assoc _ _ _).symm
    _ = ((derivedRestrictionFactorization φ).hom.app ((toHomotopyCategory B).obj M) ≫
          (quasiIsomorphisms' (squareZeroExt B J)).Q.map
            ((restrictScalarsHomotopyFunctor φ).map ((toHomotopyCategory B).map f))) ≫
          (quasiIsomorphisms' (squareZeroExt B J)).Q.map ((restrictScalarsHomotopyFunctorIso φ).hom.app N) :=
          congrArg (· ≫ _) h1
    _ = (derivedRestrictionFactorization φ).hom.app ((toHomotopyCategory B).obj M) ≫
          (quasiIsomorphisms' (squareZeroExt B J)).Q.map
            ((restrictScalarsHomotopyFunctor φ).map ((toHomotopyCategory B).map f) ≫
              (restrictScalarsHomotopyFunctorIso φ).hom.app N) :=
          (Category.assoc _ _ _).trans (congrArg _ ((quasiIsomorphisms' (squareZeroExt B J)).Q.map_comp _ _).symm)
    _ = (derivedRestrictionFactorization φ).hom.app ((toHomotopyCategory B).obj M) ≫
          (quasiIsomorphisms' (squareZeroExt B J)).Q.map
            ((restrictScalarsHomotopyFunctorIso φ).hom.app M ≫
              (toHomotopyCategory (squareZeroExt B J)).map ((SquareZeroExt.inflateFunctor B J).map f)) :=
          congrArg _ h2'
    _ = ((derivedRestrictionFactorization φ).hom.app ((toHomotopyCategory B).obj M) ≫
          (quasiIsomorphisms' (squareZeroExt B J)).Q.map ((restrictScalarsHomotopyFunctorIso φ).hom.app M)) ≫
          (toDerivedCategory' (squareZeroExt B J)).map ((SquareZeroExt.inflateFunctor B J).map f) :=
          (congrArg _ ((quasiIsomorphisms' (squareZeroExt B J)).Q.map_comp _ _)).trans (Category.assoc _ _ _).symm

/-- Every object `X` of `D(B)` isomorphic to a DG module admits a cofibrant DG `B`-module model
(left-orthogonal to acyclics). -/
lemma exists_cofibrant_model_of_iso {X : derivedCategory' B}
    {Y : DifferentialGradedModule.{u, u, u} B} (e : X ≅ (toDerivedCategory' B).obj Y) :
    ∃ (M : DifferentialGradedModule.{u, u, u} B),
      (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj M) ∧
      Nonempty (X ≅ (toDerivedCategory' B).obj M) := by
  obtain ⟨M, q, hq_qi, hM_orth⟩ := exists_quasiIso_leftOrthogonal_acyclic B Y
  have hq_w : quasiIsomorphisms' B ((toHomotopyCategory B).map q) :=
    (quasiIsomorphisms_map_iff' B q).2 hq_qi
  have : IsIso ((toDerivedCategory' B).map q) :=
    Localization.inverts (quasiIsomorphisms' B).Q (quasiIsomorphisms' B) _ hq_w
  exact ⟨M, hM_orth, ⟨e ≪≫ (asIso ((toDerivedCategory' B).map q)).symm⟩⟩

/-- Corollary A applied to `I(X)` and a shift `W⟦s⟧` (`s < -d`) of a module `W` supported in `[-d, 0]`:
if `X` has a nonpositive DG `B`-module model, then `Hom_{D(T)}(I(X), W⟦s⟧) = 0`. -/
lemma hom_inflate_supported_neg_eq_zero [IsSupportedIn (squareZeroExt B J) d]
    {X : derivedCategory' B}
    (hX : ∃ Y : DifferentialGradedModule.{u, u, u} B,
      (∀ i : ℤ, 0 < i → Y.grading i = ⊥) ∧ Nonempty (X ≅ (toDerivedCategory' B).obj Y))
    (W : DifferentialGradedModule.{u, u, u} (squareZeroExt B J))
    [LineAlg.IsSupportedInMod W d]
    (s : ℤ) (hs : s < -(d : ℤ)) :
    Subsingleton ((derivedRestriction (SquareZeroExt.proj B J)).obj X ⟶
      (toDerivedCategory' (squareZeroExt B J)).obj (shift W s)) := by
  let T := squareZeroExt B J
  obtain ⟨Y, hY_nonpos, ⟨eY⟩⟩ := hX
  let eIY : (derivedRestriction (SquareZeroExt.proj B J)).obj X ≅
      (toDerivedCategory' T).obj (SquareZeroExt.inflate B J Y) :=
    (derivedRestriction (SquareZeroExt.proj B J)).mapIso eY ≪≫ derivedInflateIso B J Y
  have hT_nonpos : IsNonpositiveDGA T := fun n hn ↦
    IsSupportedIn.grading_eq_bot (T := T) (d := d) n (Or.inr hn)
  have hIY_nonpos : ∀ n : ℤ, 0 < n → (SquareZeroExt.inflate B J Y).grading n = ⊥ := hY_nonpos
  have hWs : ∀ n : ℤ, n ≤ 0 → ExactAtDeg (shift W s) n := by
    intro n hn x hx _
    have hbot : (shift W s).grading n = ⊥ := by
      change W.grading (n + s) = ⊥
      exact LineAlg.IsSupportedInMod.grading_eq_bot (d := d) (n + s) (Or.inl (by omega))
    rw [hbot] at hx
    have hx0 : x = 0 := hx
    exact ⟨0, Submodule.zero_mem _, by rw [map_zero, hx0]⟩
  have hsub := hom_derivedCategory_eq_zero_of_nonpositive_of_cohomology_pos hT_nonpos
    (SquareZeroExt.inflate B J Y) (shift W s) hIY_nonpos hWs
  refine ⟨fun u v ↦ ?_⟩
  have h := @Subsingleton.elim _ hsub (eIY.inv ≫ u) (eIY.inv ≫ v)
  exact (cancel_epi eIY.inv).mp h

/-- Bundled orbit hypotheses for Claim 115 §3 over a field `k`. -/
structure DegreeGapOrbitData
    (B : DifferentialGradedAlgebra.{u, u} k) (J : DifferentialGraded.Bimodule B B) (d : ℕ)
    [IsSupportedIn B d] [IsSupportedIn (squareZeroExt B J) d] where
  supJ : ℤ
  infP : ℤ
  supP : ℤ
  hgap : supJ + supP < -(d : ℤ)
  hsupJ_infP : supJ ≤ infP
  hJ_top : ∀ n : ℤ, supJ < n → J.rightModule.grading n = ⊥
  P : DifferentialGradedModule.{u, u, u} B
  hP_supp : LineAlg.IsSupportedInMod (SquareZeroExt.inflate B J P) d
  hP_bot : ∀ n : ℤ, n < infP → P.grading n = ⊥
  hP_top : ∀ n : ℤ, supP < n → P.grading n = ⊥
  hP_gsp : GradedSplitProjective P
  hP_orth : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj P)
  E : ℕ → derivedCategory' B
  eE0 : E 0 ≅ (toDerivedCategory' B).obj P
  eEstep : ∀ n : ℕ, E (n + 1) ≅ (derivedTensorFunctor J).obj (E n)
  hE_nonpos : ∀ n : ℕ, ∃ Y : DifferentialGradedModule.{u, u, u} B,
    (∀ i : ℤ, 0 < i → Y.grading i = ⊥) ∧ Nonempty (E n ≅ (toDerivedCategory' B).obj Y)
  hPP_pos : ∀ j : ℤ, 0 < j →
    Subsingleton ((toDerivedCategory' B).obj P ⟶ ((toDerivedCategory' B).obj P)⟦j⟧)
  hEnP_zero : ∀ (n : ℕ), 0 < n → ∀ j : ℤ,
    Subsingleton (E n ⟶ ((toDerivedCategory' B).obj P)⟦j⟧)
  hV : ∀ (n : ℕ) (j : ℤ),
    Function.Bijective (fun f : E n ⟶ ((toDerivedCategory' B).obj (regularModule B))⟦j⟧ ↦
      (derivedTensorFunctor J).map f)
  hEd1_nonzero : ∃ j : ℤ, j ≤ 0 ∧
    ¬ Subsingleton ((toDerivedCategory' B).obj (regularModule B) ⟶ (E (d + 1))⟦j⟧)

namespace DegreeGapOrbitData

variable [IsSupportedIn B d] [IsSupportedIn (squareZeroExt B J) d]
variable (D : DegreeGapOrbitData B J d)

instance instIsSupportedInModInflate :
    LineAlg.IsSupportedInMod (SquareZeroExt.inflate B J D.P) d :=
  D.hP_supp

/-- Chosen cofibrant DG `B`-module model `M_n` of `D.E n`, with `M_0 = D.P`. -/
noncomputable def cofModel (n : ℕ) : DifferentialGradedModule.{u, u, u} B :=
  match n with
  | 0 => D.P
  | n + 1 => (exists_cofibrant_model_of_iso (D.hE_nonpos (n + 1)).choose_spec.2.some).choose

lemma cofModel_leftOrthogonal (n : ℕ) :
    (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj (D.cofModel n)) := by
  cases n with
  | zero => exact D.hP_orth
  | succ n => exact (exists_cofibrant_model_of_iso (D.hE_nonpos (n + 1)).choose_spec.2.some).choose_spec.1

noncomputable def cofModelIso (n : ℕ) :
    D.E n ≅ (toDerivedCategory' B).obj (D.cofModel n) :=
  match n with
  | 0 => D.eE0
  | n + 1 => (exists_cofibrant_model_of_iso (D.hE_nonpos (n + 1)).choose_spec.2.some).choose_spec.2.some

/-- Identification `(toDerivedCategory' B).obj (cofModel (n + 1)) ≅ (toDerivedCategory' B).obj (tensorObj J (cofModel n))`. -/
noncomputable def cofModelStepIso (n : ℕ) :
    (toDerivedCategory' B).obj (D.cofModel (n + 1)) ≅
      (toDerivedCategory' B).obj (tensorObj J (D.cofModel n)) :=
  (D.cofModelIso (n + 1)).symm ≪≫ D.eEstep n ≪≫
    (derivedTensorFunctor J).mapIso (D.cofModelIso n) ≪≫
    derivedTensorObjIsoPlain J (D.cofModel n) (D.cofModel_leftOrthogonal n)

/-- Identification `I (E n) ≅ toDerivedCategory' T (inflate (cofModel n))`. -/
noncomputable def inflateCofModelIso (n : ℕ) :
    (derivedRestriction (SquareZeroExt.proj B J)).obj (D.E n) ≅
      (toDerivedCategory' (squareZeroExt B J)).obj (SquareZeroExt.inflate B J (D.cofModel n)) :=
  (derivedRestriction (SquareZeroExt.proj B J)).mapIso (D.cofModelIso n) ≪≫
    derivedInflateIso B J (D.cofModel n)

/-- Identification `I (E (n + 1)) ≅ toDerivedCategory' T (inflate (tensorObj J (cofModel n)))`. -/
noncomputable def inflateCofModelStepIso (n : ℕ) :
    (derivedRestriction (SquareZeroExt.proj B J)).obj (D.E (n + 1)) ≅
      (toDerivedCategory' (squareZeroExt B J)).obj
        (SquareZeroExt.inflate B J (tensorObj J (D.cofModel n))) :=
  (derivedRestriction (SquareZeroExt.proj B J)).mapIso
      (D.cofModelIso (n + 1) ≪≫ D.cofModelStepIso n) ≪≫
    derivedInflateIso B J (tensorObj J (D.cofModel n))

/-- Orbit-level vanishing: `Hom_{D(T)}(I(E n), (I P)[j]) = 0` whenever `n > 0` or `j > 0`. -/
theorem hom_inflate_orbit_inflate_eq_zero (n : ℕ) (j : ℤ) (hnj : 0 < n ∨ 0 < j) :
    Subsingleton ((derivedRestriction (SquareZeroExt.proj B J)).obj (D.E n) ⟶
      ((toDerivedCategory' (squareZeroExt B J)).obj (SquareZeroExt.inflate B J D.P))⟦j⟧) := by
  let T := squareZeroExt B J
  let I := derivedRestriction (SquareZeroExt.proj B J)
  haveI : LineAlg.IsSupportedInMod (SquareZeroExt.inflate B J D.P) d := D.hP_supp
  -- Step lemma: for `n > 0 ∨ 0 < s`, `Hom(I(E_{n+1}), (I P)[s - 1]) = 0 → Hom(I(E_n), (I P)[s]) = 0`.
  have hstep : ∀ (n : ℕ) (s : ℤ), (0 < n ∨ 0 < s) →
      Subsingleton (I.obj (D.E (n + 1)) ⟶ (toDerivedCategory' T).obj (shift (SquareZeroExt.inflate B J D.P) (s - 1))) →
      Subsingleton (I.obj (D.E n) ⟶ (toDerivedCategory' T).obj (shift (SquareZeroExt.inflate B J D.P) s)) := by
    intro n s hns hnext
    let M := D.cofModel n
    have hM_orth := D.cofModel_leftOrthogonal n
    -- First show `Hom_{D(T)}(squareZeroTensor B J M, shift (inflate P) s) = 0`.
    have hmid_sub : Subsingleton ((toDerivedCategory' T).obj (squareZeroTensor B J M) ⟶
        (toDerivedCategory' T).obj (shift (SquareZeroExt.inflate B J D.P) s)) := by
      -- Transport via `sqZeroDerivedHomEquiv` to `Hom_{D(B)}(M, restrict (shift (inflate P) s))`.
      let eRes : restrictScalars (SquareZeroExt.incl B J) (shift (SquareZeroExt.inflate B J D.P) s) ≅
          shift D.P s :=
        { hom :=
            { toFun := LinearMap.id
              map_smul := fun _ _ ↦ rfl
              map_grading := fun _ _ hx ↦ hx
              map_d := rfl }
          inv :=
            { toFun := LinearMap.id
              map_smul := fun _ _ ↦ rfl
              map_grading := fun _ _ hx ↦ hx
              map_d := rfl }
          hom_inv_id := DifferentialGradedModule.Hom.ext rfl
          inv_hom_id := DifferentialGradedModule.Hom.ext rfl }
      let eShiftB : (toDerivedCategory' B).obj (shift D.P s) ≅ ((toDerivedCategory' B).obj D.P)⟦s⟧ :=
        ((toDerivedCategory' B).commShiftIso s).app D.P
      have hB_sub : Subsingleton (D.E n ⟶ ((toDerivedCategory' B).obj D.P)⟦s⟧) := by
        rcases hns with hn | hs
        · exact D.hEnP_zero n hn s
        · cases n with
          | zero =>
            refine ⟨fun u v ↦ ?_⟩
            have h := @Subsingleton.elim _ (D.hPP_pos s hs) (D.eE0.inv ≫ u) (D.eE0.inv ≫ v)
            exact (cancel_epi D.eE0.inv).mp h
          | succ m => exact D.hEnP_zero (m + 1) (Nat.succ_pos m) s
      refine ⟨fun u v ↦ ?_⟩
      apply (sqZeroDerivedHomEquiv B J M hM_orth (shift (SquareZeroExt.inflate B J D.P) s)).injective
      have h1 := @Subsingleton.elim _ hB_sub
        ((D.cofModelIso n).hom ≫ sqZeroDerivedHomEquiv B J M hM_orth _ u ≫
          ((toDerivedCategory' B).mapIso eRes).hom ≫ eShiftB.hom)
        ((D.cofModelIso n).hom ≫ sqZeroDerivedHomEquiv B J M hM_orth _ v ≫
          ((toDerivedCategory' B).mapIso eRes).hom ≫ eShiftB.hom)
      have h2 := (cancel_epi (D.cofModelIso n).hom).mp h1
      have h3 := (cancel_mono eShiftB.hom).mp (by simpa [Category.assoc] using h2)
      exact (cancel_mono ((toDerivedCategory' B).mapIso eRes).hom).mp h3
    -- Now use `Triangle.yoneda_exact₃` on `SquareZeroTensor.isDistinguished B J M`.
    have hdist := SquareZeroTensor.isDistinguished B J M
    refine subsingleton_of_forall_eq 0 fun f ↦ ?_
    let f' : (toDerivedCategory' T).obj (SquareZeroExt.inflate B J M) ⟶
        (toDerivedCategory' T).obj (shift (SquareZeroExt.inflate B J D.P) s) :=
      (D.inflateCofModelIso n).inv ≫ f
    have hcomp0 : (toDerivedCategory' T).map (SquareZeroTensor.proj B J M) ≫ f' = 0 :=
      @Subsingleton.elim _ hmid_sub _ 0
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hdist f' hcomp0
    -- Show `g = 0` using `hnext` (after shifting by `-1`).
    let eSh : ((toDerivedCategory' T).obj (shift (SquareZeroExt.inflate B J D.P) s))⟦(-1 : ℤ)⟧ ≅
        (toDerivedCategory' T).obj (shift (SquareZeroExt.inflate B J D.P) (s - 1)) :=
      (((toDerivedCategory' T).commShiftIso (-1)).symm.app _) ≪≫
        (toDerivedCategory' T).mapIso
          { hom :=
              { toFun := LinearMap.id
                map_smul := fun _ _ ↦ rfl
                map_grading := fun i x hx ↦ by
                  change x ∈ (SquareZeroExt.inflate B J D.P).grading (i + (s - 1))
                  have : i + -1 + s = i + (s - 1) := by ring
                  rw [← this]; exact hx
                map_d := LinearMap.ext fun x ↦ by
                  change ((-1 : ℤ).negOnePow • (s.negOnePow • (SquareZeroExt.inflate B J D.P).d x)) =
                    (s - 1).negOnePow • (SquareZeroExt.inflate B J D.P).d x
                  rw [smul_smul, ← Int.negOnePow_add]
                  congr 1; ring_nf }
            inv :=
              { toFun := LinearMap.id
                map_smul := fun _ _ ↦ rfl
                map_grading := fun i x hx ↦ by
                  change x ∈ (SquareZeroExt.inflate B J D.P).grading (i + -1 + s)
                  have : i + -1 + s = i + (s - 1) := by ring
                  rw [this]; exact hx
                map_d := LinearMap.ext fun x ↦ by
                  change (s - 1).negOnePow • (SquareZeroExt.inflate B J D.P).d x =
                    (-1 : ℤ).negOnePow • (s.negOnePow • (SquareZeroExt.inflate B J D.P).d x)
                  rw [smul_smul, ← Int.negOnePow_add]
                  congr 1; ring_nf }
            hom_inv_id := DifferentialGradedModule.Hom.ext rfl
            inv_hom_id := DifferentialGradedModule.Hom.ext rfl }
    have hg0 : g = 0 := by
      let g_unsh : I.obj (D.E (n + 1)) ⟶
          (toDerivedCategory' T).obj (shift (SquareZeroExt.inflate B J D.P) (s - 1)) :=
        (D.inflateCofModelStepIso n).hom ≫
          ((shiftEquiv (derivedCategory' T) (1 : ℤ)).unitIso.hom.app _) ≫
          g⟦(-1 : ℤ)⟧' ≫ eSh.hom
      have hgu0 : g_unsh = 0 := @Subsingleton.elim _ hnext g_unsh 0
      have h1 : g⟦(-1 : ℤ)⟧' = 0 := by simpa [g_unsh] using hgu0
      exact (CategoryTheory.shiftFunctor (derivedCategory' T) (-1 : ℤ)).map_injective
        (by rw [h1, CategoryTheory.Functor.map_zero])
    have hf'0 : f' = 0 := by rw [hg, hg0, comp_zero]
    exact (cancel_epi (D.inflateCofModelIso n).inv).mp (by simpa [f'] using hf'0)
  -- Iterate `m` steps down from `(0, j)` to `(m, j - m)` with `j - m < -d`.
  have hind : ∀ (m : ℕ) (n : ℕ) (s : ℤ), (0 < n ∨ 0 < s) →
      Subsingleton (I.obj (D.E (n + m)) ⟶
        (toDerivedCategory' T).obj (shift (SquareZeroExt.inflate B J D.P) (s - m))) →
      Subsingleton (I.obj (D.E n) ⟶
        (toDerivedCategory' T).obj (shift (SquareZeroExt.inflate B J D.P) s)) := by
    intro m
    induction m with
    | zero =>
      intro n s _ h
      have hn : n + 0 = n := add_zero n
      have hs : s - ((0 : ℕ) : ℤ) = s := by simp
      rw [hn, hs] at h
      exact h
    | succ m ih =>
      intro n s hns h
      apply hstep n s hns
      apply ih (n + 1) (s - 1) (Or.inl (Nat.succ_pos n))
      have hn : n + 1 + m = n + (m + 1) := by omega
      have hs : s - 1 - (m : ℤ) = s - ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hn, hs]
      exact h
  let m : ℕ := (j + (d : ℤ) + 1).toNat
  have hm_lt : j - (m : ℤ) < -(d : ℤ) := by omega
  have hneg : Subsingleton (I.obj (D.E (n + m)) ⟶
      (toDerivedCategory' T).obj (shift (SquareZeroExt.inflate B J D.P) (j - m))) :=
    hom_inflate_supported_neg_eq_zero (D.hE_nonpos (n + m)) (SquareZeroExt.inflate B J D.P) (j - m) hm_lt
  have h0 := hind m n j hnj hneg
  let eShP : ((toDerivedCategory' T).obj (SquareZeroExt.inflate B J D.P))⟦j⟧ ≅
      (toDerivedCategory' T).obj (shift (SquareZeroExt.inflate B J D.P) j) :=
    ((toDerivedCategory' T).commShiftIso j).symm.app (SquareZeroExt.inflate B J D.P)
  refine ⟨fun u v ↦ ?_⟩
  have h := @Subsingleton.elim _ h0 (u ≫ eShP.hom) (v ≫ eShP.hom)
  exact (cancel_mono eShP.hom).mp h

/-- **Claim 115 §3 (part 1)**: `Hom_{D(T)}(I P, (I P)[k]) = 0` for all `k > 0`. -/
theorem hom_inflate_inflate_pos_eq_zero (j : ℤ) (hj : 0 < j) :
    Subsingleton ((toDerivedCategory' (squareZeroExt B J)).obj (SquareZeroExt.inflate B J D.P) ⟶
      ((toDerivedCategory' (squareZeroExt B J)).obj (SquareZeroExt.inflate B J D.P))⟦j⟧) := by
  have h0 := D.hom_inflate_orbit_inflate_eq_zero 0 j (Or.inr hj)
  let e0 := D.inflateCofModelIso 0
  refine ⟨fun u v ↦ ?_⟩
  have h := @Subsingleton.elim _ h0 (e0.hom ≫ u) (e0.hom ≫ v)
  exact (cancel_epi e0.hom).mp h

/-- Shift-by-`(-1)` followed by shift-by-`s` equals shift-by-`(s - 1)` on DG modules. -/
noncomputable def dgShiftNegOneShiftIso {A : DifferentialGradedAlgebra.{u, u} k}
    (W : DifferentialGradedModule.{u, u, u} A) (s : ℤ) :
    ((toDerivedCategory' A).obj (shift W s))⟦(-1 : ℤ)⟧ ≅
      (toDerivedCategory' A).obj (shift W (s - 1)) :=
  (((toDerivedCategory' A).commShiftIso (-1)).symm.app (shift W s)) ≪≫
    (toDerivedCategory' A).mapIso
      { hom :=
          { toFun := LinearMap.id
            map_smul := fun _ _ ↦ rfl
            map_grading := fun i x hx ↦ by
              change x ∈ W.grading (i + (s - 1))
              have : i + -1 + s = i + (s - 1) := by ring
              rw [← this]; exact hx
            map_d := LinearMap.ext fun x ↦ by
              change ((-1 : ℤ).negOnePow • (s.negOnePow • W.d x)) = (s - 1).negOnePow • W.d x
              rw [smul_smul, ← Int.negOnePow_add]; congr 1; ring_nf }
        inv :=
          { toFun := LinearMap.id
            map_smul := fun _ _ ↦ rfl
            map_grading := fun i x hx ↦ by
              change x ∈ W.grading (i + -1 + s)
              have : i + -1 + s = i + (s - 1) := by ring
              rw [this]; exact hx
            map_d := LinearMap.ext fun x ↦ by
              change (s - 1).negOnePow • W.d x = (-1 : ℤ).negOnePow • (s.negOnePow • W.d x)
              rw [smul_smul, ← Int.negOnePow_add]; congr 1; ring_nf }
        hom_inv_id := DifferentialGradedModule.Hom.ext rfl
        inv_hom_id := DifferentialGradedModule.Hom.ext rfl }

/-- Generalized degree-gap vanishing: `Hom_{D(T)}(I P, T[j]) = 0` whenever `supJ < infP + j`. -/
theorem hom_inflate_regular_eq_zero_of_gap (j : ℤ) (hj : D.supJ < D.infP + j) :
    Subsingleton ((toDerivedCategory' (squareZeroExt B J)).obj (SquareZeroExt.inflate B J D.P) ⟶
      ((toDerivedCategory' (squareZeroExt B J)).obj (regularModule (squareZeroExt B J)))⟦j⟧) := by
  let T := squareZeroExt B J
  let I := derivedRestriction (SquareZeroExt.proj B J)
  haveI : LineAlg.IsSupportedInMod (regularModule T) d :=
    ⟨fun n hn ↦ IsSupportedIn.grading_eq_bot (T := T) (d := d) n hn⟩
  -- Define the three families of abelian groups for `zero_of_exact_orbit_chase`:
  let L : ℕ → ℤ → Type (u + 1) := fun n s ↦
    (I.obj (D.E n) ⟶ (toDerivedCategory' T).obj (shift (regularModule T) s))
  let A : ℕ → ℤ → Type (u + 1) := fun n s ↦
    ((toDerivedCategory' B).obj (D.cofModel n) ⟶ (toDerivedCategory' B).obj (shift (regularModule B) s))
  let C : ℕ → ℤ → Type (u + 1) := fun n s ↦
    ((toDerivedCategory' B).obj (D.cofModel n) ⟶ (toDerivedCategory' B).obj (shift J.rightModule s))
  -- Map `ι n s : C n s →+ L n s`:
  let ι : ∀ n s, C n s →+ L n s := fun n s ↦
    { toFun := fun c ↦
        (D.inflateCofModelIso n).hom ≫
          (derivedInflateIso B J (D.cofModel n)).inv ≫
          I.map c ≫
          (derivedInflateIso B J (shift J.rightModule s)).hom ≫
          (toDerivedCategory' T).map
            ((DifferentialGradedModule.shiftFunctor T s).map (SquareZeroExt.idealIncl B J))
      map_zero' := by simp
      map_add' := fun c₁ c₂ ↦ by
        dsimp only [L, C]
        simp only [CategoryTheory.Functor.map_add, Preadditive.add_comp, Preadditive.comp_add] }
  -- Helper: on `(toDerivedCategory' B).map c_dg`, `ι n s` simplifies to `inflateFunctor.map c_dg ≫ idealIncl[s]`.
  have hι_map : ∀ (n : ℕ) (s : ℤ) (c_dg : D.cofModel n ⟶ shift J.rightModule s),
      ι n s ((toDerivedCategory' B).map c_dg) =
        (D.inflateCofModelIso n).hom ≫
          (toDerivedCategory' T).map
            ((SquareZeroExt.inflateFunctor B J).map c_dg ≫
              (DifferentialGradedModule.shiftFunctor T s).map (SquareZeroExt.idealIncl B J)) := by
    intro n s c_dg
    let f1 := (derivedInflateIso B J (D.cofModel n)).inv
    let f2 := (derivedRestriction (SquareZeroExt.proj B J)).map ((toDerivedCategory' B).map c_dg)
    let f3 := (derivedInflateIso B J (shift J.rightModule s)).hom
    let f4 := (toDerivedCategory' T).map
      ((DifferentialGradedModule.shiftFunctor T s).map (SquareZeroExt.idealIncl B J))
    let f2' := (toDerivedCategory' T).map ((SquareZeroExt.inflateFunctor B J).map c_dg)
    have hnat : f2 ≫ f3 = (derivedInflateIso B J (D.cofModel n)).hom ≫ f2' :=
      derivedInflateIso_naturality B J c_dg
    have hmid : (derivedInflateIso B J (D.cofModel n)).inv ≫ f2 ≫ f3 ≫ f4 = f2' ≫ f4 := by
      have s1 : (derivedInflateIso B J (D.cofModel n)).inv ≫ f2 ≫ f3 ≫ f4 =
          (derivedInflateIso B J (D.cofModel n)).inv ≫ (f2 ≫ f3) ≫ f4 :=
        congrArg ((derivedInflateIso B J (D.cofModel n)).inv ≫ ·) (Category.assoc f2 f3 f4).symm
      have s2 : (derivedInflateIso B J (D.cofModel n)).inv ≫ (f2 ≫ f3) ≫ f4 =
          (derivedInflateIso B J (D.cofModel n)).inv ≫
            ((derivedInflateIso B J (D.cofModel n)).hom ≫ f2') ≫ f4 :=
        congrArg (fun u ↦ (derivedInflateIso B J (D.cofModel n)).inv ≫ u ≫ f4) hnat
      have s3 : (derivedInflateIso B J (D.cofModel n)).inv ≫
            ((derivedInflateIso B J (D.cofModel n)).hom ≫ f2') ≫ f4 =
          ((derivedInflateIso B J (D.cofModel n)).inv ≫ (derivedInflateIso B J (D.cofModel n)).hom) ≫
            f2' ≫ f4 :=
        (congrArg ((derivedInflateIso B J (D.cofModel n)).inv ≫ ·) (Category.assoc _ _ _)).trans
          (Category.assoc _ _ _).symm
      have s4 : ((derivedInflateIso B J (D.cofModel n)).inv ≫
            (derivedInflateIso B J (D.cofModel n)).hom) ≫ f2' ≫ f4 = f2' ≫ f4 := by
        rw [Iso.inv_hom_id, Category.id_comp]; rfl
      exact s1.trans (s2.trans (s3.trans s4))
    have hmap : f2' ≫ f4 = (toDerivedCategory' T).map
        ((SquareZeroExt.inflateFunctor B J).map c_dg ≫
          (DifferentialGradedModule.shiftFunctor T s).map (SquareZeroExt.idealIncl B J)) :=
      (CategoryTheory.Functor.map_comp (toDerivedCategory' T) _ _).symm
    exact congrArg ((D.inflateCofModelIso n).hom ≫ ·) (hmid.trans hmap)
  -- Map `α n s : L n s →+ A n s × C n s`:
  let α : ∀ n s, L n s →+ A n s × C n s := fun n s ↦
    (homRestrictRegShiftEquiv B J ((toDerivedCategory' B).obj (D.cofModel n)) s).toAddMonoidHom.comp
      ((sqZeroDerivedHomEquiv B J (D.cofModel n) (D.cofModel_leftOrthogonal n)
          (shift (regularModule T) s)).toAddMonoidHom.comp
        { toFun := fun f ↦
            (toDerivedCategory' T).map (SquareZeroTensor.proj B J (D.cofModel n)) ≫
              (D.inflateCofModelIso n).inv ≫ f
          map_zero' := by simp
          map_add' := fun f₁ f₂ ↦ by
            dsimp only [L]
            simp only [Preadditive.comp_add] })
  -- Map `β n s : A n s × C n s →+ L (n + 1) s`:
  let β : ∀ n s, A n s × C n s →+ L (n + 1) s := fun n s ↦
    { toFun := fun p ↦
        (D.inflateCofModelStepIso n).hom ≫
          (toDerivedCategory' T).map (SquareZeroTensor.idealIncl B J (D.cofModel n)) ≫
          (sqZeroDerivedHomEquiv B J (D.cofModel n) (D.cofModel_leftOrthogonal n)
            (shift (regularModule T) s)).symm
            ((homRestrictRegShiftEquiv B J ((toDerivedCategory' B).obj (D.cofModel n)) s).symm p)
      map_zero' := by simp
      map_add' := fun p₁ p₂ ↦ by simp [Preadditive.comp_add] }
  -- Map `γ n s : L (n + 1) (s - 1) →+ L n s`:
  let eShT : ∀ s : ℤ, ((toDerivedCategory' T).obj (shift (regularModule T) s))⟦(-1 : ℤ)⟧ ≅
      (toDerivedCategory' T).obj (shift (regularModule T) (s - 1)) :=
    fun s ↦ dgShiftNegOneShiftIso (regularModule T) s
  let γ : ∀ n s, L (n + 1) (s - 1) →+ L n s := fun n s ↦
    { toFun := fun y ↦
        (D.inflateCofModelIso n).hom ≫
          shortExactδ' (SquareZeroTensor.shortExact B J (D.cofModel n)) ≫
          (((D.inflateCofModelStepIso n).inv ≫ y ≫ (eShT s).inv)⟦(1 : ℤ)⟧') ≫
          (shiftEquiv (derivedCategory' T) (1 : ℤ)).counitIso.hom.app _
      map_zero' := by simp
      map_add' := fun y₁ y₂ ↦ by
        dsimp only [L]
        simp only [Preadditive.add_comp, Preadditive.comp_add, CategoryTheory.Functor.map_add] }
  -- Construct the bijection `V n s : A n s ≃+ C (n + 1) s` induced by `derivedTensorFunctor J`:
  let eBJ : ∀ s : ℤ,
      (derivedTensorFunctor J).obj ((toDerivedCategory' B).obj (shift (regularModule B) s)) ≅
        (toDerivedCategory' B).obj (shift J.rightModule s) := fun s ↦
    derivedTensorObjIsoPlain J (shift (regularModule B) s)
      (leftOrthogonal_acyclic_toHomotopyCategory_shift_regularModule B s) ≪≫
      (toDerivedCategory' B).mapIso (tensorShiftRegularIso J s)
  let V_fun : ∀ n s, A n s →+ C (n + 1) s := fun n s ↦
    { toFun := fun a ↦
        (D.cofModelStepIso n).hom ≫
          (derivedTensorObjIsoPlain J (D.cofModel n) (D.cofModel_leftOrthogonal n)).inv ≫
          (derivedTensorFunctor J).map a ≫ (eBJ s).hom
      map_zero' := by simp
      map_add' := fun a₁ a₂ ↦ by
        dsimp only [A, C]
        simp only [CategoryTheory.Functor.map_add, Preadditive.add_comp, Preadditive.comp_add] }
  -- Prove `V_fun n s` is bijective from `D.hV n s`:
  have hV_bij : ∀ n s, Function.Bijective (V_fun n s) := by
    intro n s
    let eShB : ((toDerivedCategory' B).obj (regularModule B))⟦s⟧ ≅
        (toDerivedCategory' B).obj (shift (regularModule B) s) :=
      ((toDerivedCategory' B).commShiftIso s).symm.app (regularModule B)
    have hfact : ∀ a : A n s,
        V_fun n s a =
          (D.cofModelIso (n + 1)).symm.hom ≫ (D.eEstep n).hom ≫
            (derivedTensorFunctor J).map ((D.cofModelIso n).hom ≫ a ≫ eShB.inv) ≫
            (derivedTensorFunctor J).map eShB.hom ≫ (eBJ s).hom := by
      intro a
      change (D.cofModelStepIso n).hom ≫
        (derivedTensorObjIsoPlain J (D.cofModel n) (D.cofModel_leftOrthogonal n)).inv ≫
        (derivedTensorFunctor J).map a ≫ (eBJ s).hom = _
      dsimp only [cofModelStepIso, Iso.trans_hom, Functor.mapIso_hom]
      simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc ((derivedTensorFunctor J).map eShB.inv),
        ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    -- `a ↦ (D.cofModelIso n).hom ≫ a ≫ eShB.inv` is bijective, `hV n s` is bijective, and post/pre-comp by isos is bijective!
    have hpre : Function.Bijective (fun a : A n s ↦ (D.cofModelIso n).hom ≫ a ≫ eShB.inv) := by
      refine ⟨fun a₁ a₂ h ↦ ?_, fun u ↦ ⟨(D.cofModelIso n).inv ≫ u ≫ eShB.hom, by simp [Category.assoc]⟩⟩
      exact (cancel_mono eShB.inv).mp ((cancel_epi (D.cofModelIso n).hom).mp h)
    have hpost : Function.Bijective
        (fun w : (derivedTensorFunctor J).obj (D.E n) ⟶
            (derivedTensorFunctor J).obj (((toDerivedCategory' B).obj (regularModule B))⟦s⟧) ↦
          (D.cofModelIso (n + 1)).symm.hom ≫ (D.eEstep n).hom ≫ w ≫
            (derivedTensorFunctor J).map eShB.hom ≫ (eBJ s).hom) := by
      let eL := (D.cofModelIso (n + 1)).symm ≪≫ D.eEstep n
      let eR := (derivedTensorFunctor J).mapIso eShB ≪≫ eBJ s
      refine ⟨fun w₁ w₂ h ↦ ?_, fun v ↦ ⟨eL.inv ≫ v ≫ eR.inv, by
        dsimp only [eL, eR, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv]
        simp [Category.assoc]⟩⟩
      have h' : eL.hom ≫ w₁ ≫ eR.hom = eL.hom ≫ w₂ ≫ eR.hom := by
        simpa [eL, eR, Category.assoc] using h
      exact (cancel_mono eR.hom).mp ((cancel_epi eL.hom).mp h')
    have hcomp := hpost.comp ((D.hV n s).comp hpre)
    have hfun_eq : (V_fun n s : A n s → C (n + 1) s) =
        (fun w ↦ (D.cofModelIso (n + 1)).symm.hom ≫ (D.eEstep n).hom ≫ w ≫
          (derivedTensorFunctor J).map eShB.hom ≫ (eBJ s).hom) ∘
        (fun f ↦ (derivedTensorFunctor J).map f) ∘
        (fun a ↦ (D.cofModelIso n).hom ≫ a ≫ eShB.inv) := funext hfact
    rw [hfun_eq]
    exact hcomp
  let V : ∀ n s, A n s ≃+ C (n + 1) s := fun n s ↦ AddEquiv.ofBijective (V_fun n s) (hV_bij n s)
  -- Naturality of `V_fun` on a DG map `g : cofModel n ⟶ shift (regularModule B) s`:
  have hV_map : ∀ (n : ℕ) (s : ℤ) (g : D.cofModel n ⟶ shift (regularModule B) s),
      V n s ((toDerivedCategory' B).map g) =
        (D.cofModelStepIso n).hom ≫
          (toDerivedCategory' B).map ((tensorCompFunctor J).map g ≫ (tensorShiftRegularIso J s).hom) := by
    intro n s g
    dsimp only [V, AddEquiv.ofBijective_apply, V_fun, AddMonoidHom.coe_mk, ZeroHom.coe_mk, eBJ,
      Iso.trans_hom, Functor.mapIso_hom]
    have hnat : (derivedTensorFunctor J).map ((toDerivedCategory' B).map g) ≫
        (derivedTensorObjIsoPlain J (shift (regularModule B) s)
          (leftOrthogonal_acyclic_toHomotopyCategory_shift_regularModule B s)).hom =
        (derivedTensorObjIsoPlain J (D.cofModel n) (D.cofModel_leftOrthogonal n)).hom ≫
          (toDerivedCategory' B).map ((tensorCompFunctor J).map g) := by
      have h1 := (derivedTensorFunctorCounit J).naturality ((toHomotopyCategory B).map g)
      have h2 := (tensorCompFunctor_quotient J).inv.naturality g
      have h2' := congrArg (quasiIsomorphisms' B).Q.map h2
      have s1 : (derivedTensorFunctor J).map ((toDerivedCategory' B).map g) ≫
            (derivedTensorObjIsoPlain J (shift (regularModule B) s)
              (leftOrthogonal_acyclic_toHomotopyCategory_shift_regularModule B s)).hom =
          ((derivedTensorFunctor J).map ((quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map g)) ≫
            (derivedTensorFunctorCounit J).app ((toHomotopyCategory B).obj (shift (regularModule B) s))) ≫
            (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient J).inv.app (shift (regularModule B) s)) :=
        (Category.assoc _ _ _).symm
      have s2 : ((derivedTensorFunctor J).map ((quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map g)) ≫
            (derivedTensorFunctorCounit J).app ((toHomotopyCategory B).obj (shift (regularModule B) s))) ≫
            (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient J).inv.app (shift (regularModule B) s)) =
          ((derivedTensorFunctorCounit J).app ((toHomotopyCategory B).obj (D.cofModel n)) ≫
            (quasiIsomorphisms' B).Q.map ((tensorHomotopyFunctor J).map ((toHomotopyCategory B).map g))) ≫
            (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient J).inv.app (shift (regularModule B) s)) :=
        congrArg (· ≫ _) h1
      have s3 : ((derivedTensorFunctorCounit J).app ((toHomotopyCategory B).obj (D.cofModel n)) ≫
            (quasiIsomorphisms' B).Q.map ((tensorHomotopyFunctor J).map ((toHomotopyCategory B).map g))) ≫
            (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient J).inv.app (shift (regularModule B) s)) =
          (derivedTensorFunctorCounit J).app ((toHomotopyCategory B).obj (D.cofModel n)) ≫
            (quasiIsomorphisms' B).Q.map ((tensorHomotopyFunctor J).map ((toHomotopyCategory B).map g) ≫
              (tensorCompFunctor_quotient J).inv.app (shift (regularModule B) s)) :=
        (Category.assoc _ _ _).trans (congrArg _ ((quasiIsomorphisms' B).Q.map_comp _ _).symm)
      have s4 : (derivedTensorFunctorCounit J).app ((toHomotopyCategory B).obj (D.cofModel n)) ≫
            (quasiIsomorphisms' B).Q.map ((tensorHomotopyFunctor J).map ((toHomotopyCategory B).map g) ≫
              (tensorCompFunctor_quotient J).inv.app (shift (regularModule B) s)) =
          (derivedTensorFunctorCounit J).app ((toHomotopyCategory B).obj (D.cofModel n)) ≫
            (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient J).inv.app (D.cofModel n) ≫
              (toHomotopyCategory B).map ((tensorCompFunctor J).map g)) :=
        congrArg _ h2'
      have s5 : (derivedTensorFunctorCounit J).app ((toHomotopyCategory B).obj (D.cofModel n)) ≫
            (quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient J).inv.app (D.cofModel n) ≫
              (toHomotopyCategory B).map ((tensorCompFunctor J).map g)) =
          (derivedTensorObjIsoPlain J (D.cofModel n) (D.cofModel_leftOrthogonal n)).hom ≫
            (toDerivedCategory' B).map ((tensorCompFunctor J).map g) :=
        (congrArg _ ((quasiIsomorphisms' B).Q.map_comp _ _)).trans (Category.assoc _ _ _).symm
      exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
    have hinv := (derivedTensorObjIsoPlain J (D.cofModel n) (D.cofModel_leftOrthogonal n)).inv
    let lhs_mid := (derivedTensorFunctor J).map ((toDerivedCategory' B).map g) ≫
      (derivedTensorObjIsoPlain J (shift (regularModule B) s)
        (leftOrthogonal_acyclic_toHomotopyCategory_shift_regularModule B s)).hom
    let rhs_mid := (derivedTensorObjIsoPlain J (D.cofModel n) (D.cofModel_leftOrthogonal n)).hom ≫
      (toDerivedCategory' B).map ((tensorCompFunctor J).map g)
    have hstep : (derivedTensorObjIsoPlain J (D.cofModel n) (D.cofModel_leftOrthogonal n)).inv ≫
        (derivedTensorFunctor J).map ((toDerivedCategory' B).map g) ≫ (eBJ s).hom =
        (toDerivedCategory' B).map ((tensorCompFunctor J).map g ≫ (tensorShiftRegularIso J s).hom) := by
      have p1 : (derivedTensorObjIsoPlain J (D.cofModel n) (D.cofModel_leftOrthogonal n)).inv ≫
          (derivedTensorFunctor J).map ((toDerivedCategory' B).map g) ≫ (eBJ s).hom =
          (derivedTensorObjIsoPlain J (D.cofModel n) (D.cofModel_leftOrthogonal n)).inv ≫
          lhs_mid ≫ (toDerivedCategory' B).map (tensorShiftRegularIso J s).hom := by
        dsimp only [lhs_mid, eBJ, Iso.trans_hom, Functor.mapIso_hom]
        simp only [Category.assoc]
      have p2 : (derivedTensorObjIsoPlain J (D.cofModel n) (D.cofModel_leftOrthogonal n)).inv ≫
          lhs_mid ≫ (toDerivedCategory' B).map (tensorShiftRegularIso J s).hom =
          (derivedTensorObjIsoPlain J (D.cofModel n) (D.cofModel_leftOrthogonal n)).inv ≫
          rhs_mid ≫ (toDerivedCategory' B).map (tensorShiftRegularIso J s).hom :=
        congrArg (fun u ↦ (derivedTensorObjIsoPlain J (D.cofModel n) (D.cofModel_leftOrthogonal n)).inv ≫
          u ≫ (toDerivedCategory' B).map (tensorShiftRegularIso J s).hom) hnat
      have p3 : (derivedTensorObjIsoPlain J (D.cofModel n) (D.cofModel_leftOrthogonal n)).inv ≫
          rhs_mid ≫ (toDerivedCategory' B).map (tensorShiftRegularIso J s).hom =
          (toDerivedCategory' B).map ((tensorCompFunctor J).map g) ≫
            (toDerivedCategory' B).map (tensorShiftRegularIso J s).hom := by
        dsimp only [rhs_mid]
        rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]; rfl
      have p4 : (toDerivedCategory' B).map ((tensorCompFunctor J).map g) ≫
            (toDerivedCategory' B).map (tensorShiftRegularIso J s).hom =
          (toDerivedCategory' B).map ((tensorCompFunctor J).map g ≫ (tensorShiftRegularIso J s).hom) :=
        (CategoryTheory.Functor.map_comp (toDerivedCategory' B) _ _).symm
      exact p1.trans (p2.trans (p3.trans p4))
    exact congrArg ((D.cofModelStepIso n).hom ≫ ·) hstep
  -- Helper: every morphism in `A n s` or `C n s` lifts to a DG morphism (by left-orthogonality of `cofModel n`).
  have hrep_A : ∀ (n : ℕ) (s : ℤ) (a : A n s), ∃ g : D.cofModel n ⟶ shift (regularModule B) s,
      (toDerivedCategory' B).map g = a := by
    intro n s a
    obtain ⟨k, hk⟩ := (bijective_q_map_of_leftOrthogonal (D.cofModel_leftOrthogonal n) _).2 a
    obtain ⟨g, rfl⟩ := exists_hom_of_homotopy k
    exact ⟨g, hk⟩
  have hrep_C : ∀ (n : ℕ) (s : ℤ) (c : C n s), ∃ h : D.cofModel n ⟶ shift J.rightModule s,
      (toDerivedCategory' B).map h = c := by
    intro n s c
    obtain ⟨k, hk⟩ := (bijective_q_map_of_leftOrthogonal (D.cofModel_leftOrthogonal n) _).2 c
    obtain ⟨h, rfl⟩ := exists_hom_of_homotopy k
    exact ⟨h, hk⟩
  -- Check all hypotheses of `zero_of_exact_orbit_chase`:
  have h_ker_α : ∀ n s (x : L n s), α n s x = 0 → ∃ y : L (n + 1) (s - 1), γ n s y = x := by
    intro n s x hx
    have hproj0 : (toDerivedCategory' T).map (SquareZeroTensor.proj B J (D.cofModel n)) ≫
        (D.inflateCofModelIso n).inv ≫ x = 0 := by
      have h1 : (homRestrictRegShiftEquiv B J ((toDerivedCategory' B).obj (D.cofModel n)) s)
          (sqZeroDerivedHomEquiv B J (D.cofModel n) (D.cofModel_leftOrthogonal n)
            (shift (regularModule T) s)
            ((toDerivedCategory' T).map (SquareZeroTensor.proj B J (D.cofModel n)) ≫
              (D.inflateCofModelIso n).inv ≫ x)) = 0 := hx
      have h2 := (homRestrictRegShiftEquiv B J _ s).injective (h1.trans (map_zero _).symm)
      exact (sqZeroDerivedHomEquiv B J (D.cofModel n) (D.cofModel_leftOrthogonal n) _).injective
        (h2.trans (map_zero _).symm)
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ (SquareZeroTensor.isDistinguished B J (D.cofModel n))
      ((D.inflateCofModelIso n).inv ≫ x) hproj0
    let y : L (n + 1) (s - 1) :=
      (D.inflateCofModelStepIso n).hom ≫
        (shiftEquiv (derivedCategory' T) (1 : ℤ)).unitIso.hom.app _ ≫
        g⟦(-1 : ℤ)⟧' ≫ (eShT s).hom
    refine ⟨y, ?_⟩
    dsimp only [γ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, y]
    have hstep1 : (D.inflateCofModelStepIso n).inv ≫
        ((D.inflateCofModelStepIso n).hom ≫
          (shiftEquiv (derivedCategory' T) (1 : ℤ)).unitIso.hom.app _ ≫
          g⟦(-1 : ℤ)⟧' ≫ (eShT s).hom) ≫ (eShT s).inv =
        (shiftEquiv (derivedCategory' T) (1 : ℤ)).unitIso.hom.app _ ≫ g⟦(-1 : ℤ)⟧' := by
      rw [← Category.assoc ((D.inflateCofModelStepIso n).inv),
        ← Category.assoc ((D.inflateCofModelStepIso n).inv),
        Iso.inv_hom_id, Category.id_comp, Category.assoc, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
      rfl
    rw [hstep1, CategoryTheory.Functor.map_comp, Category.assoc]
    have htri : (((shiftEquiv (derivedCategory' T) (1 : ℤ)).unitIso.hom.app _)⟦(1 : ℤ)⟧') ≫
        (g⟦(-1 : ℤ)⟧')⟦(1 : ℤ)⟧' ≫ (shiftEquiv (derivedCategory' T) (1 : ℤ)).counitIso.hom.app _ = g := by
      have hnat := (shiftEquiv (derivedCategory' T) (1 : ℤ)).counitIso.hom.naturality g
      change (((shiftEquiv (derivedCategory' T) (1 : ℤ)).unitIso.hom.app _)⟦(1 : ℤ)⟧') ≫
          (((shiftEquiv (derivedCategory' T) (1 : ℤ)).inverse ⋙
            (shiftEquiv (derivedCategory' T) (1 : ℤ)).functor).map g ≫
            (shiftEquiv (derivedCategory' T) (1 : ℤ)).counitIso.hom.app _) = g
      rw [hnat, ← Category.assoc]
      have hlt := (shiftEquiv (derivedCategory' T) (1 : ℤ)).functor_unitIso_comp
        ((toDerivedCategory' T).obj (SquareZeroExt.inflate B J (tensorObj J (D.cofModel n))))
      simpa using congrArg (· ≫ g) hlt
    have hg' : shortExactδ' (SquareZeroTensor.shortExact B J (D.cofModel n)) ≫ g =
        (D.inflateCofModelIso n).inv ≫ x := hg.symm
    rw [htri, hg', ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have h_βα : ∀ n s (x : L n s), β n s (α n s x) = 0 := by
    intro n s x
    dsimp only [β, α, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom]
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    have h0 : (toDerivedCategory' T).map (SquareZeroTensor.idealIncl B J (D.cofModel n)) ≫
        (toDerivedCategory' T).map (SquareZeroTensor.proj B J (D.cofModel n)) = 0 :=
      comp_distTriang_mor_zero₁₂ _ (SquareZeroTensor.isDistinguished B J (D.cofModel n))
    have hassoc : (D.inflateCofModelStepIso n).hom ≫
        (toDerivedCategory' T).map (SquareZeroTensor.idealIncl B J (D.cofModel n)) ≫
        (toDerivedCategory' T).map (SquareZeroTensor.proj B J (D.cofModel n)) ≫
        (D.inflateCofModelIso n).inv ≫ x =
        (D.inflateCofModelStepIso n).hom ≫
        (((toDerivedCategory' T).map (SquareZeroTensor.idealIncl B J (D.cofModel n)) ≫
          (toDerivedCategory' T).map (SquareZeroTensor.proj B J (D.cofModel n))) ≫
          (D.inflateCofModelIso n).inv ≫ x) := by simp only [Category.assoc]
    rw [hassoc, h0, zero_comp, comp_zero]
  have h_γβ : ∀ n s (p : A n (s - 1) × C n (s - 1)), γ n s (β n (s - 1) p) = 0 := by
    intro n s p
    dsimp only [γ, β, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    let u := (sqZeroDerivedHomEquiv B J (D.cofModel n) (D.cofModel_leftOrthogonal n)
      (shift (regularModule T) (s - 1))).symm
      ((homRestrictRegShiftEquiv B J ((toDerivedCategory' B).obj (D.cofModel n)) (s - 1)).symm p)
    have hsimp : (D.inflateCofModelStepIso n).inv ≫
        ((D.inflateCofModelStepIso n).hom ≫
          (toDerivedCategory' T).map (SquareZeroTensor.idealIncl B J (D.cofModel n)) ≫ u) ≫
        (eShT s).inv =
        (toDerivedCategory' T).map (SquareZeroTensor.idealIncl B J (D.cofModel n)) ≫ u ≫ (eShT s).inv := by
      simp [Category.assoc]
    rw [hsimp, CategoryTheory.Functor.map_comp]
    have h0 : shortExactδ' (SquareZeroTensor.shortExact B J (D.cofModel n)) ≫
        ((toDerivedCategory' T).map (SquareZeroTensor.idealIncl B J (D.cofModel n)))⟦(1 : ℤ)⟧' = 0 :=
      comp_distTriang_mor_zero₃₁ _ (SquareZeroTensor.isDistinguished B J (D.cofModel n))
    have hassoc : (D.inflateCofModelIso n).hom ≫
        shortExactδ' (SquareZeroTensor.shortExact B J (D.cofModel n)) ≫
        (((toDerivedCategory' T).map (SquareZeroTensor.idealIncl B J (D.cofModel n)))⟦(1 : ℤ)⟧' ≫
          (u ≫ (eShT s).inv)⟦(1 : ℤ)⟧') ≫
        (shiftEquiv (derivedCategory' T) (1 : ℤ)).counitIso.hom.app _ =
        (D.inflateCofModelIso n).hom ≫
        ((shortExactδ' (SquareZeroTensor.shortExact B J (D.cofModel n)) ≫
          ((toDerivedCategory' T).map (SquareZeroTensor.idealIncl B J (D.cofModel n)))⟦(1 : ℤ)⟧') ≫
          (u ≫ (eShT s).inv)⟦(1 : ℤ)⟧' ≫
          (shiftEquiv (derivedCategory' T) (1 : ℤ)).counitIso.hom.app _) := by simp only [Category.assoc]
    rw [hassoc, h0, zero_comp, comp_zero]
  have h_αι : ∀ n s (c : C n s), α n s (ι n s c) = (0, c) := by
    intro n s c
    obtain ⟨c_dg, rfl⟩ := hrep_C n s c
    rw [hι_map]
    dsimp only [α, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    rw [← Category.assoc ((D.inflateCofModelIso n).inv), Iso.inv_hom_id, Category.id_comp,
      ← CategoryTheory.Functor.map_comp, sqZeroDerivedHomEquiv_apply_map,
      sqZeroRestrict_proj_comp_inflate_idealIncl, CategoryTheory.Functor.map_comp]
    have hzero : (0 : A n s) ≫ (toDerivedCategory' B).map (restrictRegShiftInclB B J s) +
        (toDerivedCategory' B).map c_dg ≫ (toDerivedCategory' B).map (restrictRegShiftInclJ B J s) =
        (toDerivedCategory' B).map c_dg ≫ (toDerivedCategory' B).map (restrictRegShiftInclJ B J s) := by
      rw [zero_comp, zero_add]
    rw [← hzero]
    exact (homRestrictRegShiftEquiv B J ((toDerivedCategory' B).obj (D.cofModel n)) s).apply_symm_apply
      (0, (toDerivedCategory' B).map c_dg)
  have h_β : ∀ n s (a : A n s) (c : C n s), β n s (a, c) = ι (n + 1) s (V n s a) := by
    intro n s a c
    obtain ⟨g, rfl⟩ := hrep_A n s a
    obtain ⟨h, rfl⟩ := hrep_C n s c
    rw [hV_map]
    dsimp only [β, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hsym : (homRestrictRegShiftEquiv B J ((toDerivedCategory' B).obj (D.cofModel n)) s).symm
        ((toDerivedCategory' B).map g, (toDerivedCategory' B).map h) =
        (toDerivedCategory' B).map (g ≫ restrictRegShiftInclB B J s + h ≫ restrictRegShiftInclJ B J s) := by
      change (toDerivedCategory' B).map g ≫ (toDerivedCategory' B).map (restrictRegShiftInclB B J s) +
          (toDerivedCategory' B).map h ≫ (toDerivedCategory' B).map (restrictRegShiftInclJ B J s) = _
      rw [CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    rw [hsym, sqZeroDerivedHomEquiv_symm_apply_map, ← CategoryTheory.Functor.map_comp,
      idealIncl_comp_sqZeroExtend_regShift]
    -- Compare with `ι (n + 1) s ((D.cofModelStepIso n).hom ≫ (toDerivedCategory' B).map (...))`:
    let k_dg : tensorObj J (D.cofModel n) ⟶ shift J.rightModule s :=
      (tensorCompFunctor J).map g ≫ (tensorShiftRegularIso J s).hom
    let f1 := (derivedInflateIso B J (D.cofModel (n + 1))).inv
    let f2 := I.map (D.cofModelStepIso n).hom
    let f3 := I.map ((toDerivedCategory' B).map k_dg)
    let f4 := (derivedInflateIso B J (shift J.rightModule s)).hom
    let f5 := (toDerivedCategory' T).map
      ((DifferentialGradedModule.shiftFunctor T s).map (SquareZeroExt.idealIncl B J))
    let f3' := (toDerivedCategory' T).map ((SquareZeroExt.inflateFunctor B J).map k_dg)
    have hnat : f3 ≫ f4 = (derivedInflateIso B J (tensorObj J (D.cofModel n))).hom ≫ f3' :=
      derivedInflateIso_naturality B J k_dg
    have hstep_eq : (D.inflateCofModelIso (n + 1)).hom ≫ f1 ≫ f2 ≫
        (derivedInflateIso B J (tensorObj J (D.cofModel n))).hom =
        (D.inflateCofModelStepIso n).hom := by
      dsimp only [inflateCofModelStepIso, inflateCofModelIso, Iso.trans_hom, Functor.mapIso_hom, f1, f2, I]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
    have hrhs : ι (n + 1) s ((D.cofModelStepIso n).hom ≫ (toDerivedCategory' B).map k_dg) =
        (D.inflateCofModelStepIso n).hom ≫ (toDerivedCategory' T).map
          ((SquareZeroExt.inflateFunctor B J).map k_dg ≫
            (DifferentialGradedModule.shiftFunctor T s).map (SquareZeroExt.idealIncl B J)) := by
      have q1 : ι (n + 1) s ((D.cofModelStepIso n).hom ≫ (toDerivedCategory' B).map k_dg) =
          (D.inflateCofModelIso (n + 1)).hom ≫ f1 ≫ (f2 ≫ f3) ≫ f4 ≫ f5 := by
        change (D.inflateCofModelIso (n + 1)).hom ≫ f1 ≫
          I.map ((D.cofModelStepIso n).hom ≫ (toDerivedCategory' B).map k_dg) ≫ f4 ≫ f5 = _
        rw [CategoryTheory.Functor.map_comp]
      have q2 : (D.inflateCofModelIso (n + 1)).hom ≫ f1 ≫ (f2 ≫ f3) ≫ f4 ≫ f5 =
          (D.inflateCofModelIso (n + 1)).hom ≫ f1 ≫ f2 ≫ (f3 ≫ f4) ≫ f5 := by
        simp only [Category.assoc]
      have q3 : (D.inflateCofModelIso (n + 1)).hom ≫ f1 ≫ f2 ≫ (f3 ≫ f4) ≫ f5 =
          (D.inflateCofModelIso (n + 1)).hom ≫ f1 ≫ f2 ≫
            ((derivedInflateIso B J (tensorObj J (D.cofModel n))).hom ≫ f3') ≫ f5 :=
        congrArg (fun u ↦ (D.inflateCofModelIso (n + 1)).hom ≫ f1 ≫ f2 ≫ u ≫ f5) hnat
      have q4 : (D.inflateCofModelIso (n + 1)).hom ≫ f1 ≫ f2 ≫
            ((derivedInflateIso B J (tensorObj J (D.cofModel n))).hom ≫ f3') ≫ f5 =
          ((D.inflateCofModelIso (n + 1)).hom ≫ f1 ≫ f2 ≫
            (derivedInflateIso B J (tensorObj J (D.cofModel n))).hom) ≫ f3' ≫ f5 := by
        have q4a : (D.inflateCofModelIso (n + 1)).hom ≫ f1 ≫ f2 ≫
              ((derivedInflateIso B J (tensorObj J (D.cofModel n))).hom ≫ f3') ≫ f5 =
            (D.inflateCofModelIso (n + 1)).hom ≫ f1 ≫ f2 ≫
              (derivedInflateIso B J (tensorObj J (D.cofModel n))).hom ≫ f3' ≫ f5 :=
          congrArg (fun u ↦ (D.inflateCofModelIso (n + 1)).hom ≫ f1 ≫ f2 ≫ u)
            (Category.assoc _ _ _)
        have q4b : ((D.inflateCofModelIso (n + 1)).hom ≫ f1 ≫ f2 ≫
              (derivedInflateIso B J (tensorObj J (D.cofModel n))).hom) ≫ f3' ≫ f5 =
            (D.inflateCofModelIso (n + 1)).hom ≫ f1 ≫ f2 ≫
              (derivedInflateIso B J (tensorObj J (D.cofModel n))).hom ≫ f3' ≫ f5 := by
          simp only [Category.assoc]
        exact q4a.trans q4b.symm
      have q5 : ((D.inflateCofModelIso (n + 1)).hom ≫ f1 ≫ f2 ≫
            (derivedInflateIso B J (tensorObj J (D.cofModel n))).hom) ≫ f3' ≫ f5 =
          (D.inflateCofModelStepIso n).hom ≫ f3' ≫ f5 :=
        congrArg (· ≫ f3' ≫ f5) hstep_eq
      have q6 : (D.inflateCofModelStepIso n).hom ≫ f3' ≫ f5 =
          (D.inflateCofModelStepIso n).hom ≫ (toDerivedCategory' T).map
            ((SquareZeroExt.inflateFunctor B J).map k_dg ≫
              (DifferentialGradedModule.shiftFunctor T s).map (SquareZeroExt.idealIncl B J)) :=
        congrArg ((D.inflateCofModelStepIso n).hom ≫ ·)
          (CategoryTheory.Functor.map_comp (toDerivedCategory' T) _ _).symm
      exact q1.trans (q2.trans (q3.trans (q4.trans (q5.trans q6))))
    exact hrhs.symm
  have h_L_neg : ∀ n s, ∃ m : ℕ, ∀ x : L (n + m) (s - m), x = 0 := by
    intro n s
    let m : ℕ := (s + (d : ℤ) + 1).toNat
    refine ⟨m, fun x ↦ ?_⟩
    have hm : s - (m : ℤ) < -(d : ℤ) := by omega
    have hsub := hom_inflate_supported_neg_eq_zero (D.hE_nonpos (n + m)) (regularModule T) (s - m) hm
    exact @Subsingleton.elim _ hsub x 0
  have hC0 : ∀ c : C 0 j, c = 0 := by
    intro c
    obtain ⟨h, rfl⟩ := hrep_C 0 j c
    let h' : D.P ⟶ shift J.rightModule j := h
    have hh0 : h' = 0 := by
      apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
      change h'.toFun x = 0
      induction x using DirectSum.Decomposition.inductionOn D.P.grading with
      | zero => exact map_zero h'.toFun
      | add x₁ x₂ h₁ h₂ =>
        rw [map_add, h₁, h₂, add_zero]
      | @homogeneous p x =>
        by_cases hp : p < D.infP
        · have hx0 : x.1 = 0 :=
            (Submodule.mem_bot k).mp (by rw [← D.hP_bot p hp]; exact x.2)
          rw [hx0, map_zero]
        · have hmem : h'.toFun x.1 ∈ (shift J.rightModule j).grading p := h'.map_grading p x.1 x.2
          have hbot : (shift J.rightModule j).grading p = ⊥ := by
            change J.rightModule.grading (p + j) = ⊥
            exact D.hJ_top (p + j) (by linarith)
          rw [hbot] at hmem
          exact hmem
    have hh0' : h = 0 := hh0
    rw [hh0', CategoryTheory.Functor.map_zero]
  have hL0 := zero_of_exact_orbit_chase ι α β γ V h_ker_α h_βα h_γβ h_αι h_β h_L_neg j hC0
  let e0 : I.obj (D.E 0) ≅ (toDerivedCategory' T).obj (SquareZeroExt.inflate B J D.P) :=
    D.inflateCofModelIso 0
  let eShReg : ((toDerivedCategory' T).obj (regularModule T))⟦j⟧ ≅
      (toDerivedCategory' T).obj (shift (regularModule T) j) :=
    ((toDerivedCategory' T).commShiftIso j).symm.app (regularModule T)
  refine subsingleton_of_forall_eq 0 fun f ↦ ?_
  have h0 : e0.hom ≫ f ≫ eShReg.hom = 0 := hL0 (e0.hom ≫ f ≫ eShReg.hom)
  exact (cancel_mono eShReg.hom).mp ((cancel_epi e0.hom).mp (by simpa [Category.assoc] using h0))

/-- **Claim 115 §3 (part 2)**: `Hom_{D(T)}(I P, T[k]) = 0` for all `k > 0`. -/
theorem hom_inflate_regular_pos_eq_zero (j : ℤ) (hj : 0 < j) :
    Subsingleton ((toDerivedCategory' (squareZeroExt B J)).obj (SquareZeroExt.inflate B J D.P) ⟶
      ((toDerivedCategory' (squareZeroExt B J)).obj (regularModule (squareZeroExt B J)))⟦j⟧) :=
  D.hom_inflate_regular_eq_zero_of_gap j (by linarith [D.hsupJ_infP])

/-- Degree-`0` vanishing: `Hom_{D(T)}(I P, T) = 0` whenever the degree separation is strict (`supJ < infP`). -/
theorem hom_inflate_regular_zero_eq_zero (hstrict : D.supJ < D.infP) :
    Subsingleton ((toDerivedCategory' (squareZeroExt B J)).obj (SquareZeroExt.inflate B J D.P) ⟶
      (toDerivedCategory' (squareZeroExt B J)).obj (regularModule (squareZeroExt B J))) := by
  have h0 := D.hom_inflate_regular_eq_zero_of_gap 0 (by linarith)
  let e0 := (shiftFunctorZero (derivedCategory' (squareZeroExt B J)) ℤ).app
    ((toDerivedCategory' (squareZeroExt B J)).obj (regularModule (squareZeroExt B J)))
  refine ⟨fun u v ↦ ?_⟩
  have h := @Subsingleton.elim _ h0 (u ≫ e0.inv) (v ≫ e0.inv)
  exact (cancel_mono e0.inv).mp h

/-- **Claim 115 §3 (part 3)**: `LineAlg.ofDG (SquareZeroExt.inflate B J D.P)` is NOT projective
over `LineAlg (squareZeroExt B J) d`. -/
theorem not_projective_ofDG_inflate [Module.Finite k D.P.M] :
    ¬ Module.Projective (LineAlg (squareZeroExt B J) d)
      (LineAlg.ofDG (T := squareZeroExt B J) (d := d) (SquareZeroExt.inflate B J D.P)) := by
  let T := squareZeroExt B J
  let Γ := LineAlg T d
  let I := derivedRestriction (SquareZeroExt.proj B J)
  let L := derivedTensorFunctor (DifferentialGraded.Bimodule.regular (SquareZeroExt.proj B J))
  let M : ModuleCat.{u} Γ := LineAlg.ofDG (T := T) (d := d) (SquareZeroExt.inflate B J D.P)
  intro hproj
  have _ : Module.Projective Γ M := hproj
  -- Step 1: `M` is finite-dimensional over `k`, hence finitely generated over `Γ`, so a retract of `Γ^m`.
  have hM_fin_k : @Module.Finite k M _ _ (Module.compHom M (algebraMap k Γ)) := by
    have hsmul : ∀ (c : k) (x : D.P.M),
        (algebraMap k Γ c • (⟨x⟩ : LineAlg.OfDG d (SquareZeroExt.inflate B J D.P))).val = c • x := by
      intro c x
      rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
      rfl
    let _ : Module k M := Module.compHom M (algebraMap k Γ)
    let e : D.P.M ≃ₗ[k] M :=
      { toFun := fun x ↦ ⟨x⟩
        invFun := fun x ↦ x.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun c x ↦ by
          apply LineAlg.OfDG.ext
          exact (hsmul c x).symm }
    exact Module.Finite.equiv e
  have hM_fin_Γ : Module.Finite Γ M := by
    let _ : Module k M := Module.compHom M (algebraMap k Γ)
    obtain ⟨s, hs⟩ := hM_fin_k.fg_top
    refine Module.Finite.of_fg_top ⟨s, ?_⟩
    rw [eq_top_iff]; intro x _
    have hx : x ∈ Submodule.span k (s : Set M) := by rw [hs]; trivial
    refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span hy) (zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ add_mem h₁ h₂) (fun c y _ hy ↦ ?_) hx
    exact Submodule.smul_mem _ (algebraMap k Γ c) hy
  obtain ⟨s, hs⟩ := hM_fin_Γ.fg_top
  classical
  let m : ℕ := s.card
  let eFin : Fin m ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let π : (Fin m → Γ) →ₗ[Γ] M :=
    { toFun := fun v ↦ ∑ i : Fin m, v i • (eFin i).1
      map_add' := fun v₁ v₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v ↦ by simp [Finset.smul_sum, mul_smul] }
  have hπ_surj : Function.Surjective π := by
    intro x
    have hx : x ∈ Submodule.span Γ (s : Set M) := hs ▸ trivial
    rw [Submodule.mem_span_finset] at hx
    obtain ⟨f, -, hf⟩ := hx
    refine ⟨fun i ↦ f (eFin i).1, ?_⟩
    change ∑ i : Fin m, f (eFin i).1 • (eFin i).1 = x
    rw [← hf]
    refine Finset.sum_bij (fun (i : Fin m) _ ↦ (eFin i).1)
      (fun i _ ↦ (eFin i).2)
      (fun i₁ _ i₂ _ h ↦ eFin.injective (Subtype.ext h))
      (fun y hy ↦ ⟨eFin.symm ⟨y, hy⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ ↦ rfl)
  obtain ⟨ι, hιπ⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
  -- Step 2: Apply the additive functor `F := toD T d ⋙ L : ModuleCat Γ ⥤ D(B)` to the retraction `M ⟶ Γ^m ⟶ M`.
  let F : ModuleCat.{u} Γ ⥤ derivedCategory' B := toD T d ⋙ L
  have hF_reg : Nonempty (F.obj (ModuleCat.of Γ Γ) ≅ (toDerivedCategory' B).obj (regularModule B)) := by
    let N := DifferentialGraded.Bimodule.regular (SquareZeroExt.proj B J)
    let e1 : (toD T d).obj (ModuleCat.of Γ Γ) ≅ (toDerivedCategory' T).obj (regularModule T) :=
      toDG_regular_iso_regularModule (T := T) (d := d)
    let e2 : L.obj ((toDerivedCategory' T).obj (regularModule T)) ≅
        (toDerivedCategory' B).obj (tensorObj N (regularModule T)) :=
      derivedTensorObjIsoPlain N (regularModule T) (leftOrthogonal_acyclic_toHomotopyCategory_regularModule T)
    let e3 : tensorObj N (regularModule T) ≅ regularModule B := (tensorRegularIso N).val
    exact ⟨L.mapIso e1 ≪≫ e2 ≪≫ (toDerivedCategory' B).mapIso e3⟩
  obtain ⟨eF_reg⟩ := hF_reg
  -- Therefore `Hom_{D(B)}(B, (F.obj (Fin m → Γ))⟦s⟧) = 0` for all `s < -d`!
  have hFm_vanish : ∀ s : ℤ, s < -(d : ℤ) →
      Subsingleton ((toDerivedCategory' B).obj (regularModule B) ⟶
        (F.obj (ModuleCat.of Γ (Fin m → Γ)))⟦s⟧) := by
    intro s hs
    have hreg_s := hom_regular_shift_eq_zero_of_lt_neg_d B d s hs
    let incl : Fin m → (ModuleCat.of Γ Γ ⟶ ModuleCat.of Γ (Fin m → Γ)) := fun i ↦
      ModuleCat.ofHom (LinearMap.single Γ (fun _ : Fin m ↦ Γ) i)
    let proj : Fin m → (ModuleCat.of Γ (Fin m → Γ) ⟶ ModuleCat.of Γ Γ) := fun i ↦
      ModuleCat.ofHom (LinearMap.proj i)
    have hsum_id : ∑ i : Fin m, proj i ≫ incl i = 𝟙 (ModuleCat.of Γ (Fin m → Γ)) := by
      have hhom_sum : ∀ (t : Finset (Fin m)),
          (∑ i ∈ t, proj i ≫ incl i).hom = ∑ i ∈ t, (proj i ≫ incl i).hom := by
        intro t
        induction t using Finset.cons_induction with
        | empty => rfl
        | cons a t ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact congrArg ((proj a ≫ incl a).hom + ·) ih
      apply ModuleCat.hom_ext; rw [hhom_sum]; apply LinearMap.ext; intro v; funext j
      rw [LinearMap.sum_apply, Finset.sum_apply]
      change (∑ i : Fin m, Pi.single i (v i) j) = v j
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro h; exact absurd (Finset.mem_univ j) h
    refine subsingleton_of_forall_eq 0 fun φ ↦ ?_
    have hFsum : ∑ i : Fin m, (F.map (proj i))⟦s⟧' ≫ (F.map (incl i))⟦s⟧' =
        𝟙 ((F.obj (ModuleCat.of Γ (Fin m → Γ)))⟦s⟧) := by
      calc ∑ i : Fin m, (F.map (proj i))⟦s⟧' ≫ (F.map (incl i))⟦s⟧'
          = ∑ i : Fin m, (F.map (proj i ≫ incl i))⟦s⟧' := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        _ = (F.map (∑ i : Fin m, proj i ≫ incl i))⟦s⟧' := by
              rw [CategoryTheory.Functor.map_sum, CategoryTheory.Functor.map_sum]
        _ = 𝟙 _ := by rw [hsum_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    have hzero_i : ∀ i : Fin m, φ ≫ (F.map (proj i))⟦s⟧' = 0 := by
      intro i
      have hsub : Subsingleton ((toDerivedCategory' B).obj (regularModule B) ⟶
          (F.obj (ModuleCat.of Γ Γ))⟦s⟧) := by
        refine ⟨fun u v ↦ ?_⟩
        have h := @Subsingleton.elim _ hreg_s (u ≫ eF_reg.hom⟦s⟧') (v ≫ eF_reg.hom⟦s⟧')
        exact (cancel_mono (eF_reg.hom⟦s⟧')).mp h
      exact @Subsingleton.elim _ hsub _ 0
    calc φ = φ ≫ 𝟙 _ := (Category.comp_id φ).symm
      _ = φ ≫ ∑ i : Fin m, (F.map (proj i))⟦s⟧' ≫ (F.map (incl i))⟦s⟧' := by rw [hFsum]
      _ = ∑ i : Fin m, (φ ≫ (F.map (proj i))⟦s⟧') ≫ (F.map (incl i))⟦s⟧' := by
            rw [Preadditive.comp_sum]; refine Finset.sum_congr rfl fun i _ ↦ (Category.assoc _ _ _).symm
      _ = 0 := by simp [hzero_i]
  -- Hence `Hom_{D(B)}(B, (L.obj (I.obj (D.E 0)))⟦s⟧) = 0` for all `s < -d`!
  let eL0 : L.obj (I.obj (D.E 0)) ≅ F.obj M :=
    L.mapIso (D.inflateCofModelIso 0 ≪≫
      (toDerivedCategory' T).mapIso (LineAlg.toDGOfDGIso (T := T) (d := d)
        (SquareZeroExt.inflate B J D.P)).symm)
  have hL0_vanish : ∀ s : ℤ, s < -(d : ℤ) →
      Subsingleton ((toDerivedCategory' B).obj (regularModule B) ⟶
        (L.obj (I.obj (D.E 0)))⟦s⟧) := by
    intro s hs
    have hsec : (F.map (ModuleCat.ofHom ι))⟦s⟧' ≫ (F.map (ModuleCat.ofHom π))⟦s⟧' = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      have h1 : ModuleCat.ofHom ι ≫ ModuleCat.ofHom π = 𝟙 M := by
        ext x; exact LinearMap.congr_fun hιπ x
      rw [h1, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    refine subsingleton_of_forall_eq 0 fun φ ↦ ?_
    have h0 : φ ≫ eL0.hom⟦s⟧' ≫ (F.map (ModuleCat.ofHom ι))⟦s⟧' = 0 :=
      @Subsingleton.elim _ (hFm_vanish s hs) _ 0
    have h1 : φ ≫ eL0.hom⟦s⟧' = 0 := by
      calc φ ≫ eL0.hom⟦s⟧' = (φ ≫ eL0.hom⟦s⟧') ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = (φ ≫ eL0.hom⟦s⟧') ≫ (F.map (ModuleCat.ofHom ι))⟦s⟧' ≫ (F.map (ModuleCat.ofHom π))⟦s⟧' := by
              rw [hsec]
        _ = (φ ≫ eL0.hom⟦s⟧' ≫ (F.map (ModuleCat.ofHom ι))⟦s⟧') ≫ (F.map (ModuleCat.ofHom π))⟦s⟧' := by
              simp only [Category.assoc]
        _ = 0 := by rw [h0, zero_comp]
    exact (cancel_mono (eL0.hom⟦s⟧')).mp (by rw [h1, zero_comp])
  -- Step 3: Retract chain `(L.obj (I.obj (D.E n)))⟦n⟧` is a retract of `L.obj (I.obj (D.E 0))`,
  -- and `D.E n` is a retract of `L.obj (I.obj (D.E n))`.
  have hRetractEn : ∀ n : ℕ, ∃ (i : D.E n ⟶ L.obj (I.obj (D.E n)))
      (p : L.obj (I.obj (D.E n)) ⟶ D.E n), i ≫ p = 𝟙 (D.E n) := by
    intro n
    obtain ⟨r, hr, ⟨eMT⟩⟩ := squareZeroTensor_proj_tensor_splitMono B J (D.cofModel n)
      (D.cofModel_leftOrthogonal n)
    let eB : D.E n ≅ L.obj ((toDerivedCategory' T).obj (squareZeroTensor B J (D.cofModel n))) :=
      D.cofModelIso n ≪≫ eMT.symm
    let eI : L.obj ((toDerivedCategory' T).obj (SquareZeroExt.inflate B J (D.cofModel n))) ≅
        L.obj (I.obj (D.E n)) := (L.mapIso (D.inflateCofModelIso n)).symm
    refine ⟨eB.hom ≫ L.map ((toDerivedCategory' T).map (SquareZeroTensor.proj B J (D.cofModel n))) ≫ eI.hom,
      eI.inv ≫ r ≫ eB.inv, ?_⟩
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (L.map _), hr, Category.id_comp, eB.hom_inv_id]
  have hRetractStep : ∀ n : ℕ, ∃ (i : (L.obj (I.obj (D.E (n + 1))))⟦(1 : ℤ)⟧ ⟶ L.obj (I.obj (D.E n)))
      (p : L.obj (I.obj (D.E n)) ⟶ (L.obj (I.obj (D.E (n + 1))))⟦(1 : ℤ)⟧),
      i ≫ p = 𝟙 _ := by
    intro n
    obtain ⟨r, hr, _⟩ := squareZeroTensor_proj_tensor_splitMono B J (D.cofModel n)
      (D.cofModel_leftOrthogonal n)
    let Δ := Triangle.mk
      ((toDerivedCategory' T).map (SquareZeroTensor.idealIncl B J (D.cofModel n)))
      ((toDerivedCategory' T).map (SquareZeroTensor.proj B J (D.cofModel n)))
      (shortExactδ' (SquareZeroTensor.shortExact B J (D.cofModel n)))
    have htri := L.map_distinguished Δ (SquareZeroTensor.isDistinguished B J (D.cofModel n))
    obtain ⟨s, hs⟩ := exists_retract_shift_of_retract_second htri hr
    let e1 : (L.obj (I.obj (D.E (n + 1))))⟦(1 : ℤ)⟧ ≅
        (L.obj ((toDerivedCategory' T).obj
          (SquareZeroExt.inflate B J (tensorObj J (D.cofModel n)))))⟦(1 : ℤ)⟧ :=
      (CategoryTheory.shiftFunctor (derivedCategory' B) (1 : ℤ)).mapIso
        (L.mapIso (D.inflateCofModelStepIso n))
    let e3 : L.obj ((toDerivedCategory' T).obj (SquareZeroExt.inflate B J (D.cofModel n))) ≅
        L.obj (I.obj (D.E n)) := (L.mapIso (D.inflateCofModelIso n)).symm
    refine ⟨e1.hom ≫ s ≫ e3.hom,
      e3.inv ≫ (L.mapTriangle.obj Δ).mor₃ ≫ e1.inv, ?_⟩
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc s, hs, Category.id_comp, e1.hom_inv_id]
  have hRetractChain : ∀ n : ℕ, ∃ (i : (L.obj (I.obj (D.E n)))⟦(n : ℤ)⟧ ⟶ L.obj (I.obj (D.E 0)))
      (p : L.obj (I.obj (D.E 0)) ⟶ (L.obj (I.obj (D.E n)))⟦(n : ℤ)⟧),
      i ≫ p = 𝟙 _ := by
    intro n
    induction n with
    | zero =>
      let e0 := (shiftFunctorZero (derivedCategory' B) ℤ).app (L.obj (I.obj (D.E 0)))
      exact ⟨e0.hom, e0.inv, e0.hom_inv_id⟩
    | succ n ih =>
      obtain ⟨i₁, p₁, h₁⟩ := ih
      obtain ⟨i₂, p₂, h₂⟩ := hRetractStep n
      let eAdd : (L.obj (I.obj (D.E (n + 1))))⟦((n + 1 : ℕ) : ℤ)⟧ ≅
          ((L.obj (I.obj (D.E (n + 1))))⟦(1 : ℤ)⟧)⟦(n : ℤ)⟧ :=
        (shiftFunctorAdd' (derivedCategory' B) (1 : ℤ) (n : ℤ) ((n + 1 : ℕ) : ℤ)
          (by push_cast; ring)).app _
      refine ⟨eAdd.hom ≫ i₂⟦(n : ℤ)⟧' ≫ i₁, p₁ ≫ p₂⟦(n : ℤ)⟧' ≫ eAdd.inv, ?_⟩
      simp only [Category.assoc]
      rw [← Category.assoc i₁, h₁, Category.id_comp, ← Category.assoc (i₂⟦(n : ℤ)⟧'),
        ← CategoryTheory.Functor.map_comp, h₂, CategoryTheory.Functor.map_id,
        Category.id_comp, eAdd.hom_inv_id]
  -- Step 4: Combine `hRetractEn (d + 1)` and `hRetractChain (d + 1)` with `D.hEd1_nonzero`!
  obtain ⟨j, hj_le, hj_non⟩ := D.hEd1_nonzero
  obtain ⟨iE, pE, hE⟩ := hRetractEn (d + 1)
  obtain ⟨iC, pC, hC⟩ := hRetractChain (d + 1)
  let s : ℤ := j - ((d + 1 : ℕ) : ℤ)
  have hs_lt : s < -(d : ℤ) := by omega
  let eShift : (D.E (d + 1))⟦j⟧ ≅ ((D.E (d + 1))⟦((d + 1 : ℕ) : ℤ)⟧)⟦s⟧ :=
    (shiftFunctorAdd' (derivedCategory' B) ((d + 1 : ℕ) : ℤ) s j (by dsimp [s]; ring)).app (D.E (d + 1))
  let iTot : (D.E (d + 1))⟦j⟧ ⟶ (L.obj (I.obj (D.E 0)))⟦s⟧ :=
    eShift.hom ≫ (iE⟦((d + 1 : ℕ) : ℤ)⟧')⟦s⟧' ≫ iC⟦s⟧'
  let pTot : (L.obj (I.obj (D.E 0)))⟦s⟧ ⟶ (D.E (d + 1))⟦j⟧ :=
    pC⟦s⟧' ≫ (pE⟦((d + 1 : ℕ) : ℤ)⟧')⟦s⟧' ≫ eShift.inv
  have hTot : iTot ≫ pTot = 𝟙 ((D.E (d + 1))⟦j⟧) := by
    dsimp only [iTot, pTot]
    simp only [Category.assoc]
    rw [← Category.assoc (iC⟦s⟧'), ← CategoryTheory.Functor.map_comp, hC,
      CategoryTheory.Functor.map_id, Category.id_comp,
      ← Category.assoc ((iE⟦((d + 1 : ℕ) : ℤ)⟧')⟦s⟧'),
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hE,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      eShift.hom_inv_id]
  apply hj_non
  refine subsingleton_of_forall_eq 0 fun φ ↦ ?_
  have h0 : φ ≫ iTot = 0 := @Subsingleton.elim _ (hL0_vanish s hs_lt) (φ ≫ iTot) 0
  calc φ = φ ≫ 𝟙 _ := (Category.comp_id φ).symm
    _ = φ ≫ (iTot ≫ pTot) := by rw [hTot]
    _ = (φ ≫ iTot) ≫ pTot := (Category.assoc _ _ _).symm
    _ = 0 := by rw [h0, zero_comp]

/-- **Main Theorem of Claim 115 §3**: Under the degree-gap orbit hypotheses over a field `k`,
`(LineAlg (squareZeroExt B J) d, LineAlg.ofDG (SquareZeroExt.inflate B J D.P))` is a
finite-dimensional counterexample to the Auslander–Reiten conjecture over `k`. -/
theorem degreeGapOrbit_arc_counterexample
    [Module.Finite k B.A] [Module.Finite k J.rightModule.M] [Module.Finite k D.P.M] :
    let T := squareZeroExt B J
    let Γ := LineAlg T d
    let M : ModuleCat.{u} Γ := LineAlg.ofDG (T := T) (d := d) (SquareZeroExt.inflate B J D.P)
    ¬ Module.Projective Γ M ∧
      ∀ n : ℕ, Subsingleton (Ext.{u} M M (n + 1)) ∧
        Subsingleton (Ext.{u} M (ModuleCat.of Γ Γ) (n + 1)) := by
  intro T Γ M
  have hTA_fin : Module.Finite k T.A := by
    let e : (B.A × J.rightModule.M) ≃ₗ[k] T.A :=
      { toFun := fun p ↦ ⟨p.1, p.2⟩
        invFun := fun t ↦ (t.fst, t.snd)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact Module.Finite.equiv e
  have hMfin : LineAlg.IsFiniteDimMod (T := T) (d := d) M := by
    have hsmul : ∀ (c : k) (x : D.P.M),
        (algebraMap k Γ c • (⟨x⟩ : LineAlg.OfDG d (SquareZeroExt.inflate B J D.P))).val = c • x := by
      intro c x
      rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
      rfl
    let _ : Module k M := Module.compHom M (algebraMap k Γ)
    let e : D.P.M ≃ₗ[k] M :=
      { toFun := fun x ↦ ⟨x⟩
        invFun := fun x ↦ x.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun c x ↦ by
          apply LineAlg.OfDG.ext
          exact (hsmul c x).symm }
    exact Module.Finite.equiv e
  have hΓfin : LineAlg.IsFiniteDimMod (T := T) (d := d) (ModuleCat.of Γ Γ) := by
    let _ : Module k Γ := Module.compHom Γ (algebraMap k Γ)
    let e : ((∀ i l : Fin (d + 1), T.grading ((l.val : ℤ) - (i.val : ℤ))) ×
        (∀ i l : Fin d, T.grading ((l.val : ℤ) - (i.val : ℤ)))) ≃ₗ[k] Γ :=
      { toFun := fun p ↦ ⟨p.1, p.2⟩
        invFun := fun a ↦ (a.pure, a.diff)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun c p ↦ by
          apply LineAlg.ext_val
          · intro i l
            change c • (p.1 i l).1 = (algebraMap k Γ c * ⟨p.1, p.2⟩).pVal i l
            rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; rfl
          · intro i l
            change c • (p.2 i l).1 = (algebraMap k Γ c * ⟨p.1, p.2⟩).qVal i l
            rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; rfl }
    have : ∀ n : ℤ, Module.Finite k (T.grading n) := fun n ↦
      Module.Finite.of_injective (T.grading n).subtype Subtype.val_injective
    exact Module.Finite.equiv e
  have hExt1 : ∀ Z : ModuleCat.{u} Γ,
      LineAlg.IsFiniteDimMod (T := T) (d := d) Z →
      LineAlg.IsAcyclicMod (T := T) (d := d) Z → Subsingleton (Ext.{u} M Z 1) :=
    fun Z _ hZac ↦ ext_one_acyclic_of_degreeGap D.supJ D.supP D.hgap D.hJ_top D.P
      D.hP_top D.hP_gsp D.hP_orth Z hZac
  have hCompM : ExtComparisonHolds (T := T) (d := d) M M :=
    extComparisonHolds_of_ext_one_acyclic M hMfin hExt1 M hMfin
  have hCompΓ : ExtComparisonHolds (T := T) (d := d) M (ModuleCat.of Γ Γ) :=
    extComparisonHolds_of_ext_one_acyclic M hMfin hExt1 (ModuleCat.of Γ Γ) hΓfin
  refine ⟨D.not_projective_ofDG_inflate, fun n ↦ ⟨?_, ?_⟩⟩
  · have hbij := hCompM.2 n
    have hder := D.hom_inflate_inflate_pos_eq_zero ((n + 1 : ℕ) : ℤ) (by positivity)
    let eM : (toD T d).obj M ≅ (toDerivedCategory' T).obj (SquareZeroExt.inflate B J D.P) :=
      (toDerivedCategory' T).mapIso
        (LineAlg.toDGOfDGIso (T := T) (d := d) (SquareZeroExt.inflate B J D.P))
    have hsubD : Subsingleton ((toD T d).obj M ⟶ ((toD T d).obj M)⟦((n + 1 : ℕ) : ℤ)⟧) := by
      refine ⟨fun u v ↦ ?_⟩
      have h := @Subsingleton.elim _ hder
        (eM.inv ≫ u ≫ eM.hom⟦((n + 1 : ℕ) : ℤ)⟧')
        (eM.inv ≫ v ≫ eM.hom⟦((n + 1 : ℕ) : ℤ)⟧')
      exact (cancel_mono (eM.hom⟦((n + 1 : ℕ) : ℤ)⟧')).mp
        ((cancel_epi eM.inv).mp (by simpa [Category.assoc] using h))
    exact ⟨fun a b ↦ hbij.1 (@Subsingleton.elim _ hsubD _ _)⟩
  · have hbij := hCompΓ.2 n
    have hder := D.hom_inflate_regular_pos_eq_zero ((n + 1 : ℕ) : ℤ) (by positivity)
    let eM : (toD T d).obj M ≅ (toDerivedCategory' T).obj (SquareZeroExt.inflate B J D.P) :=
      (toDerivedCategory' T).mapIso
        (LineAlg.toDGOfDGIso (T := T) (d := d) (SquareZeroExt.inflate B J D.P))
    let eΓ : (toD T d).obj (ModuleCat.of Γ Γ) ≅ (toDerivedCategory' T).obj (regularModule T) :=
      toDG_regular_iso_regularModule (T := T) (d := d)
    have hsubD : Subsingleton ((toD T d).obj M ⟶
        ((toD T d).obj (ModuleCat.of Γ Γ))⟦((n + 1 : ℕ) : ℤ)⟧) := by
      refine ⟨fun u v ↦ ?_⟩
      have h := @Subsingleton.elim _ hder
        (eM.inv ≫ u ≫ eΓ.hom⟦((n + 1 : ℕ) : ℤ)⟧')
        (eM.inv ≫ v ≫ eΓ.hom⟦((n + 1 : ℕ) : ℤ)⟧')
      exact (cancel_mono (eΓ.hom⟦((n + 1 : ℕ) : ℤ)⟧')).mp
        ((cancel_epi eM.inv).mp (by simpa [Category.assoc] using h))
    exact ⟨fun a b ↦ hbij.1 (@Subsingleton.elim _ hsubD _ _)⟩

end DegreeGapOrbitData

end DegreeGapOrbit

end IntegralARC.Line
