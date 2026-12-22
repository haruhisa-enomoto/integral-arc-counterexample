/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.PuncturedSquare.SquareMoveStep
public import IntegralARC.Lift.FieldFiberConservativity
public import IntegralARC.Kernel.FreeTwistedExtCompact
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorLeftPropertyP

/-! # Single-pin shuffle variation triangle (Lemma 4.3)

Given a two-quiver shuffle DG algebra `S = shuffleDGA2 D₁ D₂` where `D₁₀ ↪ D₁` is a pin-free
sub-DGA (`PinFreeSub`) and `D₂₀ ↪ D₂` is a single-pin extension (`SinglePinExt`) by a unique pin
arrow `η : v₅ ⟶ v₄` of degree `-1` with `d η = b ∈ D₂₀^0`, set `A := D₁ ⊗ D₂₀`,
`e₄ := ιR(e_{v₄})`, `e₅ := ιR(e_{v₅})`, and `η_S := ιR(η)`.

## Main definitions and results

1. **`RegularLeftDecomp` and K-flatness:** a weighted left-free-with-idempotents decomposition of
   a DGA map `φ : B.Hom S` implies `tensorObj (regular φ)` preserves acyclicity and
   quasi-isomorphisms (`TensorPreservesQuasiIso (regular φ)`).
2. **`PinFreeSub`, `SinglePinExt`, `KHead`, and decompositions:** splits `ShuffleIdx2` as a left
   `D₁₀`-module (`PinLeadingIdx`) and as a left `A`-module (`Fin n₁ × Fin n₂ ⊕ KHead`), yielding
   `TensorPreservesQuasiIso` for both `regular φ_A` and `cornerLeftBim` (`e₅ · S`).
3. **Variation short exact sequence:** for every right DG `S`-module `M`,
   `0 → (M · e₄ ⊗_{D₁₀} e₅ · S)[1] --[varAlpha]--> M|_A ⊗_A S --[varMu]--> M → 0`
   is strictly graded-`R`-split exact (via `varSec` and `varRet`), and `shortExactTriangle_map`
   turns any strict morphism of short exact sequences into a morphism of distinguished triangles
   in `derivedCategory'`.
-/

@[expose] public noncomputable section

namespace IntegralARC.PuncturedSquare

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open MulOpposite TauCeti TauCeti.PathAlgebra
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Lift IntegralARC.Kernel IntegralARC.ProjectiveLine
open scoped TensorProduct GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

local instance (priority := high) smVarAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) smVarModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

/-! ## Section 1: `RegularLeftDecomp` and K-flatness -/

section RegularLeft

variable {R : Type} [CommRing R]

private lemma sgn_sq_v (a : ℤ) : (a.negOnePow : ℤ) * (a.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- View a right DG `B`-module `M` as a DG `degreeZero R R`-module by forgetting the `B`-action,
shifted by `0`. -/
abbrev forgetToBaseMod {B : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} B) :
    DifferentialGradedModule.{0, 0, 0} (degreeZero R R) :=
  restrictScalars B.baseHom M

/-- Shift a DG `degreeZero R R`-module by `-k : ℤ` so that degree `m` equals the old degree
`m - k`. -/
abbrev shiftBaseMod (M : DifferentialGradedModule.{0, 0, 0} (degreeZero R R)) (k : ℤ) :
    DifferentialGradedModule.{0, 0, 0} (degreeZero R R) :=
  (DifferentialGradedModule.shiftFunctor (degreeZero R R) (-k)).obj M

private lemma homModule_val_ext_R {A B : DifferentialGradedAlgebra.{0, 0} R}
    (N : Bimodule A B) (M : DifferentialGradedModule.{0, 0, 0} B) (n : ℤ)
    {x y : (homPresentation N M).module.M}
    (hx : x ∈ (homPresentation N M).module.grading n)
    (hy : y ∈ (homPresentation N M).module.grading n)
    (h : ∀ b : N.rightModule.M,
      ((homPresentation N M).homogeneousEquiv n ⟨x, hx⟩).val b =
        ((homPresentation N M).homogeneousEquiv n ⟨y, hy⟩).val b) : x = y := by
  have heq : (⟨x, hx⟩ : (homPresentation N M).module.grading n) = ⟨y, hy⟩ :=
    (homPresentation N M).homogeneousEquiv n |>.injective (Subtype.ext (LinearMap.ext h))
  exact congrArg Subtype.val heq

private lemma homogeneousEquiv_congr_index_R {A B : DifferentialGradedAlgebra.{0, 0} R}
    (N : Bimodule A B) (M : DifferentialGradedModule.{0, 0, 0} B) {n m : ℤ} (hnm : n = m)
    (x : (homPresentation N M).module.M)
    (hx : x ∈ (homPresentation N M).module.grading n)
    (hy : x ∈ (homPresentation N M).module.grading m) (b : N.rightModule.M) :
    ((homPresentation N M).homogeneousEquiv n ⟨x, hx⟩).val b =
      ((homPresentation N M).homogeneousEquiv m ⟨x, hy⟩).val b := by
  subst hnm; rfl

/-- General `R`-linear grading-preserving lift of a balanced `R`-bilinear map out of `M × B`
to `(tensorObj (Bimodule.regular φ) M).M →ₗ[R] P.M` over any commutative ring `R`, via coinduction
`Hom_R(B, P)` and evaluation at `1 ∈ B^0`. -/
lemma exists_liftTensorGradedBilR {A B : DifferentialGradedAlgebra.{0, 0} R}
    (φ : A.Hom B) (M : DifferentialGradedModule.{0, 0, 0} A)
    (P : DifferentialGradedModule.{0, 0, 0} (degreeZero R R))
    (f : M.M →ₗ[R] B.A →ₗ[R] P.M)
    (hgr : ∀ (p q : ℤ) (x : M.M) (b : B.A), x ∈ M.grading p → b ∈ B.grading q →
      f x b ∈ P.grading (p + q))
    (hbal : ∀ (a : A.A) (x : M.M) (b : B.A),
      f (M.rmodule.smul (op a) x) b = f x (φ.toAlgebraHom a * b)) :
    ∃ F : (tensorObj (Bimodule.regular φ) M).M →ₗ[R] P.M,
      (∀ (n : ℤ) (z : (tensorObj (Bimodule.regular φ) M).M),
        z ∈ (tensorObj (Bimodule.regular φ) M).grading n → F z ∈ P.grading n) ∧
      (∀ (x : M.M) (b : B.A),
        F ((tensorPure (Bimodule.regular φ) M).toLinearMap x b) = f x b) := by
  let k0 := degreeZero R R
  let Qpres := homPresentation (regularRight B.baseHom) P
  let Q : DifferentialGradedModule.{0, 0, 0} B := Qpres.module
  have hrmod_k : ∀ (X : DifferentialGradedModule.{0, 0, 0} k0) (r : k0.A) (y : X.M),
      (letI := X.rmodule; op r • y) = (r : R) • y := fun X r y ↦ by
    letI := X.rmodule; letI := X.isScalarTower
    rw [show op r = (r : R) • (1 : MulOpposite k0.A) from by simp [Algebra.smul_def],
      smul_assoc, one_smul]
  have hQ_smul_all : ∀ (n m : ℤ) (g : Q.grading n) (b : B.grading m) (b' : B.A),
      (Qpres.homogeneousEquiv (n + m)
        ⟨Q.rmodule.smul (op (b : B.A)) g.1, Q.smul_mem n m g.1 b.1 g.2 b.2⟩).val b' =
      (Qpres.homogeneousEquiv n g).val (b.1 * b') := by
    intro n m g b b'
    induction b' using DirectSum.Decomposition.inductionOn B.grading with
    | zero => rw [mul_zero, map_zero, map_zero]
    | add u v hu hv => rw [mul_add, map_add, map_add, hu, hv]
    | @homogeneous p b' => exact Qpres.map_smul n m p g b b'
  let mkG0 (p : ℤ) (x : M.grading p) : HomogeneousMap k0 (regularRight B.baseHom).rightModule P p :=
    ⟨f x.1, fun q b hb ↦ by
        rw [show q + p = p + q by omega]; exact hgr p q x.1 b x.2 hb,
      fun r b ↦ by
        rw [hrmod_k (regularRight B.baseHom).rightModule r b, map_smul]
        exact (hrmod_k P r (f x.1 b)).symm⟩
  let g0 (p : ℤ) (x : M.grading p) : Q.grading p := (Qpres.homogeneousEquiv p).symm (mkG0 p x)
  have hg0_val : ∀ (p : ℤ) (x : M.grading p) (b' : B.A),
      (Qpres.homogeneousEquiv p (g0 p x)).val b' = f x.1 b' := fun p x b' ↦ by
    dsimp only [g0]; rw [LinearEquiv.apply_symm_apply]; rfl
  let gHom (p : ℤ) (x : M.grading p) :
      HomogeneousMap B (Bimodule.regular φ).rightModule Q (p + 0) :=
    ⟨{ toFun := fun (b : B.A) ↦ Q.rmodule.smul (op b) (g0 p x).1
       map_add' := fun (b₁ b₂ : B.A) ↦ by
         have h : Q.rmodule.smul (op (b₁ + b₂)) (g0 p x).1 =
             Q.rmodule.smul (op b₁) (g0 p x).1 + Q.rmodule.smul (op b₂) (g0 p x).1 := by
           rw [MulOpposite.op_add]; exact Q.rmodule.add_smul _ _ _
         exact h
       map_smul' := fun r (b : B.A) ↦ by
         letI := Q.rmodule; letI := Q.isScalarTower
         change op (r • b) • (g0 p x).1 = r • (op b • (g0 p x).1)
         rw [MulOpposite.op_smul, smul_assoc] },
      fun q (b : B.A) hb ↦ by
        rw [show q + (p + 0) = p + q by omega]
        exact Q.smul_mem p q (g0 p x).1 b (g0 p x).2 hb,
      fun (b₁ : B.A) (b₂ : (Bimodule.regular φ).rightModule.M) ↦ by
        let b₂' : B.A := b₂
        change Q.rmodule.smul (op (b₂' * b₁)) (g0 p x).1 =
          Q.rmodule.smul (op b₁) (Q.rmodule.smul (op b₂') (g0 p x).1)
        rw [MulOpposite.op_mul]; exact Q.rmodule.mul_smul _ _ _⟩
  let Rpres := homPresentation (Bimodule.regular φ) Q
  let curryComp (p : ℤ) : M.grading p →ₗ[R] Rpres.module.M :=
    { toFun := fun x ↦ ((Rpres.homogeneousEquiv (p + 0)).symm (gHom p x)).1
      map_add' := fun x₁ x₂ ↦ by
        rw [← Submodule.coe_add, ← map_add]
        refine congrArg (fun t ↦ ((Rpres.homogeneousEquiv (p + 0)).symm t).1)
          (Subtype.ext (LinearMap.ext fun (b : B.A) ↦ ?_))
        have hsum : g0 p (x₁ + x₂) = g0 p x₁ + g0 p x₂ := by
          apply (Qpres.homogeneousEquiv p).injective; rw [map_add]
          apply Subtype.ext; apply LinearMap.ext; intro (b' : B.A)
          change (Qpres.homogeneousEquiv p (g0 p (x₁ + x₂))).val b' =
            (Qpres.homogeneousEquiv p (g0 p x₁)).val b' + (Qpres.homogeneousEquiv p (g0 p x₂)).val b'
          rw [hg0_val, hg0_val, hg0_val, Submodule.coe_add, map_add, LinearMap.add_apply]
        change Q.rmodule.smul (op b) (g0 p (x₁ + x₂)).1 =
          Q.rmodule.smul (op b) (g0 p x₁).1 + Q.rmodule.smul (op b) (g0 p x₂).1
        rw [hsum, Submodule.coe_add]; exact Q.rmodule.smul_add _ _ _
      map_smul' := fun r x ↦ by
        rw [← Submodule.coe_smul_of_tower, ← map_smul]
        refine congrArg (fun t ↦ ((Rpres.homogeneousEquiv (p + 0)).symm t).1)
          (Subtype.ext (LinearMap.ext fun (b : B.A) ↦ ?_))
        have hsm : g0 p (r • x) = r • g0 p x := by
          apply (Qpres.homogeneousEquiv p).injective; rw [map_smul]
          apply Subtype.ext; apply LinearMap.ext; intro (b' : B.A)
          change (Qpres.homogeneousEquiv p (g0 p (r • x))).val b' =
            r • (Qpres.homogeneousEquiv p (g0 p x)).val b'
          rw [hg0_val, hg0_val, Submodule.coe_smul_of_tower, map_smul, LinearMap.smul_apply]
        change Q.rmodule.smul (op b) (g0 p (r • x)).1 = r • Q.rmodule.smul (op b) (g0 p x).1
        rw [hsm, Submodule.coe_smul_of_tower]
        letI := Q.rmodule; letI := Q.isScalarTower
        exact smul_comm (op b) r _ }
  let curryLin : M.M →ₗ[R] Rpres.module.M :=
    (DirectSum.toModule R ℤ _ curryComp).comp (DirectSum.decomposeLinearEquiv M.grading).toLinearMap
  have hcurry_apply : ∀ (p : ℤ) (x : M.grading p), curryLin x.1 = (curryComp p) x := fun p x ↦ by
    change DirectSum.toModule R ℤ _ curryComp (DirectSum.decompose M.grading x.1) = _
    rw [DirectSum.decompose_of_mem M.grading x.2, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  have hcurry_mem : ∀ (p : ℤ) (x : M.M) (hx : x ∈ M.grading p), curryLin x ∈ Rpres.module.grading (p + 0) :=
    fun p x hx ↦ by rw [hcurry_apply p ⟨x, hx⟩]; exact ((Rpres.homogeneousEquiv (p + 0)).symm _).2
  have hcurry_smul : ∀ (a : A.A) (x : M.M),
      curryLin (M.rmodule.smul (op a) x) = Rpres.module.rmodule.smul (op a) (curryLin x) := by
    intro a x
    induction x using DirectSum.Decomposition.inductionOn M.grading with
    | zero =>
      letI := M.rmodule; letI := Rpres.module.rmodule
      change curryLin (op a • 0) = op a • curryLin 0
      rw [smul_zero, map_zero, smul_zero]
    | add x₁ x₂ h₁ h₂ =>
      letI := M.rmodule; letI := Rpres.module.rmodule
      change curryLin (op a • (x₁ + x₂)) = op a • curryLin (x₁ + x₂)
      rw [smul_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) h₁ h₂
    | @homogeneous p x =>
      induction a using DirectSum.Decomposition.inductionOn A.grading with
      | zero =>
        letI := M.rmodule; letI := Rpres.module.rmodule
        change curryLin (op (0 : A.A) • x.1) = op (0 : A.A) • curryLin x.1
        rw [MulOpposite.op_zero, zero_smul, map_zero, zero_smul]
      | add a₁ a₂ h₁ h₂ =>
        letI := M.rmodule; letI := Rpres.module.rmodule
        change curryLin (op (a₁ + a₂) • x.1) = op (a₁ + a₂) • curryLin x.1
        rw [MulOpposite.op_add, add_smul, map_add, add_smul]; exact congrArg₂ (· + ·) h₁ h₂
      | @homogeneous m a =>
        have hsm : M.rmodule.smul (op a.1) x.1 ∈ M.grading (p + m) := M.smul_mem p m x.1 a.1 x.2 a.2
        have hL := hcurry_mem (p + m) _ hsm
        have hR0 := Rpres.module.smul_mem (p + 0) m (curryLin x.1) a.1 (hcurry_mem p x.1 x.2) a.2
        have hR : Rpres.module.rmodule.smul (op a.1) (curryLin x.1) ∈ Rpres.module.grading (p + m + 0) := by
          rwa [show p + 0 + m = p + m + 0 by omega] at hR0
        refine homModule_val_ext_R (Bimodule.regular φ) Q (p + m + 0) hL hR fun (b : B.A) ↦ ?_
        let fL : B.A →ₗ[R] Q.M := (Rpres.homogeneousEquiv (p + m + 0) ⟨curryLin _, hL⟩).val
        let fR : B.A →ₗ[R] Q.M := (Rpres.homogeneousEquiv (p + m + 0) ⟨_, hR⟩).val
        change fL b = fR b
        induction b using DirectSum.Decomposition.inductionOn B.grading with
        | zero => rw [map_zero fL, map_zero fR]
        | add b₁ b₂ h₁ h₂ => rw [map_add fL, map_add fR, h₁, h₂]
        | @homogeneous q b =>
          have hlhs : fL b.1 = Q.rmodule.smul (op b.1) (g0 (p + m) ⟨_, hsm⟩).1 := by
            have h1 : (⟨curryLin _, hL⟩ : Rpres.module.grading (p + m + 0)) =
                (Rpres.homogeneousEquiv (p + m + 0)).symm (gHom (p + m) ⟨_, hsm⟩) :=
              Subtype.ext (hcurry_apply (p + m) ⟨_, hsm⟩)
            dsimp only [fL]; rw [h1, LinearEquiv.apply_symm_apply]; rfl
          have hrhs : fR b.1 = Q.rmodule.smul (op (φ.toAlgebraHom a.1 * b.1)) (g0 p x).1 := by
            refine (homogeneousEquiv_congr_index_R (Bimodule.regular φ) Q
              (show p + m + 0 = p + 0 + m by omega) _ hR hR0 b.1).trans ?_
            letI := Rpres.module.rmodule
            refine ((homPresentation (Bimodule.regular φ) Q).map_smul (p + 0) m q
              ⟨curryLin x.1, hcurry_mem p x.1 x.2⟩ a b).trans ?_
            have h1 : (⟨curryLin x.1, hcurry_mem p x.1 x.2⟩ : Rpres.module.grading (p + 0)) =
                (Rpres.homogeneousEquiv (p + 0)).symm (gHom p x) :=
              Subtype.ext (hcurry_apply p x)
            have hact : ((show B.grading (q + m) from ((Bimodule.regular φ).leftAction.val.action m a).v
                q (q + m) (by omega) b) : B.A) = φ.toAlgebraHom a.1 * b.1 :=
              regularBimoduleStructure_action φ m q a b
            rw [h1, LinearEquiv.apply_symm_apply]
            exact congrArg (gHom p x).val hact
          rw [hlhs, hrhs]
          have hmul : Q.rmodule.smul (op (φ.toAlgebraHom a.1 * b.1)) (g0 p x).1 =
              Q.rmodule.smul (op b.1) (Q.rmodule.smul (op (φ.toAlgebraHom a.1)) (g0 p x).1) :=
            (congrArg (fun u ↦ Q.rmodule.smul u (g0 p x).1) (MulOpposite.op_mul _ _)).trans
              (Q.rmodule.mul_smul _ _ _)
          refine Eq.trans ?_ hmul.symm
          have hg0_eq : g0 (p + m) ⟨_, hsm⟩ =
              ⟨Q.rmodule.smul (op (φ.toAlgebraHom a.1)) (g0 p x).1,
                Q.smul_mem p m (g0 p x).1 _ (g0 p x).2 (φ.map_grading m a.1 a.2)⟩ := by
            apply (Qpres.homogeneousEquiv (p + m)).injective
            apply Subtype.ext; apply LinearMap.ext; intro b'
            rw [hg0_val (p + m) ⟨_, hsm⟩ b',
              hQ_smul_all p m (g0 p x) ⟨_, φ.map_grading m a.1 a.2⟩ b',
              hg0_val p x, hbal a.1 x.1 b']
          exact congrArg (fun u : Q.M ↦ Q.rmodule.smul (op b.1) u) (congrArg Subtype.val hg0_eq)
  obtain ⟨e, hpure, _⟩ := exists_tensorHomComplexIso (Bimodule.regular φ) M Q
  let ψ : HomogeneousMap B (tensorObj (Bimodule.regular φ) M) Q 0 :=
    (e 0).symm ⟨curryLin, hcurry_mem, hcurry_smul⟩
  let oneB : (regularRight B.baseHom).rightModule.M := (1 : B.A)
  let eval1 : Q.M →ₗ[R] P.M :=
    (DirectSum.toModule R ℤ P.M fun n ↦
      { toFun := fun g ↦ (Qpres.homogeneousEquiv n g).val oneB
        map_add' := fun g₁ g₂ ↦ by rw [map_add]; rfl
        map_smul' := fun r g ↦ by rw [map_smul]; rfl }).comp
      (DirectSum.decomposeLinearEquiv Q.grading).toLinearMap
  have heval1 : ∀ (n : ℤ) (g : Q.grading n), eval1 g.1 = (Qpres.homogeneousEquiv n g).val oneB :=
    fun n g ↦ by
      change DirectSum.toModule R ℤ P.M _ (DirectSum.decompose Q.grading g.1) = _
      rw [DirectSum.decompose_of_mem Q.grading g.2, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]; rfl
  refine ⟨eval1.comp ψ.val, fun n z hz ↦ ?_, fun x b ↦ ?_⟩
  · have hψz : ψ.val z ∈ Q.grading (n + 0) := ψ.2.1 n z hz
    rw [add_zero] at hψz
    rw [LinearMap.comp_apply, heval1 n ⟨ψ.val z, hψz⟩]
    have h1B : oneB ∈ (regularRight B.baseHom).rightModule.grading 0 :=
      (SetLike.GradedOne.one_mem : (1 : B.A) ∈ B.grading 0)
    have h := (Qpres.homogeneousEquiv n ⟨ψ.val z, hψz⟩).2.1 0 oneB h1B
    rwa [zero_add] at h
  · induction x using DirectSum.Decomposition.inductionOn M.grading with
    | zero => rw [map_zero, LinearMap.zero_apply, map_zero, map_zero, LinearMap.zero_apply]
    | add x₁ x₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, map_add, LinearMap.add_apply]
    | @homogeneous p x =>
      let f1 : B.A →ₗ[R] P.M :=
        (eval1.comp ψ.val).comp ((tensorPure (Bimodule.regular φ) M).toLinearMap x.1)
      let f2 : B.A →ₗ[R] P.M := f x.1
      change f1 b = f2 b
      induction b using DirectSum.Decomposition.inductionOn B.grading with
      | zero => rw [map_zero f1, map_zero f2]
      | add b₁ b₂ h₁ h₂ => rw [map_add f1, map_add f2, h₁, h₂]
      | @homogeneous q b =>
        have h1 := hpure 0 p ψ x.1 x.2 b.1
        have hinv : e 0 ψ = ⟨curryLin, hcurry_mem, hcurry_smul⟩ := LinearEquiv.apply_symm_apply (e 0) _
        rw [hinv] at h1
        have h2 : (⟨curryLin x.1, hcurry_mem p x.1 x.2⟩ : Rpres.module.grading (p + 0)) =
            (Rpres.homogeneousEquiv (p + 0)).symm (gHom p x) := Subtype.ext (hcurry_apply p x)
        rw [h2, LinearEquiv.apply_symm_apply] at h1
        have h3 : ψ.val ((tensorPure (Bimodule.regular φ) M).toLinearMap x.1 b.1) =
            Q.rmodule.smul (op b.1) (g0 p x).1 := h1.symm
        change eval1 (ψ.val ((tensorPure (Bimodule.regular φ) M).toLinearMap x.1 b.1)) = f x.1 b.1
        rw [h3, heval1 (p + q) ⟨Q.rmodule.smul (op b.1) (g0 p x).1, Q.smul_mem p q (g0 p x).1 b.1 (g0 p x).2 b.2⟩,
          hQ_smul_all p q (g0 p x) b 1, mul_one, hg0_val p x b.1]

/-- A weighted left `B`-module decomposition of `S` (along `φ : B.Hom S`) into summands
`B · idem u · gen u` with strictly weight-lowering differential on the generators. -/
structure RegularLeftDecomp {B S : DifferentialGradedAlgebra.{0, 0} R}
    (φ : B.Hom S) (ι : Type) [DecidableEq ι] where
  wt : ι → ℕ
  deg : ι → ℤ
  idem : ι → B.A
  idem_mem : ∀ u, idem u ∈ B.grading 0
  idem_d : ∀ u, B.d (idem u) = 0
  idem_idem : ∀ u, idem u * idem u = idem u
  gen : ι → S.A
  gen_mem : ∀ u, gen u ∈ S.grading (deg u)
  idem_gen : ∀ u, φ.toAlgebraHom (idem u) * gen u = gen u
  coord : ι → S.A →ₗ[R] B.A
  coord_mem : ∀ u (m : ℤ) (s : S.A), s ∈ S.grading m → coord u s ∈ B.grading (m - deg u)
  coord_left : ∀ u (b : B.A) (s : S.A), coord u (φ.toAlgebraHom b * s) = b * coord u s
  coord_expand : ∀ s : S.A, ∃ F : Finset ι, s = ∑ u ∈ F, φ.toAlgebraHom (coord u s) * gen u
  coord_gen : ∀ u v, coord u (gen v) = if u = v then idem u else 0
  coord_d_ge : ∀ u v, wt v ≤ wt u → coord u (S.d (gen v)) = 0

lemma tensorPure_balance_regular {B S : DifferentialGradedAlgebra.{0, 0} R}
    (φ : B.Hom S) (M : DifferentialGradedModule.{0, 0, 0} B)
    (x : M.M) (b : B.A) (s : S.A) :
    (tensorPure (regular φ) M).toLinearMap (M.rmodule.smul (op b) x) s =
      (tensorPure (regular φ) M).toLinearMap x (φ.toAlgebraHom b * s) := by
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero =>
    rw [show M.rmodule.smul (op b) 0 = 0 from M.rmodule.smul_zero _,
      map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  | add x₁ x₂ h₁ h₂ =>
    rw [show M.rmodule.smul (op b) (x₁ + x₂) = M.rmodule.smul (op b) x₁ + M.rmodule.smul (op b) x₂ from
        M.rmodule.smul_add _ _ _]
    have hl := congrArg (fun g : (regular φ).rightModule.M →ₗ[R] _ ↦ g s)
      ((tensorPure (regular φ) M).toLinearMap.map_add (M.rmodule.smul (op b) x₁) (M.rmodule.smul (op b) x₂))
    have hr := congrArg (fun g : (regular φ).rightModule.M →ₗ[R] _ ↦ g (φ.toAlgebraHom b * s))
      ((tensorPure (regular φ) M).toLinearMap.map_add x₁ x₂)
    exact hl.trans ((congrArg₂ (· + ·) h₁ h₂).trans hr.symm)
  | @homogeneous p x =>
    induction b using DirectSum.Decomposition.inductionOn B.grading with
    | zero =>
      rw [MulOpposite.op_zero, show M.rmodule.smul 0 x.1 = 0 from M.rmodule.zero_smul _,
        map_zero, LinearMap.zero_apply, map_zero, zero_mul, map_zero]
    | add b₁ b₂ h₁ h₂ =>
      rw [MulOpposite.op_add,
        show M.rmodule.smul (op b₁ + op b₂) x.1 = M.rmodule.smul (op b₁) x.1 + M.rmodule.smul (op b₂) x.1 from
          M.rmodule.add_smul _ _ _,
        map_add, LinearMap.add_apply, h₁, h₂, map_add, add_mul, map_add]
    | @homogeneous n b =>
      induction s using DirectSum.Decomposition.inductionOn S.grading with
      | zero => rw [map_zero, mul_zero, map_zero]
      | add s₁ s₂ h₁ h₂ => rw [map_add, h₁, h₂, mul_add, map_add]
      | @homogeneous q s =>
        exact ((tensorPure (regular φ) M).balance p q n x s b).trans
          (congrArg ((tensorPure (regular φ) M).toLinearMap x.1)
            (regularBimoduleStructure_action φ n q b s))

/-- If `φ : B.Hom S` admits a `RegularLeftDecomp`, then `tensorObj (regular φ) M` is acyclic
whenever `M` is acyclic. -/
theorem acyclic_tensorObj_of_regularLeftDecomp {B S : DifferentialGradedAlgebra.{0, 0} R}
    {φ : B.Hom S} {ι : Type} [DecidableEq ι] (W : RegularLeftDecomp φ ι)
    (M : DifferentialGradedModule.{0, 0, 0} B) (hM : M.toCochainComplex.Acyclic) :
    (tensorObj (regular φ) M).toCochainComplex.Acyclic := by
  classical
  let P := regular φ
  let E := tensorObj P M
  let _ := M.rmodule
  have hpure_d : ∀ (p : ℤ) (x : M.M), x ∈ M.grading p → ∀ (s : S.A),
      E.d ((tensorPure P M).toLinearMap x s) =
        (tensorPure P M).toLinearMap (M.d x) s +
          (p.negOnePow : ℤ) • (tensorPure P M).toLinearMap x (S.d s) := fun p x hx s ↦
    (tensorPure P M).map_d p ⟨x, hx⟩ s
  -- Build coordinate projections `coordM u : E.M →ₗ[R] M.M` via `exists_liftTensorGradedBil`.
  have hcoordM_ex : ∀ u : ι, ∃ f : E.M →ₗ[R] M.M,
      (∀ (n : ℤ) (z : E.M), z ∈ E.grading n → f z ∈ M.grading (n - W.deg u)) ∧
      (∀ (x : M.M) (s : S.A), f ((tensorPure P M).toLinearMap x s) = op (W.coord u s) • x) := by
    intro u
    let T0 := forgetToBaseMod M
    let bil : M.M →ₗ[R] S.A →ₗ[R] M.M :=
      { toFun := fun x ↦
          { toFun := fun s ↦ op (W.coord u s) • x
            map_add' := fun s₁ s₂ ↦ by rw [map_add, MulOpposite.op_add, add_smul]
            map_smul' := fun r s ↦ by
              letI := M.rmodule; letI := M.isScalarTower
              rw [map_smul, MulOpposite.op_smul]; exact smul_assoc r (op (W.coord u s)) x }
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun s ↦ smul_add _ _ _
        map_smul' := fun r x ↦ LinearMap.ext fun s ↦ by
          letI := M.rmodule; letI := M.isScalarTower
          exact smul_comm (op (W.coord u s)) r x }
    obtain ⟨f, hf_gr, hf_pure⟩ := exists_liftTensorGradedBilR φ M (shiftBaseMod T0 (W.deg u)) bil
      (fun p q x s hx hs ↦ by
        change op (W.coord u s) • x ∈ M.grading (p + q + -W.deg u)
        have hm := M.smul_mem p (q - W.deg u) x (W.coord u s) hx (W.coord_mem u q s hs)
        exact (show p + (q - W.deg u) = p + q + -W.deg u by omega) ▸ hm)
      (fun b x s ↦ by
        change op (W.coord u s) • (op b • x) = op (W.coord u (φ.toAlgebraHom b * s)) • x
        rw [W.coord_left, MulOpposite.op_mul, mul_smul])
    exact ⟨f, fun n z hz ↦ by
      have := hf_gr n z hz
      change f z ∈ M.grading (n + -W.deg u) at this
      rwa [show n - W.deg u = n + -W.deg u by omega], hf_pure⟩
  choose coordM hcoordM_gr hcoordM_pure using hcoordM_ex
  let wSpan (K : ℕ) : Submodule R E.M :=
    Submodule.span R { z | ∃ (x : M.M) (u : ι), W.wt u < K ∧
      z = (tensorPure P M).toLinearMap x (W.gen u) }
  have hpure_expand : ∀ (x : M.M) (s : S.A), ∃ F : Finset ι,
      (tensorPure P M).toLinearMap x s =
        ∑ u ∈ F, (tensorPure P M).toLinearMap (op (W.coord u s) • x) (W.gen u) := by
    intro x s
    obtain ⟨F, hF⟩ := W.coord_expand s
    refine ⟨F, ?_⟩
    conv_lhs => rw [hF, map_sum]
    exact Finset.sum_congr rfl fun u _ ↦ (tensorPure_balance_regular φ M x _ _).symm
  have hgen_d_mem : ∀ (v : ι) (x : M.M),
      (tensorPure P M).toLinearMap x (S.d (W.gen v)) ∈ wSpan (W.wt v) := by
    intro v x
    obtain ⟨F, hF⟩ := hpure_expand x (S.d (W.gen v))
    rw [hF]
    refine Submodule.sum_mem _ fun u _ ↦ ?_
    by_cases hlt : W.wt u < W.wt v
    · exact Submodule.subset_span ⟨_, u, hlt, rfl⟩
    · rw [W.coord_d_ge u v (by omega), MulOpposite.op_zero, zero_smul, map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
  have hd_wSpan : ∀ (K : ℕ) (z : E.M), z ∈ wSpan K → E.d z ∈ wSpan K := by
    intro K z hz
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hz
    rintro _ ⟨x, u, hu, rfl⟩
    induction x using DirectSum.Decomposition.inductionOn M.grading with
    | zero => rw [map_zero, LinearMap.zero_apply, map_zero]; exact Submodule.zero_mem _
    | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add]; exact Submodule.add_mem _ ha hb
    | @homogeneous p x =>
      rw [hpure_d p x.1 x.2 (W.gen u)]
      refine Submodule.add_mem _ (Submodule.subset_span ⟨M.d x.1, u, hu, rfl⟩)
        (zsmul_mem (Submodule.span_mono (fun _ h ↦ by
          rcases h with ⟨y, v, hv, rfl⟩; exact ⟨y, v, lt_trans hv hu, rfl⟩) (hgen_d_mem u x.1)) _)
  have hcoordM_zero_of_wSpan : ∀ (K : ℕ) (z : E.M), z ∈ wSpan K → ∀ (u : ι), W.wt u = K →
      coordM u z = 0 := by
    intro K z hz u hu
    refine Submodule.span_induction ?_ (map_zero _)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun r _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hz
    rintro _ ⟨x, v, hv, rfl⟩
    rw [hcoordM_pure, W.coord_gen, if_neg (by rintro rfl; omega), MulOpposite.op_zero, zero_smul]
  have hsupp : ∀ z : E.M, ∃ F : Finset ι,
      z = ∑ u ∈ F, (tensorPure P M).toLinearMap (coordM u z) (W.gen u) := by
    intro z
    have hz : z ∈ pureSpan P M := by rw [pureSpan_eq_top]; exact Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨_, _, x, s, rfl⟩ := hw
      obtain ⟨F, hF⟩ := hpure_expand x.1 s.1
      exact ⟨F, hF.trans (Finset.sum_congr rfl fun u _ ↦ by rw [hcoordM_pure])⟩
    | zero => exact ⟨∅, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨Fa, hFa⟩ := ha; obtain ⟨Fb, hFb⟩ := hb
      refine ⟨Fa ∪ Fb, ?_⟩
      have hsub : ∀ (c : E.M) (Fc : Finset ι),
          c = ∑ u ∈ Fc, (tensorPure P M).toLinearMap (coordM u c) (W.gen u) →
          ∀ {Fd : Finset ι}, Fc ⊆ Fd →
          c = ∑ u ∈ Fd, (tensorPure P M).toLinearMap (coordM u c) (W.gen u) := by
        intro c Fc hFc Fd hsub'
        conv_lhs => rw [hFc]
        refine Finset.sum_subset hsub' fun u _ hu ↦ ?_
        have hc0 : coordM u c = 0 := by
          conv_lhs => rw [hFc, map_sum]
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          rw [hcoordM_pure, W.coord_gen, if_neg (by rintro rfl; exact hu hv), MulOpposite.op_zero, zero_smul]
        rw [hc0, map_zero, LinearMap.zero_apply]
      have ha_eq := hsub a Fa hFa (Fd := Fa ∪ Fb) Finset.subset_union_left
      have hb_eq := hsub b Fb hFb (Fd := Fa ∪ Fb) Finset.subset_union_right
      calc a + b
          = (∑ u ∈ Fa ∪ Fb, (tensorPure P M).toLinearMap (coordM u a) (W.gen u)) +
              ∑ u ∈ Fa ∪ Fb, (tensorPure P M).toLinearMap (coordM u b) (W.gen u) :=
            congrArg₂ (· + ·) ha_eq hb_eq
        _ = ∑ u ∈ Fa ∪ Fb, ((tensorPure P M).toLinearMap (coordM u a) (W.gen u) +
              (tensorPure P M).toLinearMap (coordM u b) (W.gen u)) := (Finset.sum_add_distrib).symm
        _ = ∑ u ∈ Fa ∪ Fb, (tensorPure P M).toLinearMap (coordM u (a + b)) (W.gen u) :=
            Finset.sum_congr rfl fun u _ ↦ by rw [map_add, map_add, LinearMap.add_apply]
    | smul r a _ ha =>
      obtain ⟨Fa, hFa⟩ := ha
      refine ⟨Fa, ?_⟩
      conv_lhs => rw [hFa, Finset.smul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [map_smul, map_smul, LinearMap.smul_apply]
  have hind : ∀ (K : ℕ) (m : ℤ) (z : E.M), z ∈ wSpan K → z ∈ E.grading m → E.d z = 0 →
      ∃ w ∈ E.grading (m - 1), E.d w = z := by
    intro K
    induction K with
    | zero =>
      intro m z hz _ _
      have h0 : z = 0 := by
        have hbot : wSpan 0 = ⊥ := by
          rw [Submodule.span_eq_bot]; rintro _ ⟨_, _, h, _⟩; exact absurd h (Nat.not_lt_zero _)
        rwa [hbot, Submodule.mem_bot] at hz
      exact ⟨0, Submodule.zero_mem _, by rw [map_zero, h0]⟩
    | succ K ih =>
      intro m z hz hzm hdz
      obtain ⟨F, hF⟩ := hsupp z
      have hle : ∀ u ∈ F, coordM u z ≠ 0 → W.wt u ≤ K := fun u _ hne ↦ by
        by_contra hgt; apply hne
        refine Submodule.span_induction ?_ (map_zero _)
          (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
          (fun r _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hz
        rintro _ ⟨x, v, hv, rfl⟩
        rw [hcoordM_pure, W.coord_gen, if_neg (by rintro rfl; omega), MulOpposite.op_zero, zero_smul]
      let Ftop := F.filter (fun u ↦ W.wt u = K)
      let Flo := F.filter (fun u ↦ W.wt u ≠ K)
      have hz_split : z = (∑ u ∈ Ftop, (tensorPure P M).toLinearMap (coordM u z) (W.gen u)) +
          ∑ u ∈ Flo, (tensorPure P M).toLinearMap (coordM u z) (W.gen u) := by
        conv_lhs => rw [hF]
        exact (Finset.sum_filter_add_sum_filter_not F (fun u ↦ W.wt u = K) _).symm
      have hFlo : (∑ u ∈ Flo, (tensorPure P M).toLinearMap (coordM u z) (W.gen u)) ∈ wSpan K :=
        Submodule.sum_mem _ fun u hu ↦ by
          by_cases h0 : coordM u z = 0
          · rw [h0, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
          · simp only [Flo, Finset.mem_filter] at hu
            have := hle u hu.1 h0
            exact Submodule.subset_span ⟨coordM u z, u, by omega, rfl⟩
      have htop_d : ∀ u ∈ Ftop, M.d (coordM u z) = 0 := fun u hu ↦ by
        have huK : W.wt u = K := (Finset.mem_filter.mp hu).2
        have hcz : coordM u (E.d z) = 0 := by rw [hdz, map_zero]
        rw [hz_split, map_add, map_add, hcoordM_zero_of_wSpan K _ (hd_wSpan K _ hFlo) u huK,
          add_zero, map_sum, map_sum] at hcz
        have hterm : ∀ v ∈ Ftop,
            coordM u (E.d ((tensorPure P M).toLinearMap (coordM v z) (W.gen v))) =
              if u = v then M.d (coordM u z) else 0 := fun v hv ↦ by
          have hvK : W.wt v = K := (Finset.mem_filter.mp hv).2
          rw [hpure_d _ _ (hcoordM_gr v m z hzm), map_add, map_zsmul, hcoordM_pure, W.coord_gen,
            hcoordM_zero_of_wSpan K _ (hvK ▸ hgen_d_mem v (coordM v z)) u huK, smul_zero, add_zero]
          split_ifs with huv
          · subst huv
            have hid : op (W.idem u) • coordM u z = coordM u z := by
              have hc : coordM u z = op (W.idem u) • coordM u z := by
                conv_lhs => rw [hF, map_sum]
                rw [Finset.sum_eq_single u (fun w _ hw ↦ by
                  rw [hcoordM_pure, W.coord_gen, if_neg hw.symm, MulOpposite.op_zero, zero_smul])
                  (fun h ↦ (h (Finset.mem_filter.mp hu).1).elim),
                  hcoordM_pure, W.coord_gen, if_pos rfl]
              exact hc.symm
            rw [← hid]
            have hleib := M.leibniz (m - W.deg u) 0 (coordM u z) (W.idem u)
              (hcoordM_gr u m z hzm) (W.idem_mem u)
            rw [W.idem_d, MulOpposite.op_zero, zero_smul, smul_zero, add_zero] at hleib
            rw [hleib, ← mul_smul, ← MulOpposite.op_mul, W.idem_idem]
          · rw [MulOpposite.op_zero, zero_smul]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq Ftop u, if_pos hu] at hcz
        exact hcz
      have hex : ∀ u : ι, ∃ y : M.M, y ∈ M.grading (m - W.deg u - 1) ∧
          (u ∈ Ftop → M.d y = coordM u z) := fun u ↦ by
        by_cases hu : u ∈ Ftop
        · obtain ⟨y, hy, hdy⟩ := (FiniteDirectedDGA.acyclic_iff_exists_d_eq M).mp hM
            (m - W.deg u - 1) (coordM u z)
            (by simpa [sub_add_cancel] using hcoordM_gr u m z hzm) (htop_d u hu)
          exact ⟨y, hy, fun _ ↦ hdy⟩
        · exact ⟨0, Submodule.zero_mem _, fun h ↦ (hu h).elim⟩
      choose y hy hdy using hex
      let w₀ : E.M := ∑ u ∈ Ftop, (tensorPure P M).toLinearMap (y u) (W.gen u)
      have hw₀_mem : w₀ ∈ E.grading (m - 1) := Submodule.sum_mem _ fun u _ ↦ by
        have hm := (tensorPure P M).map_grading (m - W.deg u - 1) (W.deg u)
          ⟨y u, hy u⟩ ⟨W.gen u, W.gen_mem u⟩
        exact (show m - W.deg u - 1 + W.deg u = m - 1 by omega) ▸ hm
      have hdiff_mem : z - E.d w₀ ∈ wSpan K := by
        rw [hz_split]
        have hdw₀ : E.d w₀ = (∑ u ∈ Ftop, (tensorPure P M).toLinearMap (coordM u z) (W.gen u)) +
            ∑ u ∈ Ftop, ((m - W.deg u - 1).negOnePow : ℤ) •
              (tensorPure P M).toLinearMap (y u) (S.d (W.gen u)) := by
          dsimp only [w₀]; rw [map_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u hu ↦ by rw [hpure_d _ _ (hy u), hdy u hu]
        rw [hdw₀, add_sub_add_left_eq_sub]
        exact Submodule.sub_mem _ hFlo (Submodule.sum_mem _ fun u hu ↦
          zsmul_mem ((Finset.mem_filter.mp hu).2 ▸ hgen_d_mem u (y u)) _)
      have hdiff_gr : z - E.d w₀ ∈ E.grading m :=
        Submodule.sub_mem _ hzm (by simpa [sub_add_cancel] using E.d_mem (m - 1) w₀ hw₀_mem)
      have hdiff_d : E.d (z - E.d w₀) = 0 := by
        rw [map_sub, hdz, show E.d (E.d w₀) = 0 from LinearMap.congr_fun E.d_comp_d w₀, sub_self]
      obtain ⟨w₁, hw₁, hdw₁⟩ := ih m (z - E.d w₀) hdiff_mem hdiff_gr hdiff_d
      exact ⟨w₀ + w₁, Submodule.add_mem _ hw₀_mem hw₁, by rw [map_add, hdw₁, add_sub_cancel]⟩
  refine (FiniteDirectedDGA.acyclic_iff_exists_d_eq E).mpr fun m z hzm hdz ↦ ?_
  obtain ⟨F, hF⟩ := hsupp z
  have hzK : z ∈ wSpan (F.sup (fun u ↦ W.wt u + 1)) := by
    rw [hF]
    exact Submodule.sum_mem _ fun u hu ↦ Submodule.subset_span ⟨coordM u z, u,
      lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := fun v ↦ W.wt v + 1) hu), rfl⟩
  simpa [add_sub_cancel_right] using hind _ (m + 1) z hzK hzm hdz

/-- If `φ : B.Hom S` preserves acyclicity under `tensorObj (regular φ)`, then it satisfies
`TensorPreservesQuasiIso (regular φ)` (via the strict cone isomorphism
`tensorObj (regular φ) (coneModule f) ≅ coneModule (tensorMap f)`). -/
theorem tensorPreservesQuasiIso_regular_of_preservesAcyclic {B S : DifferentialGradedAlgebra.{0, 0} R}
    (φ : B.Hom S)
    (hac : ∀ M : DifferentialGradedModule.{0, 0, 0} B,
      M.toCochainComplex.Acyclic → (tensorObj (regular φ) M).toCochainComplex.Acyclic) :
    TensorPreservesQuasiIso (regular φ) := by
  let N := regular φ
  intro M M' f hf
  let g : tensorObj N M ⟶ tensorObj N M' := (tensorCompFunctor N).map f
  have hcf_ac : (coneModule f).toCochainComplex.Acyclic := by
    have hi : IsIso ((quasiIsomorphisms' B).Q.map ((toHomotopyCategory B).map f)) :=
      (isIso_q_map_toHomotopyCategory_map_iff B f).mpr hf
    rw [isIso_Q_map_iff_isZero_cone, isZero_dQ_iff] at hi
    exact hi
  have htc_ac : (tensorObj N (coneModule f)).toCochainComplex.Acyclic := hac (coneModule f) hcf_ac
  let C1 := coneModule f
  let C2 := coneModule g
  let p1 := tensorPure N C1
  let pM := tensorPure N M
  let pM' := tensorPure N M'
  let _ := M.rmodule; let _ := M'.rmodule; let _ := C1.rmodule
  let _ := (tensorObj N M).rmodule; let _ := (tensorObj N M').rmodule; let _ := C2.rmodule
  have hC1_smul : ∀ (b : B.A) (w : C1.M),
      (cone f).coordinates (C1.rmodule.smul (op b) w) =
        (M'.rmodule.smul (op b) ((cone f).coordinates w).1,
         M.rmodule.smul (op b) ((cone f).coordinates w).2) := fun _ _ ↦ rfl
  have hC2_smul : ∀ (s : S.A) (w : C2.M),
      (cone g).coordinates (C2.rmodule.smul (op s) w) =
        ((tensorObj N M').rmodule.smul (op s) ((cone g).coordinates w).1,
         (tensorObj N M).rmodule.smul (op s) ((cone g).coordinates w).2) := fun _ _ ↦ rfl
  let fwdLM : C1.M →ₗ[R] N.rightModule.M →ₗ[R] C2.M :=
    { toFun := fun w ↦
        { toFun := fun y ↦ (cone g).coordinates.symm
            (pM'.toLinearMap ((cone f).coordinates w).1 y,
             pM.toLinearMap ((cone f).coordinates w).2 y)
          map_add' := fun y₁ y₂ ↦ by rw [map_add, map_add, ← Prod.mk_add_mk, map_add]
          map_smul' := fun r y ↦ by
            change (cone g).coordinates.symm (pM'.toLinearMap _ (r • y), pM.toLinearMap _ (r • y)) =
              r • (cone g).coordinates.symm _
            exact (congrArg (cone g).coordinates.symm
              (Prod.ext ((pM'.toLinearMap _).map_smul r y) ((pM.toLinearMap _).map_smul r y))).trans
              ((map_smul (cone g).coordinates.symm r _).symm) }
      map_add' := fun w₁ w₂ ↦ LinearMap.ext fun y ↦ by
        change (cone g).coordinates.symm
            (pM'.toLinearMap ((cone f).coordinates (w₁ + w₂)).1 y,
             pM.toLinearMap ((cone f).coordinates (w₁ + w₂)).2 y) =
          (cone g).coordinates.symm _ + (cone g).coordinates.symm _
        rw [map_add, Prod.fst_add, Prod.snd_add, map_add, map_add, LinearMap.add_apply,
          LinearMap.add_apply, ← map_add, Prod.mk_add_mk]
      map_smul' := fun r w ↦ LinearMap.ext fun y ↦ by
        change (cone g).coordinates.symm
            (pM'.toLinearMap ((cone f).coordinates (r • w)).1 y,
             pM.toLinearMap ((cone f).coordinates (r • w)).2 y) =
          r • (cone g).coordinates.symm _
        rw [map_smul, Prod.smul_fst, Prod.smul_snd, map_smul, map_smul, LinearMap.smul_apply,
          LinearMap.smul_apply, ← Prod.smul_mk, map_smul] }
  let fwdBil : BalancedBilinearMap C1 N C2 :=
    { toLinearMap := fwdLM
      map_grading := fun p q w y ↦ by
        obtain ⟨hw1, hw2⟩ := ((cone f).grading_iff p w.1).mp w.2
        rw [(cone g).grading_iff]
        change ((cone g).coordinates ((cone g).coordinates.symm _)).1 ∈ _ ∧ _
        rw [(cone g).coordinates.apply_symm_apply]
        refine ⟨pM'.map_grading p q ⟨_, hw1⟩ y, ?_⟩
        exact (show p + 1 + q = p + q + 1 by omega) ▸ pM.map_grading (p + 1) q ⟨_, hw2⟩ y
      map_d := fun p w y ↦ by
        obtain ⟨hw1, hw2⟩ := ((cone f).grading_iff p w.1).mp w.2
        apply (cone g).coordinates.injective
        change (cone g).coordinates (C2.d ((cone g).coordinates.symm _)) =
          (cone g).coordinates ((cone g).coordinates.symm _ + (p.negOnePow : ℤ) • (cone g).coordinates.symm _)
        rw [(cone g).differential, (cone g).coordinates.apply_symm_apply, map_add, map_zsmul,
          (cone g).coordinates.apply_symm_apply, (cone g).coordinates.apply_symm_apply,
          (cone f).differential]
        apply Prod.ext
        · change (tensorObj N M').d (pM'.toLinearMap _ y) + g.toFun (pM.toLinearMap _ y) =
            pM'.toLinearMap (M'.d _ + f.toFun _) y + (p.negOnePow : ℤ) • pM'.toLinearMap _ _
          rw [pM'.map_d p ⟨_, hw1⟩ y, map_add, LinearMap.add_apply,
            show g.toFun (pM.toLinearMap _ y) = pM'.toLinearMap (f.toFun _) y from
              tensorCompFunctor_map_pure N f _ y]
          abel
        · change -(tensorObj N M).d (pM.toLinearMap _ y) =
            pM.toLinearMap (-M.d _) y + (p.negOnePow : ℤ) • pM.toLinearMap _ _
          rw [pM.map_d (p + 1) ⟨_, hw2⟩ y, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul,
            Units.val_neg, Units.val_one, mul_neg_one, neg_smul, map_neg, LinearMap.neg_apply,
            neg_add, neg_neg]
      balance := fun p q n w y b ↦ by
        obtain ⟨hw1, hw2⟩ := ((cone f).grading_iff p w.1).mp w.2
        apply (cone g).coordinates.injective
        change (cone g).coordinates ((cone g).coordinates.symm _) =
          (cone g).coordinates ((cone g).coordinates.symm _)
        rw [(cone g).coordinates.apply_symm_apply, (cone g).coordinates.apply_symm_apply]
        have hcs := hC1_smul b.1 w.1
        have h1 : ((cone f).coordinates (C1.rmodule.smul (op b.1) w.1)).1 =
            M'.rmodule.smul (op b.1) ((cone f).coordinates w.1).1 := congrArg Prod.fst hcs
        have h2 : ((cone f).coordinates (C1.rmodule.smul (op b.1) w.1)).2 =
            M.rmodule.smul (op b.1) ((cone f).coordinates w.1).2 := congrArg Prod.snd hcs
        exact Prod.ext
          ((congrArg (fun u ↦ pM'.toLinearMap u y.1) h1).trans (pM'.balance p q n ⟨_, hw1⟩ y b))
          ((congrArg (fun u ↦ pM.toLinearMap u y.1) h2).trans (pM.balance (p + 1) q n ⟨_, hw2⟩ y b))
      map_right := fun w y s ↦ by
        apply (cone g).coordinates.injective
        change (cone g).coordinates ((cone g).coordinates.symm _) = (cone g).coordinates (C2.rmodule.smul (op s) ((cone g).coordinates.symm _))
        rw [(cone g).coordinates.apply_symm_apply, hC2_smul, (cone g).coordinates.apply_symm_apply]
        exact Prod.ext (pM'.map_right _ y s) (pM.map_right _ y s) }
  let fwd := bimTensorLift N C1 C2 fwdBil
  let inlC1 : M'.M →ₗ[R] C1.M :=
    (cone f).coordinates.symm.toLinearMap.comp (LinearMap.inl R M'.M M.M)
  let inrC1 : M.M →ₗ[R] C1.M :=
    (cone f).coordinates.symm.toLinearMap.comp (LinearMap.inr R M'.M M.M)
  obtain ⟨inv1_raw, _, hinv1⟩ := exists_liftTensorGradedBilR φ M' (forgetToBaseMod (tensorObj N C1))
    (p1.toLinearMap.comp inlC1)
    (fun p q x s hx hs ↦ p1.map_grading p q ⟨_, by
      rw [(cone f).grading_iff]; change ((cone f).coordinates ((cone f).coordinates.symm (x, 0))).1 ∈ _ ∧ _
      rw [(cone f).coordinates.apply_symm_apply]; exact ⟨hx, Submodule.zero_mem _⟩⟩ ⟨s, hs⟩)
    (fun b x s ↦ by
      change p1.toLinearMap (inlC1 (M'.rmodule.smul (op b) x)) s = p1.toLinearMap (inlC1 x) (φ.toAlgebraHom b * s)
      have hsm : inlC1 (M'.rmodule.smul (op b) x) = C1.rmodule.smul (op b) (inlC1 x) :=
        (cone f).coordinates.injective (by
          change (cone f).coordinates ((cone f).coordinates.symm (M'.rmodule.smul (op b) x, 0)) =
            (cone f).coordinates (C1.rmodule.smul (op b) ((cone f).coordinates.symm (x, 0)))
          rw [hC1_smul, (cone f).coordinates.apply_symm_apply, (cone f).coordinates.apply_symm_apply]
          exact Prod.ext rfl (M.rmodule.smul_zero _).symm)
      rw [hsm]; exact tensorPure_balance_regular φ C1 _ b s)
  obtain ⟨inv2_raw, _, hinv2⟩ := exists_liftTensorGradedBilR φ M
    (shiftBaseMod (forgetToBaseMod (tensorObj N C1)) 1)
    (p1.toLinearMap.comp inrC1)
    (fun p q x s hx hs ↦ by
      change p1.toLinearMap (inrC1 x) s ∈ (tensorObj N C1).grading (p + q + -1)
      have hm := p1.map_grading (p - 1) q ⟨_, by
        rw [(cone f).grading_iff]; change ((cone f).coordinates ((cone f).coordinates.symm (0, x))).1 ∈ _ ∧ _
        rw [(cone f).coordinates.apply_symm_apply]
        exact ⟨Submodule.zero_mem _, by simpa [sub_add_cancel] using hx⟩⟩ ⟨s, hs⟩
      exact (show p - 1 + q = p + q + -1 by omega) ▸ hm)
    (fun b x s ↦ by
      change p1.toLinearMap (inrC1 (M.rmodule.smul (op b) x)) s = p1.toLinearMap (inrC1 x) (φ.toAlgebraHom b * s)
      have hsm : inrC1 (M.rmodule.smul (op b) x) = C1.rmodule.smul (op b) (inrC1 x) :=
        (cone f).coordinates.injective (by
          change (cone f).coordinates ((cone f).coordinates.symm (0, M.rmodule.smul (op b) x)) =
            (cone f).coordinates (C1.rmodule.smul (op b) ((cone f).coordinates.symm (0, x)))
          rw [hC1_smul, (cone f).coordinates.apply_symm_apply, (cone f).coordinates.apply_symm_apply]
          exact Prod.ext (M'.rmodule.smul_zero _).symm rfl)
      rw [hsm]; exact tensorPure_balance_regular φ C1 _ b s)
  let inv1 : (tensorObj N M').M →ₗ[R] (tensorObj N C1).M := inv1_raw
  let inv2 : (tensorObj N M).M →ₗ[R] (tensorObj N C1).M := inv2_raw
  have hinv1' : ∀ (x : M'.M) (s : S.A), inv1 (pM'.toLinearMap x s) = p1.toLinearMap (inlC1 x) s := hinv1
  have hinv2' : ∀ (x : M.M) (s : S.A), inv2 (pM.toLinearMap x s) = p1.toLinearMap (inrC1 x) s := hinv2
  let inv : C2.M →ₗ[R] (tensorObj N C1).M :=
    (inv1.comp (LinearMap.fst R (tensorObj N M').M (tensorObj N M).M)).comp (cone g).coordinates.toLinearMap +
    (inv2.comp (LinearMap.snd R (tensorObj N M').M (tensorObj N M).M)).comp (cone g).coordinates.toLinearMap
  have hfwd_inv : ∀ z : C2.M, fwd.toFun (inv z) = z := fun z ↦ by
    have h1 : ∀ u : (tensorObj N M').M, fwd.toFun (inv1 u) = (cone g).coordinates.symm (u, 0) :=
      LinearMap.congr_fun (tensorObj_linearMap_ext N M' (fwd.toFun.comp inv1)
        ((cone g).coordinates.symm.toLinearMap.comp (LinearMap.inl R (tensorObj N M').M (tensorObj N M).M)) fun x s ↦ by
        change fwd.toFun (inv1 (pM'.toLinearMap x s)) = (cone g).coordinates.symm (pM'.toLinearMap x s, 0)
        rw [hinv1']; refine (bimTensorLift_pure N C1 C2 fwdBil _ s).trans ?_
        apply congrArg (cone g).coordinates.symm
        change (pM'.toLinearMap ((cone f).coordinates ((cone f).coordinates.symm (x, 0))).1 s,
          pM.toLinearMap ((cone f).coordinates ((cone f).coordinates.symm (x, 0))).2 s) = _
        rw [(cone f).coordinates.apply_symm_apply, map_zero, LinearMap.zero_apply])
    have h2 : ∀ u : (tensorObj N M).M, fwd.toFun (inv2 u) = (cone g).coordinates.symm (0, u) :=
      LinearMap.congr_fun (tensorObj_linearMap_ext N M (fwd.toFun.comp inv2)
        ((cone g).coordinates.symm.toLinearMap.comp (LinearMap.inr R (tensorObj N M').M (tensorObj N M).M)) fun x s ↦ by
        change fwd.toFun (inv2 (pM.toLinearMap x s)) = (cone g).coordinates.symm (0, pM.toLinearMap x s)
        rw [hinv2']; refine (bimTensorLift_pure N C1 C2 fwdBil _ s).trans ?_
        apply congrArg (cone g).coordinates.symm
        change (pM'.toLinearMap ((cone f).coordinates ((cone f).coordinates.symm (0, x))).1 s,
          pM.toLinearMap ((cone f).coordinates ((cone f).coordinates.symm (0, x))).2 s) = _
        rw [(cone f).coordinates.apply_symm_apply, map_zero, LinearMap.zero_apply])
    change fwd.toFun (inv1 ((cone g).coordinates z).1 + inv2 ((cone g).coordinates z).2) = z
    rw [map_add, h1, h2, ← map_add, Prod.mk_add_mk, add_zero, zero_add,
      LinearEquiv.symm_apply_apply]
  have hC2_ac : C2.toCochainComplex.Acyclic := by
    refine (FiniteDirectedDGA.acyclic_iff_exists_d_eq C2).mpr fun m z hzm hdz ↦ ?_
    have hinv_fwd : inv.comp fwd.toFun = LinearMap.id :=
      tensorObj_linearMap_ext N C1 _ _ fun w s ↦ by
        change inv (fwd.toFun (p1.toLinearMap w s)) = p1.toLinearMap w s
        rw [bimTensorLift_pure N C1 C2 fwdBil w s]
        change inv1 (pM'.toLinearMap ((cone f).coordinates w).1 s) +
            inv2 (pM.toLinearMap ((cone f).coordinates w).2 s) = _
        rw [hinv1', hinv2', ← LinearMap.add_apply, ← map_add]
        have hw : inlC1 ((cone f).coordinates w).1 + inrC1 ((cone f).coordinates w).2 = w := by
          apply (cone f).coordinates.injective
          change (cone f).coordinates ((cone f).coordinates.symm (((cone f).coordinates w).1, 0) +
            (cone f).coordinates.symm (0, ((cone f).coordinates w).2)) = _
          rw [map_add, (cone f).coordinates.apply_symm_apply, (cone f).coordinates.apply_symm_apply,
            Prod.mk_add_mk, add_zero, zero_add]
        rw [hw]
    have hbij : Function.Bijective fwd.toFun :=
      Function.bijective_iff_has_inverse.mpr ⟨inv, fun w ↦ LinearMap.congr_fun hinv_fwd w, hfwd_inv⟩
    let eC : tensorObj N C1 ≅ C2 := dgModIsoOfBijective fwd hbij
    have heC_d : ∀ y, (tensorObj N C1).d (eC.inv.toFun y) = eC.inv.toFun (C2.d y) := fun y ↦ by
      have := LinearMap.congr_fun eC.inv.map_d y; exact this.symm
    obtain ⟨w, hwm, hdw⟩ := (FiniteDirectedDGA.acyclic_iff_exists_d_eq _).mp htc_ac m
      (eC.inv.toFun z) (eC.inv.map_grading (m + 1) z hzm) (by rw [heC_d, hdz, map_zero])
    exact ⟨eC.hom.toFun w, eC.hom.map_grading m w hwm, by
      have := LinearMap.congr_fun eC.hom.map_d w
      change eC.hom.toFun ((tensorObj N C1).d w) = C2.d (eC.hom.toFun w) at this
      rw [← this, hdw]
      exact LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun eC.inv_hom_id) z⟩
  have hgi : IsIso ((quasiIsomorphisms' S).Q.map ((toHomotopyCategory S).map g)) := by
    rw [isIso_Q_map_iff_isZero_cone, isZero_dQ_iff]; exact hC2_ac
  exact (isIso_q_map_toHomotopyCategory_map_iff S g).mp hgi

/-- Corollary: `RegularLeftDecomp` implies `TensorPreservesQuasiIso (regular φ)`. -/
theorem tensorPreservesQuasiIso_of_regularLeftDecomp {B S : DifferentialGradedAlgebra.{0, 0} R}
    {φ : B.Hom S} {ι : Type} [DecidableEq ι] (W : RegularLeftDecomp φ ι) :
    TensorPreservesQuasiIso (regular φ) :=
  tensorPreservesQuasiIso_regular_of_preservesAcyclic φ (acyclic_tensorObj_of_regularLeftDecomp W)

/-- If a bimodule `N'` is a direct summand of `N` (`i : N' → N`, `r : N → N'`, `r ∘ i = id` as
`tensorCompFunctor` natural transformations), then `TensorPreservesQuasiIso N` implies
`TensorPreservesQuasiIso N'`. -/
theorem tensorPreservesQuasiIso_of_retract {B S : DifferentialGradedAlgebra.{0, 0} R}
    (N N' : Bimodule B S) (hN : TensorPreservesQuasiIso N)
    (ι : ∀ M, tensorObj N' M ⟶ tensorObj N M)
    (ρ : ∀ M, tensorObj N M ⟶ tensorObj N' M)
    (hret : ∀ M, ι M ≫ ρ M = 𝟙 _)
    (hnat_ι : ∀ {M M'} (f : M ⟶ M'), (tensorCompFunctor N').map f ≫ ι M' = ι M ≫ (tensorCompFunctor N).map f)
    (hnat_ρ : ∀ {M M'} (f : M ⟶ M'), (tensorCompFunctor N).map f ≫ ρ M' = ρ M ≫ (tensorCompFunctor N').map f) :
    TensorPreservesQuasiIso N' := by
  intro M M' f hf
  let Q := toDerivedCategory' S
  let g' := (tensorCompFunctor N').map f
  let g := (tensorCompFunctor N).map f
  have hQ : IsIso (Q.map g) := (isIso_q_map_toHomotopyCategory_map_iff S g).mpr (hN f hf)
  have hinv_iso : IsIso (Q.map g') :=
    ⟨Q.map (ι M') ≫ inv (Q.map g) ≫ Q.map (ρ M), by
      rw [← Category.assoc, ← Functor.map_comp, hnat_ι, Functor.map_comp, Category.assoc,
        IsIso.hom_inv_id_assoc, ← Functor.map_comp, hret]; exact CategoryTheory.Functor.map_id Q (N'.tensorObj M), by
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← hnat_ρ, Functor.map_comp,
        IsIso.inv_hom_id_assoc, ← Functor.map_comp, hret]; exact CategoryTheory.Functor.map_id Q (N'.tensorObj M')⟩
  exact (isIso_q_map_toHomotopyCategory_map_iff S g').mp hinv_iso

end RegularLeft

/-! ## Section 2: `PinFreeSub`, `SinglePinExt`, and pin-leading decomposition -/

section PinSplit

variable (R : Type) [CommRing R]

/-- A pin-free sub-DGA `B` of a quiver DGA `D` (on vertex set `Fin n`), with a graded algebra
embedding `forget : B → D` preserving vertex idempotents and lifting every non-pin arrow. -/
structure PinFreeSub {n : ℕ} [Q : Quiver.{0} (Fin n)]
    (B : DifferentialGradedAlgebra.{0, 0} R) (D : QuiverDGData R (n := n))
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) where
  forget : B.Hom D.algebra
  idem : Fin n → B.A
  idem_mem : ∀ i : Fin n, idem i ∈ B.grading 0
  idem_d : ∀ i : Fin n, B.d (idem i) = 0
  idem_idem : ∀ i : Fin n, idem i * idem i = idem i
  forget_idem : ∀ i : Fin n, forget.toAlgebraHom (idem i) = vertexIdempotent R i
  forget_isPinFree : ∀ x : B.A, IsPinFree isPin (forget.toAlgebraHom x)
  liftArrow : ∀ {i j : Fin n} (e : Q.Hom i j), isPin e = false → B.A
  liftArrow_mem : ∀ {i j : Fin n} (e : Q.Hom i j) (h : isPin e = false),
    liftArrow e h ∈ B.grading (D.degree e)
  forget_liftArrow : ∀ {i j : Fin n} (e : Q.Hom i j) (h : isPin e = false),
    forget.toAlgebraHom (liftArrow e h) = ofArrow e
  forget_injective : Function.Injective forget.toAlgebraHom

/-- A single-pin extension `D` of `B` by a unique pin arrow `η : v₅ ⟶ v₄` of degree `-1`
whose differential lies in `B^0`. -/
structure SinglePinExt {n : ℕ} [Q : Quiver.{0} (Fin n)]
    (B : DifferentialGradedAlgebra.{0, 0} R) (D : QuiverDGData R (n := n))
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) extends PinFreeSub R B D isPin where
  v₅ : Fin n
  v₄ : Fin n
  η : Q.Hom v₅ v₄
  η_pin : isPin η = true
  η_deg : D.degree η = -1
  isPin_unique : ∀ {i j : Fin n} (e : Q.Hom i j), isPin e = true →
    ∃ (hi : i = v₅) (hj : j = v₄), hi ▸ hj ▸ e = η
  b : B.A
  b_mem : b ∈ B.grading 0
  forget_b : forget.toAlgebraHom b = D.boundary η

variable {R}

/-- Lift a pin-free path `p` in `D` to `B`. -/
def PinFreeSub.liftPath {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {B : DifferentialGradedAlgebra.{0, 0} R} {D : QuiverDGData R (n := n)}
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (P : PinFreeSub R B D isPin) :
    ∀ {i j : Fin n} (p : Quiver.Path i j), pinCount isPin p = 0 → B.A
  | i, _, .nil, _ => P.idem i
  | _, _, .cons p e, h =>
    have he : isPin e = false := by
      cases h' : isPin e
      · rfl
      · simp [pinCount_cons, h'] at h
    have hp : pinCount isPin p = 0 := by simpa [pinCount_cons, he] using h
    P.liftArrow e he * P.liftPath p hp

lemma PinFreeSub.liftPath_mem {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {B : DifferentialGradedAlgebra.{0, 0} R} {D : QuiverDGData R (n := n)}
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (P : PinFreeSub R B D isPin)
    {i j : Fin n} (p : Quiver.Path i j) (h : pinCount isPin p = 0) :
    P.liftPath p h ∈ B.grading (p.addWeight D.degree) := by
  induction p with
  | nil => rw [PinFreeSub.liftPath, Quiver.Path.addWeight_nil]; exact P.idem_mem i
  | cons p e ih =>
    have he : isPin e = false := by
      cases h' : isPin e
      · rfl
      · simp [pinCount_cons, h'] at h
    have hp : pinCount isPin p = 0 := by simpa [pinCount_cons, he] using h
    simp only [PinFreeSub.liftPath, Quiver.Path.addWeight_cons]
    have hm := SetLike.mul_mem_graded (P.liftArrow_mem e he) (ih hp)
    rwa [add_comm] at hm

lemma PinFreeSub.forget_liftPath {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {B : DifferentialGradedAlgebra.{0, 0} R} {D : QuiverDGData R (n := n)}
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (P : PinFreeSub R B D isPin)
    {i j : Fin n} (p : Quiver.Path i j) (h : pinCount isPin p = 0) :
    P.forget.toAlgebraHom (P.liftPath p h) = ofPath ⟨i, j, p⟩ := by
  induction p with
  | nil => rw [PinFreeSub.liftPath, P.forget_idem, vertexIdempotent_eq_ofPath]
  | cons p e ih =>
    have he : isPin e = false := by
      cases h' : isPin e
      · rfl
      · simp [pinCount_cons, h'] at h
    have hp : pinCount isPin p = 0 := by simpa [pinCount_cons, he] using h
    simp only [PinFreeSub.liftPath, map_mul, P.forget_liftArrow, ih hp]
    rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl

lemma PinFreeSub.liftPath_eq_of_forget_eq {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {B : DifferentialGradedAlgebra.{0, 0} R} {D : QuiverDGData R (n := n)}
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (P : PinFreeSub R B D isPin)
    {i j : Fin n} {p q : Quiver.Path i j} (hp : pinCount isPin p = 0) (hq : pinCount isPin q = 0)
    (heq : p = q) : P.liftPath p hp = P.liftPath q hq := by subst heq; rfl

lemma PinFreeSub.liftPath_comp {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {B : DifferentialGradedAlgebra.{0, 0} R} {D : QuiverDGData R (n := n)}
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (P : PinFreeSub R B D isPin)
    {i j k : Fin n} (p : Quiver.Path i j) (q : Quiver.Path j k)
    (hp : pinCount isPin p = 0) (hq : pinCount isPin q = 0) :
    P.liftPath (p.comp q) (by rw [pinCount_comp, hp, hq]) = P.liftPath q hq * P.liftPath p hp :=
  P.forget_injective (by
    rw [map_mul, P.forget_liftPath, P.forget_liftPath, P.forget_liftPath,
      ofPath_mul_ofPath_of_comp])

/-- A path is *pin-leading* if it is either trivial (`nil`) or ends (`cons`, leftmost in
`pathAlgebra` multiplication) with a pin arrow. -/
def IsPinLeading {n : ℕ} [Q : Quiver.{0} (Fin n)]
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) : ∀ {i j : Fin n}, Quiver.Path i j → Prop
  | _, _, .nil => True
  | _, _, .cons _ e => isPin e = true

instance isPinLeading_decidable {n : ℕ} [Q : Quiver.{0} (Fin n)]
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) {i j : Fin n} (p : Quiver.Path i j) :
    Decidable (IsPinLeading isPin p) := by
  cases p with
  | nil => exact isTrue trivial
  | cons _ e => exact inferInstanceAs (Decidable (isPin e = true))

/-- Unique split of a path `p : i ⟶ j` as `rest.comp pref` (so `ofPath p = ofPath pref * ofPath rest`)
with `pref` pin-free and `rest` pin-leading. -/
structure PinLeadSplit {n : ℕ} [Q : Quiver.{0} (Fin n)]
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) {i j : Fin n} (p : Quiver.Path i j) where
  mid : Fin n
  rest : Quiver.Path i mid
  pref : Quiver.Path mid j
  hpref : pinCount isPin pref = 0
  hlead : IsPinLeading isPin rest
  heq : rest.comp pref = p

/-- Compute the `PinLeadSplit` of any path by splitting at its first (leftmost) pin arrow. -/
def splitPinLead {n : ℕ} [Q : Quiver.{0} (Fin n)]
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) {i j : Fin n} (p : Quiver.Path i j) :
    PinLeadSplit isPin p :=
  if h : 0 < pinCount isPin p then
    let s := splitFirstPin isPin p h
    ⟨s.mid₂, s.rest.cons s.arrow, s.pref, s.hpref, s.hpin, s.heq⟩
  else
    ⟨i, .nil, p, by omega, trivial, by simp⟩

lemma PinLeadSplit.unique {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {i j : Fin n} {p : Quiver.Path i j}
    (s₁ s₂ : PinLeadSplit isPin p) :
    s₁.mid = s₂.mid ∧ HEq s₁.rest s₂.rest ∧ HEq s₁.pref s₂.pref := by
  rcases s₁ with ⟨m₁, r₁, f₁, hf₁, hl₁, h₁⟩
  rcases s₂ with ⟨m₂, r₂, f₂, hf₂, hl₂, h₂⟩
  have heq : r₁.comp f₁ = r₂.comp f₂ := h₁.trans h₂.symm
  induction f₁ with
  | nil =>
    cases f₂ with
    | nil => exact ⟨rfl, heq_of_eq (by simpa using heq), HEq.rfl⟩
    | cons f₂' e =>
      have h : r₁ = (r₂.comp f₂').cons e := by simpa using heq
      rw [h] at hl₁; dsimp [IsPinLeading] at hl₁
      simp [pinCount_cons, hl₁] at hf₂
  | cons f₁' e₁ ih =>
    cases f₂ with
    | nil =>
      have h : (r₁.comp f₁').cons e₁ = r₂ := by simpa using heq
      rw [← h] at hl₂; dsimp [IsPinLeading] at hl₂
      simp [pinCount_cons, hl₂] at hf₁
    | cons f₂' e₂ =>
      simp only [Quiver.Path.comp_cons, Quiver.Path.cons.injEq] at heq
      rcases heq with ⟨rfl, hr, rfl⟩
      have hpf1 : pinCount isPin f₁' = 0 := by
        cases hc : isPin e₁ <;> simp [pinCount_cons, hc] at hf₁; exact hf₁
      have hpf2 : pinCount isPin f₂' = 0 := by
        cases hc : isPin e₁ <;> simp [pinCount_cons, hc] at hf₂; exact hf₂
      obtain ⟨rfl, hrr, hff⟩ := ih hpf1 rfl f₂' hpf2 (eq_of_heq hr).symm (eq_of_heq hr)
      cases eq_of_heq hff
      exact ⟨rfl, hrr, HEq.rfl⟩

lemma PinLeadSplit.pinCount_rest {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {i j : Fin n} {p : Quiver.Path i j}
    (s : PinLeadSplit isPin p) : pinCount isPin s.rest = pinCount isPin p := by
  rcases s with ⟨m, r, f, hpf, _, rfl⟩; dsimp only; rw [pinCount_comp, hpf, zero_add]

lemma PinLeadSplit.addWeight_rest_le {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (wt : ∀ {i j : Fin n}, Q.Hom i j → ℕ)
    {i j : Fin n} {p : Quiver.Path i j} (s : PinLeadSplit isPin p) :
    s.rest.addWeight wt ≤ p.addWeight wt := by
  rcases s with ⟨m, r, f, _, _, rfl⟩; dsimp only; rw [Quiver.Path.addWeight_comp]; omega

lemma PinLeadSplit.addWeight_eq {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (wt : ∀ {i j : Fin n}, Q.Hom i j → ℤ)
    {i j : Fin n} {p : Quiver.Path i j} (s : PinLeadSplit isPin p) :
    p.addWeight wt = s.rest.addWeight wt + s.pref.addWeight wt := by
  rcases s with ⟨m, r, f, _, _, rfl⟩; rw [Quiver.Path.addWeight_comp]

lemma PinLeadSplit.ofPath_eq {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {i j : Fin n} {p : Quiver.Path i j}
    (s : PinLeadSplit isPin p) :
    (ofPath ⟨i, j, p⟩ : pathAlgebra R (Fin n)) =
      ofPath ⟨s.mid, j, s.pref⟩ * ofPath ⟨i, s.mid, s.rest⟩ := by
  rw [ofPath_mul_ofPath_of_comp]; exact congrArg (fun q ↦ ofPath ⟨i, j, q⟩) s.heq.symm

lemma FirstPinSplit.unique {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {i j : Fin n} {p : Quiver.Path i j}
    (s₁ s₂ : FirstPinSplit isPin p) :
    s₁.mid₁ = s₂.mid₁ ∧ s₁.mid₂ = s₂.mid₂ ∧ HEq s₁.rest s₂.rest ∧
      HEq s₁.arrow s₂.arrow ∧ HEq s₁.pref s₂.pref := by
  let l₁ : PinLeadSplit isPin p := ⟨s₁.mid₂, s₁.rest.cons s₁.arrow, s₁.pref, s₁.hpref, s₁.hpin, s₁.heq⟩
  let l₂ : PinLeadSplit isPin p := ⟨s₂.mid₂, s₂.rest.cons s₂.arrow, s₂.pref, s₂.hpref, s₂.hpin, s₂.heq⟩
  obtain ⟨hm2, hr, hf⟩ := PinLeadSplit.unique l₁ l₂
  rcases s₁ with ⟨m1, m2, r1, a1, f1, hp1, hf1, h1⟩
  rcases s₂ with ⟨m1', m2', r2, a2, f2, hp2, hf2, h2⟩
  dsimp only [l₁, l₂] at hm2 hr hf
  subst hm2
  have hrc := eq_of_heq hr
  simp only [Quiver.Path.cons.injEq] at hrc
  rcases hrc with ⟨rfl, hrr, rfl⟩
  exact ⟨rfl, rfl, hrr, HEq.rfl, hf⟩

/-- Split off the leading `false` prefix of a `List Bool` with at least one `true`. -/
def splitFirstTrue : (w : List Bool) → 0 < w.count true → ℕ × List Bool
  | [], h => absurd h (by simp)
  | true :: w', _ => (0, w')
  | false :: w', h =>
    let r := splitFirstTrue w' (by simpa using h)
    (r.1 + 1, r.2)

lemma splitFirstTrue_spec : ∀ (w : List Bool) (h : 0 < w.count true),
    w = List.replicate (splitFirstTrue w h).1 false ++ true :: (splitFirstTrue w h).2
  | [], h => absurd h (by simp)
  | true :: _, _ => rfl
  | false :: w', h => by
    simp only [splitFirstTrue, List.replicate_succ, List.cons_append]
    exact congrArg (false :: ·) (splitFirstTrue_spec w' (by simpa using h))

/-- Basis index for `S` as a left `D₁₀`-module: shuffle indices whose first-coordinate path is
pin-leading. -/
def PinLeadingIdx {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool)
    (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool) : Type :=
  { u : ShuffleIdx2 isPin₁ isPin₂ // IsPinLeading isPin₁ u.1.2.1.2.2 }

/-- Basis index for the non-trivial part of `S` as a left `A`-module (and for `e₅ · S` as a left
`D₁₀`-module): pin-leading shuffle indices ending at vertex `v₅` in coordinate 2. -/
def KHead {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool)
    (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool) (v₅ : Fin n₂) : Type :=
  { u : ShuffleIdx2 isPin₁ isPin₂ // IsPinLeading isPin₁ u.1.2.1.2.2 ∧ u.1.2.2.2.1 = v₅ }

/-- Prepend `true` and the pin arrow `η : v₅ ⟶ v₄` to a `KHead` index. -/
def KHead.consEta {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool}
    {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
    {v₅ v₄ : Fin n₂} (η : Q₂.Hom v₅ v₄) (hη : isPin₂ η = true)
    (u : KHead isPin₁ isPin₂ v₅) : ShuffleIdx2 isPin₁ isPin₂ :=
  ⟨(true :: u.1.1.1, u.1.1.2.1, ⟨u.1.1.2.2.1, v₄, (u.2.2 ▸ u.1.1.2.2.2.2).cons η⟩),
    by simpa using u.1.2.1,
    by
      rcases u with ⟨⟨⟨w, p, ⟨i, j, q⟩⟩, hp, hq⟩, _, hj⟩
      dsimp only at hj hq ⊢; subst hj
      simp [pinCount_cons, hη, hq]; omega⟩

lemma KHead.consEta_injective {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool}
    {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
    {v₅ v₄ : Fin n₂} (η : Q₂.Hom v₅ v₄) (hη : isPin₂ η = true) :
    Function.Injective (KHead.consEta (isPin₁ := isPin₁) (isPin₂ := isPin₂) η hη) := by
  rintro ⟨⟨⟨w₁, p₁, ⟨i₁, j₁, q₁⟩⟩, hp₁, hq₁⟩, hl₁, hj₁⟩
         ⟨⟨⟨w₂, p₂, ⟨i₂, j₂, q₂⟩⟩, hp₂, hq₂⟩, hl₂, hj₂⟩ h
  dsimp only [KHead.consEta] at h hj₁ hj₂
  subst hj₁; subst hj₂
  have h1 := congrArg (fun x : ShuffleIdx2 isPin₁ isPin₂ ↦ x.1.1) h
  have h2 := congrArg (fun x : ShuffleIdx2 isPin₁ isPin₂ ↦ x.1.2.1) h
  have h3 := congrArg (fun x : ShuffleIdx2 isPin₁ isPin₂ ↦ x.1.2.2) h
  dsimp only at h1 h2 h3
  cases h1; cases h2
  have h3_1 := congrArg Sigma.fst h3; dsimp only at h3_1; subst h3_1
  have h3_2 := eq_of_heq (Sigma.mk.inj h3).2
  have h3_q := eq_of_heq (Sigma.mk.inj h3_2).2
  simp only [Quiver.Path.cons.injEq] at h3_q
  rcases h3_q with ⟨_, hqq, _⟩
  cases eq_of_heq hqq
  rfl

/-- Split a `ShuffleIdx2` into `(p_pref ∈ B₁, u : PinLeadingIdx)`. -/
def splitShuffleK {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    {B₁ : DifferentialGradedAlgebra.{0, 0} R} {D₁ : QuiverDGData R (n := n₁)}
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool}
    {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
    (P₁ : PinFreeSub R B₁ D₁ isPin₁) (s : ShuffleIdx2 isPin₁ isPin₂) :
    B₁.A × PinLeadingIdx isPin₁ isPin₂ :=
  let sp := splitPinLead isPin₁ s.1.2.1.2.2
  (P₁.liftPath sp.pref sp.hpref,
   ⟨⟨(s.1.1, ⟨s.1.2.1.1, sp.mid, sp.rest⟩, s.1.2.2),
     by simpa [PinLeadSplit.pinCount_rest] using s.2.1, s.2.2⟩, sp.hlead⟩)

lemma splitShuffleK_self {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    {B₁ : DifferentialGradedAlgebra.{0, 0} R} {D₁ : QuiverDGData R (n := n₁)}
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool}
    {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
    (P₁ : PinFreeSub R B₁ D₁ isPin₁) (u : PinLeadingIdx isPin₁ isPin₂) :
    splitShuffleK P₁ u.1 = (P₁.idem u.1.1.2.1.2.1, u) := by
  rcases u with ⟨⟨⟨w, ⟨i, j, p⟩, q⟩, hp, hq⟩, hl⟩
  let triv : PinLeadSplit isPin₁ p := ⟨j, p, .nil, rfl, hl, rfl⟩
  dsimp only [splitShuffleK]
  have hgen : ∀ (sp : PinLeadSplit isPin₁ p),
      (P₁.liftPath sp.pref sp.hpref,
        (⟨⟨(w, ⟨i, sp.mid, sp.rest⟩, q),
          by simpa [PinLeadSplit.pinCount_rest] using hp, hq⟩, sp.hlead⟩ : PinLeadingIdx isPin₁ isPin₂)) =
      (P₁.idem j, ⟨⟨(w, ⟨i, j, p⟩, q), hp, hq⟩, hl⟩) := fun sp ↦ by
    obtain ⟨hm, hr, hf⟩ := PinLeadSplit.unique sp triv
    rcases sp with ⟨m, r, f, hpf, hld, heq⟩
    dsimp only [triv] at hm hr hf ⊢
    subst hm; cases eq_of_heq hr; cases eq_of_heq hf
    exact Prod.ext (by simp [PinFreeSub.liftPath]) rfl
  exact hgen (splitPinLead isPin₁ p)

/-- Weight of a `ShuffleIdx2` index. -/
def shuffleWt2 {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    (wt₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → ℕ) (wt₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → ℕ)
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool}
    {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
    (s : ShuffleIdx2 isPin₁ isPin₂) : ℕ :=
  s.1.2.1.2.2.addWeight wt₁ + s.1.2.2.2.2.addWeight wt₂

lemma shuffleWt2_embed_lt {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    (wt₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → ℕ) (wt₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → ℕ)
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool}
    {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
    (w : List Bool) {x : pathAlgebra R (Fin n₁)} {y : pathAlgebra R (Fin n₂)}
    {K₁ K₂ : ℕ} (hx : x ∈ ltSpan R wt₁ K₁) (hy : y ∈ ltSpan R wt₂ K₂) :
    embedShuffle2 (R := R) isPin₁ isPin₂ w x y ∈
      Submodule.span R { z | ∃ s : ShuffleIdx2 isPin₁ isPin₂,
        shuffleWt2 wt₁ wt₂ s + 1 < K₁ + K₂ ∧ z = Finsupp.single s (1 : R) } := by
  refine Submodule.span_induction (p := fun x _ ↦ embedShuffle2 (R := R) isPin₁ isPin₂ w x y ∈ _)
    ?_ (by rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha) hx
  rintro _ ⟨p, hp, rfl⟩
  change p.2.2.addWeight wt₁ < K₁ at hp
  refine Submodule.span_induction (p := fun y _ ↦ embedShuffle2 (R := R) isPin₁ isPin₂ w (ofPath p) y ∈ _)
    ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hy
  rintro _ ⟨q, hq, rfl⟩
  change q.2.2.addWeight wt₂ < K₂ at hq
  by_cases hc : pinCount isPin₁ p.2.2 = w.count false ∧ pinCount isPin₂ q.2.2 = w.count true
  · rw [embedShuffle2_ofPath w p q hc]
    exact Submodule.subset_span ⟨⟨(w, p, q), hc⟩, by simp only [shuffleWt2]; omega, rfl⟩
  · rw [embedShuffle2_ofPath_of_not w p q hc]; exact Submodule.zero_mem _

/-- Differential on `shuffleDGA2 D₁ D₂` strictly lowers `shuffleWt2 wt₁ wt₂`. -/
lemma shuffleD2_mem_ltWt {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
    {wt₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → ℕ} {wt₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → ℕ}
    (hw₁ : IsWeighted R wt₁ D₁) (hw₂ : IsWeighted R wt₂ D₂)
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool}
    {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
    (s : ShuffleIdx2 isPin₁ isPin₂) :
    shuffleD2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single s (1 : R)) ∈
      Submodule.span R { z | ∃ s' : ShuffleIdx2 isPin₁ isPin₂,
        shuffleWt2 wt₁ wt₂ s' < shuffleWt2 wt₁ wt₂ s ∧ z = Finsupp.single s' (1 : R) } := by
  let p := s.1.2.1; let q := s.1.2.2
  have hmono : ∀ (w' : List Bool) {x : pathAlgebra R (Fin n₁)} {y : pathAlgebra R (Fin n₂)}
      {K₁ K₂ : ℕ}, x ∈ ltSpan R wt₁ K₁ → y ∈ ltSpan R wt₂ K₂ → K₁ + K₂ ≤ shuffleWt2 wt₁ wt₂ s + 1 →
      embedShuffle2 (R := R) isPin₁ isPin₂ w' x y ∈
        Submodule.span R { z | ∃ s' : ShuffleIdx2 isPin₁ isPin₂,
          shuffleWt2 wt₁ wt₂ s' < shuffleWt2 wt₁ wt₂ s ∧ z = Finsupp.single s' (1 : R) } := by
    intro w' x y K₁ K₂ hx hy hle
    exact Submodule.span_mono (fun _ h ↦ by rcases h with ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩)
      (shuffleWt2_embed_lt (R := R) wt₁ wt₂ w' hx hy)
  rw [shuffleD2_single, shuffleDIdx2]
  have hp_mem : ofPath p ∈ ltSpan R wt₁ (p.2.2.addWeight wt₁ + 1) :=
    ofPath_mem_ltSpan wt₁ p.2.2 (Nat.lt_succ_self _)
  have hq_mem : ofPath q ∈ ltSpan R wt₂ (q.2.2.addWeight wt₂ + 1) :=
    ofPath_mem_ltSpan wt₂ q.2.2 (Nat.lt_succ_self _)
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun k _ ↦ ?_))
    (zsmul_mem (Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun k _ ↦ ?_)) _)
  · exact hmono _ (dKeep_ofPath_mem_ltSpan isPin₁ hw₁ p.2.2) hq_mem (by simp [shuffleWt2, p, q]; omega)
  · exact hmono _ (dDrop_ofPath_mem_ltSpan isPin₁ hw₁ p.2.2 k) hq_mem (by simp [shuffleWt2, p, q]; omega)
  · exact hmono _ hp_mem (dKeep_ofPath_mem_ltSpan isPin₂ hw₂ q.2.2) (by simp [shuffleWt2, p, q]; omega)
  · exact hmono _ hp_mem (dDrop_ofPath_mem_ltSpan isPin₂ hw₂ q.2.2 k) (by simp [shuffleWt2, p, q]; omega)

end PinSplit

/-! ## Section 3: `RegularLeftDecomp` for `ιL₀` and `φ_A`, and corner bimodules -/

section ShuffleDecomp

variable {R : Type} [CommRing R]
variable {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
variable (B₁ : DifferentialGradedAlgebra.{0, 0} R) (D₁ : QuiverDGData R (n := n₁))
variable (B₂ : DifferentialGradedAlgebra.{0, 0} R) (D₂ : QuiverDGData R (n := n₂))
variable (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool)
variable (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
variable (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
variable (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))

/-- Left inclusion of the pin-free sub-DGA `B₁` into `shuffleDGA2 D₁ D₂`. -/
def shufInclL₀ (P₁ : PinFreeSub R B₁ D₁ isPin₁) :
    B₁.Hom (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) :=
  (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).comp P₁.forget

/-- Right inclusion of the pin-free sub-DGA `B₂` into `shuffleDGA2 D₁ D₂`. -/
def shufInclR₀ (P₂ : SinglePinExt R B₂ D₂ isPin₂) :
    B₂.Hom (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) :=
  (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).comp P₂.forget

/-- Canonical DGA homomorphism `A := D₁ ⊗ B₂ → shuffleDGA2 D₁ D₂`. -/
def shufInclA (P₂ : SinglePinExt R B₂ D₂ isPin₂) :
    (D₁.algebra.tensorProduct B₂).Hom (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) :=
  DifferentialGradedAlgebra.tensorLift (f := shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)
    (g := shufInclR₀ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂) fun m k a b ↦ by
      have h := shuffleInclL2_comm_R2 D₁ D₂ isPin₁ isPin₂ (hpf₁ := hpf₁) (hpf₂ := hpf₂) a.2
        (P₂.forget.map_grading k b.1 b.2) (Or.inr (P₂.forget_isPinFree b.1))
      have h1 := congrArg (((m * k).negOnePow : ℤ) • ·) h
      dsimp only at h1
      rw [smul_smul, sgn_sq_v, one_zsmul] at h1
      change (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom a.1 *
          (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (P₂.forget.toAlgebraHom b.1) =
        ((-1 : ℤˣ) ^ (k * m)) • _
      rw [← h1, Units.smul_def, show (((-1 : ℤˣ) ^ (k * m) : ℤˣ) : ℤ) = ((m * k).negOnePow : ℤ) from by
        rw [mul_comm k m]; rfl]; rfl

lemma shufInclA_tmul (P₂ : SinglePinExt R B₂ D₂ isPin₂) (a : D₁.algebra.A) (b : B₂.A) :
    (shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂).toAlgebraHom
        (GradedTensorProduct.of R D₁.algebra.grading B₂.grading (a ⊗ₜ[R] b)) =
      (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom a *
        (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (P₂.forget.toAlgebraHom b) := by
  rw [shufInclA, tensorLift_toAlgebraHom]
  exact tensorLiftAlgebraHom_tmul _ a b

/-- Basis element `Finsupp.single s 1` viewed in `(shuffleDGA2 D₁ D₂ ...).A`. -/
abbrev shufSingle (s : ShuffleIdx2 isPin₁ isPin₂) :
    (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A :=
  Finsupp.single s (1 : R)

lemma shufInclL₀_mul_single
    {i j : Fin n₁} (p₀ : Quiver.Path i j) (hp₀ : pinCount isPin₁ p₀ = 0)
    (s : ShuffleIdx2 isPin₁ isPin₂) :
    (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofPath ⟨i, j, p₀⟩) *
        shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ s =
      if h : s.1.2.1.2.1 = i then
        shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ ⟨(s.1.1, ⟨s.1.2.1.1, j, (h ▸ s.1.2.1.2.2).comp p₀⟩, s.1.2.2),
          by
            rcases s with ⟨⟨w, ⟨a, b, p⟩, q⟩, hp, hq⟩
            dsimp only at h hp ⊢; subst h; rw [pinCount_comp, hp₀, zero_add, hp],
          s.2.2⟩
      else 0 := by
  dsimp only [shufSingle]
  change shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ _ (Finsupp.single s (1 : R)) = _
  rw [shuffleInclL2_ofPath, ← embedShuffle2_single s]
  rw [shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
    (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin₁) ⟨i, j, p₀⟩ rfl)
    (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₂)
    (HasPinCount.ofPath (R := R) (isPin := isPin₁) s.1.2.1 s.2.1)
    (HasPinCount.ofPath (R := R) (isPin := isPin₂) s.1.2.2 s.2.2)
    (SetLike.one_mem_graded _) (ofPath_mem_gradeBy D₁.degree s.1.2.1)]
  rw [hp₀, List.replicate_zero, List.nil_append, zero_mul, Int.negOnePow_zero, Units.val_one,
    one_zsmul, one_mul]
  by_cases h : s.1.2.1.2.1 = i
  · rw [dif_pos h]
    rcases s with ⟨⟨w, ⟨a, b, p⟩, q⟩, hp, hq⟩
    dsimp only at h hp hq ⊢; subst h
    rw [ofPath_mul_ofPath_of_comp]
    exact embedShuffle2_ofPath w _ q ⟨by rw [pinCount_comp, hp₀, zero_add, hp], hq⟩
  · rw [dif_neg h, ofPath_mul_ofPath_of_not_composable (by simpa [eq_comm] using h),
      map_zero, LinearMap.zero_apply]

/-- `RegularLeftDecomp` for `shufInclL₀ : B₁ → shuffleDGA2 D₁ D₂` indexed by `PinLeadingIdx`. -/
def shufInclL₀_decomp
    {wt₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → ℕ} {wt₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → ℕ}
    (hw₁ : IsWeighted R wt₁ D₁) (hw₂ : IsWeighted R wt₂ D₂)
    (P₁ : PinFreeSub R B₁ D₁ isPin₁)
    [DecidableEq (PinLeadingIdx isPin₁ isPin₂)] :
    RegularLeftDecomp (shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁)
      (PinLeadingIdx isPin₁ isPin₂) := by
  let φ := shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁
  let S := shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let mkS : ShuffleIdx2 isPin₁ isPin₂ → S.A := shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let coordS (u : PinLeadingIdx isPin₁ isPin₂) (s : ShuffleIdx2 isPin₁ isPin₂) : B₁.A :=
    let r := splitShuffleK P₁ s
    if r.2 = u then r.1 else 0
  let coord (u : PinLeadingIdx isPin₁ isPin₂) : S.A →ₗ[R] B₁.A :=
    Finsupp.linearCombination R (coordS u)
  have hcoord_single : ∀ u s, coord u (mkS s) = coordS u s := fun u s ↦
    (Finsupp.linearCombination_single R (1 : R) s (v := coordS u)).trans (one_smul R _)
  have hsum_S : ∀ s : S.A, ∃ F : Finset (ShuffleIdx2 isPin₁ isPin₂), ∃ c : ShuffleIdx2 isPin₁ isPin₂ → R,
      s = ∑ t ∈ F, c t • mkS t ∧ (∀ m, s ∈ S.grading m → ∀ t ∈ F, shuffleDeg2 D₁ D₂ isPin₁ isPin₂ t = m) := by
    intro s
    let s' : ShuffleIdx2 isPin₁ isPin₂ →₀ R := s
    refine ⟨s'.support, s', ?_, fun m hm t ht ↦ hm t ht⟩
    change s' = ∑ t ∈ s'.support, s' t • Finsupp.single t (1 : R)
    conv_lhs => rw [← Finsupp.sum_single s']
    exact Finset.sum_congr rfl fun t _ ↦ by simp
  have hsingle_eq : ∀ s : ShuffleIdx2 isPin₁ isPin₂,
      let r := splitShuffleK P₁ s
      mkS s = φ.toAlgebraHom r.1 * mkS r.2.1 := fun s ↦ by
    dsimp only [splitShuffleK, φ, shufInclL₀, mkS]
    change (Finsupp.single s (1 : R) : S.A) = (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
        (P₁.forget.toAlgebraHom (P₁.liftPath (splitPinLead isPin₁ s.1.2.1.2.2).pref
          (splitPinLead isPin₁ s.1.2.1.2.2).hpref)) *
        shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
          ⟨(s.1.1, ⟨s.1.2.1.1, _, (splitPinLead isPin₁ s.1.2.1.2.2).rest⟩, s.1.2.2),
            ((splitPinLead isPin₁ s.1.2.1.2.2).pinCount_rest).trans s.2.1, s.2.2⟩
    rw [PinFreeSub.forget_liftPath,
      shufInclL₀_mul_single (hp₀ := (splitPinLead isPin₁ s.1.2.1.2.2).hpref), dif_pos rfl]
    apply congrArg (fun t ↦ (Finsupp.single t (1 : R) : S.A))
    rcases s with ⟨⟨w, ⟨a, b, p⟩, q⟩, hp, hq⟩
    apply Subtype.ext; dsimp only
    exact Prod.ext rfl (Prod.ext
      (congrArg (fun t ↦ (⟨a, b, t⟩ : TauCeti.Quiver.TotalPath (Fin n₁)))
        (splitPinLead isPin₁ p).heq.symm) rfl)
  refine
    { wt := fun u ↦ shuffleWt2 wt₁ wt₂ u.1
      deg := fun u ↦ shuffleDeg2 D₁ D₂ isPin₁ isPin₂ u.1
      idem := fun u ↦ P₁.idem u.1.1.2.1.2.1
      idem_mem := fun u ↦ P₁.idem_mem _
      idem_d := fun u ↦ P₁.idem_d _
      idem_idem := fun u ↦ P₁.idem_idem _
      gen := fun u ↦ mkS u.1
      gen_mem := fun u ↦ single_mem_shuffleGrading2 (D₁ := D₁) (D₂ := D₂) u.1 1
      idem_gen := fun u ↦ by
        change (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
            (P₁.forget.toAlgebraHom (P₁.idem _)) * shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1 = _
        rw [P₁.forget_idem, vertexIdempotent_eq_ofPath]
        exact (shufInclL₀_mul_single D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ .nil (pinCount_nil _ _) u.1).trans
          (by rw [dif_pos rfl]; rfl)
      coord := coord
      coord_mem := fun u m s hs ↦ by
        obtain ⟨F, c, hsum, hdeg⟩ := hsum_S s
        rw [hsum, map_sum]
        refine Submodule.sum_mem _ fun t ht ↦ ?_
        rw [map_smul, hcoord_single]
        have hdt := hdeg m hs t ht
        dsimp only [coordS]
        split_ifs with hu
        · refine Submodule.smul_mem _ _ ?_
          subst hu
          have hm := P₁.liftPath_mem (splitPinLead isPin₁ t.1.2.1.2.2).pref
            (splitPinLead isPin₁ t.1.2.1.2.2).hpref
          have hdeq : (splitPinLead isPin₁ t.1.2.1.2.2).pref.addWeight D₁.degree =
              m - shuffleDeg2 D₁ D₂ isPin₁ isPin₂
                ⟨(t.1.1, ⟨t.1.2.1.1, _, (splitPinLead isPin₁ t.1.2.1.2.2).rest⟩, t.1.2.2),
                  by simpa [PinLeadSplit.pinCount_rest] using t.2.1, t.2.2⟩ := by
            have := (splitPinLead isPin₁ t.1.2.1.2.2).addWeight_eq D₁.degree
            simp only [shuffleDeg2] at hdt ⊢; omega
          exact hdeq ▸ hm
        · rw [smul_zero]; exact Submodule.zero_mem _
      coord_left := fun u b s ↦ by
        obtain ⟨F, c, hs, _⟩ := hsum_S s
        conv_lhs => rw [hs, Finset.mul_sum, map_sum]
        conv_rhs => rw [hs, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm]
        congr 1
        let x : pathAlgebra R (Fin n₁) := P₁.forget.toAlgebraHom b
        have hpf_x : IsPinFree isPin₁ x := P₁.forget_isPinFree b
        refine P₁.forget_injective ?_
        have hmul_eq : ∀ q : TauCeti.Quiver.TotalPath (Fin n₁), pinCount isPin₁ q.2.2 = 0 →
            P₁.forget.toAlgebraHom (coord u ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
              (ofPath q) * mkS t)) =
            ofPath q * P₁.forget.toAlgebraHom (coord u (mkS t)) := fun q hq ↦ by
          rw [shufInclL₀_mul_single D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ q.2.2 hq t, hcoord_single]
          let sp := splitPinLead isPin₁ t.1.2.1.2.2
          by_cases hct : t.1.2.1.2.1 = q.1
          · rw [dif_pos hct, hcoord_single]
            rcases t with ⟨⟨w, ⟨a, r_v, r⟩, r₂⟩, hr, hr₂⟩
            rcases q with ⟨i₀, j₀, q₀⟩
            dsimp only at hct hq hr hr₂ sp ⊢; subst hct
            let comb : PinLeadSplit isPin₁ (r.comp q₀) :=
              ⟨sp.mid, sp.rest, sp.pref.comp q₀, by rw [pinCount_comp, hq, sp.hpref], sp.hlead,
                by rw [← Quiver.Path.comp_assoc, sp.heq]⟩
            have hgen : ∀ (sp' : PinLeadSplit isPin₁ (r.comp q₀)),
                P₁.forget.toAlgebraHom (if (⟨⟨(w, ⟨a, sp'.mid, sp'.rest⟩, r₂),
                  by simpa [PinLeadSplit.pinCount_rest, pinCount_comp, hq] using hr, hr₂⟩, sp'.hlead⟩ :
                    PinLeadingIdx isPin₁ isPin₂) = u
                  then P₁.liftPath sp'.pref sp'.hpref else 0) =
                ofPath ⟨r_v, j₀, q₀⟩ * P₁.forget.toAlgebraHom (coordS u ⟨(w, ⟨a, r_v, r⟩, r₂), hr, hr₂⟩) := fun sp' ↦ by
              obtain ⟨hm, hrr, hff⟩ := PinLeadSplit.unique sp' comb
              rcases sp' with ⟨m', r', f', hpf', hld', heq'⟩
              dsimp only [comb] at hm hrr hff ⊢
              subst hm; cases eq_of_heq hrr; cases eq_of_heq hff
              dsimp only [coordS, splitShuffleK]
              split_ifs
              · rw [PinFreeSub.forget_liftPath, PinFreeSub.forget_liftPath, ofPath_mul_ofPath_of_comp]
              · rw [map_zero, mul_zero]
            exact hgen (splitPinLead isPin₁ (r.comp q₀))
          · rw [dif_neg hct, map_zero, map_zero]
            dsimp only [coordS, splitShuffleK]
            split_ifs
            · rw [PinFreeSub.forget_liftPath,
                ofPath_mul_ofPath_of_not_composable (by simpa [eq_comm] using hct)]
            · rw [map_zero, mul_zero]
        change P₁.forget.toAlgebraHom (coord u ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom x *
            mkS t)) = P₁.forget.toAlgebraHom (b * coord u (mkS t))
        conv_rhs => rw [map_mul]
        change _ = x * P₁.forget.toAlgebraHom (coord u (mkS t))
        rw [pathAlgebra_eq_sum x, map_sum, Finset.sum_mul, Finset.sum_mul, map_sum, map_sum]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [map_smul, smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hmul_eq q (hpf_x q hq)]
      coord_expand := fun s ↦ by
        obtain ⟨Fs, cs, hsum, _⟩ := hsum_S s
        let F := Fs.image (fun t ↦ (splitShuffleK P₁ t).2)
        refine ⟨F, ?_⟩
        have hterm : ∀ t ∈ Fs,
            mkS t = ∑ u ∈ F, φ.toAlgebraHom (coordS u t) * mkS u.1 := fun t ht ↦ by
          dsimp only [coordS]
          rw [Finset.sum_eq_single_of_mem _ (Finset.mem_image_of_mem _ ht)
            (fun u _ hu ↦ by rw [if_neg hu.symm, map_zero, zero_mul]), if_pos rfl]
          exact hsingle_eq t
        conv_lhs => rw [hsum]
        rw [Finset.sum_congr rfl fun t ht ↦ congrArg (cs t • ·) (hterm t ht),
          Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum, Finset.sum_comm (s := Fs)]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        conv_rhs => rw [hsum, map_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [map_smul, hcoord_single, map_smul, smul_mul_assoc]
      coord_gen := fun u v ↦ by
        rw [hcoord_single]; dsimp only [coordS]
        rw [splitShuffleK_self P₁ v]
        by_cases h : u = v
        · subst h; change (if u = u then P₁.idem _ else 0) = if u = u then P₁.idem _ else 0; rfl
        · rw [if_neg (Ne.symm h), if_neg h]
      coord_d_ge := fun u v hle ↦ by
        have hd := shuffleD2_mem_ltWt D₁ D₂ hw₁ hw₂ v.1
        change coord u (shuffleD2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single v.1 (1 : R))) = 0
        refine Submodule.span_induction (p := fun z _ ↦ coord u z = 0) ?_ (map_zero _)
          (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
          (fun r _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hd
        rintro _ ⟨t, ht, rfl⟩
        change coord u (mkS t) = 0
        rw [hcoord_single]; dsimp only [coordS, splitShuffleK]
        split_ifs with hu
        · exfalso
          have hwt : shuffleWt2 wt₁ wt₂
              ⟨(t.1.1, ⟨t.1.2.1.1, _, (splitPinLead isPin₁ t.1.2.1.2.2).rest⟩, t.1.2.2),
                ((splitPinLead isPin₁ t.1.2.1.2.2).pinCount_rest).trans t.2.1, t.2.2⟩ ≤
              shuffleWt2 wt₁ wt₂ t := by
            simp only [shuffleWt2]
            have := (splitPinLead isPin₁ t.1.2.1.2.2).addWeight_rest_le wt₁
            omega
          have htu : shuffleWt2 wt₁ wt₂ t < shuffleWt2 wt₁ wt₂ v.1 := ht
          have hue := congrArg (fun x : PinLeadingIdx isPin₁ isPin₂ ↦ shuffleWt2 wt₁ wt₂ x.1) hu
          dsimp only at hue; omega
        · rfl }

/-- Unique split of a path `p : i ⟶ j` as `tail.comp head` with `pinCount head = k` and
`IsPinLeading tail`. -/
structure AfterNPinsLeadSplit {n : ℕ} [Q : Quiver.{0} (Fin n)]
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) (k : ℕ) {i j : Fin n} (p : Quiver.Path i j) where
  mid : Fin n
  head : Quiver.Path mid j
  tail : Quiver.Path i mid
  hpin : pinCount isPin head = k
  hlead : IsPinLeading isPin tail
  heq : tail.comp head = p

/-- Compute `AfterNPinsLeadSplit` by chaining `splitAfterNPins` and `splitPinLead`. -/
def splitAfterNPinsLead {n : ℕ} [Q : Quiver.{0} (Fin n)]
    (isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool) (k : ℕ) {i j : Fin n}
    (p : Quiver.Path i j) (hk : k ≤ pinCount isPin p) :
    AfterNPinsLeadSplit isPin k p :=
  let r := splitAfterNPins isPin k p hk
  let s := splitPinLead isPin r.tail
  ⟨s.mid, s.pref.comp r.head, s.rest,
    by rw [pinCount_comp, r.hpin, s.hpref, add_zero],
    s.hlead,
    by rw [← Quiver.Path.comp_assoc, s.heq, r.heq]⟩

lemma AfterNPinsLeadSplit.unique {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {k : ℕ} {i j : Fin n} {p : Quiver.Path i j}
    (s₁ s₂ : AfterNPinsLeadSplit isPin k p) :
    s₁.mid = s₂.mid ∧ HEq s₁.head s₂.head ∧ HEq s₁.tail s₂.tail := by
  rcases s₁ with ⟨m₁, h₁, t₁, hp₁, hl₁, he₁⟩
  rcases s₂ with ⟨m₂, h₂, t₂, hp₂, hl₂, he₂⟩
  have heq : t₁.comp h₁ = t₂.comp h₂ := he₁.trans he₂.symm
  induction h₁ generalizing k with
  | nil =>
    cases h₂ with
    | nil => exact ⟨rfl, HEq.rfl, heq_of_eq (by simpa using heq)⟩
    | cons h₂' e =>
      have h : t₁ = (t₂.comp h₂').cons e := by simpa using heq
      rw [h] at hl₁; dsimp [IsPinLeading] at hl₁
      have hk0 : 0 = k := by simpa using hp₁
      simp [pinCount_cons, hl₁] at hp₂; omega
  | cons h₁' e₁ ih =>
    cases h₂ with
    | nil =>
      have h : (t₁.comp h₁').cons e₁ = t₂ := by simpa using heq
      rw [← h] at hl₂; dsimp [IsPinLeading] at hl₂
      have hk0 : 0 = k := by simpa using hp₂
      simp [pinCount_cons, hl₂] at hp₁; omega
    | cons h₂' e₂ =>
      simp only [Quiver.Path.comp_cons, Quiver.Path.cons.injEq] at heq
      rcases heq with ⟨rfl, ht, rfl⟩
      cases hc : isPin e₁
      · rw [pinCount_cons, hc] at hp₁ hp₂
        obtain ⟨rfl, hhh, htt⟩ := ih (by simpa using hp₁) rfl h₂' (by simpa using hp₂)
          (eq_of_heq ht).symm (eq_of_heq ht)
        cases eq_of_heq hhh
        exact ⟨rfl, HEq.rfl, htt⟩
      · cases k with
        | zero => simp [pinCount_cons, hc] at hp₁
        | succ k' =>
          simp [pinCount_cons, hc] at hp₁ hp₂
          obtain ⟨hm, hhh, htt⟩ := ih (k := k') (by omega) rfl h₂' (by omega)
            (eq_of_heq ht).symm (eq_of_heq ht)
          exact ⟨hm, by cases hm; cases eq_of_heq hhh; exact HEq.rfl, htt⟩

lemma AfterNPinsLeadSplit.pinCount_tail {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} {k : ℕ} {i j : Fin n} {p : Quiver.Path i j}
    (s : AfterNPinsLeadSplit isPin k p) : pinCount isPin s.tail = pinCount isPin p - k := by
  rcases s with ⟨m, h, t, hp, _, rfl⟩; dsimp only; rw [pinCount_comp, hp]; omega

lemma AfterNPinsLeadSplit.addWeight_tail_le {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (wt : ∀ {i j : Fin n}, Q.Hom i j → ℕ)
    {k : ℕ} {i j : Fin n} {p : Quiver.Path i j} (s : AfterNPinsLeadSplit isPin k p) :
    s.tail.addWeight wt ≤ p.addWeight wt := by
  rcases s with ⟨m, h, t, _, _, rfl⟩; dsimp only; rw [Quiver.Path.addWeight_comp]; omega

lemma AfterNPinsLeadSplit.addWeight_eq {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {isPin : ∀ {i j : Fin n}, Q.Hom i j → Bool} (wt : ∀ {i j : Fin n}, Q.Hom i j → ℤ)
    {k : ℕ} {i j : Fin n} {p : Quiver.Path i j} (s : AfterNPinsLeadSplit isPin k p) :
    p.addWeight wt = s.tail.addWeight wt + s.head.addWeight wt := by
  rcases s with ⟨m, h, t, _, _, rfl⟩; dsimp only; rw [Quiver.Path.addWeight_comp]

lemma splitFirstTrue_unique {k₁ k₂ : ℕ} {w₁ w₂ : List Bool}
    (h : List.replicate k₁ false ++ true :: w₁ = List.replicate k₂ false ++ true :: w₂) :
    k₁ = k₂ ∧ w₁ = w₂ := by
  induction k₁ generalizing k₂ with
  | zero =>
    cases k₂ with
    | zero => simpa using h
    | succ _ => simp [List.replicate_succ] at h
  | succ k₁' ih =>
    cases k₂ with
    | zero => simp [List.replicate_succ] at h
    | succ k₂' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

/-- Index type for `shuffleDGA2 D₁ D₂` as a left `A := D₁ ⊗ B₂`-module. -/
abbrev AHead (P₂ : SinglePinExt R B₂ D₂ isPin₂) : Type :=
  (Fin n₁ × Fin n₂) ⊕ KHead isPin₁ isPin₂ P₂.v₅

/-- Generator of `shuffleDGA2 D₁ D₂` over `A := D₁ ⊗ B₂` indexed by `AHead`. -/
def genA (P₂ : SinglePinExt R B₂ D₂ isPin₂) :
    AHead B₂ D₂ isPin₁ isPin₂ P₂ → (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A
  | .inl (i, j) => shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ (shuffleNil2 isPin₁ isPin₂ i j)
  | .inr u => shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ (KHead.consEta P₂.η P₂.η_pin u)

/-- Left multiplication by `ofA (ofPath p₁ ⊗ₜ liftPath q₀)` on `shufSingle s`. -/
lemma shufInclA_mul_single (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (p₁ : TauCeti.Quiver.TotalPath (Fin n₁)) (q₀ : TauCeti.Quiver.TotalPath (Fin n₂))
    (hq₀ : pinCount isPin₂ q₀.2.2 = 0) (s : ShuffleIdx2 isPin₁ isPin₂) :
    (shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂).toAlgebraHom
        (GradedTensorProduct.of R D₁.algebra.grading B₂.grading
          (ofPath p₁ ⊗ₜ[R] P₂.liftPath q₀.2.2 hq₀)) *
        shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ s =
      if h : s.1.2.1.2.1 = p₁.1 ∧ s.1.2.2.2.1 = q₀.1 then
        ((q₀.2.2.addWeight D₂.degree * s.1.2.1.2.2.addWeight D₁.degree).negOnePow : ℤ) •
          shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
            ⟨(List.replicate (pinCount isPin₁ p₁.2.2) false ++ s.1.1,
              ⟨s.1.2.1.1, p₁.2.1, (h.1 ▸ s.1.2.1.2.2).comp p₁.2.2⟩,
              ⟨s.1.2.2.1, q₀.2.1, (h.2 ▸ s.1.2.2.2.2).comp q₀.2.2⟩),
              by
                rcases s with ⟨⟨w, ⟨a₁, b₁, r₁⟩, ⟨a₂, b₂, r₂⟩⟩, hr₁, hr₂⟩
                dsimp only at h hr₁ ⊢; cases h.1
                rw [List.count_append, List.count_replicate_self, pinCount_comp, hr₁],
              by
                rcases s with ⟨⟨w, ⟨a₁, b₁, r₁⟩, ⟨a₂, b₂, r₂⟩⟩, hr₁, hr₂⟩
                dsimp only at h hr₂ ⊢; cases h.2
                rw [List.count_append, List.count_replicate, if_neg (by decide), zero_add,
                  pinCount_comp, hq₀, zero_add, hr₂]⟩
      else 0 := by
  rw [shufInclA_tmul, PinFreeSub.forget_liftPath, shuffleInclL2_mul_inclR2_ofPath,
    hq₀, List.replicate_zero, List.append_nil]
  change shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ _ (Finsupp.single s (1 : R)) = _
  rw [← embedShuffle2_single s,
    shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
      (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin₁) p₁ rfl)
      (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin₂) q₀ hq₀)
      (HasPinCount.ofPath (R := R) (isPin := isPin₁) s.1.2.1 s.2.1)
      (HasPinCount.ofPath (R := R) (isPin := isPin₂) s.1.2.2 s.2.2)
      (ofPath_mem_gradeBy D₂.degree q₀) (ofPath_mem_gradeBy D₁.degree s.1.2.1)]
  by_cases h : s.1.2.1.2.1 = p₁.1 ∧ s.1.2.2.2.1 = q₀.1
  · rw [dif_pos h]
    rcases s with ⟨⟨w, ⟨a₁, b₁, r₁⟩, ⟨a₂, b₂, r₂⟩⟩, hr₁, hr₂⟩
    rcases p₁ with ⟨i₁, j₁, p₁⟩; rcases q₀ with ⟨i₂, j₂, q₀⟩
    dsimp only at h hq₀ hr₁ hr₂ ⊢; rcases h with ⟨rfl, rfl⟩
    rw [ofPath_mul_ofPath_of_comp, ofPath_mul_ofPath_of_comp, embedShuffle2_ofPath]
  · rw [dif_neg h]
    by_cases h1 : s.1.2.1.2.1 = p₁.1
    · have h2 : s.1.2.2.2.1 ≠ q₀.1 := fun hc ↦ h ⟨h1, hc⟩
      have h0 : (ofPath q₀ : pathAlgebra R (Fin n₂)) * ofPath s.1.2.2 = 0 :=
        ofPath_mul_ofPath_of_not_composable (by simpa [eq_comm] using h2)
      rw [h0, map_zero, smul_zero]
    · rw [ofPath_mul_ofPath_of_not_composable (by simpa [eq_comm] using h1), map_zero,
        LinearMap.zero_apply, smul_zero]

/-- Split a `ShuffleIdx2` into `(a ∈ A := D₁ ⊗ B₂, v : AHead)` such that
`shufSingle s = shufInclA a * genA v`. -/
def splitShuffleA (P₂ : SinglePinExt R B₂ D₂ isPin₂) (s : ShuffleIdx2 isPin₁ isPin₂) :
    (D₁.algebra.tensorProduct B₂).A × AHead B₂ D₂ isPin₁ isPin₂ P₂ :=
  let ofA : D₁.algebra.A ⊗[R] B₂.A →ₗ[R] (D₁.algebra.tensorProduct B₂).A :=
    (GradedTensorProduct.of R D₁.algebra.grading B₂.grading).toLinearMap
  if h : 0 < s.1.1.count true then
    let r := splitFirstTrue s.1.1 h
    have hw : s.1.1 = List.replicate r.1 false ++ true :: r.2 := splitFirstTrue_spec s.1.1 h
    have hk : r.1 ≤ pinCount isPin₁ s.1.2.1.2.2 := by
      have h1 := congrArg (List.count false) hw
      rw [List.count_append, List.count_replicate_self, List.count_cons_of_ne (by decide)] at h1
      have hp : pinCount isPin₁ s.1.2.1.2.2 = s.1.1.count false := s.2.1
      omega
    let sp := splitAfterNPinsLead isPin₁ r.1 s.1.2.1.2.2 hk
    have hq_pos : 0 < pinCount isPin₂ s.1.2.2.2.2 := by
      have hq : pinCount isPin₂ s.1.2.2.2.2 = s.1.1.count true := s.2.2
      omega
    let sq := splitFirstPin isPin₂ s.1.2.2.2.2 hq_pos
    have huniq := P₂.isPin_unique sq.arrow sq.hpin
    let hi : sq.mid₁ = P₂.v₅ := huniq.choose
    let sgn : ℤ := ((sq.pref.addWeight D₂.degree * sp.tail.addWeight D₁.degree).negOnePow : ℤ)
    let a := sgn • ofA (ofPath ⟨sp.mid, s.1.2.1.2.1, sp.head⟩ ⊗ₜ[R] P₂.liftPath sq.pref sq.hpref)
    have hrc : pinCount isPin₂ (hi ▸ sq.rest) = pinCount isPin₂ sq.rest := by
      have hg : ∀ (sq' : FirstPinSplit isPin₂ s.1.2.2.2.2) (hi' : sq'.mid₁ = P₂.v₅),
          pinCount isPin₂ (hi' ▸ sq'.rest) = pinCount isPin₂ sq'.rest := by
        rintro ⟨m1, m2, r', ar, pr, _, _, _⟩ hi'; dsimp only at hi' ⊢; subst hi'; rfl
      exact hg sq hi
    let u : KHead isPin₁ isPin₂ P₂.v₅ :=
      ⟨⟨(r.2, ⟨s.1.2.1.1, sp.mid, sp.tail⟩, ⟨s.1.2.2.1, P₂.v₅, hi ▸ sq.rest⟩),
        by
          dsimp only
          have h1 := congrArg (List.count false) hw
          rw [List.count_append, List.count_replicate_self, List.count_cons_of_ne (by decide)] at h1
          have h2 : pinCount isPin₁ sp.tail = pinCount isPin₁ s.1.2.1.2.2 - r.1 := sp.pinCount_tail
          have h3 : pinCount isPin₁ s.1.2.1.2.2 = s.1.1.count false := s.2.1
          change pinCount isPin₁ sp.tail = r.2.count false
          omega,
        by
          dsimp only
          have h1 := congrArg (List.count true) hw
          rw [List.count_append, List.count_replicate, if_neg (by decide), zero_add,
            List.count_cons_self] at h1
          have h2 : pinCount isPin₂ s.1.2.2.2.2 = 1 + pinCount isPin₂ sq.rest := sq.pinCount_eq
          have h3 : pinCount isPin₂ s.1.2.2.2.2 = s.1.1.count true := s.2.2
          change pinCount isPin₂ (hi ▸ sq.rest) = r.2.count true
          omega⟩,
        sp.hlead, rfl⟩
    (a, .inr u)
  else
    have hq0 : pinCount isPin₂ s.1.2.2.2.2 = 0 := by
      have h3 : pinCount isPin₂ s.1.2.2.2.2 = s.1.1.count true := s.2.2
      omega
    (ofA (ofPath s.1.2.1 ⊗ₜ[R] P₂.liftPath s.1.2.2.2.2 hq0), .inl (s.1.2.1.1, s.1.2.2.1))

lemma splitShuffleA_eq (P₂ : SinglePinExt R B₂ D₂ isPin₂) (s : ShuffleIdx2 isPin₁ isPin₂) :
    shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ s =
      (shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂).toAlgebraHom
          (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s).1 *
        genA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂
          (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s).2 := by
  dsimp only [splitShuffleA]
  by_cases h : 0 < s.1.1.count true
  · rw [dif_pos h]
    dsimp only [genA]
    rw [map_zsmul, smul_mul_assoc]
    let hk : (splitFirstTrue s.1.1 h).1 ≤ pinCount isPin₁ s.1.2.1.2.2 := by
      have h1 := congrArg (List.count false) (splitFirstTrue_spec s.1.1 h)
      rw [List.count_append, List.count_replicate_self, List.count_cons_of_ne (by decide)] at h1
      have hp : pinCount isPin₁ s.1.2.1.2.2 = s.1.1.count false := s.2.1; omega
    let hq_pos : 0 < pinCount isPin₂ s.1.2.2.2.2 := by
      have hq : pinCount isPin₂ s.1.2.2.2.2 = s.1.1.count true := s.2.2; omega
    let sp := splitAfterNPinsLead isPin₁ (splitFirstTrue s.1.1 h).1 s.1.2.1.2.2 hk
    let sq := splitFirstPin isPin₂ s.1.2.2.2.2 hq_pos
    let hi : sq.mid₁ = P₂.v₅ := (P₂.isPin_unique sq.arrow sq.hpin).choose
    have hrc : pinCount isPin₂ (hi ▸ sq.rest) = pinCount isPin₂ sq.rest := by
      have hg : ∀ (sq' : FirstPinSplit isPin₂ s.1.2.2.2.2) (hi' : sq'.mid₁ = P₂.v₅),
          pinCount isPin₂ (hi' ▸ sq'.rest) = pinCount isPin₂ sq'.rest := by
        rintro ⟨m1, m2, r', ar, pr, _, _, _⟩ hi'; dsimp only at hi' ⊢; subst hi'; rfl
      exact hg sq hi
    let u : KHead isPin₁ isPin₂ P₂.v₅ :=
      ⟨⟨((splitFirstTrue s.1.1 h).2, ⟨s.1.2.1.1, sp.mid, sp.tail⟩, ⟨s.1.2.2.1, P₂.v₅, hi ▸ sq.rest⟩),
        by
          have h1 := congrArg (List.count false) (splitFirstTrue_spec s.1.1 h)
          rw [List.count_append, List.count_replicate_self, List.count_cons_of_ne (by decide)] at h1
          have h2 : pinCount isPin₁ sp.tail = pinCount isPin₁ s.1.2.1.2.2 - (splitFirstTrue s.1.1 h).1 := sp.pinCount_tail
          have h3 : pinCount isPin₁ s.1.2.1.2.2 = s.1.1.count false := s.2.1
          change pinCount isPin₁ sp.tail = (splitFirstTrue s.1.1 h).2.count false; omega,
        by
          have h1 := congrArg (List.count true) (splitFirstTrue_spec s.1.1 h)
          rw [List.count_append, List.count_replicate, if_neg (by decide), zero_add,
            List.count_cons_self] at h1
          have h2 : pinCount isPin₂ s.1.2.2.2.2 = 1 + pinCount isPin₂ sq.rest := sq.pinCount_eq
          have h3 : pinCount isPin₂ s.1.2.2.2.2 = s.1.1.count true := s.2.2
          change pinCount isPin₂ (hi ▸ sq.rest) = (splitFirstTrue s.1.1 h).2.count true; omega⟩,
        sp.hlead, rfl⟩
    change shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ s = _ •
      ((shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂).toAlgebraHom
        (GradedTensorProduct.of R D₁.algebra.grading B₂.grading
          (ofPath ⟨sp.mid, s.1.2.1.2.1, sp.head⟩ ⊗ₜ[R] P₂.liftPath sq.pref sq.hpref)) *
        shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ (KHead.consEta P₂.η P₂.η_pin u))
    rw [shufInclA_mul_single D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂
      ⟨sp.mid, s.1.2.1.2.1, sp.head⟩ ⟨sq.mid₂, s.1.2.2.2.1, sq.pref⟩ sq.hpref
      (KHead.consEta P₂.η P₂.η_pin u)]
    have hj : sq.mid₂ = P₂.v₄ := (P₂.isPin_unique sq.arrow sq.hpin).choose_spec.choose
    have hη_eq : hi ▸ hj ▸ sq.arrow = P₂.η := (P₂.isPin_unique sq.arrow sq.hpin).choose_spec.choose_spec
    rw [dif_pos ⟨rfl, hj.symm⟩, smul_smul]
    refine (one_zsmul _).symm.trans (congrArg₂ (· • ·) (sgn_sq_v _).symm ?_)
    apply congrArg (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)
    apply Subtype.ext
    apply Prod.ext ((splitFirstTrue_spec s.1.1 h).trans
      (congrArg (fun k ↦ List.replicate k false ++ true :: (splitFirstTrue s.1.1 h).2) sp.hpin.symm))
    apply Prod.ext
    · have hp : ∀ (a₁ b₁ : Fin n₁) (p : Quiver.Path a₁ b₁) (k : ℕ) (sp' : AfterNPinsLeadSplit isPin₁ k p),
          (⟨a₁, b₁, p⟩ : TauCeti.Quiver.TotalPath (Fin n₁)) = ⟨a₁, b₁, sp'.tail.comp sp'.head⟩ := by
        rintro a₁ b₁ p k ⟨m, hd, tl, _, _, rfl⟩; rfl
      exact hp s.1.2.1.1 s.1.2.1.2.1 s.1.2.1.2.2 _ sp
    · have hsq : ∀ (a₂ b₂ : Fin n₂) (q : Quiver.Path a₂ b₂) (sq' : FirstPinSplit isPin₂ q)
          (hi' : sq'.mid₁ = P₂.v₅) (hj' : sq'.mid₂ = P₂.v₄) (he : hi' ▸ hj' ▸ sq'.arrow = P₂.η),
          (⟨a₂, b₂, q⟩ : TauCeti.Quiver.TotalPath (Fin n₂)) =
            ⟨a₂, b₂, (hj'.symm ▸ (hi' ▸ sq'.rest).cons P₂.η).comp sq'.pref⟩ := by
        rintro a₂ b₂ q ⟨m1, m2, r', ar, pr, _, _, rfl⟩ hi' hj' he
        dsimp only at hi' hj' he ⊢; subst hi'; subst hj'; subst he; rfl
      exact hsq s.1.2.2.1 s.1.2.2.2.1 s.1.2.2.2.2 sq hi hj hη_eq
  · rw [dif_neg h]
    dsimp only [genA]
    have hq0 : pinCount isPin₂ s.1.2.2.2.2 = 0 := by
      have h3 : pinCount isPin₂ s.1.2.2.2.2 = s.1.1.count true := s.2.2; omega
    change shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ s =
      (shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂).toAlgebraHom
        (GradedTensorProduct.of R D₁.algebra.grading B₂.grading
          (ofPath s.1.2.1 ⊗ₜ[R] P₂.liftPath s.1.2.2.2.2 hq0)) *
        shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ (shuffleNil2 isPin₁ isPin₂ s.1.2.1.1 s.1.2.2.1)
    rw [shufInclA_mul_single D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂
      s.1.2.1 s.1.2.2 hq0 (shuffleNil2 isPin₁ isPin₂ s.1.2.1.1 s.1.2.2.1), dif_pos ⟨rfl, rfl⟩,
      show (shuffleNil2 isPin₁ isPin₂ s.1.2.1.1 s.1.2.2.1).1.2.1.2.2.addWeight D₁.degree = 0 from
        Quiver.Path.addWeight_nil D₁.degree _,
      mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul]
    apply congrArg (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)
    apply Subtype.ext
    have hw0 : s.1.1 = List.replicate (pinCount isPin₁ s.1.2.1.2.2) false := by
      rw [s.2.1]; exact replicate_false_of_count_true_zero s.1.1 (by omega)
    rcases s with ⟨⟨w, ⟨a₁, b₁, p⟩, ⟨a₂, b₂, q⟩⟩, hp, hq⟩
    dsimp only at hw0 hq0 hp hq ⊢
    exact Prod.ext (by simpa [shuffleNil2] using hw0)
      (Prod.ext (by simp [shuffleNil2]) (by simp [shuffleNil2]))

set_option maxHeartbeats 800000 in
/-- `RegularLeftDecomp` for `shufInclA : D₁ ⊗ B₂ → shuffleDGA2 D₁ D₂` indexed by `AHead`. -/
def shufInclA_decomp
    {wt₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → ℕ} {wt₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → ℕ}
    (hw₁ : IsWeighted R wt₁ D₁) (hw₂ : IsWeighted R wt₂ D₂)
    (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    [DecidableEq (AHead B₂ D₂ isPin₁ isPin₂ P₂)] :
    RegularLeftDecomp (shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂)
      (AHead B₂ D₂ isPin₁ isPin₂ P₂) := by
  let S := shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let A := D₁.algebra.tensorProduct B₂
  let φ := shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂
  let ofA : D₁.algebra.A ⊗[R] B₂.A ≃ₗ[R] A.A := GradedTensorProduct.of R D₁.algebra.grading B₂.grading
  let mkS := shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let gA := genA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂
  let wtA : AHead B₂ D₂ isPin₁ isPin₂ P₂ → ℕ
    | .inl _ => 0
    | .inr u => 1 + shuffleWt2 wt₁ wt₂ (KHead.consEta P₂.η P₂.η_pin u)
  let degA : AHead B₂ D₂ isPin₁ isPin₂ P₂ → ℤ
    | .inl _ => 0
    | .inr u => shuffleDeg2 D₁ D₂ isPin₁ isPin₂ (KHead.consEta P₂.η P₂.η_pin u)
  let idemA : AHead B₂ D₂ isPin₁ isPin₂ P₂ → A.A
    | .inl (i, j) => ofA (vertexIdempotent R i ⊗ₜ[R] P₂.idem j)
    | .inr u => ofA (vertexIdempotent R u.1.1.2.1.2.1 ⊗ₜ[R] P₂.idem P₂.v₄)
  let coordS (v : AHead B₂ D₂ isPin₁ isPin₂ P₂) (s : ShuffleIdx2 isPin₁ isPin₂) : A.A :=
    let r := splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s
    if r.2 = v then r.1 else 0
  let coord (v : AHead B₂ D₂ isPin₁ isPin₂ P₂) : S.A →ₗ[R] A.A :=
    Finsupp.linearCombination R (coordS v)
  have hcoord_single : ∀ v s, coord v (mkS s) = coordS v s := fun v s ↦
    (Finsupp.linearCombination_single R (1 : R) s (v := coordS v)).trans (one_smul R _)
  have hsum_S : ∀ s : S.A, ∃ F : Finset (ShuffleIdx2 isPin₁ isPin₂), ∃ c : ShuffleIdx2 isPin₁ isPin₂ → R,
      s = ∑ t ∈ F, c t • mkS t ∧ (∀ m, s ∈ S.grading m → ∀ t ∈ F, shuffleDeg2 D₁ D₂ isPin₁ isPin₂ t = m) := by
    intro s; let s' : ShuffleIdx2 isPin₁ isPin₂ →₀ R := s
    refine ⟨s'.support, s', ?_, fun m hm t ht ↦ hm t ht⟩
    change s' = ∑ t ∈ s'.support, s' t • Finsupp.single t (1 : R)
    conv_lhs => rw [← Finsupp.sum_single s']
    exact Finset.sum_congr rfl fun t _ ↦ by simp
  have hofA_eq_mul : ∀ (a : D₁.algebra.A) (b : B₂.A),
      ofA (a ⊗ₜ[R] b) = (tensorInclLeft D₁.algebra B₂).toAlgebraHom a *
        (tensorInclRight D₁.algebra B₂).toAlgebraHom b := fun a b ↦ by
    change GradedTensorProduct.of R D₁.algebra.grading B₂.grading (a ⊗ₜ[R] b) =
      GradedTensorProduct.includeLeft D₁.algebra.grading B₂.grading a *
        GradedTensorProduct.includeRight D₁.algebra.grading B₂.grading b
    rw [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
    exact ((GradedTensorProduct.tmul_zero_coe_mul_coe_tmul D₁.algebra.grading B₂.grading a
      ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ b).trans
      (by rw [mul_one, one_mul])).symm
  have hofA_mul_ofA : ∀ (a₁ a₂ : D₁.algebra.A) (b₁ b₂ : B₂.A),
      b₁ ∈ B₂.grading 0 → ofA (a₁ ⊗ₜ[R] b₁) * ofA (a₂ ⊗ₜ[R] b₂) = ofA ((a₁ * a₂) ⊗ₜ[R] (b₁ * b₂)) := by
    intro a₁ a₂ b₁ b₂ hb₁
    rw [hofA_eq_mul, hofA_eq_mul, hofA_eq_mul, map_mul, map_mul, mul_assoc, ← mul_assoc _ _ ((tensorInclRight D₁.algebra B₂).toAlgebraHom b₂)]
    have hcomm : (tensorInclRight D₁.algebra B₂).toAlgebraHom b₁ * (tensorInclLeft D₁.algebra B₂).toAlgebraHom a₂ =
        (tensorInclLeft D₁.algebra B₂).toAlgebraHom a₂ * (tensorInclRight D₁.algebra B₂).toAlgebraHom b₁ := by
      induction a₂ using DirectSum.Decomposition.inductionOn D₁.algebra.grading with
      | zero => rw [map_zero, mul_zero, zero_mul]
      | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]
      | @homogeneous m x =>
        have hc := tensorInclRight_mul_left_comm' R x.2 hb₁
        rwa [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at hc
    simp only [mul_assoc, hcomm]
  have hofA_mem : ∀ (p q : ℤ) (a : D₁.algebra.A) (b : B₂.A),
      a ∈ D₁.algebra.grading p → b ∈ B₂.grading q → ofA (a ⊗ₜ[R] b) ∈ A.grading (p + q) := by
    intro p q a b ha hb
    rw [hofA_eq_mul]
    exact SetLike.mul_mem_graded ((tensorInclLeft D₁.algebra B₂).map_grading p a ha)
      ((tensorInclRight D₁.algebra B₂).map_grading q b hb)
  have hsplit_self : ∀ v : AHead B₂ D₂ isPin₁ isPin₂ P₂,
      splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂
        (v.elim (fun p ↦ shuffleNil2 isPin₁ isPin₂ p.1 p.2) (KHead.consEta P₂.η P₂.η_pin)) =
        (idemA v, v) := by
    rintro (⟨i, j⟩ | u)
    · dsimp only [Sum.elim, splitShuffleA, shuffleNil2]
      rw [dif_neg (by simp)]
      refine Prod.ext (congrArg ofA ?_) rfl
      rw [← vertexIdempotent_eq_ofPath]; simp [PinFreeSub.liftPath]
    · rcases u with ⟨⟨⟨w, ⟨a₁, b₁, p⟩, ⟨a₂, b₂, q⟩⟩, hp, hq⟩, hl, hbv⟩
      dsimp only [Sum.elim, splitShuffleA, KHead.consEta] at hbv ⊢
      subst hbv
      rw [dif_pos (by simp)]
      have hsp_eq : ∀ (sp : AfterNPinsLeadSplit isPin₁ 0 p),
          sp.mid = b₁ ∧ HEq sp.head (Quiver.Path.nil (a := b₁)) ∧ HEq sp.tail p := fun sp ↦
        AfterNPinsLeadSplit.unique sp ⟨b₁, .nil, p, pinCount_nil _ _, hl, rfl⟩
      have hsq_u := fun (sq : FirstPinSplit isPin₂ (q.cons P₂.η)) ↦
        FirstPinSplit.unique sq ⟨P₂.v₅, P₂.v₄, q, P₂.η, .nil, P₂.η_pin, pinCount_nil _ _, rfl⟩
      dsimp only [splitFirstTrue, KHead.consEta] at hsp_eq hsq_u ⊢
      have hgen : ∀ (sp : AfterNPinsLeadSplit isPin₁ 0 p) (sq : FirstPinSplit isPin₂ (q.cons P₂.η))
          (hi : sq.mid₁ = P₂.v₅)
          (hpu : pinCount isPin₁ sp.tail = w.count false)
          (hqu : pinCount isPin₂ (hi ▸ sq.rest) = w.count true),
          (((sq.pref.addWeight D₂.degree * sp.tail.addWeight D₁.degree).negOnePow : ℤ) •
              ofA.toLinearMap (ofPath ⟨sp.mid, b₁, sp.head⟩ ⊗ₜ[R] P₂.liftPath sq.pref sq.hpref),
            (Sum.inr ⟨⟨(w, ⟨a₁, sp.mid, sp.tail⟩, ⟨a₂, P₂.v₅, hi ▸ sq.rest⟩), hpu, hqu⟩, sp.hlead, rfl⟩ :
              AHead B₂ D₂ isPin₁ isPin₂ P₂)) =
          (idemA (.inr ⟨⟨(w, ⟨a₁, b₁, p⟩, ⟨a₂, P₂.v₅, q⟩), hp, hq⟩, hl, rfl⟩),
            .inr ⟨⟨(w, ⟨a₁, b₁, p⟩, ⟨a₂, P₂.v₅, q⟩), hp, hq⟩, hl, rfl⟩) := by
        intro sp sq hi _ _
        obtain ⟨hm, hh, ht⟩ := hsp_eq sp
        obtain ⟨hm1, hm2, hr, har, hpr⟩ := hsq_u sq
        rcases sp with ⟨m, hd, tl, _, _, _⟩; rcases sq with ⟨m1, m2, r', ar, pr, _, _, _⟩
        dsimp only at hm hh ht hm1 hm2 hr har hpr hi ⊢
        subst hm; subst hm1; subst hm2
        cases eq_of_heq hh; cases eq_of_heq ht; cases eq_of_heq hr; cases eq_of_heq hpr
        refine Prod.ext ?_ rfl
        simp only [Quiver.Path.addWeight_nil, zero_mul, Int.negOnePow_zero, Units.val_one,
          one_zsmul, LinearEquiv.coe_toLinearMap, idemA, ← vertexIdempotent_eq_ofPath,
          PinFreeSub.liftPath]
      exact hgen _ _ _
        (by
          obtain ⟨hm, _, ht⟩ := hsp_eq (splitAfterNPinsLead isPin₁ 0 p (Nat.zero_le _))
          have hg : ∀ (sp : AfterNPinsLeadSplit isPin₁ 0 p), sp.mid = b₁ → HEq sp.tail p →
              pinCount isPin₁ sp.tail = w.count false := by
            rintro ⟨m, hd, tl, _, _, _⟩ hm ht; dsimp only at hm ht ⊢; subst hm; cases eq_of_heq ht; exact hp
          exact hg _ hm ht)
        (by
          obtain ⟨hm1, _, hr, _, _⟩ := hsq_u (splitFirstPin isPin₂ (q.cons P₂.η) _)
          have hg : ∀ (sq : FirstPinSplit isPin₂ (q.cons P₂.η)) (hi : sq.mid₁ = P₂.v₅),
              HEq sq.rest q → pinCount isPin₂ (hi ▸ sq.rest) = w.count true := by
            rintro ⟨m1, m2, r', ar, pr, _, _, _⟩ hi hr; dsimp only at hi hr ⊢; subst hi; cases eq_of_heq hr; exact hq
          exact hg _ _ hr)
  have hwt_le : ∀ s : ShuffleIdx2 isPin₁ isPin₂,
      (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s).2.elim (fun _ ↦ 0)
        (fun u ↦ 1 + shuffleWt2 wt₁ wt₂ (KHead.consEta P₂.η P₂.η_pin u)) ≤
      shuffleWt2 wt₁ wt₂ s + 1 := by
    intro s; dsimp only [splitShuffleA]
    split_ifs with h
    · dsimp only [Sum.elim, KHead.consEta, shuffleWt2]
      have hk : (splitFirstTrue s.1.1 h).1 ≤ pinCount isPin₁ s.1.2.1.2.2 := by
        have h' := congrArg (List.count false) (splitFirstTrue_spec s.1.1 h)
        rw [List.count_append, List.count_replicate_self, List.count_cons_of_ne (by decide)] at h'
        have hp : pinCount isPin₁ s.1.2.1.2.2 = s.1.1.count false := s.2.1; omega
      have hqp : 0 < pinCount isPin₂ s.1.2.2.2.2 := by
        have hq : pinCount isPin₂ s.1.2.2.2.2 = s.1.1.count true := s.2.2; omega
      have h1 := (splitAfterNPinsLead isPin₁ (splitFirstTrue s.1.1 h).1 s.1.2.1.2.2 hk).addWeight_tail_le wt₁
      have h2 : ∀ (a₂ b₂ : Fin n₂) (q : Quiver.Path a₂ b₂) (sq : FirstPinSplit isPin₂ q)
          (hi : sq.mid₁ = P₂.v₅) (hj : sq.mid₂ = P₂.v₄) (he : hi ▸ hj ▸ sq.arrow = P₂.η),
          ((hi ▸ sq.rest).cons P₂.η).addWeight wt₂ ≤ q.addWeight wt₂ := by
        rintro a₂ b₂ q ⟨m1, m2, r', ar, pr, _, _, rfl⟩ hi hj he
        dsimp only at hi hj he ⊢; subst hi; subst hj; subst he
        rw [Quiver.Path.addWeight_comp]; exact Nat.le_add_right _ _
      let sq := splitFirstPin isPin₂ s.1.2.2.2.2 hqp
      have h2' := h2 s.1.2.2.1 s.1.2.2.2.1 s.1.2.2.2.2 sq
        (P₂.isPin_unique sq.arrow sq.hpin).choose
        (P₂.isPin_unique sq.arrow sq.hpin).choose_spec.choose
        (P₂.isPin_unique sq.arrow sq.hpin).choose_spec.choose_spec
      change 1 + ((splitAfterNPinsLead isPin₁ (splitFirstTrue s.1.1 h).1 s.1.2.1.2.2 hk).tail.addWeight wt₁ +
          (((P₂.isPin_unique sq.arrow sq.hpin).choose ▸ sq.rest).cons P₂.η).addWeight wt₂) ≤
        s.1.2.1.2.2.addWeight wt₁ + s.1.2.2.2.2.addWeight wt₂ + 1
      omega
    · dsimp only [Sum.elim]; omega
  refine
    { wt := wtA
      deg := degA
      idem := idemA
      idem_mem := fun v ↦ by
        have hv : ∀ i : Fin n₁, vertexIdempotent R i ∈ D₁.algebra.grading 0 := fun i ↦ by
          rw [vertexIdempotent_eq_ofPath]
          simpa [Quiver.Path.addWeight_nil] using ofPath_mem_gradeBy (k := R) D₁.degree ⟨i, i, .nil⟩
        rcases v with ⟨i, j⟩ | u <;>
          exact zero_add (0 : ℤ) ▸ hofA_mem 0 0 _ _ (hv _) (P₂.idem_mem _)
      idem_d := fun v ↦ by
        have hv : ∀ i : Fin n₁, vertexIdempotent R i ∈ D₁.algebra.grading 0 := fun i ↦ by
          rw [vertexIdempotent_eq_ofPath]
          simpa [Quiver.Path.addWeight_nil] using ofPath_mem_gradeBy (k := R) D₁.degree ⟨i, i, .nil⟩
        have hvd : ∀ i : Fin n₁, D₁.algebra.d (vertexIdempotent R i) = 0 := fun i ↦
          liftDerivation_vertexIdempotent R D₁.degree D₁.boundary i
        have hmain : ∀ (i : Fin n₁) (j : Fin n₂), A.d (ofA (vertexIdempotent R i ⊗ₜ[R] P₂.idem j)) = 0 := fun i j ↦ by
          rw [hofA_eq_mul, DGA.leibniz_left A ((tensorInclLeft D₁.algebra B₂).map_grading 0 _ (hv i)),
            ← (tensorInclLeft D₁.algebra B₂).map_d, ← (tensorInclRight D₁.algebra B₂).map_d,
            P₂.idem_d, hvd, map_zero, map_zero, mul_zero, smul_zero, zero_mul, add_zero]
        rcases v with ⟨i, j⟩ | u <;> exact hmain _ _
      idem_idem := fun v ↦ by
        rcases v with ⟨i, j⟩ | u <;>
          exact (hofA_mul_ofA _ _ _ _ (P₂.idem_mem _)).trans
            (by rw [vertexIdempotent_mul_self, P₂.idem_idem])
      gen := gA
      gen_mem := fun v ↦ by
        rcases v with ⟨i, j⟩ | u
        · have hd0 : shuffleDeg2 D₁ D₂ isPin₁ isPin₂ (shuffleNil2 isPin₁ isPin₂ i j) = 0 := by
            simp [shuffleDeg2, shuffleNil2]
          have hm := single_mem_shuffleGrading2 (D₁ := D₁) (D₂ := D₂) (shuffleNil2 isPin₁ isPin₂ i j) 1
          rwa [hd0] at hm
        · exact single_mem_shuffleGrading2 (D₁ := D₁) (D₂ := D₂) (KHead.consEta P₂.η P₂.η_pin u) 1
      idem_gen := fun v ↦ by
        have hlift_nil : ∀ j : Fin n₂, P₂.idem j = P₂.liftPath (Quiver.Path.nil (a := j)) (pinCount_nil isPin₂ j) :=
          fun j ↦ (by simp [PinFreeSub.liftPath])
        rcases v with ⟨i, j⟩ | u
        · dsimp only [idemA, gA, genA]
          rw [vertexIdempotent_eq_ofPath, hlift_nil j]
          exact (shufInclA_mul_single D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ ⟨i, i, .nil⟩ ⟨j, j, .nil⟩
            (pinCount_nil isPin₂ j) (shuffleNil2 isPin₁ isPin₂ i j)).trans (by
              rw [dif_pos ⟨rfl, rfl⟩]; simp [shuffleNil2, pinCount_nil])
        · dsimp only [idemA, gA, genA]
          rw [vertexIdempotent_eq_ofPath, hlift_nil P₂.v₄]
          exact (shufInclA_mul_single D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂
            ⟨u.1.1.2.1.2.1, u.1.1.2.1.2.1, .nil⟩ ⟨P₂.v₄, P₂.v₄, .nil⟩ (pinCount_nil isPin₂ P₂.v₄)
            (KHead.consEta P₂.η P₂.η_pin u)).trans (by
              rw [dif_pos ⟨rfl, rfl⟩]; simp [KHead.consEta, pinCount_nil])
      coord := coord
      coord_mem := fun v m s hs ↦ by
        obtain ⟨F, c, hsum, hdeg⟩ := hsum_S s
        rw [hsum, map_sum]; refine Submodule.sum_mem _ fun t ht ↦ ?_
        rw [map_smul, hcoord_single]; have hdt := hdeg m hs t ht
        dsimp only [coordS, splitShuffleA]
        split_ifs with h hu hu
        · subst hu; refine Submodule.smul_mem _ _ (zsmul_mem ?_ _)
          have hk : (splitFirstTrue t.1.1 h).1 ≤ pinCount isPin₁ t.1.2.1.2.2 := by
            have h' := congrArg (List.count false) (splitFirstTrue_spec t.1.1 h)
            rw [List.count_append, List.count_replicate_self, List.count_cons_of_ne (by decide)] at h'
            have hp : pinCount isPin₁ t.1.2.1.2.2 = t.1.1.count false := t.2.1; omega
          have hqp : 0 < pinCount isPin₂ t.1.2.2.2.2 := by
            have hq : pinCount isPin₂ t.1.2.2.2.2 = t.1.1.count true := t.2.2; omega
          let sp := splitAfterNPinsLead isPin₁ (splitFirstTrue t.1.1 h).1 t.1.2.1.2.2 hk
          let sq := splitFirstPin isPin₂ t.1.2.2.2.2 hqp
          have hm := hofA_mem (sp.head.addWeight D₁.degree) (sq.pref.addWeight D₂.degree)
            (ofPath ⟨sp.mid, t.1.2.1.2.1, sp.head⟩) (P₂.liftPath sq.pref sq.hpref)
            (ofPath_mem_gradeBy (k := R) D₁.degree ⟨sp.mid, t.1.2.1.2.1, sp.head⟩)
            (P₂.liftPath_mem sq.pref sq.hpref)
          have h1 := sp.addWeight_eq D₁.degree
          have h2 := sq.addWeight_eq D₂.degree
          have h3 : ∀ (a₂ b₂ : Fin n₂) (q : Quiver.Path a₂ b₂) (sq' : FirstPinSplit isPin₂ q)
              (hi : sq'.mid₁ = P₂.v₅) (hj : sq'.mid₂ = P₂.v₄) (he : hi ▸ hj ▸ sq'.arrow = P₂.η),
              ((hi ▸ sq'.rest).cons P₂.η).addWeight D₂.degree = sq'.rest.addWeight D₂.degree + D₂.degree sq'.arrow := by
            rintro a₂ b₂ q ⟨m1, m2, r', ar, pr, _, _, rfl⟩ hi hj he
            dsimp only at hi hj he ⊢; subst hi; subst hj; subst he; rw [Quiver.Path.addWeight_cons]
          have h3' := h3 t.1.2.2.1 t.1.2.2.2.1 t.1.2.2.2.2 sq
            (P₂.isPin_unique sq.arrow sq.hpin).choose
            (P₂.isPin_unique sq.arrow sq.hpin).choose_spec.choose
            (P₂.isPin_unique sq.arrow sq.hpin).choose_spec.choose_spec
          have hdeq : sp.head.addWeight D₁.degree + sq.pref.addWeight D₂.degree =
              m - (sp.tail.addWeight D₁.degree +
                (((P₂.isPin_unique sq.arrow sq.hpin).choose ▸ sq.rest).cons P₂.η).addWeight D₂.degree) := by
            simp only [shuffleDeg2] at hdt; omega
          change ofA (ofPath ⟨sp.mid, t.1.2.1.2.1, sp.head⟩ ⊗ₜ[R] P₂.liftPath sq.pref sq.hpref) ∈ A.grading _
          convert hm using 2; exact hdeq.symm
        · rw [smul_zero]; exact Submodule.zero_mem _
        · subst hu; refine Submodule.smul_mem _ _ ?_
          have hq0 : pinCount isPin₂ t.1.2.2.2.2 = 0 := by
            have hq : pinCount isPin₂ t.1.2.2.2.2 = t.1.1.count true := t.2.2; omega
          have hm := hofA_mem (t.1.2.1.2.2.addWeight D₁.degree) (t.1.2.2.2.2.addWeight D₂.degree)
            (ofPath t.1.2.1) (P₂.liftPath t.1.2.2.2.2 hq0)
            (ofPath_mem_gradeBy (k := R) D₁.degree t.1.2.1) (P₂.liftPath_mem t.1.2.2.2.2 hq0)
          have hdeq : t.1.2.1.2.2.addWeight D₁.degree + t.1.2.2.2.2.addWeight D₂.degree = m - 0 := by
            simp only [shuffleDeg2] at hdt; omega
          change ofA (ofPath t.1.2.1 ⊗ₜ[R] P₂.liftPath t.1.2.2.2.2 hq0) ∈ A.grading _
          convert hm using 2; exact hdeq.symm
        · rw [smul_zero]; exact Submodule.zero_mem _
      coord_left := fun v a s ↦ by
        obtain ⟨F, c, hs, _⟩ := hsum_S s
        conv_lhs => rw [hs, Finset.mul_sum, map_sum]
        conv_rhs => rw [hs, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm]; congr 1
        have hbasis : ∀ (p₁ : TauCeti.Quiver.TotalPath (Fin n₁)) (q₀ : TauCeti.Quiver.TotalPath (Fin n₂))
            (hq₀ : pinCount isPin₂ q₀.2.2 = 0),
            coord v (φ.toAlgebraHom (ofA (ofPath p₁ ⊗ₜ[R] P₂.liftPath q₀.2.2 hq₀)) * mkS t) =
              ofA (ofPath p₁ ⊗ₜ[R] P₂.liftPath q₀.2.2 hq₀) * coord v (mkS t) := fun p₁ q₀ hq₀ ↦ by
          have hmulS : φ.toAlgebraHom (ofA (ofPath p₁ ⊗ₜ[R] P₂.liftPath q₀.2.2 hq₀)) * mkS t = _ :=
            shufInclA_mul_single D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ p₁ q₀ hq₀ t
          rw [hmulS, hcoord_single]
          -- Unique `splitShuffleA` decomposition on `ofA (p₁ ⊗ q₀) * mkS t`
          by_cases hct : t.1.2.1.2.1 = p₁.1 ∧ t.1.2.2.2.1 = q₀.1
          · rw [dif_pos hct, map_zsmul, hcoord_single]
            dsimp only [coordS, splitShuffleA]
            have hofA_mul_gen : ∀ (x₁ x₂ : D₁.algebra.A) (y₁ y₂ : B₂.A) (my₁ mx₂ : ℤ),
                y₁ ∈ B₂.grading my₁ → x₂ ∈ D₁.algebra.grading mx₂ →
                ofA (x₁ ⊗ₜ[R] y₁) * ofA (x₂ ⊗ₜ[R] y₂) =
                  ((my₁ * mx₂).negOnePow : ℤ) • ofA ((x₁ * x₂) ⊗ₜ[R] (y₁ * y₂)) := by
              intro x₁ x₂ y₁ y₂ my₁ mx₂ hy₁ hx₂
              rw [hofA_eq_mul, hofA_eq_mul, hofA_eq_mul, map_mul, map_mul,
                mul_assoc ((tensorInclLeft D₁.algebra B₂).toAlgebraHom x₁),
                mul_assoc ((tensorInclLeft D₁.algebra B₂).toAlgebraHom x₁),
                ← mul_assoc ((tensorInclRight D₁.algebra B₂).toAlgebraHom y₁),
                tensorInclRight_mul_left_comm' R hx₂ hy₁, smul_mul_assoc, mul_smul_comm, mul_assoc]
              congr 1; exact congrArg (fun z : ℤ ↦ (z.negOnePow : ℤ)) (mul_comm _ _)
            rcases t with ⟨⟨w, ⟨a₁, b₁, r₁⟩, ⟨a₂, b₂, r₂⟩⟩, hr₁, hr₂⟩
            rcases p₁ with ⟨i₁, j₁, p₁⟩; rcases q₀ with ⟨i₂, j₂, q₀⟩
            dsimp only at hct hq₀ hr₁ hr₂ ⊢; rcases hct with ⟨rfl, rfl⟩
            have hcnt : (List.replicate (pinCount isPin₁ p₁) false ++ w).count true = w.count true := by
              rw [List.count_append, List.count_replicate, if_neg (by decide), zero_add]
            have hr₁' : pinCount isPin₁ r₁ = w.count false := hr₁
            have hr₂' : pinCount isPin₂ r₂ = w.count true := hr₂
            have hif_l := hcnt
            by_cases h1 : 0 < (List.replicate (pinCount isPin₁ p₁) false ++ w).count true
            · have h2 : 0 < w.count true := by omega
              rw [dif_pos h1, dif_pos h2]
              dsimp only
              let r := splitFirstTrue w h2
              have hw_eq := splitFirstTrue_spec w h2
              have hwf : w.count false = r.1 + r.2.count false := by
                have := congrArg (List.count false) hw_eq
                rwa [List.count_append, List.count_replicate_self, List.count_cons_of_ne (by decide)] at this
              have hwt : w.count true = r.2.count true + 1 := by
                have := congrArg (List.count true) hw_eq
                rwa [List.count_append, List.count_replicate, if_neg (by decide), zero_add,
                  List.count_cons_self] at this
              let r' := splitFirstTrue (List.replicate (pinCount isPin₁ p₁) false ++ w) h1
              have hw_eq' := splitFirstTrue_spec (List.replicate (pinCount isPin₁ p₁) false ++ w) h1
              have hruniq : r'.1 = pinCount isPin₁ p₁ + r.1 ∧ r'.2 = r.2 := by
                refine splitFirstTrue_unique ?_
                rw [List.replicate_add, List.append_assoc, ← hw_eq, ← hw_eq']
              let sp := splitAfterNPinsLead isPin₁ r.1 r₁ (by omega)
              let sq := splitFirstPin isPin₂ r₂ (by omega)
              let comb_p : AfterNPinsLeadSplit isPin₁ (pinCount isPin₁ p₁ + r.1) (r₁.comp p₁) :=
                ⟨sp.mid, sp.head.comp p₁, sp.tail, by rw [pinCount_comp, sp.hpin], sp.hlead,
                  by rw [← Quiver.Path.comp_assoc, sp.heq]⟩
              let comb_q : FirstPinSplit isPin₂ (r₂.comp q₀) :=
                ⟨sq.mid₁, sq.mid₂, sq.rest, sq.arrow, sq.pref.comp q₀, sq.hpin,
                  by rw [pinCount_comp, hq₀, sq.hpref], by rw [← Quiver.Path.comp_assoc, sq.heq]⟩
              have hgen : ∀ (k' : ℕ) (w' : List Bool) (hk' : k' = pinCount isPin₁ p₁ + r.1) (hw' : w' = r.2)
                  (sp' : AfterNPinsLeadSplit isPin₁ k' (r₁.comp p₁))
                  (sq' : FirstPinSplit isPin₂ (r₂.comp q₀))
                  (hi' : sq'.mid₁ = P₂.v₅),
                  ((q₀.addWeight D₂.degree * r₁.addWeight D₁.degree).negOnePow : ℤ) •
                    (if (Sum.inr ⟨⟨(w', ⟨a₁, sp'.mid, sp'.tail⟩, ⟨a₂, P₂.v₅, hi' ▸ sq'.rest⟩),
                          by
                            subst hk'; subst hw'; dsimp only
                            have hpt : pinCount isPin₁ sp'.tail = pinCount isPin₁ (r₁.comp p₁) - (pinCount isPin₁ p₁ + r.1) := sp'.pinCount_tail
                            rw [pinCount_comp] at hpt
                            change pinCount isPin₁ sp'.tail = r.2.count false; omega,
                          by
                            subst hw'; dsimp only
                            have hrc : pinCount isPin₂ (hi' ▸ sq'.rest) = pinCount isPin₂ sq'.rest := by
                              rcases sq' with ⟨m1, m2, r0, ar, pr, _, _, _⟩; dsimp only at hi' ⊢; subst hi'; rfl
                            have hpq : pinCount isPin₂ (r₂.comp q₀) = 1 + pinCount isPin₂ sq'.rest := sq'.pinCount_eq
                            rw [pinCount_comp, hq₀, zero_add] at hpq
                            change pinCount isPin₂ (hi' ▸ sq'.rest) = r.2.count true; omega⟩,
                        sp'.hlead, rfl⟩ : AHead B₂ D₂ isPin₁ isPin₂ P₂) = v then
                      ((sq'.pref.addWeight D₂.degree * sp'.tail.addWeight D₁.degree).negOnePow : ℤ) •
                        ofA.toLinearMap (ofPath ⟨sp'.mid, j₁, sp'.head⟩ ⊗ₜ[R] P₂.liftPath sq'.pref sq'.hpref)
                    else 0) =
                  ofA (ofPath ⟨b₁, j₁, p₁⟩ ⊗ₜ[R] P₂.liftPath q₀ hq₀) *
                    (if (Sum.inr ⟨⟨(r.2, ⟨a₁, sp.mid, sp.tail⟩, ⟨a₂, P₂.v₅, (P₂.isPin_unique sq.arrow sq.hpin).choose ▸ sq.rest⟩),
                          by
                            dsimp only
                            have hpt : pinCount isPin₁ sp.tail = pinCount isPin₁ r₁ - r.1 := sp.pinCount_tail
                            change pinCount isPin₁ sp.tail = r.2.count false; omega,
                          by
                            dsimp only
                            have hrc : pinCount isPin₂ ((P₂.isPin_unique sq.arrow sq.hpin).choose ▸ sq.rest) = pinCount isPin₂ sq.rest := by
                              have hg : ∀ (sq' : FirstPinSplit isPin₂ r₂) (hi' : sq'.mid₁ = P₂.v₅),
                                  pinCount isPin₂ (hi' ▸ sq'.rest) = pinCount isPin₂ sq'.rest := by
                                rintro ⟨m1, m2, r0, ar, pr, _, _, _⟩ hi'; dsimp only at hi' ⊢; subst hi'; rfl
                              exact hg sq _
                            have hpq : pinCount isPin₂ r₂ = 1 + pinCount isPin₂ sq.rest := sq.pinCount_eq
                            change pinCount isPin₂ ((P₂.isPin_unique sq.arrow sq.hpin).choose ▸ sq.rest) = r.2.count true; omega⟩,
                        sp.hlead, rfl⟩ : AHead B₂ D₂ isPin₁ isPin₂ P₂) = v then
                      ((sq.pref.addWeight D₂.degree * sp.tail.addWeight D₁.degree).negOnePow : ℤ) •
                        ofA.toLinearMap (ofPath ⟨sp.mid, b₁, sp.head⟩ ⊗ₜ[R] P₂.liftPath sq.pref sq.hpref)
                    else 0) := by
                intro k' w' hk' hw' sp' sq' hi'
                subst hk'; subst hw'
                obtain ⟨hm, hh, ht⟩ := AfterNPinsLeadSplit.unique sp' comb_p
                obtain ⟨hm1, hm2, hqr, har, hqf⟩ := FirstPinSplit.unique sq' comb_q
                rcases sp' with ⟨m', hd', tl', _, _, _⟩; rcases sq' with ⟨m1', m2', qr', ar', qf', _, _, _⟩
                dsimp only [comb_p, comb_q] at hm hh ht hm1 hm2 hqr har hqf hi' ⊢
                subst hm; subst hm1; subst hm2
                cases eq_of_heq hh; cases eq_of_heq ht; cases eq_of_heq hqr; cases eq_of_heq hqf
                split_ifs with hv1
                · dsimp only [LinearEquiv.coe_toLinearMap]
                  rw [mul_smul_comm, smul_smul,
                    show ofA (ofPath ⟨b₁, j₁, p₁⟩ ⊗ₜ[R] P₂.liftPath q₀ hq₀) *
                        ofA (ofPath ⟨sp.mid, b₁, sp.head⟩ ⊗ₜ[R] P₂.liftPath sq.pref sq.hpref) = _ from
                      hofA_mul_gen _ _ _ _ (q₀.addWeight D₂.degree) (sp.head.addWeight D₁.degree)
                        (P₂.liftPath_mem q₀ hq₀) (ofPath_mem_gradeBy (k := R) D₁.degree ⟨sp.mid, b₁, sp.head⟩),
                    smul_smul, ofPath_mul_ofPath_of_comp, ← P₂.liftPath_comp sq.pref q₀ sq.hpref hq₀]
                  refine congrArg₂ (· • ·) ?_ rfl
                  rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add,
                    sp.addWeight_eq D₁.degree, Quiver.Path.addWeight_comp,
                    show q₀.addWeight D₂.degree * (sp.tail.addWeight D₁.degree + sp.head.addWeight D₁.degree) +
                        (sq.pref.addWeight D₂.degree + q₀.addWeight D₂.degree) * sp.tail.addWeight D₁.degree =
                      (q₀.addWeight D₂.degree * sp.tail.addWeight D₁.degree +
                        q₀.addWeight D₂.degree * sp.tail.addWeight D₁.degree) +
                      (sq.pref.addWeight D₂.degree * sp.tail.addWeight D₁.degree +
                        q₀.addWeight D₂.degree * sp.head.addWeight D₁.degree) by ring,
                    Int.negOnePow_add, Int.negOnePow_even _ ⟨_, rfl⟩, one_mul]
                · rw [smul_zero, mul_zero]
              exact hgen r'.1 r'.2 hruniq.1 hruniq.2 _ _ _
            · have h2 : ¬ 0 < w.count true := by omega
              rw [dif_neg h1, dif_neg h2]
              dsimp only
              split_ifs
              · have hmg := hofA_mul_gen (ofPath ⟨b₁, j₁, p₁⟩) (ofPath ⟨a₁, b₁, r₁⟩)
                  (P₂.liftPath q₀ hq₀) (P₂.liftPath r₂ (by omega))
                  (q₀.addWeight D₂.degree) (r₁.addWeight D₁.degree)
                  (P₂.liftPath_mem q₀ hq₀) (ofPath_mem_gradeBy (k := R) D₁.degree ⟨a₁, b₁, r₁⟩)
                change _ = ofA (ofPath ⟨b₁, j₁, p₁⟩ ⊗ₜ[R] P₂.liftPath q₀ hq₀) *
                    ofA (ofPath ⟨a₁, b₁, r₁⟩ ⊗ₜ[R] P₂.liftPath r₂ (by omega))
                rw [hmg, ofPath_mul_ofPath_of_comp, ← P₂.liftPath_comp r₂ q₀ _ hq₀]; rfl
              · rw [smul_zero, mul_zero]
          · rw [dif_neg hct, map_zero]
            have hzero_mul : ∀ (x₂ : TauCeti.Quiver.TotalPath (Fin n₁)) (y₂ : TauCeti.Quiver.TotalPath (Fin n₂))
                (hy₂ : pinCount isPin₂ y₂.2.2 = 0),
                x₂.2.1 = t.1.2.1.2.1 → y₂.2.1 = t.1.2.2.2.1 →
                ofA (ofPath p₁ ⊗ₜ[R] P₂.liftPath q₀.2.2 hq₀) *
                  ofA (ofPath x₂ ⊗ₜ[R] P₂.liftPath y₂.2.2 hy₂) = 0 := fun x₂ y₂ hy₂ hx hy ↦ by
              rw [hofA_eq_mul, hofA_eq_mul, mul_assoc ((tensorInclLeft D₁.algebra B₂).toAlgebraHom (ofPath p₁)),
                ← mul_assoc ((tensorInclRight D₁.algebra B₂).toAlgebraHom _),
                tensorInclRight_mul_left_comm' R (ofPath_mem_gradeBy (k := R) D₁.degree x₂) (P₂.liftPath_mem _ _),
                smul_mul_assoc, mul_smul_comm,
                mul_assoc ((tensorInclLeft D₁.algebra B₂).toAlgebraHom (ofPath x₂)),
                ← mul_assoc ((tensorInclLeft D₁.algebra B₂).toAlgebraHom (ofPath p₁)),
                ← map_mul, ← map_mul]
              by_cases h1 : t.1.2.1.2.1 = p₁.1
              · have h2 : y₂.2.1 ≠ q₀.1 := by intro hc; exact hct ⟨h1, hy.symm.trans hc⟩
                have hq_zero : P₂.liftPath q₀.2.2 hq₀ * P₂.liftPath y₂.2.2 hy₂ = 0 :=
                  P₂.forget_injective (by
                    rw [map_mul, map_zero, PinFreeSub.forget_liftPath, PinFreeSub.forget_liftPath,
                      ofPath_mul_ofPath_of_not_composable (by simpa [eq_comm] using h2)])
                rw [hq_zero, map_zero, mul_zero, smul_zero]
              · have h1' : x₂.2.1 ≠ p₁.1 := by intro hc; exact h1 (hx.symm.trans hc)
                rw [ofPath_mul_ofPath_of_not_composable (by simpa [eq_comm] using h1'),
                  map_zero, zero_mul, smul_zero]
            dsimp only [coordS, splitShuffleA]
            split_ifs with h1 h2 h2
            · dsimp only [LinearEquiv.coe_toLinearMap]
              rw [mul_smul_comm]
              have hk : (splitFirstTrue t.1.1 h1).1 ≤ pinCount isPin₁ t.1.2.1.2.2 := by
                have h := congrArg (List.count false) (splitFirstTrue_spec t.1.1 h1)
                rw [List.count_append, List.count_replicate_self, List.count_cons_of_ne (by decide)] at h
                have hp : pinCount isPin₁ t.1.2.1.2.2 = t.1.1.count false := t.2.1; omega
              have hqp : 0 < pinCount isPin₂ t.1.2.2.2.2 := by
                have hq : pinCount isPin₂ t.1.2.2.2.2 = t.1.1.count true := t.2.2; omega
              let sp := splitAfterNPinsLead isPin₁ (splitFirstTrue t.1.1 h1).1 t.1.2.1.2.2 hk
              let sq := splitFirstPin isPin₂ t.1.2.2.2.2 hqp
              have hz := hzero_mul ⟨sp.mid, t.1.2.1.2.1, sp.head⟩ ⟨sq.mid₂, t.1.2.2.2.1, sq.pref⟩ sq.hpref rfl rfl
              change 0 = _ • (ofA (ofPath p₁ ⊗ₜ[R] P₂.liftPath q₀.2.2 hq₀) *
                ofA (ofPath ⟨sp.mid, t.1.2.1.2.1, sp.head⟩ ⊗ₜ[R] P₂.liftPath sq.pref sq.hpref))
              rw [hz, smul_zero]
            · rw [mul_zero]
            · exact (hzero_mul _ _ _ rfl rfl).symm
            · rw [mul_zero]
        refine tensorProduct_induction D₁.algebra B₂
          (P := fun a ↦ coord v (φ.toAlgebraHom a * mkS t) = a * coord v (mkS t))
          (by rw [map_zero, zero_mul, zero_mul, map_zero])
          (fun u₁ u₂ h₁ h₂ ↦ by rw [map_add, add_mul, add_mul, map_add, h₁, h₂])
          (fun _ _ a b ↦ ?_) a
        have hb_pf := P₂.forget_isPinFree b.1
        have hlift_b : b.1 = ∑ q₀ ∈ ((pathAlgebraBasis R (Fin n₂)).repr (P₂.forget.toAlgebraHom b.1)).support,
            ((pathAlgebraBasis R (Fin n₂)).repr (P₂.forget.toAlgebraHom b.1)) q₀ •
              (if hq : pinCount isPin₂ q₀.2.2 = 0 then P₂.liftPath q₀.2.2 hq else 0) :=
          P₂.forget_injective (by
            conv_lhs => rw [pathAlgebra_eq_sum (P₂.forget.toAlgebraHom b.1)]
            rw [map_sum]
            refine Finset.sum_congr rfl fun q₀ hq₀ ↦ ?_
            rw [map_smul, dif_pos (hb_pf q₀ hq₀), PinFreeSub.forget_liftPath])
        change coord v (φ.toAlgebraHom (ofA (a.1 ⊗ₜ[R] b.1)) * mkS t) = ofA (a.1 ⊗ₜ[R] b.1) * coord v (mkS t)
        rw [pathAlgebra_eq_sum a.1, hlift_b, TensorProduct.sum_tmul, map_sum, map_sum,
          Finset.sum_mul, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
        rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, map_smul,
          smul_mul_assoc, map_smul, smul_mul_assoc]
        congr 1
        rw [TensorProduct.tmul_sum, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
        rw [TensorProduct.tmul_smul, map_smul, map_smul, smul_mul_assoc, map_smul, smul_mul_assoc]
        split_ifs with hq
        · rw [hbasis p₁ q₀ hq]
        · rw [TensorProduct.tmul_zero, map_zero, map_zero, zero_mul, map_zero, zero_mul]
      coord_expand := fun s ↦ by
        obtain ⟨Fs, cs, hsum, _⟩ := hsum_S s
        let F := Fs.image (fun t ↦ (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ t).2)
        refine ⟨F, ?_⟩
        have hterm : ∀ t ∈ Fs, mkS t = ∑ v ∈ F, φ.toAlgebraHom (coordS v t) * gA v := fun t ht ↦ by
          dsimp only [coordS]
          rw [Finset.sum_eq_single_of_mem _ (Finset.mem_image_of_mem _ ht)
            (fun v _ hv ↦ by rw [if_neg hv.symm, map_zero, zero_mul]), if_pos rfl]
          exact splitShuffleA_eq D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ t
        conv_lhs => rw [hsum]
        rw [Finset.sum_congr rfl fun t ht ↦ congrArg (cs t • ·) (hterm t ht),
          Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum, Finset.sum_comm (s := Fs)]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        conv_rhs => rw [hsum, map_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [map_smul, hcoord_single, map_smul, smul_mul_assoc]
      coord_gen := fun u v ↦ by
        have hself : splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂
            (v.elim (fun p ↦ shuffleNil2 isPin₁ isPin₂ p.1 p.2) (KHead.consEta P₂.η P₂.η_pin)) =
            (idemA v, v) := by
          exact hsplit_self v
        have hgv : gA v = mkS (v.elim (fun p ↦ shuffleNil2 isPin₁ isPin₂ p.1 p.2) (KHead.consEta P₂.η P₂.η_pin)) := by
          rcases v with ⟨i, j⟩ | w <;> rfl
        rw [hgv, hcoord_single]; dsimp only [coordS]; rw [hself]
        by_cases h : u = v
        · subst h; change (if u = u then idemA u else 0) = if u = u then idemA u else 0; rfl
        · rw [if_neg (Ne.symm h), if_neg h]
      coord_d_ge := fun u v hle ↦ by
        rcases v with ⟨i, j⟩ | w
        · have hd0 : S.d (gA (.inl (i, j))) = 0 := by
            change shuffleD2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single (shuffleNil2 isPin₁ isPin₂ i j) 1) = 0
            rw [show (Finsupp.single (shuffleNil2 isPin₁ isPin₂ i j) (1 : R) : S.A) =
              (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R i) *
                (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R j) from
              (shuffleInclL2_idem_mul_inclR2_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ i j).symm]
            change S.d _ = 0
            have hvi : vertexIdempotent R i ∈ D₁.algebra.grading 0 :=
              vertexIdempotent_mem_gradeBy_zero D₁.degree i
            rw [DGA.leibniz_left S ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).map_grading 0 _ hvi),
              ← (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).map_d,
              ← (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).map_d,
              show D₁.algebra.d (vertexIdempotent R i) = 0 from
                liftDerivation_vertexIdempotent R D₁.degree D₁.boundary i,
              show D₂.algebra.d (vertexIdempotent R j) = 0 from
                liftDerivation_vertexIdempotent R D₂.degree D₂.boundary j,
              map_zero, map_zero, zero_mul, mul_zero, smul_zero, add_zero]
          rw [hd0, map_zero]
        · have hd := shuffleD2_mem_ltWt D₁ D₂ hw₁ hw₂ (KHead.consEta P₂.η P₂.η_pin w)
          change coord u (shuffleD2 D₁ D₂ isPin₁ isPin₂ (Finsupp.single (KHead.consEta P₂.η P₂.η_pin w) 1)) = 0
          refine Submodule.span_induction (p := fun z _ ↦ coord u z = 0) ?_ (map_zero _)
            (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
            (fun r _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hd
          rintro _ ⟨t, ht, rfl⟩
          change coord u (mkS t) = 0
          rw [hcoord_single]; dsimp only [coordS]
          split_ifs with hu
          · exfalso
            have hwt := hwt_le t
            rw [hu] at hwt
            rcases u with ⟨i, j⟩ | u' <;> simp only [wtA, Sum.elim] at hle hwt <;> omega
          · rfl }

end ShuffleDecomp

end IntegralARC.PuncturedSquare
