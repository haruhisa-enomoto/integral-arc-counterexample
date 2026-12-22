/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.PuncturedSquare.SquareMoveVar

/-! # Variation short exact sequence and distinguished triangles (Lemma 4.3)

Builds on `IntegralARC.PuncturedSquare.SquareMoveVar` to establish the single-pin variation short
exact sequence for a right DG `S`-module `M`, where `S = shuffleDGA2 D₁ D₂`, `P₁ : PinFreeSub R B₁ D₁`,
`P₂ : SinglePinExt R B₂ D₂`, and `A := D₁ ⊗ B₂`:

1. **Idempotent-cut corner bimodules and modules:**
   - `idemLeftData`, `idemLeftBim` (`e · S` as a `(E, S)`-bimodule via `TwistEnd.bimodule`),
     and `idemRightMod` (`M · e` as a right DG `E`-module).
   - `shufE4`, `shufE5`, `shufEta`, `cornerLeftBim` (`e₅ · S` as a `(B₁, S)`-bimodule),
     `cornerRightMod` (`M · e₄` as a right DG `D₁`-module), `cornerRightMod₀` (restricted to `B₁`).
   - `tensorPreservesQuasiIso_shufInclA` and `tensorPreservesQuasiIso_cornerLeftBim`.
2. **Variation short exact sequence:**
   - `varA M := tensorObj (regular shufInclA) (restrictScalars shufInclA M)`
   - `varK M := tensorObj cornerLeftBim (shift (cornerRightMod₀ M) 1)`
   - `varAlpha M : varK M ⟶ varA M`, `varMu M : varA M ⟶ M`, `varAlpha_comp_varMu`.
   - Graded-`R`-splitting `varSec M` and `varRet M` (via `exists_liftTensorGradedBilR` and
     `splitShuffleA`), proving `varAlpha_injective`, `varMu_surjective`, `varSES_exact`.
3. **Functorial distinguished triangles and five lemma:**
   - `coneMapDGM`, `shortExactDelta`, `shortExactDelta_mem_distTriang`, `shortExactDelta_natural`.
   - `five_lemma_addCommGroup`.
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

local instance (priority := high) smSesAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) smSesModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

/-! ## Section 1: Generic idempotent-cut modules and bimodules -/

section IdemCut

variable {R : Type} [CommRing R]

private lemma sgn_sq_s (a : ℤ) : (a.negOnePow : ℤ) * (a.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

private lemma sgn_add_one (p : ℤ) : ((p + 1).negOnePow : ℤ) = -((p.negOnePow : ℤ)) := by
  rw [Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]

private lemma sgn_neg_mul (n : ℤ) : ((-n).negOnePow : ℤ) = (n.negOnePow : ℤ) := by
  rw [Int.negOnePow_neg]

/-- Induction principle on `tensorObj N M` from pure tensors (via `pureSpan_eq_top`). -/
lemma bimTensor_induction {A B : DifferentialGradedAlgebra.{0, 0} R} (N : Bimodule A B)
    (M : DifferentialGradedModule.{0, 0, 0} A) {P : (tensorObj N M).M → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : R) x, P x → P (r • x))
    (hpure : ∀ (x : M.M) (y : N.rightModule.M), P ((tensorPure N M).toLinearMap x y))
    (z : (tensorObj N M).M) : P z := by
  have hz : z ∈ pureSpan N M := by rw [pureSpan_eq_top]; exact Submodule.mem_top
  refine Submodule.span_induction (p := fun w _ ↦ P w) ?_ h0 (fun _ _ _ _ ↦ hadd _ _)
    (fun r _ _ ↦ hsmul r _) hz
  rintro _ ⟨_, _, x, y, rfl⟩
  exact hpure x.1 y.1

/-- Extensionality for morphisms out of `tensorObj N M` on pure tensors. -/
lemma bimTensor_hom_ext {A B : DifferentialGradedAlgebra.{0, 0} R} {N : Bimodule A B}
    {M : DifferentialGradedModule.{0, 0, 0} A} {P : DifferentialGradedModule.{0, 0, 0} B}
    {f g : tensorObj N M ⟶ P}
    (h : ∀ (x : M.M) (y : N.rightModule.M),
      f.toFun ((tensorPure N M).toLinearMap x y) = g.toFun ((tensorPure N M).toLinearMap x y)) :
    f = g :=
  DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
    bimTensor_induction N M (P := fun z ↦ f.toFun z = g.toFun z) (by rw [map_zero, map_zero])
      (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
      (fun r a ha ↦ by rw [map_smul, map_smul, ha]) h z)

lemma rmod_smul_comm_R {S : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} S) (s : S.A) (r : R) (x : M.M) :
    M.rmodule.smul (op s) (r • x) = r • M.rmodule.smul (op s) x := by
  letI := M.rmodule
  change op s • (r • x) = r • (op s • x)
  have hr : r • x = op (r • (1 : S.A)) • x := by
    rw [MulOpposite.op_smul, smul_assoc, op_one, one_smul]
  rw [hr, ← mul_smul, ← op_mul, smul_mul_assoc, one_mul, MulOpposite.op_smul, smul_assoc]

/-- One-generator `TwistCol.Data S Unit` representing `e · S` in degree `0`. -/
def idemLeftData {S : DifferentialGradedAlgebra.{0, 0} R} (e : S.A)
    (he_mem : e ∈ S.grading 0) (he_idem : e * e = e) (he_d : S.d e = 0) :
    TwistCol.Data S Unit where
  f _ := e
  deg _ := 0
  δ _ _ := 0
  f_mem _ := he_mem
  f_idem _ := he_idem
  f_d _ := he_d
  δ_mem _ _ := Submodule.zero_mem _
  δ_left _ _ := mul_zero _
  δ_right _ _ := zero_mul _
  mc _ _ := by simp [map_zero]

/-- Left-action DG `(E, S)`-bimodule `e · S` for a DGA map `ψ : E → S` commuting with `e`. -/
def idemLeftBim {S E : DifferentialGradedAlgebra.{0, 0} R} (ψ : E.Hom S) (e : S.A)
    (he_mem : e ∈ S.grading 0) (he_idem : e * e = e) (he_d : S.d e = 0)
    (hcomm : ∀ b : E.A, ψ.toAlgebraHom b * e = e * ψ.toAlgebraHom b) : Bimodule E S :=
  TwistEnd.bimodule (idemLeftData e he_mem he_idem he_d)
    (twistEndDiagHom (idemLeftData e he_mem he_idem he_d) ψ
      (fun b _ ↦ hcomm b)
      (fun _ _ _ _ _ ↦ by change _ * 0 = _ • (0 * _); rw [mul_zero, zero_mul, smul_zero]))

/-- Left action on `idemLeftBim ψ e` is simply left multiplication by `ψ a`. -/
lemma idemLeftBim_leftAct {S E : DifferentialGradedAlgebra.{0, 0} R} (ψ : E.Hom S) (e : S.A)
    (he_mem : e ∈ S.grading 0) (he_idem : e * e = e) (he_d : S.d e = 0)
    (hcomm : ∀ b : E.A, ψ.toAlgebraHom b * e = e * ψ.toAlgebraHom b)
    {n q : ℤ} (a : E.grading n)
    (s : (idemLeftBim ψ e he_mem he_idem he_d hcomm).rightModule.grading q) :
    let T := idemLeftData e he_mem he_idem he_d
    let N := idemLeftBim ψ e he_mem he_idem he_d hcomm
    TwistCol.ent T ((show N.rightModule.grading (q + n) from
        (N.leftAction.val.action n a).v q (q + n) (by omega) s) : N.rightModule.M) () =
      ψ.toAlgebraHom a.1 * TwistCol.ent T s.1 () := by
  intro T N
  change ∑ i : Unit, TwistEnd.val T ((twistEndDiagHom T ψ _ _).toAlgebraHom a.1) () i *
      TwistCol.ent T s.1 i = ψ.toAlgebraHom a.1 * TwistCol.ent T s.1 ()
  rw [Fintype.sum_unique, twistEndDiagHom_apply_homog T ψ _ _ a.2]
  change (((0 * n).negOnePow : ℤ) • (e * ψ.toAlgebraHom a.1)) * TwistCol.ent T s.1 () = _
  have hcut : e * TwistCol.ent T s.1 () = TwistCol.ent T s.1 () := (show TwistCol.sub T from s.1).2 ()
  rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, ← hcomm, mul_assoc, hcut]

/-- Retract inclusion `tensorObj (idemLeftBim ψ e) M ⟶ tensorObj (regular ψ) M`. -/
def idemLeftBimIncl {S E : DifferentialGradedAlgebra.{0, 0} R} (ψ : E.Hom S) (e : S.A)
    (he_mem : e ∈ S.grading 0) (he_idem : e * e = e) (he_d : S.d e = 0)
    (hcomm : ∀ b : E.A, ψ.toAlgebraHom b * e = e * ψ.toAlgebraHom b)
    (M : DifferentialGradedModule.{0, 0, 0} E) :
    tensorObj (idemLeftBim ψ e he_mem he_idem he_d hcomm) M ⟶ tensorObj (regular ψ) M :=
  let T := idemLeftData e he_mem he_idem he_d
  let N' := idemLeftBim ψ e he_mem he_idem he_d hcomm
  let N := regular ψ
  let pN := (tensorPure N M).toLinearMap
  let ent0 : N'.rightModule.M →ₗ[R] S.A :=
    { toFun := fun s ↦ TwistCol.ent T s ()
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  bimTensorLift N' M (tensorObj N M)
    { toLinearMap :=
        { toFun := fun x ↦ (pN x).comp ent0
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun s ↦ by
            change pN (x₁ + x₂) (ent0 s) = pN x₁ (ent0 s) + pN x₂ (ent0 s)
            rw [map_add, LinearMap.add_apply]
          map_smul' := fun r x ↦ LinearMap.ext fun s ↦ by
            change pN (r • x) (ent0 s) = r • pN x (ent0 s)
            rw [map_smul, LinearMap.smul_apply] }
      map_grading := fun p q x s ↦ by
        have hs : TwistCol.ent T s.1 () ∈ N.rightModule.grading q := by
          change TwistCol.ent T s.1 () ∈ S.grading q
          have := s.2 (); rwa [show T.deg () = 0 from rfl, sub_zero] at this
        exact (tensorPure N M).map_grading p q x ⟨TwistCol.ent T s.1 (), hs⟩
      map_d := fun p x s ↦ by
        have hd : S.d (TwistCol.ent T s ()) = TwistCol.ent T (N'.rightModule.d s) () := by
          change S.d (TwistCol.ent T s ()) = TwistCol.ent T ((TwistCol.module T).d s) ()
          rw [TwistCol.ent_d]; simp [idemLeftData, T, TwistCol.sgn]
        have hpd := (tensorPure N M).map_d p x (TwistCol.ent T s ())
        change (tensorObj N M).d (pN x.1 (TwistCol.ent T s ())) =
          pN (M.d x.1) (TwistCol.ent T s ()) + (p.negOnePow : ℤ) • pN x.1 (TwistCol.ent T (N'.rightModule.d s) ())
        rw [hpd, ← hd]; rfl
      balance := fun p q n x s a ↦ by
        have hs : TwistCol.ent T s.1 () ∈ N.rightModule.grading q := by
          change TwistCol.ent T s.1 () ∈ S.grading q
          have := s.2 (); rwa [show T.deg () = 0 from rfl, sub_zero] at this
        have hbal := (tensorPure N M).balance p q n x ⟨TwistCol.ent T s.1 (), hs⟩ a
        letI := M.rmodule
        change pN (op a.1 • x.1) (TwistCol.ent T s.1 ()) = pN x.1 _
        refine hbal.trans (congrArg (pN x.1) ?_)
        change ψ.toAlgebraHom a.1 * TwistCol.ent T s.1 () =
          ∑ i : Unit, TwistEnd.val T ((twistEndDiagHom T ψ _ _).toAlgebraHom a.1) () i *
            TwistCol.ent T s.1 i
        rw [Fintype.sum_unique, twistEndDiagHom_apply_homog T ψ _ _ a.2]
        change ψ.toAlgebraHom a.1 * TwistCol.ent T s.1 () =
          (((0 * n).negOnePow : ℤ) • (e * ψ.toAlgebraHom a.1)) * TwistCol.ent T s.1 ()
        have hcut : e * TwistCol.ent T s.1 () = TwistCol.ent T s.1 () := (show TwistCol.sub T from s.1).2 ()
        rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, ← hcomm, mul_assoc, hcut]
      map_right := fun x s b ↦ by
        exact (tensorPure N M).map_right x (TwistCol.ent T s ()) b }

/-- Retract projection `tensorObj (regular ψ) M ⟶ tensorObj (idemLeftBim ψ e) M`. -/
def idemLeftBimProj {S E : DifferentialGradedAlgebra.{0, 0} R} (ψ : E.Hom S) (e : S.A)
    (he_mem : e ∈ S.grading 0) (he_idem : e * e = e) (he_d : S.d e = 0)
    (hcomm : ∀ b : E.A, ψ.toAlgebraHom b * e = e * ψ.toAlgebraHom b)
    (M : DifferentialGradedModule.{0, 0, 0} E) :
    tensorObj (regular ψ) M ⟶ tensorObj (idemLeftBim ψ e he_mem he_idem he_d hcomm) M :=
  let T := idemLeftData e he_mem he_idem he_d
  let N' := idemLeftBim ψ e he_mem he_idem he_d hcomm
  let N := regular ψ
  let pN' := (tensorPure N' M).toLinearMap
  let cut : S.A →ₗ[R] N'.rightModule.M :=
    { toFun := fun s ↦ ⟨fun _ ↦ e * s, fun _ ↦ by change e * (e * s) = e * s; rw [← mul_assoc, he_idem]⟩
      map_add' := fun s₁ s₂ ↦ TwistCol.ent_ext T (funext fun _ ↦ mul_add e s₁ s₂)
      map_smul' := fun r s ↦ TwistCol.ent_ext T (funext fun _ ↦ mul_smul_comm r e s) }
  bimTensorLift N M (tensorObj N' M)
    { toLinearMap :=
        { toFun := fun x ↦ (pN' x).comp cut
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun s ↦ by
            change pN' (x₁ + x₂) (cut s) = pN' x₁ (cut s) + pN' x₂ (cut s)
            rw [map_add, LinearMap.add_apply]
          map_smul' := fun r x ↦ LinearMap.ext fun s ↦ by
            change pN' (r • x) (cut s) = r • pN' x (cut s)
            rw [map_smul, LinearMap.smul_apply] }
      map_grading := fun p q x s ↦ by
        let s' : S.A := s.1
        have hs' : cut s' ∈ N'.rightModule.grading q := fun _ ↦ by
          change e * s' ∈ S.grading (q - 0); rw [sub_zero]
          simpa using SetLike.mul_mem_graded he_mem (s.2 : s' ∈ S.grading q)
        exact (tensorPure N' M).map_grading p q x ⟨cut s', hs'⟩
      map_d := fun p x s ↦ by
        let s' : S.A := s
        change (tensorObj N' M).d (pN' x.1 (cut s')) =
          pN' (M.d x.1) (cut s') + (p.negOnePow : ℤ) • pN' x.1 (cut (S.d s'))
        rw [(tensorPure N' M).map_d p x (cut s')]
        refine congrArg _ (congrArg _ (congrArg (pN' x.1) ?_))
        refine TwistCol.ent_ext T (funext fun _ ↦ ?_)
        change TwistCol.ent T ((TwistCol.module T).d (cut s')) () = e * S.d s'
        rw [TwistCol.ent_d]; simp only [idemLeftData, T, TwistCol.sgn, zero_mul, Int.negOnePow_zero,
          Units.val_one, one_zsmul, Finset.sum_const_zero, zero_add]
        change S.d (e * s') = e * S.d s'
        rw [DGA.leibniz_left S he_mem, he_d, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one,
          one_zsmul]
      balance := fun p q n x s a ↦ by
        let s' : S.A := s.1
        have hs' : cut s' ∈ N'.rightModule.grading q := fun _ ↦ by
          change e * s' ∈ S.grading (q - 0); rw [sub_zero]
          simpa using SetLike.mul_mem_graded he_mem (s.2 : s' ∈ S.grading q)
        have hbal := (tensorPure N' M).balance p q n x ⟨cut s', hs'⟩ a
        letI := M.rmodule
        change pN' (op a.1 • x.1) (cut s') = pN' x.1 (cut (ψ.toAlgebraHom a.1 * s'))
        refine hbal.trans (congrArg (pN' x.1) ?_)
        refine TwistCol.ent_ext T (funext fun _ ↦ ?_)
        change ∑ i : Unit, TwistEnd.val T ((twistEndDiagHom T ψ _ _).toAlgebraHom a.1) () i * (e * s') =
          e * (ψ.toAlgebraHom a.1 * s')
        rw [Fintype.sum_unique, twistEndDiagHom_apply_homog T ψ _ _ a.2]
        change (((0 * n).negOnePow : ℤ) • (e * ψ.toAlgebraHom a.1)) * (e * s') = _
        rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, mul_assoc, ← mul_assoc (ψ.toAlgebraHom a.1),
          hcomm, mul_assoc e (ψ.toAlgebraHom a.1), ← mul_assoc e e, he_idem]
      map_right := fun x s b ↦ by
        let s' : S.A := s
        have hcut : cut (s' * b) = N'.rightModule.rmodule.smul (op b) (cut s') :=
          TwistCol.ent_ext T (funext fun _ ↦ (mul_assoc e s' b).symm)
        change pN' x (cut (s' * b)) = _
        rw [hcut]; exact (tensorPure N' M).map_right x (cut s') b }

/-- If `TensorPreservesQuasiIso (regular ψ)`, then `TensorPreservesQuasiIso (idemLeftBim ψ e)`. -/
theorem tensorPreservesQuasiIso_idemLeftBim {S E : DifferentialGradedAlgebra.{0, 0} R}
    (ψ : E.Hom S) (e : S.A) (he_mem : e ∈ S.grading 0) (he_idem : e * e = e) (he_d : S.d e = 0)
    (hcomm : ∀ b : E.A, ψ.toAlgebraHom b * e = e * ψ.toAlgebraHom b)
    (hreg : TensorPreservesQuasiIso (regular ψ)) :
    TensorPreservesQuasiIso (idemLeftBim ψ e he_mem he_idem he_d hcomm) := by
  let T := idemLeftData e he_mem he_idem he_d
  let N' := idemLeftBim ψ e he_mem he_idem he_d hcomm
  let N := regular ψ
  intro M₀ M₁ f₀ hf₀
  refine tensorPreservesQuasiIso_of_retract N N' hreg
    (idemLeftBimIncl ψ e he_mem he_idem he_d hcomm)
    (idemLeftBimProj ψ e he_mem he_idem he_d hcomm)
    (fun M ↦ bimTensor_hom_ext fun x s ↦ by
      change (idemLeftBimProj ψ e he_mem he_idem he_d hcomm M).toFun
        ((idemLeftBimIncl ψ e he_mem he_idem he_d hcomm M).toFun ((tensorPure N' M).toLinearMap x s)) = _
      dsimp only [idemLeftBimIncl, idemLeftBimProj]
      rw [bimTensorLift_pure]
      change (bimTensorLift (regular ψ) M _ _).toFun ((tensorPure (regular ψ) M).toLinearMap x (TwistCol.ent T s ())) = _
      rw [bimTensorLift_pure]
      change (tensorPure N' M).toLinearMap x ⟨fun _ ↦ e * TwistCol.ent T s (), _⟩ =
        (tensorPure N' M).toLinearMap x s
      congr 1; apply TwistCol.ent_ext T; funext i; cases i
      change e * TwistCol.ent T s () = TwistCol.ent T s ()
      exact (show TwistCol.sub T from s).2 ())
    (fun {M M'} f ↦ bimTensor_hom_ext fun x s ↦ by
      change (idemLeftBimIncl ψ e he_mem he_idem he_d hcomm M').toFun
          (((tensorCompFunctor N').map f).toFun ((tensorPure N' M).toLinearMap x s)) =
        ((tensorCompFunctor N).map f).toFun
          ((idemLeftBimIncl ψ e he_mem he_idem he_d hcomm M).toFun ((tensorPure N' M).toLinearMap x s))
      dsimp only [idemLeftBimIncl]
      rw [tensorCompFunctor_map_pure, bimTensorLift_pure]; dsimp only
      rw [bimTensorLift_pure]; dsimp only
      exact (tensorCompFunctor_map_pure N f x (TwistCol.ent T s ())).symm)
    (fun {M M'} f ↦ bimTensor_hom_ext fun x s ↦ by
      change (idemLeftBimProj ψ e he_mem he_idem he_d hcomm M').toFun
          (((tensorCompFunctor N).map f).toFun ((tensorPure N M).toLinearMap x s)) =
        ((tensorCompFunctor N').map f).toFun
          ((idemLeftBimProj ψ e he_mem he_idem he_d hcomm M).toFun ((tensorPure N M).toLinearMap x s))
      dsimp only [idemLeftBimProj]
      rw [tensorCompFunctor_map_pure, bimTensorLift_pure]; dsimp only
      rw [bimTensorLift_pure]; dsimp only
      exact (tensorCompFunctor_map_pure N' f x _).symm)
    f₀ hf₀

/-- Underlying `R`-submodule `{x : M.M // x · e = x}` of `idemRightMod`. -/
def idemRightSub {S : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} S) (e : S.A) : Submodule R M.M where
  carrier := {x | M.rmodule.smul (op e) x = x}
  add_mem' := fun hx hy ↦ (M.rmodule.smul_add (op e) _ _).trans (congrArg₂ (· + ·) hx hy)
  zero_mem' := M.rmodule.smul_zero (op e)
  smul_mem' := fun r _ hx ↦ (rmod_smul_comm_R M e r _).trans (congrArg (r • ·) hx)

/-- Right DG `E`-module `M · e` cut out of a right DG `S`-module `M` by a closed degree-0
idempotent `e ∈ S^0` commuting with `ψ : E → S`. -/
def idemRightMod {S E : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} S) (ψ : E.Hom S) (e : S.A)
    (he_mem : e ∈ S.grading 0) (he_idem : e * e = e) (he_d : S.d e = 0)
    (hcomm : ∀ b : E.A, ψ.toAlgebraHom b * e = e * ψ.toAlgebraHom b) :
    DifferentialGradedModule.{0, 0, 0} E :=
  let sub := idemRightSub M e
  let gr (n : ℤ) : Submodule R sub :=
    { carrier := {x | x.1 ∈ M.grading n}
      add_mem' := fun hx hy ↦ Submodule.add_mem _ hx hy
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun r _ hx ↦ Submodule.smul_mem _ r hx }
  letI : Module E.Aᵐᵒᵖ sub :=
    { smul := fun b x ↦ ⟨M.rmodule.smul (op (ψ.toAlgebraHom b.unop)) x.1, by
        letI := M.rmodule
        have hx : op e • x.1 = x.1 := x.2
        change op e • (op (ψ.toAlgebraHom b.unop) • x.1) = op (ψ.toAlgebraHom b.unop) • x.1
        rw [← mul_smul, ← op_mul, hcomm, op_mul, mul_smul, hx]⟩
      one_smul := fun x ↦ Subtype.ext (by
        letI := M.rmodule; change op (ψ.toAlgebraHom 1) • x.1 = x.1
        rw [map_one, op_one, one_smul])
      mul_smul := fun a b x ↦ Subtype.ext (by
        letI := M.rmodule
        change op (ψ.toAlgebraHom (b.unop * a.unop)) • x.1 =
          op (ψ.toAlgebraHom a.unop) • (op (ψ.toAlgebraHom b.unop) • x.1)
        rw [map_mul, op_mul, mul_smul])
      smul_zero := fun b ↦ Subtype.ext (M.rmodule.smul_zero _)
      smul_add := fun b _ _ ↦ Subtype.ext (M.rmodule.smul_add _ _ _)
      add_smul := fun a b x ↦ Subtype.ext (by
        letI := M.rmodule
        change op (ψ.toAlgebraHom (a.unop + b.unop)) • x.1 =
          op (ψ.toAlgebraHom a.unop) • x.1 + op (ψ.toAlgebraHom b.unop) • x.1
        rw [map_add, MulOpposite.op_add, add_smul])
      zero_smul := fun x ↦ Subtype.ext (by
        letI := M.rmodule; change op (ψ.toAlgebraHom 0) • x.1 = 0
        rw [map_zero, MulOpposite.op_zero, zero_smul]) }
  haveI : IsScalarTower R E.Aᵐᵒᵖ sub := ⟨fun r b x ↦ Subtype.ext (by
    letI := M.rmodule
    change op (ψ.toAlgebraHom (r • b.unop)) • x.1 = r • (op (ψ.toAlgebraHom b.unop) • x.1)
    rw [map_smul, MulOpposite.op_smul, smul_assoc])⟩
  have hint : DirectSum.IsInternal gr := by
    classical
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
    · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
      intro s z hz hsum n hn
      apply Subtype.ext
      exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
        (DirectSum.Decomposition.isInternal M.grading).submodule_iSupIndep s
        (fun m ↦ (z m : sub).1) (fun m hm ↦ hz m hm)
        (by simpa using congrArg Subtype.val hsum) n hn
    · rw [eq_top_iff]; rintro x -
      let proj : M.M →ₗ[R] sub :=
        { toFun := fun y ↦ ⟨M.rmodule.smul (op e) y, by
            letI := M.rmodule; change op e • (op e • y) = op e • y
            rw [← mul_smul, ← op_mul, he_idem]⟩
          map_add' := fun _ _ ↦ Subtype.ext (M.rmodule.smul_add _ _ _)
          map_smul' := fun r _ ↦ Subtype.ext (rmod_smul_comm_R M e r _) }
      have hx : x = ∑ n ∈ (DirectSum.decompose M.grading x.1).support,
          proj (DirectSum.decompose M.grading x.1 n) := by
        rw [← map_sum, DirectSum.sum_support_decompose M.grading]
        exact Subtype.ext x.2.symm
      rw [hx]
      refine Submodule.sum_mem _ fun n _ ↦ Submodule.mem_iSup_of_mem n ?_
      have hm := M.smul_mem n 0 (DirectSum.decompose M.grading x.1 n) e (SetLike.coe_mem _) he_mem
      rwa [add_zero] at hm
  letI := hint.chooseDecomposition
  { M := sub
    grading := gr
    smul_mem := fun p m x b hx hb ↦ M.smul_mem p m x.1 (ψ.toAlgebraHom b) hx (ψ.map_grading m b hb)
    d :=
      { toFun := fun x ↦ ⟨M.d x.1, by
          letI := M.rmodule
          change op e • M.d x.1 = M.d x.1
          have hde : ∀ y : M.M, op e • M.d y = M.d (op e • y) := fun y ↦ by
            induction y using DirectSum.Decomposition.inductionOn M.grading with
            | zero => rw [map_zero, smul_zero, map_zero]
            | add u v hu hv => rw [map_add, smul_add, smul_add, map_add, hu, hv]
            | @homogeneous n y =>
              rw [M.leibniz n 0 y.1 e y.2 he_mem, he_d, MulOpposite.op_zero, zero_smul,
                smul_zero, add_zero]
          have hx : op e • x.1 = x.1 := x.2
          rw [hde, hx]⟩
        map_add' := fun x y ↦ Subtype.ext (map_add M.d x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul M.d r x.1) }
    d_comp_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun M.d_comp_d x.1)
    d_mem := fun n x hx ↦ M.d_mem n x.1 hx
    leibniz := fun p m x b hx hb ↦ Subtype.ext (by
      letI := M.rmodule
      change M.d (op (ψ.toAlgebraHom b) • x.1) =
        op (ψ.toAlgebraHom b) • M.d x.1 + (p.negOnePow : ℤ) • (op (ψ.toAlgebraHom (E.d b)) • x.1)
      rw [M.leibniz p m x.1 (ψ.toAlgebraHom b) hx (ψ.map_grading m b hb), ← ψ.map_d]) }

/-- Underlying `M.M` value of an element of `idemRightMod`. -/
def idemRightVal {S E : DifferentialGradedAlgebra.{0, 0} R}
    {M : DifferentialGradedModule.{0, 0, 0} S} {ψ : E.Hom S} {e : S.A}
    {he_mem he_idem he_d hcomm}
    (x : (idemRightMod M ψ e he_mem he_idem he_d hcomm).M) : M.M :=
  (show idemRightSub M e from x).1

lemma idemRightVal_prop {S E : DifferentialGradedAlgebra.{0, 0} R}
    {M : DifferentialGradedModule.{0, 0, 0} S} {ψ : E.Hom S} {e : S.A}
    {he_mem he_idem he_d hcomm}
    (x : (idemRightMod M ψ e he_mem he_idem he_d hcomm).M) :
    M.rmodule.smul (op e) (idemRightVal x) = idemRightVal x :=
  (show idemRightSub M e from x).2

lemma idemRightVal_ext {S E : DifferentialGradedAlgebra.{0, 0} R}
    {M : DifferentialGradedModule.{0, 0, 0} S} {ψ : E.Hom S} {e : S.A}
    {he_mem he_idem he_d hcomm}
    {x y : (idemRightMod M ψ e he_mem he_idem he_d hcomm).M}
    (h : idemRightVal x = idemRightVal y) : x = y :=
  Subtype.ext h

/-- Construct an element of `idemRightMod` from `m : M.M` satisfying `m · e = m`. -/
def idemRightMk {S E : DifferentialGradedAlgebra.{0, 0} R}
    {M : DifferentialGradedModule.{0, 0, 0} S} (ψ : E.Hom S) (e : S.A)
    (he_mem he_idem he_d hcomm) (m : M.M) (hm : M.rmodule.smul (op e) m = m) :
    (idemRightMod M ψ e he_mem he_idem he_d hcomm).M :=
  (⟨m, hm⟩ : idemRightSub M e)

/-- Induced morphism on `idemRightMod` from a strict morphism `f : M ⟶ N`. -/
def idemRightModMap {S E : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} S} (ψ : E.Hom S) (e : S.A)
    (he_mem : e ∈ S.grading 0) (he_idem : e * e = e) (he_d : S.d e = 0)
    (hcomm : ∀ b : E.A, ψ.toAlgebraHom b * e = e * ψ.toAlgebraHom b) (f : M ⟶ N) :
    idemRightMod M ψ e he_mem he_idem he_d hcomm ⟶
      idemRightMod N ψ e he_mem he_idem he_d hcomm where
  toFun :=
    { toFun := fun x ↦ idemRightMk ψ e he_mem he_idem he_d hcomm (f.toFun (idemRightVal x)) (by
        have h := f.map_smul (idemRightVal x) e
        change f.toFun (M.rmodule.smul (op e) (idemRightVal x)) =
          N.rmodule.smul (op e) (f.toFun (idemRightVal x)) at h
        rw [← h, idemRightVal_prop x])
      map_add' := fun x y ↦ idemRightVal_ext (map_add f.toFun (idemRightVal x) (idemRightVal y))
      map_smul' := fun r x ↦ idemRightVal_ext (map_smul f.toFun r (idemRightVal x)) }
  map_smul := fun x b ↦ idemRightVal_ext (f.map_smul (idemRightVal x) (ψ.toAlgebraHom b))
  map_grading := fun n x hx ↦ f.map_grading n (idemRightVal x) hx
  map_d := LinearMap.ext fun x ↦ idemRightVal_ext (LinearMap.congr_fun f.map_d (idemRightVal x))

/-- Degree-piecewise sign map `x ∈ X^p ↦ (-1)^p • x` on any DG `E`-module `X`. -/
def koszulParity {E : DifferentialGradedAlgebra.{0, 0} R}
    (X : DifferentialGradedModule.{0, 0, 0} E) : X.M →ₗ[R] X.M :=
  (DirectSum.toModule R ℤ X.M fun p ↦ (p.negOnePow : ℤ) • (X.grading p).subtype).comp
    (DirectSum.decomposeLinearEquiv X.grading).toLinearMap

lemma koszulParity_of_mem {E : DifferentialGradedAlgebra.{0, 0} R}
    (X : DifferentialGradedModule.{0, 0, 0} E) {p : ℤ} {x : X.M} (hx : x ∈ X.grading p) :
    koszulParity X x = (p.negOnePow : ℤ) • x := by
  change DirectSum.toModule R ℤ X.M _ (DirectSum.decompose X.grading x) = _
  rw [DirectSum.decompose_of_mem X.grading hx]
  exact DirectSum.toModule_lof R p _

lemma koszulParity_comp_self {E : DifferentialGradedAlgebra.{0, 0} R}
    (X : DifferentialGradedModule.{0, 0, 0} E) (x : X.M) :
    koszulParity X (koszulParity X x) = x := by
  induction x using DirectSum.Decomposition.inductionOn X.grading with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | @homogeneous p x =>
    rw [koszulParity_of_mem X x.2, koszulParity_of_mem X (zsmul_mem x.2 _),
      smul_smul, sgn_sq_s, one_zsmul]

end IdemCut

/-! ## Section 2: Variation short exact sequence for a single-pin shuffle extension -/

section VariationSES

variable {R : Type} [CommRing R]
variable {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
variable (B₁ : DifferentialGradedAlgebra.{0, 0} R) (D₁ : QuiverDGData R (n := n₁))
variable (B₂ : DifferentialGradedAlgebra.{0, 0} R) (D₂ : QuiverDGData R (n := n₂))
variable (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool)
variable (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
variable (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
variable (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))

/-- Right-factor vertex idempotent `ιR(e_j)` in `shuffleDGA2 D₁ D₂`. -/
def shufIdemR (j : Fin n₂) : (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A :=
  (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (vertexIdempotent R j)

lemma shufIdemR_mem (j : Fin n₂) :
    shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ j ∈
      (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).grading 0 :=
  (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).map_grading 0 _
    (vertexIdempotent_mem_gradeBy_zero D₂.degree j)

lemma shufIdemR_idem (j : Fin n₂) :
    shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ j * shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ j =
      shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ j := by
  dsimp only [shufIdemR]; rw [← map_mul, vertexIdempotent_mul_self]

lemma shufIdemR_d (j : Fin n₂) :
    (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).d (shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ j) = 0 := by
  dsimp only [shufIdemR]
  rw [← (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).map_d,
    show D₂.algebra.d (vertexIdempotent R j) = 0 from
      liftDerivation_vertexIdempotent R D₂.degree D₂.boundary j,
    map_zero]

lemma shufInclL_comm_idemR (j : Fin n₂) (x : D₁.algebra.A) :
    (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom x *
        shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ j =
      shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ j *
        (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom x := by
  have hj_mem : vertexIdempotent R j ∈ D₂.algebra.grading 0 :=
    vertexIdempotent_mem_gradeBy_zero D₂.degree j
  have hj_pf : IsPinFree isPin₂ (vertexIdempotent R j) :=
    HasPinCount.vertexIdempotent (R := R) isPin₂ j
  induction x using DirectSum.Decomposition.inductionOn D₁.algebra.grading with
  | zero => rw [map_zero, zero_mul, mul_zero]
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]
  | @homogeneous m x =>
    have hc := shuffleInclL2_comm_R2 D₁ D₂ isPin₁ isPin₂ (hpf₁ := hpf₁) (hpf₂ := hpf₂)
      x.2 hj_mem (Or.inr hj_pf)
    rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at hc
    exact hc.symm

/-- The unique right-factor pin arrow `η_S := ιR(ofArrow P₂.η)` in `shuffleDGA2 D₁ D₂`. -/
def shufEta (P₂ : SinglePinExt R B₂ D₂ isPin₂) :
    (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A :=
  (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofArrow P₂.η)

lemma shufEta_mem (P₂ : SinglePinExt R B₂ D₂ isPin₂) :
    shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ ∈
      (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).grading (-1) := by
  dsimp only [shufEta]
  refine (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).map_grading (-1) _ ?_
  rw [← P₂.η_deg]; exact ofArrow_mem_gradeBy D₂.degree P₂.η

lemma shufE4_mul_eta (P₂ : SinglePinExt R B₂ D₂ isPin₂) :
    shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₄ * shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ =
      shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ := by
  dsimp only [shufIdemR, shufEta]; rw [← map_mul, vertexIdempotent_mul_ofArrow_self]

lemma shufEta_mul_e5 (P₂ : SinglePinExt R B₂ D₂ isPin₂) :
    shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ * shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅ =
      shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ := by
  dsimp only [shufIdemR, shufEta]; rw [← map_mul, ofArrow_mul_vertexIdempotent_self]

lemma shufEta_d (P₂ : SinglePinExt R B₂ D₂ isPin₂) :
    (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).d (shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂) =
      (shufInclR₀ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂).toAlgebraHom P₂.b := by
  dsimp only [shufEta, shufInclR₀]
  rw [← (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).map_d]
  exact congrArg (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
    ((liftDerivation_ofArrow R D₂.degree D₂.boundary D₂.boundary_right P₂.η).trans P₂.forget_b.symm)

lemma shufEta_comm_inclL₀ (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    {n : ℤ} {a : B₁.A} (ha : a ∈ B₁.grading n) :
    shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ *
        (shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁).toAlgebraHom a =
      (n.negOnePow : ℤ) •
        ((shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁).toAlgebraHom a *
          shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂) := by
  have hc := shuffleInclL2_comm_R2 D₁ D₂ isPin₁ isPin₂ (hpf₁ := hpf₁) (hpf₂ := hpf₂)
    (P₁.forget.map_grading n a ha) (P₂.η_deg ▸ ofArrow_mem_gradeBy D₂.degree P₂.η)
    (Or.inl (P₁.forget_isPinFree a))
  have hsgn : (n * (-1 : ℤ)).negOnePow = n.negOnePow := by rw [mul_neg_one, Int.negOnePow_neg]
  rw [hsgn] at hc; exact hc

lemma shufInclL₀_comm_eta (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    {n : ℤ} {a : B₁.A} (ha : a ∈ B₁.grading n) :
    (shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁).toAlgebraHom a *
        shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ =
      (n.negOnePow : ℤ) •
        (shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ *
          (shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁).toAlgebraHom a) := by
  have h := congrArg ((n.negOnePow : ℤ) • ·) (shufEta_comm_inclL₀ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ ha)
  rw [smul_smul, sgn_sq_s, one_zsmul, eq_comm] at h; exact h

/-- Left multiplication of `shufEta` on a `KHead` basis element `u` equals `(-1)^{|u.p|} • consEta η u`. -/
lemma shufEta_mul_khead (P₂ : SinglePinExt R B₂ D₂ isPin₂) (u : KHead isPin₁ isPin₂ P₂.v₅) :
    shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ *
        shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1 =
      ((u.1.1.2.1.2.2.addWeight D₁.degree).negOnePow : ℤ) •
        shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ (KHead.consEta P₂.η P₂.η_pin u) := by
  dsimp only [shufEta, shufSingle]
  rw [ofArrow_eq_ofPath, shuffleInclR2_ofPath, ← embedShuffle2_single u.1]
  dsimp only [Quiver.Hom.toPath]
  change shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ _ _ = _
  rw [shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
    (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₁)
    (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin₂) ⟨P₂.v₅, P₂.v₄, Quiver.Path.nil.cons P₂.η⟩ rfl)
    (HasPinCount.ofPath (R := R) (isPin := isPin₁) u.1.1.2.1 u.1.2.1)
    (HasPinCount.ofPath (R := R) (isPin := isPin₂) u.1.1.2.2 u.1.2.2)
    (ofPath_mem_gradeBy D₂.degree ⟨P₂.v₅, P₂.v₄, Quiver.Path.nil.cons P₂.η⟩)
    (ofPath_mem_gradeBy D₁.degree u.1.1.2.1)]
  rw [one_mul]
  rcases u with ⟨⟨⟨w, p, ⟨a₂, b₂, q⟩⟩, hp, hq⟩, hl, hj⟩
  dsimp only at hj hq ⊢; subst hj
  rw [ofPath_mul_ofPath_of_comp,
    show pinCount isPin₂ (Quiver.Path.nil.cons P₂.η) = 1 from by simp [pinCount_cons, P₂.η_pin],
    List.replicate_one, List.singleton_append,
    show (Quiver.Path.nil.cons P₂.η).addWeight D₂.degree = -1 from by
      simp [Quiver.Path.addWeight_cons, P₂.η_deg],
    neg_one_mul, Int.negOnePow_neg]
  exact congrArg _ (embedShuffle2_ofPath (true :: w) p ⟨a₂, P₂.v₄, q.cons P₂.η⟩
    (KHead.consEta P₂.η P₂.η_pin ⟨⟨⟨w, p, ⟨a₂, P₂.v₅, q⟩⟩, hp, hq⟩, hl, rfl⟩).2)

/-- Right multiplication of `shufIdemR P₂.v₅` on a single basis element. -/
lemma shufIdemR_mul_single (j : Fin n₂) (s : ShuffleIdx2 isPin₁ isPin₂) :
    shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ j * shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ s =
      if s.1.2.2.2.1 = j then shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ s else 0 := by
  dsimp only [shufIdemR, shufSingle]
  rw [vertexIdempotent_eq_ofPath, shuffleInclR2_ofPath, ← embedShuffle2_single s]
  change shuffleMulBil2 D₁ D₂ isPin₁ isPin₂ _ _ = _
  rw [shuffleMulBil2_embed D₁ D₂ isPin₁ isPin₂
    (by simpa [List.count_replicate] using HasPinCount.one (R := R) isPin₁)
    (by simpa [List.count_replicate] using HasPinCount.ofPath (R := R) (isPin := isPin₂) ⟨j, j, .nil⟩ rfl)
    (HasPinCount.ofPath (R := R) (isPin := isPin₁) s.1.2.1 s.2.1)
    (HasPinCount.ofPath (R := R) (isPin := isPin₂) s.1.2.2 s.2.2)
    (ofPath_mem_gradeBy D₂.degree ⟨j, j, .nil⟩)
    (ofPath_mem_gradeBy D₁.degree s.1.2.1)]
  rw [one_mul, show pinCount isPin₂ (Quiver.Path.nil (a := j)) = 0 from pinCount_nil isPin₂ j,
    List.replicate_zero, List.nil_append,
    show (Quiver.Path.nil (a := j)).addWeight D₂.degree = 0 from Quiver.Path.addWeight_nil D₂.degree j,
    zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
  by_cases h : s.1.2.2.2.1 = j
  · rw [if_pos h]
    rcases s with ⟨⟨w, p, ⟨a, b, q⟩⟩, hp, hq⟩; dsimp only at h hp hq ⊢; subst h
    rw [ofPath_mul_ofPath_of_comp (k := R) _ _]
    have hq' := embedShuffle2_ofPath (R := R) w p ⟨a, b, q.comp (Quiver.Path.nil (a := b))⟩ ⟨hp, hq⟩
    simpa [shufSingle] using hq'
  · rw [if_neg h, ofPath_mul_ofPath_of_not_composable (by simpa [eq_comm] using h), map_zero]

/-- The `(B₁, S)`-bimodule `e₅ · S`. -/
def cornerLeftBim (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂) :
    Bimodule B₁ (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) :=
  idemLeftBim (shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁)
    (shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
    (shufIdemR_mem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
    (shufIdemR_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
    (shufIdemR_d D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
    (fun b ↦ shufInclL_comm_idemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅ (P₁.forget.toAlgebraHom b))

/-- The right DG `D₁`-module `M · e₄`. -/
def cornerRightMod (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (M : DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)) :
    DifferentialGradedModule.{0, 0, 0} D₁.algebra :=
  idemRightMod M (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)
    (shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₄)
    (shufIdemR_mem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₄)
    (shufIdemR_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₄)
    (shufIdemR_d D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₄)
    (shufInclL_comm_idemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₄)

/-- The right DG `B₁`-module `M · e₄` (restricted along `P₁.forget`). -/
abbrev cornerRightMod₀ (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (M : DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)) :
    DifferentialGradedModule.{0, 0, 0} B₁ :=
  restrictScalars P₁.forget (cornerRightMod D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M)

/-- Underlying `M.M` value of an element of `cornerRightMod₀`. -/
abbrev cornerRightVal {P₁ : PinFreeSub R B₁ D₁ isPin₁} {P₂ : SinglePinExt R B₂ D₂ isPin₂}
    {M : DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)}
    (x : (cornerRightMod₀ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M).M) : M.M :=
  (show idemRightSub M (shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₄) from x).1

/-- The right DG `D₁`-module `M · e₅`. -/
def cornerRightMod5 (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (M : DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)) :
    DifferentialGradedModule.{0, 0, 0} D₁.algebra :=
  idemRightMod M (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)
    (shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
    (shufIdemR_mem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
    (shufIdemR_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
    (shufIdemR_d D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
    (shufInclL_comm_idemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)

/-- `regular shufInclA` preserves quasi-isomorphisms. -/
theorem tensorPreservesQuasiIso_shufInclA
    {wt₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → ℕ} {wt₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → ℕ}
    (hw₁ : IsWeighted R wt₁ D₁) (hw₂ : IsWeighted R wt₂ D₂)
    (P₂ : SinglePinExt R B₂ D₂ isPin₂) :
    TensorPreservesQuasiIso (regular (shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂)) := by
  classical
  exact tensorPreservesQuasiIso_of_regularLeftDecomp
    (shufInclA_decomp D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ hw₁ hw₂ P₂)

/-- `cornerLeftBim` (`e₅ · S`) preserves quasi-isomorphisms. -/
theorem tensorPreservesQuasiIso_cornerLeftBim
    {wt₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → ℕ} {wt₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → ℕ}
    (hw₁ : IsWeighted R wt₁ D₁) (hw₂ : IsWeighted R wt₂ D₂)
    (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂) :
    TensorPreservesQuasiIso (cornerLeftBim B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂) := by
  classical
  exact tensorPreservesQuasiIso_idemLeftBim _ _ _ _ _ _
    (tensorPreservesQuasiIso_of_regularLeftDecomp
      (shufInclL₀_decomp B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ hw₁ hw₂ P₁))

/-- Middle term `M|_A ⊗_A S` of the variation short exact sequence. -/
abbrev varA (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (M : DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)) :
    DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) :=
  tensorObj (regular (shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂))
    (restrictScalars (shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂) M)

/-- Kernel term `(M · e₄)[1] ⊗_{B₁} (e₅ · S)` of the variation short exact sequence. -/
abbrev varK (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (M : DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)) :
    DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) :=
  tensorObj (cornerLeftBim B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂)
    (DifferentialGradedModule.shift (cornerRightMod₀ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M) 1)

/-- Helper: `tensorPure (regular φ_A)` balances elements of `D₁` (via `shuffleInclL2`) and `B₂` (via `shufInclR₀`). -/
lemma varA_balance_inclL (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (M : DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (a : D₁.algebra.A) (m : M.M) (s : (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A) :
    let φ := shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂
    let pA := (tensorPure (regular φ) (restrictScalars φ M)).toLinearMap
    pA (M.rmodule.smul (op ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom a)) m) s =
      pA m ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom a * s) := by
  intro φ pA
  let a' := (tensorInclLeft D₁.algebra B₂).toAlgebraHom a
  have ha' : φ.toAlgebraHom a' = (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom a := by
    change φ.toAlgebraHom (GradedTensorProduct.includeLeft D₁.algebra.grading B₂.grading a) = _
    rw [GradedTensorProduct.includeLeft_apply, shufInclA_tmul, map_one, map_one, mul_one]
  rw [← ha']
  exact tensorPure_balance_regular φ (restrictScalars φ M) m a' s

lemma varA_balance_inclR₀ (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (M : DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (b : B₂.A) (m : M.M) (s : (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A) :
    let φ := shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂
    let pA := (tensorPure (regular φ) (restrictScalars φ M)).toLinearMap
    pA (M.rmodule.smul (op ((shufInclR₀ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂).toAlgebraHom b)) m) s =
      pA m ((shufInclR₀ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂).toAlgebraHom b * s) := by
  intro φ pA
  let b' := (tensorInclRight D₁.algebra B₂).toAlgebraHom b
  have hb' : φ.toAlgebraHom b' = (shufInclR₀ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂).toAlgebraHom b := by
    change φ.toAlgebraHom (GradedTensorProduct.includeRight D₁.algebra.grading B₂.grading b) = _
    rw [GradedTensorProduct.includeRight_apply, shufInclA_tmul, map_one, one_mul]; rfl
  rw [← hb']
  exact tensorPure_balance_regular φ (restrictScalars φ M) m b' s

/-- The strict inclusion `varAlpha : varK M ⟶ varA M` sending `x ⊗ s` (with `x ∈ (M · e₄)^{p+1}`)
to `(-1)^{p+1} • ((x · η_S) ⊗ s - x ⊗ (η_S · s))`. -/
def varAlpha (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (M : DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)) :
    varK B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M ⟶
      varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M := by
  let S := shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let φ := shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂
  let η := shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂
  let M₄ := cornerRightMod₀ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M
  let sM₄ := DifferentialGradedModule.shift M₄ 1
  let NK := cornerLeftBim B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂
  let NA := regular φ
  let pA := (tensorPure NA (restrictScalars φ M)).toLinearMap
  let T₅ := idemLeftData (shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
    (shufIdemR_mem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
    (shufIdemR_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
    (shufIdemR_d D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
  let iv (x : M₄.M) : M.M := cornerRightVal B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ x
  let raw : M₄.M →ₗ[R] NK.rightModule.M →ₗ[R] (varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).M :=
    { toFun := fun x ↦
        { toFun := fun s ↦
            pA (M.rmodule.smul (op η) (iv x)) (TwistCol.ent T₅ s ()) -
              pA (iv x) (η * TwistCol.ent T₅ s ())
          map_add' := fun s₁ s₂ ↦ by
            have h1 : TwistCol.ent T₅ (s₁ + s₂) () = TwistCol.ent T₅ s₁ () + TwistCol.ent T₅ s₂ () := rfl
            rw [h1, mul_add, map_add, map_add]; abel
          map_smul' := fun r s ↦ by
            have h1 : TwistCol.ent T₅ (r • s) () = r • TwistCol.ent T₅ s () := rfl
            rw [h1, mul_smul_comm, map_smul, map_smul, RingHom.id_apply, smul_sub] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun s ↦ by
        letI := M.rmodule
        have h1 : iv (x₁ + x₂) = iv x₁ + iv x₂ := rfl
        change pA (op η • iv (x₁ + x₂)) (TwistCol.ent T₅ s ()) - pA (iv (x₁ + x₂)) (η * TwistCol.ent T₅ s ()) =
          (pA (op η • iv x₁) (TwistCol.ent T₅ s ()) - pA (iv x₁) (η * TwistCol.ent T₅ s ())) +
          (pA (op η • iv x₂) (TwistCol.ent T₅ s ()) - pA (iv x₂) (η * TwistCol.ent T₅ s ()))
        rw [h1, smul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]; abel
      map_smul' := fun r x ↦ LinearMap.ext fun s ↦ by
        change pA (M.rmodule.smul (op η) (r • iv x)) (TwistCol.ent T₅ s ()) -
            pA (r • iv x) (η * TwistCol.ent T₅ s ()) =
          r • (pA (M.rmodule.smul (op η) (iv x)) (TwistCol.ent T₅ s ()) -
            pA (iv x) (η * TwistCol.ent T₅ s ()))
        rw [rmod_smul_comm_R, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
          smul_sub] }
  let tLM : sM₄.M →ₗ[R] NK.rightModule.M →ₗ[R] (varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).M :=
    raw.comp (koszulParity M₄)
  refine bimTensorLift NK sM₄ (varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M)
    { toLinearMap := tLM
      map_grading := fun p q x s ↦ by
        change raw (koszulParity M₄ x.1) s.1 ∈ _
        rw [koszulParity_of_mem M₄ x.2, map_zsmul, LinearMap.smul_apply]
        refine zsmul_mem (Submodule.sub_mem _ ?_ ?_) _
        · have hxη : M.rmodule.smul (op η) (iv x.1) ∈ (restrictScalars φ M).grading p := by
            have := M.smul_mem (p + 1) (-1) (iv x.1) η x.2 (shufEta_mem D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂)
            rwa [add_neg_cancel_right] at this
          have hs : TwistCol.ent T₅ s.1 () ∈ NA.rightModule.grading q := by
            have := s.2 (); rwa [show T₅.deg () = 0 from rfl, sub_zero] at this
          exact (tensorPure NA (restrictScalars φ M)).map_grading p q ⟨_, hxη⟩ ⟨_, hs⟩
        · have hsη : η * TwistCol.ent T₅ s.1 () ∈ NA.rightModule.grading (q - 1) := by
            have hs : TwistCol.ent T₅ s.1 () ∈ S.grading q := by
              have := s.2 (); rwa [show T₅.deg () = 0 from rfl, sub_zero] at this
            have := SetLike.mul_mem_graded (shufEta_mem D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂) hs
            rwa [show (-1 : ℤ) + q = q - 1 by ring] at this
          have hm := (tensorPure NA (restrictScalars φ M)).map_grading (p + 1) (q - 1)
            ⟨iv x.1, x.2⟩ ⟨_, hsη⟩
          rwa [show (p + 1) + (q - 1) = p + q by ring] at hm
      map_d := fun p x s ↦ by
        letI := M.rmodule
        let xv : M.M := iv x.1
        have hx1 : x.1 ∈ M₄.grading (p + 1) := x.2
        have hdx1 : M₄.d x.1 ∈ M₄.grading (p + 2) := by
          have := M₄.d_mem (p + 1) x.1 hx1; convert this using 2; ring
        have hds : S.d (TwistCol.ent T₅ s ()) = TwistCol.ent T₅ (NK.rightModule.d s) () := by
          change S.d (TwistCol.ent T₅ s ()) = TwistCol.ent T₅ ((TwistCol.module T₅).d s) ()
          rw [TwistCol.ent_d]; simp only [T₅, idemLeftData, TwistCol.sgn, zero_mul, Int.negOnePow_zero,
            Units.val_one, one_zsmul, Finset.sum_const_zero, zero_add]; rfl
        have hbal_b : pA (op (S.d η) • xv) (TwistCol.ent T₅ s ()) =
            pA xv (S.d η * TwistCol.ent T₅ s ()) := by
          rw [shufEta_d D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂]
          exact varA_balance_inclR₀ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M P₂.b xv _
        change (varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).d (raw (koszulParity M₄ x.1) s) =
          raw (koszulParity M₄ (sM₄.d x.1)) s + (p.negOnePow : ℤ) • raw (koszulParity M₄ x.1) (NK.rightModule.d s)
        have hsd : sM₄.d x.1 = -(M₄.d x.1) := by
          change (1 : ℤ).negOnePow • M₄.d x.1 = -(M₄.d x.1)
          rw [Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul]
        rw [hsd, map_neg, koszulParity_of_mem M₄ hdx1, koszulParity_of_mem M₄ hx1,
          map_neg, map_zsmul, map_zsmul, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          map_zsmul]
        change ((p + 1).negOnePow : ℤ) • (varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).d
            (pA (op η • xv) (TwistCol.ent T₅ s ()) - pA xv (η * TwistCol.ent T₅ s ())) = _
        have hxη_m : M.rmodule.smul (op η) xv ∈ (restrictScalars φ M).grading p := by
          have := M.smul_mem (p + 1) (-1) xv η hx1 (shufEta_mem D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂)
          rwa [add_neg_cancel_right] at this
        rw [map_sub]
        have hpd1 := (tensorPure NA (restrictScalars φ M)).map_d p ⟨_, hxη_m⟩ (TwistCol.ent T₅ s ())
        have hpd2 := (tensorPure NA (restrictScalars φ M)).map_d (p + 1) ⟨xv, hx1⟩ (η * TwistCol.ent T₅ s ())
        rw [show (varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).d (pA (op η • xv) (TwistCol.ent T₅ s ())) = _ from hpd1,
          show (varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).d (pA xv (η * TwistCol.ent T₅ s ())) = _ from hpd2]
        change ((p + 1).negOnePow : ℤ) •
          ((pA (M.d (op η • xv)) (TwistCol.ent T₅ s ()) +
              (p.negOnePow : ℤ) • pA (op η • xv) (S.d (TwistCol.ent T₅ s ()))) -
            (pA (M.d xv) (η * TwistCol.ent T₅ s ()) +
              ((p + 1).negOnePow : ℤ) • pA xv (S.d (η * TwistCol.ent T₅ s ())))) = _
        rw [M.leibniz (p + 1) (-1) xv η hx1 (shufEta_mem D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂),
          DGA.leibniz_left S (shufEta_mem D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂),
          Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul,
          map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply,
          map_add, map_neg, smul_add, smul_neg, hbal_b, hds]
        have hs1 : -((p + 2).negOnePow : ℤ) = ((p + 1).negOnePow : ℤ) := by
          rw [show p + 2 = (p + 1) + 1 by ring, sgn_add_one, neg_neg]
        have hs2 : ((p + 1).negOnePow : ℤ) * ((p + 1).negOnePow : ℤ) = 1 := sgn_sq_s _
        have hs3 : ((p + 1).negOnePow : ℤ) * (p.negOnePow : ℤ) = -1 := by
          rw [sgn_add_one, neg_mul, sgn_sq_s]
        have hs4 : (p.negOnePow : ℤ) * ((p + 1).negOnePow : ℤ) = -1 := by
          rw [mul_comm, hs3]
        change ((p + 1).negOnePow : ℤ) • _ =
          -(((p + 2).negOnePow : ℤ) • (pA (op η • M.d xv) (TwistCol.ent T₅ s ()) - pA (M.d xv) (η * TwistCol.ent T₅ s ()))) +
            (p.negOnePow : ℤ) • (((p + 1).negOnePow : ℤ) • (pA (op η • xv) (TwistCol.ent T₅ (NK.rightModule.d s) ()) - pA xv (η * TwistCol.ent T₅ (NK.rightModule.d s) ())))
        conv_rhs => rw [← neg_smul, hs1, smul_smul, hs4, neg_one_zsmul]
        simp only [smul_sub, smul_add, smul_neg, smul_smul, hs2, hs3, one_zsmul, neg_one_zsmul]
        abel
      balance := fun p q n x s a ↦ by
        letI := M.rmodule
        let xv : M.M := iv x.1
        let aL := (shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁).toAlgebraHom a.1
        have hax : sM₄.rmodule.smul (op a.1) x.1 ∈ M₄.grading (p + 1 + n) :=
          M₄.smul_mem (p + 1) n x.1 a.1 x.2 a.2
        have hax_v : iv (sM₄.rmodule.smul (op a.1) x.1) = op aL • xv := rfl
        change raw (koszulParity M₄ (sM₄.rmodule.smul (op a.1) x.1)) s.1 =
          raw (koszulParity M₄ x.1) _
        rw [koszulParity_of_mem M₄ hax, koszulParity_of_mem M₄ x.2, map_zsmul, map_zsmul,
          LinearMap.smul_apply, LinearMap.smul_apply]
        have hs_act := idemLeftBim_leftAct (shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁)
          (shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅) _ _ _ _ a s
        change ((p + 1 + n).negOnePow : ℤ) •
            (pA (op η • (op aL • xv)) (TwistCol.ent T₅ s.1 ()) -
              pA (op aL • xv) (η * TwistCol.ent T₅ s.1 ())) =
          ((p + 1).negOnePow : ℤ) •
            (pA (op η • xv) (TwistCol.ent T₅ ((show NK.rightModule.grading (q + n) from
                (NK.leftAction.val.action n a).v q (q + n) (by omega) s) : NK.rightModule.M) ()) -
              pA xv (η * TwistCol.ent T₅ ((show NK.rightModule.grading (q + n) from
                (NK.leftAction.val.action n a).v q (q + n) (by omega) s) : NK.rightModule.M) ()))
        rw [show TwistCol.ent T₅ ((show NK.rightModule.grading (q + n) from
            (NK.leftAction.val.action n a).v q (q + n) (by omega) s) : NK.rightModule.M) () =
          aL * TwistCol.ent T₅ s.1 () from hs_act]
        have h1 : op η • (op aL • xv) = (n.negOnePow : ℤ) • (op aL • (op η • xv)) := by
          rw [← mul_smul, ← op_mul, shufInclL₀_comm_eta B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ a.2,
            MulOpposite.op_smul, smul_assoc, op_mul, mul_smul]
        have h2 : η * (aL * TwistCol.ent T₅ s.1 ()) = (n.negOnePow : ℤ) • (aL * (η * TwistCol.ent T₅ s.1 ())) := by
          rw [← mul_assoc, shufEta_comm_inclL₀ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ a.2,
            smul_mul_assoc, mul_assoc]
        have hbal1 : pA (op aL • (op η • xv)) (TwistCol.ent T₅ s.1 ()) =
            pA (op η • xv) (aL * TwistCol.ent T₅ s.1 ()) :=
          varA_balance_inclL D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M (P₁.forget.toAlgebraHom a.1) _ _
        have hbal2 : pA (op aL • xv) (η * TwistCol.ent T₅ s.1 ()) =
            pA xv (aL * (η * TwistCol.ent T₅ s.1 ())) :=
          varA_balance_inclL D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M (P₁.forget.toAlgebraHom a.1) _ _
        have hs1 : ((p + 1 + n).negOnePow : ℤ) = ((p + 1).negOnePow : ℤ) * (n.negOnePow : ℤ) := by
          rw [Int.negOnePow_add, Units.val_mul]
        rw [h1, hbal2, map_zsmul, LinearMap.smul_apply, hbal1, h2, map_zsmul, smul_sub, smul_smul,
          hs1, mul_assoc, sgn_sq_s, mul_one, smul_sub, smul_smul, mul_comm ((p + 1).negOnePow : ℤ)]
      map_right := fun x s b ↦ by
        change raw (koszulParity M₄ x) (NK.rightModule.rmodule.smul (op b) s) = _
        have h1 := (tensorPure NA (restrictScalars φ M)).map_right
          (M.rmodule.smul (op η) (iv (koszulParity M₄ x))) (TwistCol.ent T₅ s ()) b
        have h2 := (tensorPure NA (restrictScalars φ M)).map_right
          (iv (koszulParity M₄ x)) (η * TwistCol.ent T₅ s ()) b
        change pA (M.rmodule.smul (op η) (iv (koszulParity M₄ x))) (TwistCol.ent T₅ s () * b) -
            pA (iv (koszulParity M₄ x)) (η * (TwistCol.ent T₅ s () * b)) = _
        have h1' : pA (M.rmodule.smul (op η) (iv (koszulParity M₄ x))) (TwistCol.ent T₅ s () * b) =
            (varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).rmodule.smul (op b)
              (pA (M.rmodule.smul (op η) (iv (koszulParity M₄ x))) (TwistCol.ent T₅ s ())) := h1
        have h2' : pA (iv (koszulParity M₄ x)) (η * TwistCol.ent T₅ s () * b) =
            (varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).rmodule.smul (op b)
              (pA (iv (koszulParity M₄ x)) (η * TwistCol.ent T₅ s ())) := h2
        rw [← mul_assoc, h1', h2']
        letI := (varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).rmodule
        exact (smul_sub (op b) _ _).symm }

/-- The multiplication map `varMu : varA M ⟶ M` sending `m ⊗ s ↦ m · s`. -/
def varMu (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (M : DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)) :
    varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M ⟶ M := by
  let S := shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let φ := shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂
  let toS : (regular φ).rightModule.M → S.A := fun s ↦ s
  let toM : (restrictScalars φ M).M → M.M := fun m ↦ m
  letI := M.rmodule
  refine bimTensorLift (regular φ) (restrictScalars φ M) M
    { toLinearMap :=
        { toFun := fun m ↦
            { toFun := fun s ↦ M.rmodule.smul (op (toS s)) (toM m)
              map_add' := fun s₁ s₂ ↦ by
                change op (toS s₁ + toS s₂) • toM m = op (toS s₁) • toM m + op (toS s₂) • toM m
                rw [MulOpposite.op_add, add_smul]
              map_smul' := fun r s ↦ by
                change op (r • toS s) • toM m = r • (op (toS s) • toM m)
                rw [MulOpposite.op_smul, smul_assoc] }
          map_add' := fun m₁ m₂ ↦ LinearMap.ext fun s ↦ M.rmodule.smul_add (op (toS s)) (toM m₁) (toM m₂)
          map_smul' := fun r m ↦ LinearMap.ext fun s ↦ rmod_smul_comm_R M (toS s) r (toM m) }
      map_grading := fun p q m s ↦ M.smul_mem p q (toM m.1) (toS s.1) m.2 s.2
      map_d := fun p m s ↦ by
        let s' : S.A := toS s
        change M.d (op s' • toM m.1) = op s' • M.d (toM m.1) +
          (p.negOnePow : ℤ) • (op (S.d s') • toM m.1)
        induction s' using DirectSum.Decomposition.inductionOn S.grading with
        | zero => simp [map_zero, MulOpposite.op_zero]
        | add a b ha hb =>
          rw [MulOpposite.op_add, add_smul, map_add, ha, hb, map_add,
            MulOpposite.op_add, add_smul, add_smul, smul_add]; abel
        | @homogeneous q s => exact M.leibniz p q (toM m.1) s.1 m.2 s.2
      balance := fun _ _ _ m s a ↦ by
        change op (toS s.1) • (op (φ.toAlgebraHom a.1) • toM m.1) = op (φ.toAlgebraHom a.1 * toS s.1) • toM m.1
        rw [← mul_smul, ← op_mul]
      map_right := fun m s b ↦ by
        change op (toS s * b) • toM m = op b • (op (toS s) • toM m)
        rw [op_mul, mul_smul] }

/-- Evaluation of `varMu` on a pure tensor. -/
lemma varMu_pure (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (M : DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (m : M.M) (s : (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).A) :
    (varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).toFun
        ((tensorPure (regular (shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂))
          (restrictScalars (shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂) M)).toLinearMap m s) =
      M.rmodule.smul (op s) m := by
  let φ := shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂
  dsimp only [varMu]
  exact bimTensorLift_pure (regular φ) (restrictScalars φ M) M _ m s

/-- `varAlpha` and `varMu` compose to zero. -/
lemma varAlpha_comp_varMu (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (M : DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)) :
    varAlpha B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M ≫
      varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M = 0 := by
  let NK := cornerLeftBim B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂
  let M₄ := cornerRightMod₀ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M
  let sM₄ := DifferentialGradedModule.shift M₄ 1
  refine bimTensor_hom_ext fun x s ↦ ?_
  change (varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).toFun
    ((varAlpha B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M).toFun ((tensorPure NK sM₄).toLinearMap x s)) = 0
  dsimp only [varAlpha]; rw [bimTensorLift_pure]
  change (varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).toFun (_ - _) = 0
  rw [map_sub, varMu_pure, varMu_pure]
  let T₅ := idemLeftData (shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
    (shufIdemR_mem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
    (shufIdemR_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
    (shufIdemR_d D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
  let y := koszulParity (cornerRightMod₀ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M) x
  letI := M.rmodule
  change op (TwistCol.ent T₅ s ()) • (op (shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂) •
      cornerRightVal B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ y) -
    op (shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ * TwistCol.ent T₅ s ()) •
      cornerRightVal B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ y = 0
  rw [← mul_smul, ← op_mul, sub_self]

set_option maxHeartbeats 800000 in
/-- Graded-`R`-splitting retraction and exactness of `0 → varK M → varA M → M → 0`. -/
theorem varSES_exact
    {wt₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → ℕ} {wt₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → ℕ}
    (hw₁ : IsWeighted R wt₁ D₁) (hw₂ : IsWeighted R wt₂ D₂)
    (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (M : DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)) :
    Function.Injective (varAlpha B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M).toFun ∧
    (∀ (n : ℤ) (m : M.M), m ∈ M.grading n →
      ∃ l ∈ (varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).grading n,
        (varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).toFun l = m) ∧
    (∀ (n : ℤ) (l : (varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).M),
      l ∈ (varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).grading n →
      (varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).toFun l = 0 →
      ∃ k ∈ (varK B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M).grading n,
        (varAlpha B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M).toFun k = l) := by
  classical
  let S := shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let A := D₁.algebra.tensorProduct B₂
  let φ := shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂
  let η := shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂
  let e₄ := shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₄
  let e₅ := shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅
  let M₄ := cornerRightMod₀ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M
  let sM₄ := DifferentialGradedModule.shift M₄ 1
  let NK := cornerLeftBim B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂
  let NA := regular φ
  let pA := (tensorPure NA (restrictScalars φ M)).toLinearMap
  let pK := (tensorPure NK sM₄).toLinearMap
  let T₅ := idemLeftData e₅ (shufIdemR_mem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
    (shufIdemR_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
    (shufIdemR_d D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
  let mkK (u : KHead isPin₁ isPin₂ P₂.v₅) : NK.rightModule.M :=
    ⟨fun _ ↦ shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1, fun _ ↦ by
      change e₅ * shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1 = _
      rw [shufIdemR_mul_single, if_pos u.2.2]⟩
  let cut4 : M.M →ₗ[R] M₄.M :=
    { toFun := fun m ↦ (⟨M.rmodule.smul (op e₄) m, by
        letI := M.rmodule; change op e₄ • (op e₄ • m) = op e₄ • m
        rw [← mul_smul, ← op_mul, shufIdemR_idem]⟩ : idemRightSub M e₄)
      map_add' := fun _ _ ↦ Subtype.ext (M.rmodule.smul_add _ _ _)
      map_smul' := fun r m ↦ Subtype.ext (rmod_smul_comm_R M e₄ r m) }
  -- Helper recursive `R`-linear map `fIdx k s : M.M →ₗ[R] (varK M).M`
  let fIdx : ℕ → ShuffleIdx2 isPin₁ isPin₂ → M.M →ₗ[R] (varK B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M).M :=
    Nat.rec (fun _ ↦ 0) fun k ih s ↦
      if h : 0 < s.1.1.count true then
        let sp := splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s
        match sp.2 with
        | .inl _ => 0
        | .inr u =>
          let sgn : ℤ := ((u.1.1.2.1.2.2.addWeight D₁.degree).negOnePow : ℤ)
          sgn •
            ({ toFun := fun m ↦
                -(pK (koszulParity M₄ (cut4 (M.rmodule.smul (op (φ.toAlgebraHom sp.1)) m))) (mkK u)) +
                  ih u.1 (M.rmodule.smul (op η) (M.rmodule.smul (op (φ.toAlgebraHom sp.1)) m))
               map_add' := fun m₁ m₂ ↦ by
                have hadd : ∀ (z : S.A) (a b : M.M), M.rmodule.smul (op z) (a + b) =
                    M.rmodule.smul (op z) a + M.rmodule.smul (op z) b := fun z ↦ M.rmodule.smul_add (op z)
                simp only [hadd, map_add, LinearMap.add_apply, neg_add]; abel
               map_smul' := fun r m ↦ by
                simp only [rmod_smul_comm_R, map_smul, LinearMap.smul_apply, smul_neg,
                  RingHom.id_apply, smul_add] } : M.M →ₗ[R] _)
      else 0
  let f : M.M →ₗ[R] S.A →ₗ[R] (varK B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M).M :=
    { toFun := fun m ↦ Finsupp.linearCombination R (fun s ↦ fIdx (s.1.1.count true) s m)
      map_add' := fun m₁ m₂ ↦ LinearMap.ext fun s ↦ by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.add_apply, LinearMap.coe_mk,
          AddHom.coe_mk, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun r m ↦ LinearMap.ext fun s ↦ by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.smul_apply, RingHom.id_apply,
          map_smul, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _ }
  have hfIdx_zero : ∀ s, fIdx 0 s = 0 := fun _ ↦ rfl
  have hfIdx_succ : ∀ k s, fIdx (k + 1) s =
      if h : 0 < s.1.1.count true then
        let sp := splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s
        match sp.2 with
        | .inl _ => 0
        | .inr u =>
          let sgn : ℤ := ((u.1.1.2.1.2.2.addWeight D₁.degree).negOnePow : ℤ)
          sgn •
            ({ toFun := fun m ↦
                -(pK (koszulParity M₄ (cut4 (M.rmodule.smul (op (φ.toAlgebraHom sp.1)) m))) (mkK u)) +
                  fIdx k u.1 (M.rmodule.smul (op η) (M.rmodule.smul (op (φ.toAlgebraHom sp.1)) m))
               map_add' := fun m₁ m₂ ↦ by
                have hadd : ∀ (z : S.A) (a b : M.M), M.rmodule.smul (op z) (a + b) =
                    M.rmodule.smul (op z) a + M.rmodule.smul (op z) b := fun z ↦ M.rmodule.smul_add (op z)
                simp only [hadd, map_add, LinearMap.add_apply, neg_add]; abel
               map_smul' := fun r m ↦ by
                simp only [rmod_smul_comm_R, map_smul, LinearMap.smul_apply, smul_neg,
                  RingHom.id_apply, smul_add] } : M.M →ₗ[R] _)
      else 0 := fun _ _ ↦ rfl
  have hf_k_indep : ∀ (k₁ k₂ : ℕ) (s : ShuffleIdx2 isPin₁ isPin₂),
      s.1.1.count true ≤ k₁ → s.1.1.count true ≤ k₂ → fIdx k₁ s = fIdx k₂ s := by
    intro k₁
    induction k₁ with
    | zero =>
      intro k₂ s h1 _
      cases k₂ with
      | zero => rfl
      | succ k₂' => rw [hfIdx_zero, hfIdx_succ, dif_neg (by omega)]
    | succ k₁' ih =>
      intro k₂ s h1 h2
      cases k₂ with
      | zero => rw [hfIdx_zero, hfIdx_succ, dif_neg (by omega)]
      | succ k₂' =>
        rw [hfIdx_succ, hfIdx_succ]
        by_cases h : 0 < s.1.1.count true
        · rw [dif_pos h, dif_pos h]
          have hlt : ∀ u : KHead isPin₁ isPin₂ P₂.v₅,
              (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s).2 = .inr u →
              u.1.1.1.count true < s.1.1.count true := by
            intro u hu
            dsimp only [splitShuffleA] at hu; rw [dif_pos h] at hu
            cases hu
            have hw := congrArg (List.count true) (splitFirstTrue_spec s.1.1 h)
            rw [List.count_append, List.count_replicate, if_neg (by decide), zero_add,
              List.count_cons_self] at hw
            change (splitFirstTrue s.1.1 h).2.count true < s.1.1.count true; omega
          dsimp only; cases hsp : (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s).2 with
          | inl _ => rfl
          | inr u =>
            have hu := hlt u hsp
            dsimp only
            apply congrArg ((((u.1.1.2.1.2.2.addWeight D₁.degree).negOnePow : ℤ) • ·) : (M.M →ₗ[R] _) → (M.M →ₗ[R] _))
            exact LinearMap.ext fun m ↦ congrArg _ (LinearMap.congr_fun (ih k₂' u.1 (by omega) (by omega)) _)
        · rw [dif_neg h, dif_neg h]
  let WA := shufInclA_decomp D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ hw₁ hw₂ P₂
  let gV : AHead B₂ D₂ isPin₁ isPin₂ P₂ → M.M →ₗ[R] (varK B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M).M
    | .inl _ => 0
    | .inr u =>
      let sgn : ℤ := ((u.1.1.2.1.2.2.addWeight D₁.degree).negOnePow : ℤ)
      sgn •
        { toFun := fun m ↦
            -(pK (koszulParity M₄ (cut4 m)) (mkK u)) +
              fIdx (u.1.1.1.count true) u.1 (M.rmodule.smul (op η) m)
          map_add' := fun m₁ m₂ ↦ by
            have hadd : ∀ z : S.A, M.rmodule.smul (op z) (m₁ + m₂) =
                M.rmodule.smul (op z) m₁ + M.rmodule.smul (op z) m₂ :=
              fun z ↦ M.rmodule.smul_add (op z) m₁ m₂
            simp only [hadd, map_add, LinearMap.add_apply, neg_add]; abel
          map_smul' := fun r m ↦ by
            simp only [rmod_smul_comm_R, map_smul, LinearMap.smul_apply, smul_neg,
              RingHom.id_apply, smul_add] }
  have hf_single : ∀ (m : M.M) (s : ShuffleIdx2 isPin₁ isPin₂),
      f m (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ s) = fIdx (s.1.1.count true) s m := fun m s ↦
    (Finsupp.linearCombination_single R (1 : R) s).trans (one_smul R _)
  have hfIdx_eq_gV : ∀ (s : ShuffleIdx2 isPin₁ isPin₂) (m : M.M),
      fIdx (s.1.1.count true) s m =
        gV (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s).2
          (M.rmodule.smul (op (φ.toAlgebraHom (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s).1)) m) := by
    intro s m
    cases hc : s.1.1.count true with
    | zero =>
      rw [hfIdx_zero]; dsimp only [splitShuffleA]; rw [dif_neg (by omega)]; rfl
    | succ k =>
      rw [hfIdx_succ, dif_pos (by omega)]
      have hlt : ∀ u : KHead isPin₁ isPin₂ P₂.v₅,
          (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s).2 = .inr u →
          u.1.1.1.count true ≤ k := by
        intro u hu
        dsimp only [splitShuffleA] at hu; rw [dif_pos (by omega)] at hu
        cases hu
        have hw := congrArg (List.count true) (splitFirstTrue_spec s.1.1 (by omega))
        rw [List.count_append, List.count_replicate, if_neg (by decide), zero_add,
          List.count_cons_self] at hw
        change (splitFirstTrue s.1.1 (by omega)).2.count true ≤ k; omega
      dsimp only; cases hsp : (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s).2 with
      | inl _ => rfl
      | inr u =>
        dsimp only [gV, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
        exact congrArg _ (congrArg _ (LinearMap.congr_fun (hf_k_indep k (u.1.1.1.count true) u.1 (hlt u hsp) le_rfl) _))
  have hf_eq_sum : ∀ (m : M.M) (s : S.A) (F : Finset (AHead B₂ D₂ isPin₁ isPin₂ P₂)),
      s = ∑ v ∈ F, φ.toAlgebraHom (WA.coord v s) * WA.gen v →
      f m s = ∑ v ∈ F, gV v (M.rmodule.smul (op (φ.toAlgebraHom (WA.coord v s))) m) := by
    intro m s F hF
    have hzero_smul : M.rmodule.smul (op (0 : S.A)) m = 0 := by
      letI := M.rmodule; change op (0 : S.A) • m = 0; rw [MulOpposite.op_zero, zero_smul]
    have hsum_single : ∀ (t : ShuffleIdx2 isPin₁ isPin₂) (F' : Finset (AHead B₂ D₂ isPin₁ isPin₂ P₂)),
        (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ t).2 ∈ F' →
        f m (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t) =
          ∑ v ∈ F', gV v (M.rmodule.smul (op (φ.toAlgebraHom
            (WA.coord v (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t)))) m) := by
      intro t F' ht
      rw [hf_single, hfIdx_eq_gV, Finset.sum_eq_single_of_mem _ ht]
      · have hceq : WA.coord (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ t).2
            (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t) =
            (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ t).1 := by
          dsimp only [WA, shufInclA_decomp]
          exact (Finsupp.linearCombination_single R (1 : R) t).trans (by rw [one_smul]; exact if_pos rfl)
        rw [hceq]
      · intro v _ hv
        have hc0 : WA.coord v (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t) = 0 := by
          dsimp only [WA, shufInclA_decomp]
          exact (Finsupp.linearCombination_single R (1 : R) t).trans (by rw [one_smul]; exact if_neg hv.symm)
        rw [hc0, map_zero, hzero_smul, map_zero]
    have hzero_outside : ∀ v : AHead B₂ D₂ isPin₁ isPin₂ P₂, v ∉ F → WA.coord v s = 0 := by
      intro v hv
      conv_lhs => rw [hF, map_sum]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [WA.coord_left, WA.coord_gen, if_neg (fun h : v = u ↦ hv (h.symm ▸ hu)), mul_zero]
    let s' : ShuffleIdx2 isPin₁ isPin₂ →₀ R := s
    let G := F ∪ s'.support.image (fun t ↦ (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ t).2)
    have hs_eq : s = ∑ t ∈ s'.support, s' t • shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t := by
      conv_lhs => change s'; rw [← Finsupp.sum_single s']
      exact Finset.sum_congr rfl fun t _ ↦ by
        change Finsupp.single t (s' t) = s' t • Finsupp.single t (1 : R)
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    calc f m s
        = ∑ t ∈ s'.support, s' t • f m (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t) := by
          conv_lhs => rw [hs_eq, map_sum]
          exact Finset.sum_congr rfl fun t _ ↦ map_smul _ _ _
      _ = ∑ t ∈ s'.support, ∑ v ∈ G, s' t • gV v (M.rmodule.smul (op (φ.toAlgebraHom
            (WA.coord v (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t)))) m) :=
          Finset.sum_congr rfl fun t ht ↦ by
            rw [hsum_single t G (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)), Finset.smul_sum]
      _ = ∑ v ∈ G, gV v (M.rmodule.smul (op (φ.toAlgebraHom (WA.coord v s))) m) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          conv_rhs => rw [hs_eq, map_sum, map_sum, Finset.op_sum]
          letI := M.rmodule
          change _ = gV v ((∑ t ∈ s'.support, op (φ.toAlgebraHom ((WA.coord v)
            (s' t • shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t)))) • m)
          rw [Finset.sum_smul, map_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hst : (WA.coord v) (s' t • shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t) =
              s' t • (WA.coord v) (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t) := map_smul _ _ _
          have hφt : φ.toAlgebraHom (s' t • (WA.coord v) (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t)) =
              s' t • φ.toAlgebraHom ((WA.coord v) (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t)) := map_smul _ _ _
          rw [hst, hφt, MulOpposite.op_smul, smul_assoc, map_smul]; rfl
      _ = ∑ v ∈ F, gV v (M.rmodule.smul (op (φ.toAlgebraHom (WA.coord v s))) m) :=
          (Finset.sum_subset Finset.subset_union_left fun v _ hv ↦ by
            rw [hzero_outside v hv, map_zero, hzero_smul, map_zero]).symm
  have hf_bal : ∀ (a : A.A) (m : M.M) (s : S.A),
      f ((restrictScalars φ M).rmodule.smul (op a) m) s = f m (φ.toAlgebraHom a * s) := by
    intro a m s
    obtain ⟨F, hF⟩ := WA.coord_expand s
    have hFas : φ.toAlgebraHom a * s = ∑ v ∈ F, φ.toAlgebraHom (WA.coord v (φ.toAlgebraHom a * s)) * WA.gen v := by
      conv_lhs => rw [hF, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [WA.coord_left, map_mul, mul_assoc]
    rw [hf_eq_sum _ s F hF, hf_eq_sum m (φ.toAlgebraHom a * s) F hFas]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [WA.coord_left, map_mul]; congr 1
    letI := M.rmodule; change op (φ.toAlgebraHom (WA.coord v s)) • (op (φ.toAlgebraHom a) • m) = _
    rw [← mul_smul, ← op_mul]; rfl
  have hf_gr : ∀ (p q : ℤ) (m : M.M) (s : S.A), m ∈ (restrictScalars φ M).grading p → s ∈ S.grading q →
      f m s ∈ (forgetToBaseMod (varK B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M)).grading (p + q) := by
    have hfIdx_gr : ∀ (k : ℕ) (s : ShuffleIdx2 isPin₁ isPin₂) (p : ℤ) (m : M.M),
        m ∈ M.grading p →
        fIdx k s m ∈ (varK B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M).grading
          (p + shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s) := by
      intro k
      induction k with
      | zero => intro _ _ _ _; exact Submodule.zero_mem _
      | succ k' ih =>
        intro s p m hm
        rw [hfIdx_succ]
        split_ifs with h
        · dsimp only; cases hsp : (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s).2 with
          | inl _ => exact Submodule.zero_mem _
          | inr u =>
            dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
            have ha_mem : (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s).1 ∈
                A.grading (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s -
                  shuffleDeg2 D₁ D₂ isPin₁ isPin₂ (KHead.consEta P₂.η P₂.η_pin u)) := by
              have hcm := WA.coord_mem (.inr u) (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s)
                (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ s)
                (single_mem_shuffleGrading2 (D₁ := D₁) (D₂ := D₂) s 1)
              have hceq : WA.coord (.inr u) (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ s) =
                  (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s).1 := by
                dsimp only [WA, shufInclA_decomp]
                exact (Finsupp.linearCombination_single R (1 : R) s).trans (by rw [one_smul, if_pos hsp])
              rwa [hceq] at hcm
            have hcons_deg : shuffleDeg2 D₁ D₂ isPin₁ isPin₂ (KHead.consEta P₂.η P₂.η_pin u) =
                shuffleDeg2 D₁ D₂ isPin₁ isPin₂ u.1 - 1 := by
              rcases u with ⟨⟨⟨w, p₁, ⟨a₂, b₂, q₂⟩⟩, hp, hq⟩, hl, hj⟩
              dsimp only at hj; subst hj
              simp only [KHead.consEta, shuffleDeg2, Quiver.Path.addWeight_cons, P₂.η_deg]; ring
            have hm' : M.rmodule.smul (op (φ.toAlgebraHom (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s).1)) m ∈
                M.grading (p + (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s -
                  (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ u.1 - 1))) := by
              rw [← hcons_deg]; exact M.smul_mem _ _ m _ hm (φ.map_grading _ _ ha_mem)
            refine zsmul_mem (Submodule.add_mem _ (Submodule.neg_mem _ ?_) ?_) _
            · let mv := M.rmodule.smul (op (φ.toAlgebraHom (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s).1)) m
              have hc4 : koszulParity M₄ (cut4 mv) ∈ sM₄.grading
                  (p + shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s - shuffleDeg2 D₁ D₂ isPin₁ isPin₂ u.1) := by
                have hc' : cut4 mv ∈ M₄.grading (p + shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s -
                    shuffleDeg2 D₁ D₂ isPin₁ isPin₂ u.1 + 1) := by
                  have h0 : M.rmodule.smul (op e₄) mv ∈ M.grading
                      (p + (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s -
                        (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ u.1 - 1)) + 0) :=
                    M.smul_mem _ 0 mv e₄ hm' (shufIdemR_mem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₄)
                  have heq : p + (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s -
                      (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ u.1 - 1)) + 0 =
                      p + shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s -
                        shuffleDeg2 D₁ D₂ isPin₁ isPin₂ u.1 + 1 := by ring
                  exact heq ▸ h0
                rw [koszulParity_of_mem M₄ hc']; exact zsmul_mem hc' _
              have huK : mkK u ∈ NK.rightModule.grading (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ u.1) := by
                intro _; change shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1 ∈ S.grading (_ - 0)
                rw [sub_zero]; exact single_mem_shuffleGrading2 (D₁ := D₁) (D₂ := D₂) u.1 1
              have hpK := (tensorPure NK sM₄).map_grading _ _ ⟨_, hc4⟩ ⟨_, huK⟩
              convert hpK using 2; ring
            · let mv := M.rmodule.smul (op (φ.toAlgebraHom (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s).1)) m
              have hm'η : M.rmodule.smul (op η) mv ∈
                  M.grading (p + shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s - shuffleDeg2 D₁ D₂ isPin₁ isPin₂ u.1) := by
                have h0 : M.rmodule.smul (op η) mv ∈ M.grading
                    (p + (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s -
                      (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ u.1 - 1)) + -1) :=
                  M.smul_mem _ (-1) mv η hm' (shufEta_mem D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂)
                have heq : p + (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s -
                    (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ u.1 - 1)) + -1 =
                    p + shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s - shuffleDeg2 D₁ D₂ isPin₁ isPin₂ u.1 := by ring
                exact heq ▸ h0
              have hrec := ih u.1 (p + shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s -
                  shuffleDeg2 D₁ D₂ isPin₁ isPin₂ u.1) (M.rmodule.smul (op η) mv) hm'η
              have heq2 : p + shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s -
                  shuffleDeg2 D₁ D₂ isPin₁ isPin₂ u.1 + shuffleDeg2 D₁ D₂ isPin₁ isPin₂ u.1 =
                  p + shuffleDeg2 D₁ D₂ isPin₁ isPin₂ s := by ring
              exact heq2 ▸ hrec
        · exact Submodule.zero_mem _
    intro p q m s hm hs
    let s' : ShuffleIdx2 isPin₁ isPin₂ →₀ R := s
    have hs_eq : s = ∑ t ∈ s'.support, s' t • shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t := by
      conv_lhs => change s'; rw [← Finsupp.sum_single s']
      exact Finset.sum_congr rfl fun t _ ↦ by
        change Finsupp.single t (s' t) = s' t • Finsupp.single t (1 : R)
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs_eq, map_sum]
    refine Submodule.sum_mem _ fun t ht ↦ ?_
    rw [map_smul, hf_single]
    exact Submodule.smul_mem _ _ (hs t ht ▸ hfIdx_gr _ t p m hm)
  obtain ⟨ret, hret_gr, hret_pure⟩ := exists_liftTensorGradedBilR φ (restrictScalars φ M)
    (forgetToBaseMod (varK B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M)) f hf_gr hf_bal
  -- Helper: `varAlpha (pK x s) = raw (koszulParity M₄ x) s`
  have hα_pure : ∀ (x : sM₄.M) (s : NK.rightModule.M),
      (varAlpha B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M).toFun (pK x s) =
        pA (M.rmodule.smul (op η) (koszulParity M₄ x).1) (TwistCol.ent T₅ s ()) -
          pA (koszulParity M₄ x).1 (η * TwistCol.ent T₅ s ()) := fun x s ↦ by
    dsimp only [varAlpha]; rw [bimTensorLift_pure]; rfl
  -- (A) `ret (varAlpha k) = k` for all `k`
  have hret_α_khead : ∀ (x : sM₄.M) (u : KHead isPin₁ isPin₂ P₂.v₅),
      ret ((varAlpha B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M).toFun (pK x (mkK u))) =
        pK x (mkK u) := by
    intro x u
    letI := M.rmodule
    let y : M₄.M := koszulParity M₄ x
    have hy_kp : koszulParity M₄ y = x := koszulParity_comp_self M₄ x
    have hy4 : cut4 y.1 = y := Subtype.ext y.2
    rw [hα_pure, map_sub, hret_pure, hret_pure]
    change f (op η • y.1) (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1) -
        f y.1 (η * shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1) = _
    rw [shufEta_mul_khead D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ u, map_zsmul]
    conv_lhs => arg 2; arg 2; rw [hf_single, hfIdx_eq_gV]
    have hself : splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ (KHead.consEta P₂.η P₂.η_pin u) =
        (WA.idem (.inr u), .inr u) := by
      have hcg := WA.coord_gen (.inr u) (.inr u)
      rw [if_pos rfl] at hcg
      have hc1 : WA.coord (.inr u) (WA.gen (.inr u)) =
          if (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ (KHead.consEta P₂.η P₂.η_pin u)).2 = .inr u
          then (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ (KHead.consEta P₂.η P₂.η_pin u)).1 else 0 :=
        (Finsupp.linearCombination_single R (1 : R) _).trans (one_smul R _)
      have heq_s := splitShuffleA_eq D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ (KHead.consEta P₂.η P₂.η_pin u)
      have hself' : (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ (KHead.consEta P₂.η P₂.η_pin u)).2 = .inr u := by
        dsimp only [splitShuffleA, KHead.consEta]; rw [dif_pos (by simp)]
        have hcg0 := WA.coord_gen (.inr u) (.inr u)
        rw [if_pos rfl] at hcg0
        -- Note: `splitShuffleA` on `consEta η u` is directly `(.inr u)` by `KHead` uniqueness;
        -- compute `gV` via `hf_eq_sum` using `WA.coord_gen`!
        rcases u with ⟨⟨⟨w, ⟨a₁, b₁, p⟩, ⟨a₂, b₂, q⟩⟩, hp, hq⟩, hl, hj⟩
        dsimp only [splitFirstTrue] at hj ⊢; subst hj
        congr 1; apply Subtype.ext; apply Subtype.ext
        have hsp := AfterNPinsLeadSplit.unique
          (splitAfterNPinsLead isPin₁ 0 p (Nat.zero_le _)) ⟨b₁, .nil, p, pinCount_nil _ _, hl, rfl⟩
        have hsq := FirstPinSplit.unique
          (splitFirstPin isPin₂ (q.cons P₂.η) (by simp [pinCount_cons, P₂.η_pin]))
          ⟨P₂.v₅, P₂.v₄, q, P₂.η, .nil, P₂.η_pin, pinCount_nil _ _, rfl⟩
        rcases hsp with ⟨h1, _, h3⟩; rcases hsq with ⟨h4, _, h6, _, _⟩
        have hg : ∀ (sp : AfterNPinsLeadSplit isPin₁ 0 p) (sq : FirstPinSplit isPin₂ (q.cons P₂.η))
            (hi : sq.mid₁ = P₂.v₅), sp.mid = b₁ → HEq sp.tail p → sq.mid₁ = P₂.v₅ → HEq sq.rest q →
            (w, (⟨a₁, sp.mid, sp.tail⟩ : TauCeti.Quiver.TotalPath (Fin n₁)),
              (⟨a₂, P₂.v₅, hi ▸ sq.rest⟩ : TauCeti.Quiver.TotalPath (Fin n₂))) =
            (w, ⟨a₁, b₁, p⟩, ⟨a₂, P₂.v₅, q⟩) := by
          rintro ⟨m, hd, tl, _, _, _⟩ ⟨m1, m2, r', ar, pr, _, _, _⟩ hi hm ht hm1 hr
          dsimp only at hm ht hm1 hr hi ⊢; subst hm; subst hm1
          cases eq_of_heq ht; cases eq_of_heq hr; rfl
        exact hg _ _ _ h1 h3 h4 h6
      rw [hself', if_pos rfl] at hc1
      exact Prod.ext (hc1.symm.trans hcg) hself'
    rw [hself]
    dsimp only [gV, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [smul_smul, sgn_sq_s, one_zsmul]
    have hidem_eq : φ.toAlgebraHom (WA.idem (.inr u)) =
        (shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁).toAlgebraHom (P₁.idem u.1.1.2.1.2.1) * e₄ := by
      change φ.toAlgebraHom (GradedTensorProduct.of R D₁.algebra.grading B₂.grading
          (vertexIdempotent R u.1.1.2.1.2.1 ⊗ₜ[R] P₂.idem P₂.v₄)) = _
      rw [shufInclA_tmul, P₂.forget_idem]
      change _ = (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
          (P₁.forget.toAlgebraHom (P₁.idem u.1.1.2.1.2.1)) * e₄
      rw [P₁.forget_idem]; rfl
    have he4_y : op e₄ • y.1 = y.1 := y.2
    have hcomm4 : ∀ i : Fin n₁, (shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁).toAlgebraHom (P₁.idem i) * e₄ =
        e₄ * (shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁).toAlgebraHom (P₁.idem i) := fun i ↦
      shufInclL_comm_idemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₄ (P₁.forget.toAlgebraHom (P₁.idem i))
    have hcomm5 : ∀ i : Fin n₁, (shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁).toAlgebraHom (P₁.idem i) * e₅ =
        e₅ * (shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁).toAlgebraHom (P₁.idem i) := fun i ↦
      shufInclL_comm_idemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅ (P₁.forget.toAlgebraHom (P₁.idem i))
    have hye : op (φ.toAlgebraHom (WA.idem (.inr u))) • y.1 =
        op ((shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁).toAlgebraHom (P₁.idem u.1.1.2.1.2.1)) • y.1 := by
      rw [hidem_eq, hcomm4, op_mul, mul_smul, he4_y]
    have hterm1 : pK (koszulParity M₄ (cut4 (op (φ.toAlgebraHom (WA.idem (.inr u))) • y.1))) (mkK u) =
        pK x (mkK u) := by
      have hbal_e : ∀ (z : sM₄.M) (i : Fin n₁),
          pK (sM₄.rmodule.smul (op (P₁.idem i)) z) (mkK u) =
            pK z ⟨fun _ ↦ (shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁).toAlgebraHom (P₁.idem i) *
              shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1, fun _ ↦ by
                change e₅ * _ = _; rw [← mul_assoc, ← hcomm5 i, mul_assoc,
                  shufIdemR_mul_single, if_pos u.2.2]⟩ := by
        intro z i
        letI := sM₄.rmodule
        change pK (op (P₁.idem i) • z) (mkK u) = _
        induction z using DirectSum.Decomposition.inductionOn sM₄.grading with
        | zero => rw [smul_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
        | add a b ha hb => rw [smul_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, ha, hb]
        | @homogeneous p z =>
          have hu_m : mkK u ∈ NK.rightModule.grading (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ u.1) := fun _ ↦ by
            change shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1 ∈ S.grading (_ - 0)
            rw [sub_zero]; exact single_mem_shuffleGrading2 (D₁ := D₁) (D₂ := D₂) u.1 1
          have hbu := (tensorPure NK sM₄).balance p (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ u.1) 0 z
            ⟨mkK u, hu_m⟩ ⟨P₁.idem i, P₁.idem_mem i⟩
          refine hbu.trans (congrArg (pK z.1) (TwistCol.ent_ext T₅ (funext fun () ↦ ?_)))
          exact idemLeftBim_leftAct (shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁) e₅ _ _ _ _
            ⟨P₁.idem i, P₁.idem_mem i⟩ ⟨mkK u, hu_m⟩
      have hcut_eq : koszulParity M₄ (cut4 (op (φ.toAlgebraHom (WA.idem (.inr u))) • y.1)) =
          sM₄.rmodule.smul (op (P₁.idem u.1.1.2.1.2.1)) x := by
        have hc : cut4 (op (φ.toAlgebraHom (WA.idem (.inr u))) • y.1) =
            M₄.rmodule.smul (op (P₁.idem u.1.1.2.1.2.1)) y := by
          apply Subtype.ext
          change op e₄ • (op (φ.toAlgebraHom (WA.idem (.inr u))) • y.1) =
            op ((shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁).toAlgebraHom (P₁.idem u.1.1.2.1.2.1)) • y.1
          rw [hye, ← mul_smul, ← op_mul, hcomm4, op_mul, mul_smul, he4_y]
        rw [hc]
        have hkp_e : ∀ (z : M₄.M), koszulParity M₄ (M₄.rmodule.smul (op (P₁.idem u.1.1.2.1.2.1)) z) =
            M₄.rmodule.smul (op (P₁.idem u.1.1.2.1.2.1)) (koszulParity M₄ z) := by
          intro z
          letI := M₄.rmodule
          change koszulParity M₄ (op (P₁.idem u.1.1.2.1.2.1) • z) = op (P₁.idem u.1.1.2.1.2.1) • koszulParity M₄ z
          induction z using DirectSum.Decomposition.inductionOn M₄.grading with
          | zero => rw [smul_zero, map_zero, smul_zero]
          | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb]
          | @homogeneous p z =>
            have hm0 : op (P₁.idem u.1.1.2.1.2.1) • z.1 ∈ M₄.grading p := by
              have := M₄.smul_mem p 0 z.1 (P₁.idem u.1.1.2.1.2.1) z.2 (P₁.idem_mem _)
              rwa [add_zero] at this
            rw [koszulParity_of_mem M₄ hm0, koszulParity_of_mem M₄ z.2]
            exact (map_zsmul (DistribSMul.toAddMonoidHom M₄.M (op (P₁.idem u.1.1.2.1.2.1)))
              (p.negOnePow : ℤ) z.1).symm
        rw [hkp_e, hy_kp]
      rw [hcut_eq, hbal_e]
      congr 1; apply TwistCol.ent_ext T₅; funext _
      change (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
          (P₁.forget.toAlgebraHom (P₁.idem u.1.1.2.1.2.1)) * _ = _
      rw [P₁.forget_idem, vertexIdempotent_eq_ofPath,
        shufInclL₀_mul_single D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ .nil (pinCount_nil _ _) u.1, dif_pos rfl]
      rfl
    have hterm2 : fIdx (u.1.1.1.count true) u.1 (op η • (op (φ.toAlgebraHom (WA.idem (.inr u))) • y.1)) =
        f (op η • y.1) (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1) := by
      have hφ_e : (shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁).toAlgebraHom (P₁.idem u.1.1.2.1.2.1) =
          φ.toAlgebraHom ((tensorInclLeft D₁.algebra B₂).toAlgebraHom (P₁.forget.toAlgebraHom (P₁.idem u.1.1.2.1.2.1))) := by
        change _ = φ.toAlgebraHom (GradedTensorProduct.includeLeft D₁.algebra.grading B₂.grading _)
        rw [GradedTensorProduct.includeLeft_apply, shufInclA_tmul, map_one, map_one, mul_one]; rfl
      rw [hye, ← mul_smul, ← op_mul,
        shufInclL₀_comm_eta B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ (P₁.idem_mem _),
        Int.negOnePow_zero, Units.val_one, one_zsmul, op_mul, mul_smul, ← hf_single, hφ_e]
      refine (hf_bal _ (op η • y.1) _).trans ?_
      rw [← hφ_e]
      congr 1
      change (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
          (P₁.forget.toAlgebraHom (P₁.idem u.1.1.2.1.2.1)) * _ = _
      rw [P₁.forget_idem, vertexIdempotent_eq_ofPath,
        shufInclL₀_mul_single D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ .nil (pinCount_nil _ _) u.1, dif_pos rfl]
      rfl
    change f (op η • y.1) (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1) -
        (-(pK (koszulParity M₄ (cut4 (op (φ.toAlgebraHom (WA.idem (.inr u))) • y.1))) (mkK u)) +
          fIdx (u.1.1.1.count true) u.1 (op η • (op (φ.toAlgebraHom (WA.idem (.inr u))) • y.1))) = _
    rw [hterm1, hterm2]; abel
  have hret_α : ∀ k : (varK B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M).M,
      ret ((varAlpha B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M).toFun k) = k := by
    intro k
    refine bimTensor_induction NK sM₄ (P := fun k ↦ ret ((varAlpha _ _ _ _ _ _ _ _ P₁ P₂ M).toFun k) = k)
      (by rw [map_zero, map_zero])
      (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
      (fun r a ha ↦ by rw [map_smul, map_smul, ha]) (fun x s ↦ ?_) k
    let s0 : ShuffleIdx2 isPin₁ isPin₂ →₀ R := TwistCol.ent T₅ s ()
    have hs_decomp : s = ∑ t ∈ s0.support, s0 t • ⟨fun _ ↦ e₅ * shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t,
        fun _ ↦ by change e₅ * (e₅ * _) = _; rw [← mul_assoc, shufIdemR_idem]⟩ := by
      apply TwistCol.ent_ext T₅; funext _
      have hcs : e₅ * TwistCol.ent T₅ s () = TwistCol.ent T₅ s () := (show TwistCol.sub T₅ from s).2 ()
      rw [TwistCol.ent_sum, Finset.sum_apply, ← hcs]
      change e₅ * (show S.A from s0) = ∑ t ∈ s0.support, s0 t • (e₅ * shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t)
      conv_lhs => rw [← Finsupp.sum_single s0]
      rw [Finsupp.sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [← mul_smul_comm]; congr 1
        change Finsupp.single t (s0 t) = s0 t • Finsupp.single t (1 : R)
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs_decomp, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_smul, map_smul, map_smul]; congr 1
    by_cases ht5 : t.1.2.2.2.1 = P₂.v₅
    · let sp := splitShuffleK P₁ t
      let u : KHead isPin₁ isPin₂ P₂.v₅ := ⟨sp.2.1, sp.2.2, ht5⟩
      let e₅t : NK.rightModule.M := ⟨fun _ ↦ e₅ * shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t,
        fun _ ↦ by change e₅ * (e₅ * _) = _; rw [← mul_assoc, shufIdemR_idem]⟩
      have hbal_p : pK x e₅t = pK (sM₄.rmodule.smul (op sp.1) x) (mkK u) := by
        have hteq : e₅ * shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t =
            (shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁).toAlgebraHom sp.1 *
              shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1 := by
          rw [shufIdemR_mul_single, if_pos ht5]
          dsimp only [sp, splitShuffleK, u, shufInclL₀]
          change shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t =
            (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom
              (P₁.forget.toAlgebraHom (P₁.liftPath (splitPinLead isPin₁ t.1.2.1.2.2).pref
                (splitPinLead isPin₁ t.1.2.1.2.2).hpref)) * _
          rw [PinFreeSub.forget_liftPath,
            shufInclL₀_mul_single D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ _ (splitPinLead isPin₁ t.1.2.1.2.2).hpref,
            dif_pos rfl]
          apply congrArg (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)
          rcases t with ⟨⟨w, ⟨a, b, p⟩, q⟩, hp, hq⟩; apply Subtype.ext; dsimp only
          exact Prod.ext rfl (Prod.ext (congrArg (fun r ↦ (⟨a, b, r⟩ : TauCeti.Quiver.TotalPath (Fin n₁)))
            (splitPinLead isPin₁ p).heq.symm) rfl)
        induction x using DirectSum.Decomposition.inductionOn sM₄.grading with
        | zero =>
          change pK 0 e₅t = pK (sM₄.rmodule.smul (op sp.1) 0) (mkK u)
          have h0 : sM₄.rmodule.smul (op sp.1) 0 = 0 := sM₄.rmodule.smul_zero (op sp.1)
          rw [h0, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
        | add a b ha hb =>
          have hadd : sM₄.rmodule.smul (op sp.1) (a + b) =
              sM₄.rmodule.smul (op sp.1) a + sM₄.rmodule.smul (op sp.1) b :=
            sM₄.rmodule.smul_add (op sp.1) a b
          rw [hadd, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, ha, hb]
        | @homogeneous p x =>
          have hsp_m : sp.1 ∈ B₁.grading ((splitPinLead isPin₁ t.1.2.1.2.2).pref.addWeight D₁.degree) :=
            P₁.liftPath_mem _ _
          have hu_m : mkK u ∈ NK.rightModule.grading (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ u.1) := fun _ ↦ by
            change shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1 ∈ S.grading (_ - 0)
            rw [sub_zero]; exact single_mem_shuffleGrading2 (D₁ := D₁) (D₂ := D₂) u.1 1
          have hbu := (tensorPure NK sM₄).balance p (shuffleDeg2 D₁ D₂ isPin₁ isPin₂ u.1) _ x
            ⟨mkK u, hu_m⟩ ⟨sp.1, hsp_m⟩
          refine (congrArg (pK x.1) (TwistCol.ent_ext T₅ (funext fun () ↦ ?_))).trans hbu.symm
          exact hteq.trans (idemLeftBim_leftAct (shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁) e₅ _ _ _ _
            ⟨sp.1, hsp_m⟩ ⟨mkK u, hu_m⟩).symm
      rw [hbal_p]; exact hret_α_khead _ u
    · let e₅t : NK.rightModule.M := ⟨fun _ ↦ e₅ * shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t,
        fun _ ↦ by change e₅ * (e₅ * _) = _; rw [← mul_assoc, shufIdemR_idem]⟩
      have hz : e₅t = 0 :=
        TwistCol.ent_ext T₅ (funext fun _ ↦ by
          change e₅ * shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t = 0
          rw [shufIdemR_mul_single, if_neg ht5])
      change ret ((varAlpha B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M).toFun (pK x e₅t)) = pK x e₅t
      rw [hz, map_zero, map_zero, map_zero]
  -- (B) `varAlpha (ret l) = l - pA (varMu l) 1` for all `l`
  have hα_ret_single : ∀ (k : ℕ) (s : ShuffleIdx2 isPin₁ isPin₂) (m : M.M),
      s.1.1.count true ≤ k →
      (varAlpha B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M).toFun (f m (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ s)) =
        pA m (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ s) -
          pA (M.rmodule.smul (op (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ s)) m) (1 : S.A) := by
    intro k
    induction k with
    | zero =>
      intro s m hk
      have h0 : s.1.1.count true = 0 := Nat.eq_zero_of_le_zero hk
      rw [hf_single, h0, show fIdx 0 s m = 0 from rfl, map_zero]
      have hsp := splitShuffleA_eq D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ s
      dsimp only [splitShuffleA] at hsp; rw [dif_neg (by omega)] at hsp; dsimp only [genA, LinearEquiv.coe_toLinearMap] at hsp
      let a' : A.A := GradedTensorProduct.of R D₁.algebra.grading B₂.grading
        (ofPath s.1.2.1 ⊗ₜ[R] P₂.liftPath s.1.2.2.2.2 (by have : pinCount isPin₂ s.1.2.2.2.2 = s.1.1.count true := s.2.2; omega)) *
        GradedTensorProduct.of R D₁.algebra.grading B₂.grading
          (vertexIdempotent R s.1.2.1.1 ⊗ₜ[R] P₂.idem s.1.2.2.1)
      have hs_eq : shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ s = φ.toAlgebraHom a' := by
        have hidem : φ.toAlgebraHom (GradedTensorProduct.of R D₁.algebra.grading B₂.grading
            (vertexIdempotent R s.1.2.1.1 ⊗ₜ[R] P₂.idem s.1.2.2.1)) =
            Finsupp.single (shuffleNil2 isPin₁ isPin₂ s.1.2.1.1 s.1.2.2.1) (1 : R) := by
          rw [shufInclA_tmul, P₂.forget_idem]
          exact shuffleInclL2_idem_mul_inclR2_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ _ _
        rw [map_mul, hidem]; exact hsp
      have hbal : pA (M.rmodule.smul (op (φ.toAlgebraHom a')) m) (1 : S.A) = pA m (φ.toAlgebraHom a') := by
        have h := tensorPure_balance_regular φ (restrictScalars φ M) m a' (1 : S.A)
        rw [mul_one] at h; exact h
      rw [hs_eq, hbal, sub_self]
    | succ k' ih =>
      intro s m hk
      by_cases h : 0 < s.1.1.count true
      · rw [hf_single, hfIdx_eq_gV]
        have heq_s := splitShuffleA_eq D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ s
        have hlt : ∀ u : KHead isPin₁ isPin₂ P₂.v₅,
            (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s).2 = .inr u → u.1.1.1.count true ≤ k' := by
          intro u hu
          dsimp only [splitShuffleA] at hu; rw [dif_pos h] at hu; cases hu
          have hw := congrArg (List.count true) (splitFirstTrue_spec s.1.1 h)
          rw [List.count_append, List.count_replicate, if_neg (by decide), zero_add,
            List.count_cons_self] at hw
          change (splitFirstTrue s.1.1 h).2.count true ≤ k'; omega
        cases hsp : (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s).2 with
        | inl p =>
          dsimp only [splitShuffleA] at hsp; rw [dif_pos h] at hsp; cases hsp
        | inr u =>
          letI := M.rmodule
          let a := (splitShuffleA D₁ B₂ D₂ isPin₁ isPin₂ P₂ s).1
          let m' := op (φ.toAlgebraHom a) • m
          let sgn : ℤ := ((u.1.1.2.1.2.2.addWeight D₁.degree).negOnePow : ℤ)
          rw [hsp] at heq_s
          dsimp only [genA] at heq_s
          dsimp only [gV, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
          have hrec_ih :
              (varAlpha B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M).toFun
                (fIdx (u.1.1.1.count true) u.1 (M.rmodule.smul (op η) m')) =
              pA (M.rmodule.smul (op η) m') (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1) -
                pA (M.rmodule.smul (op (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1))
                  (M.rmodule.smul (op η) m')) (1 : S.A) :=
            (congrArg _ (hf_single (M.rmodule.smul (op η) m') u.1).symm).trans
              (ih u.1 (M.rmodule.smul (op η) m') (hlt u hsp))
          rw [map_zsmul, map_add, map_neg, hα_pure, koszulParity_comp_self]
          have hrec_rew :
              (varAlpha B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M).toFun
                (fIdx (u.1.1.1.count true) u.1
                  (M.rmodule.smul (op η) (M.rmodule.smul (op (φ.toAlgebraHom a)) m))) =
              pA (op η • m') (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1) -
                pA (op (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1) • (op η • m')) (1 : S.A) :=
            hrec_ih
          rw [hrec_rew]
          have h1 : M.rmodule.smul (op η) (cut4 m').1 = op η • m' := by
            change op η • (op e₄ • m') = _; rw [← mul_smul, ← op_mul, shufE4_mul_eta]
          have h2 : pA (cut4 m').1 (η * TwistCol.ent T₅ (mkK u) ()) =
              pA m' (η * TwistCol.ent T₅ (mkK u) ()) := by
            have he4_eq : e₄ = (shufInclR₀ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂).toAlgebraHom (P₂.idem P₂.v₄) := by
              change _ = (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (P₂.forget.toAlgebraHom (P₂.idem P₂.v₄))
              rw [P₂.forget_idem]; rfl
            have hstep : pA (M.rmodule.smul (op ((shufInclR₀ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂).toAlgebraHom (P₂.idem P₂.v₄))) m')
                (η * TwistCol.ent T₅ (mkK u) ()) =
                pA m' ((shufInclR₀ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂).toAlgebraHom (P₂.idem P₂.v₄) *
                  (η * TwistCol.ent T₅ (mkK u) ())) :=
              varA_balance_inclR₀ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M (P₂.idem P₂.v₄) m' _
            rw [← he4_eq, ← mul_assoc, shufE4_mul_eta] at hstep
            exact hstep
          change sgn • (-(pA (M.rmodule.smul (op η) (cut4 m').1) (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1) -
              pA (cut4 m').1 (η * TwistCol.ent T₅ (mkK u) ())) +
            (pA (op η • m') (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1) -
              pA (op (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1) • (op η • m')) (1 : S.A))) = _
          rw [h1, h2]
          change sgn • (-(pA (op η • m') (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1) -
              pA m' (η * shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1)) +
            (pA (op η • m') (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1) -
              pA (op (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1) • (op η • m')) (1 : S.A))) = _
          have hηu_act : pA (op (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1) • (op η • m')) (1 : S.A) =
              sgn • pA (op (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ (KHead.consEta P₂.η P₂.η_pin u)) • m') (1 : S.A) := by
            rw [← mul_smul (op (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1)) (op η) m', ← op_mul,
              shufEta_mul_khead D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ u,
              MulOpposite.op_smul, smul_assoc, map_zsmul, LinearMap.smul_apply]
          have hηu_mul : pA m' (η * shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1) =
              sgn • pA m' (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ (KHead.consEta P₂.η P₂.η_pin u)) := by
            rw [shufEta_mul_khead D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ u, map_zsmul]
          rw [hηu_mul, hηu_act]
          have hsimp : -(pA (op η • m') (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1) -
                sgn • pA m' (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ (KHead.consEta P₂.η P₂.η_pin u))) +
              (pA (op η • m') (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ u.1) -
                sgn • pA (op (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ (KHead.consEta P₂.η P₂.η_pin u)) • m') (1 : S.A)) =
              sgn • (pA m' (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ (KHead.consEta P₂.η P₂.η_pin u)) -
                pA (op (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ (KHead.consEta P₂.η P₂.η_pin u)) • m') (1 : S.A)) := by
            rw [smul_sub]; abel
          rw [hsimp, smul_smul, sgn_sq_s, one_zsmul]
          have hbal_m : pA m' (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ (KHead.consEta P₂.η P₂.η_pin u)) =
              pA m (shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ s) := by
            rw [heq_s]; exact tensorPure_balance_regular φ (restrictScalars φ M) m a _
          rw [hbal_m, ← mul_smul, ← op_mul, ← heq_s]; rfl
      · exact ih s m (by omega)
  have hα_ret : ∀ l : (varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).M,
      (varAlpha B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ M).toFun (ret l) =
        l - pA ((varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).toFun l) (1 : S.A) := by
    intro l
    refine bimTensor_induction NA (restrictScalars φ M)
      (P := fun l ↦ (varAlpha _ _ _ _ _ _ _ _ P₁ P₂ M).toFun (ret l) = l - pA ((varMu _ _ _ _ _ _ _ P₂ M).toFun l) (1 : S.A))
      (by simp [map_zero])
      (fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, ha, hb]; abel)
      (fun r a ha ↦ by simp only [map_smul, LinearMap.smul_apply, ha, smul_sub]) (fun m s ↦ ?_) l
    rw [hret_pure, varMu_pure]
    let s' : ShuffleIdx2 isPin₁ isPin₂ →₀ R := s
    have hs_eq : s = ∑ t ∈ s'.support, s' t • shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t := by
      conv_lhs => change s'; rw [← Finsupp.sum_single s']
      exact Finset.sum_congr rfl fun t _ ↦ by
        change Finsupp.single t (s' t) = s' t • Finsupp.single t (1 : R)
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs_eq, map_sum, map_sum, map_sum, Finset.op_sum]
    letI := M.rmodule
    let m' : M.M := m
    change _ = _ - pA ((∑ t ∈ s'.support, op (s' t • shufSingle D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ t)) • m') (1 : S.A)
    rw [Finset.sum_smul, map_sum, LinearMap.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_smul, map_smul, map_smul, MulOpposite.op_smul, smul_assoc, map_smul, LinearMap.smul_apply,
      ← smul_sub]
    exact congrArg (s' t • ·) (hα_ret_single (t.1.1.count true) t m le_rfl)
  refine ⟨fun x y hxy ↦ by rw [← hret_α x, ← hret_α y, hxy], ?_, ?_⟩
  · intro n m hm
    have h1m : (1 : S.A) ∈ NA.rightModule.grading 0 := SetLike.one_mem_graded S.grading
    have hmem : pA m (1 : S.A) ∈ (varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).grading n := by
      have := (tensorPure NA (restrictScalars φ M)).map_grading n 0 ⟨m, hm⟩ ⟨_, h1m⟩
      rwa [add_zero] at this
    have hmu : (varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ M).toFun (pA m (1 : S.A)) = m := by
      rw [varMu_pure, op_one]; exact M.rmodule.one_smul m
    exact ⟨pA m (1 : S.A), hmem, hmu⟩
  · intro n l hl hml
    exact ⟨ret l, hret_gr n l hl, by rw [hα_ret l, hml, map_zero, LinearMap.zero_apply, sub_zero]⟩

end VariationSES

/-! ## Section 3: Functorial distinguished triangles and five lemma -/

section ShortExactFunc

variable {R : Type} [CommRing R]

/-- Functoriality of `coneModule` for a commutative square `f ≫ v = u ≫ f'`. -/
def coneMapDGM {A : DifferentialGradedAlgebra.{0, 0} R}
    {K L K' L' : DifferentialGradedModule.{0, 0, 0} A}
    {f : K ⟶ L} {f' : K' ⟶ L'} (u : K ⟶ K') (v : L ⟶ L') (hfv : f ≫ v = u ≫ f') :
    coneModule f ⟶ coneModule f' where
  toFun :=
    (cone f').coordinates.symm.toLinearMap.comp
      ((v.toFun.prodMap u.toFun).comp (cone f).coordinates.toLinearMap)
  map_smul := fun x a ↦ by
    apply (cone f').coordinates.injective
    change (cone f').coordinates ((cone f').coordinates.symm
        (v.toFun ((cone f).coordinates (op a • x)).1, u.toFun ((cone f).coordinates (op a • x)).2)) =
      (cone f').coordinates (op a • (cone f').coordinates.symm
        (v.toFun ((cone f).coordinates x).1, u.toFun ((cone f).coordinates x).2))
    rw [(cone f').coordinates.apply_symm_apply]
    change (v.toFun (L.rmodule.smul (op a) ((cone f).coordinates x).1),
        u.toFun (K.rmodule.smul (op a) ((cone f).coordinates x).2)) =
      (L'.rmodule.smul (op a) ((cone f').coordinates ((cone f').coordinates.symm
          (v.toFun ((cone f).coordinates x).1, u.toFun ((cone f).coordinates x).2))).1,
       K'.rmodule.smul (op a) ((cone f').coordinates ((cone f').coordinates.symm
          (v.toFun ((cone f).coordinates x).1, u.toFun ((cone f).coordinates x).2))).2)
    rw [(cone f').coordinates.apply_symm_apply]
    exact Prod.ext (v.map_smul _ a) (u.map_smul _ a)
  map_grading := fun n x hx ↦ by
    rw [(cone f').grading_iff]
    change v.toFun ((cone f).coordinates x).1 ∈ L'.grading n ∧
      u.toFun ((cone f).coordinates x).2 ∈ K'.grading (n + 1)
    exact ⟨v.map_grading n _ (((cone f).grading_iff n x).mp hx).1,
      u.map_grading (n + 1) _ (((cone f).grading_iff n x).mp hx).2⟩
  map_d := LinearMap.ext fun x ↦ by
    apply (cone f').coordinates.injective
    change (v.toFun ((cone f).coordinates ((coneModule f).d x)).1,
        u.toFun ((cone f).coordinates ((coneModule f).d x)).2) =
      (cone f').coordinates ((coneModule f').d ((cone f').coordinates.symm
        (v.toFun ((cone f).coordinates x).1, u.toFun ((cone f).coordinates x).2)))
    rw [(cone f).differential, (cone f').differential, (cone f').coordinates.apply_symm_apply]
    apply Prod.ext
    · change v.toFun (L.d ((cone f).coordinates x).1 + f.toFun ((cone f).coordinates x).2) =
        L'.d (v.toFun ((cone f).coordinates x).1) + f'.toFun (u.toFun ((cone f).coordinates x).2)
      rw [map_add, show v.toFun (L.d ((cone f).coordinates x).1) = L'.d (v.toFun ((cone f).coordinates x).1) from
          LinearMap.congr_fun v.map_d _,
        show v.toFun (f.toFun ((cone f).coordinates x).2) = f'.toFun (u.toFun ((cone f).coordinates x).2) from
          LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun hfv) _]
    · change u.toFun (-K.d ((cone f).coordinates x).2) = -K'.d (u.toFun ((cone f).coordinates x).2)
      rw [map_neg, show u.toFun (K.d ((cone f).coordinates x).2) = K'.d (u.toFun ((cone f).coordinates x).2) from
        LinearMap.congr_fun u.map_d _]

/-- Canonical connecting morphism `Q M ⟶ (Q K)⟦1⟧` of a short exact sequence `0 → K → L → M → 0`. -/
def shortExactDelta {A : DifferentialGradedAlgebra.{0, 0} R}
    {K L M : DifferentialGradedModule.{0, 0, 0} A}
    (f : K ⟶ L) (g : L ⟶ M) (hfg : f ≫ g = 0)
    (hf_inj : Function.Injective f.toFun)
    (hg_surj : ∀ (n : ℤ) (m : M.M), m ∈ M.grading n → ∃ l ∈ L.grading n, g.toFun l = m)
    (hexact : ∀ (n : ℤ) (l : L.M), l ∈ L.grading n → g.toFun l = 0 →
      ∃ k ∈ K.grading n, f.toFun k = l) :
    (toD' A).obj M ⟶ ((toD' A).obj K)⟦(1 : ℤ)⟧ :=
  let q := coneQuotientHom f g hfg
  let hqi : IsIso ((toD' A).map q) :=
    (isIso_q_map_toHomotopyCategory_map_iff A q).2
      (quasiIso_of_isQuasiIsomorphism q (isQuasiIsomorphism_coneQuotientHom f g hfg hf_inj hg_surj hexact))
  (@asIso _ _ _ _ ((toD' A).map q) hqi).inv ≫
    (((quasiIsomorphisms' A).Q).mapTriangle.obj (mappingConeTriangle f)).mor₃

/-- The short exact triangle with connecting morphism `shortExactDelta` is distinguished. -/
theorem shortExactDelta_mem_distTriang {A : DifferentialGradedAlgebra.{0, 0} R}
    {K L M : DifferentialGradedModule.{0, 0, 0} A}
    (f : K ⟶ L) (g : L ⟶ M) (hfg : f ≫ g = 0)
    (hf_inj : Function.Injective f.toFun)
    (hg_surj : ∀ (n : ℤ) (m : M.M), m ∈ M.grading n → ∃ l ∈ L.grading n, g.toFun l = m)
    (hexact : ∀ (n : ℤ) (l : L.M), l ∈ L.grading n → g.toFun l = 0 →
      ∃ k ∈ K.grading n, f.toFun k = l) :
    Triangle.mk ((toD' A).map f) ((toD' A).map g)
        (shortExactDelta f g hfg hf_inj hg_surj hexact) ∈ distTriang (derivedCategory' A) := by
  let q := coneQuotientHom f g hfg
  have hqi : IsIso ((toD' A).map q) :=
    (isIso_q_map_toHomotopyCategory_map_iff A q).2
      (quasiIso_of_isQuasiIsomorphism q (isQuasiIsomorphism_coneQuotientHom f g hfg hf_inj hg_surj hexact))
  let e3 : (toD' A).obj (coneModule f) ≅ (toD' A).obj M := @asIso _ _ _ _ ((toD' A).map q) hqi
  obtain ⟨L', M', f', g', hfg', _, _, e_cone, _, _⟩ :=
    exists_associatedTriangle_iso_mappingConeTriangle f
  have hT_distD : ((quasiIsomorphisms' A).Q).mapTriangle.obj (mappingConeTriangle f) ∈
      distTriang (derivedCategory' A) :=
    ((quasiIsomorphisms' A).Q).map_distinguished _
      (isomorphic_distinguished _ (associatedTriangle_mem_distTriang A f' g' hfg') _ e_cone.symm)
  refine isomorphic_distinguished _ hT_distD _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e3.symm ?_ ?_ ?_)
  · simp [mappingConeTriangle, toD']
  · simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom]
    have hcomp : (toD' A).map (coneInclusion f) ≫ e3.hom = (toD' A).map g := by
      change (toD' A).map (coneInclusion f) ≫ (toD' A).map q = _
      rw [← Functor.map_comp, coneQuotientHom_comp_inclusion]
    change (toD' A).map g ≫ e3.inv = (toD' A).map (coneInclusion f)
    rw [← hcomp, Category.assoc, e3.hom_inv_id, Category.comp_id]
  · change shortExactDelta f g hfg hf_inj hg_surj hexact ≫
        (CategoryTheory.shiftFunctor (derivedCategory' A) 1).map (𝟙 _) = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]; rfl

/-- Naturality of `shortExactDelta` with respect to a strict morphism of short exact sequences. -/
theorem shortExactDelta_natural {A : DifferentialGradedAlgebra.{0, 0} R}
    {K L M K' L' M' : DifferentialGradedModule.{0, 0, 0} A}
    {f : K ⟶ L} {g : L ⟶ M} (hfg : f ≫ g = 0)
    (hf_inj : Function.Injective f.toFun)
    (hg_surj : ∀ (n : ℤ) (m : M.M), m ∈ M.grading n → ∃ l ∈ L.grading n, g.toFun l = m)
    (hexact : ∀ (n : ℤ) (l : L.M), l ∈ L.grading n → g.toFun l = 0 →
      ∃ k ∈ K.grading n, f.toFun k = l)
    {f' : K' ⟶ L'} {g' : L' ⟶ M'} (hfg' : f' ≫ g' = 0)
    (hf'_inj : Function.Injective f'.toFun)
    (hg'_surj : ∀ (n : ℤ) (m : M'.M), m ∈ M'.grading n → ∃ l ∈ L'.grading n, g'.toFun l = m)
    (hexact' : ∀ (n : ℤ) (l : L'.M), l ∈ L'.grading n → g'.toFun l = 0 →
      ∃ k ∈ K'.grading n, f'.toFun k = l)
    (u : K ⟶ K') (v : L ⟶ L') (w : M ⟶ M')
    (hfv : f ≫ v = u ≫ f') (hgw : g ≫ w = v ≫ g') :
    (toD' A).map w ≫ shortExactDelta f' g' hfg' hf'_inj hg'_surj hexact' =
      shortExactDelta f g hfg hf_inj hg_surj hexact ≫
        (CategoryTheory.shiftFunctor (derivedCategory' A) 1).map ((toD' A).map u) := by
  let q := coneQuotientHom f g hfg
  let q' := coneQuotientHom f' g' hfg'
  have hqi : IsIso ((toD' A).map q) :=
    (isIso_q_map_toHomotopyCategory_map_iff A q).2
      (quasiIso_of_isQuasiIsomorphism q (isQuasiIsomorphism_coneQuotientHom f g hfg hf_inj hg_surj hexact))
  have hqi' : IsIso ((toD' A).map q') :=
    (isIso_q_map_toHomotopyCategory_map_iff A q').2
      (quasiIso_of_isQuasiIsomorphism q' (isQuasiIsomorphism_coneQuotientHom f' g' hfg' hf'_inj hg'_surj hexact'))
  let c := coneMapDGM u v hfv
  have hcq : c ≫ q' = q ≫ w := by
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
    change g'.toFun ((cone f').coordinates ((cone f').coordinates.symm
      (v.toFun ((cone f).coordinates x).1, u.toFun ((cone f).coordinates x).2))).1 =
      w.toFun (g.toFun ((cone f).coordinates x).1)
    rw [(cone f').coordinates.apply_symm_apply]
    exact (LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun hgw) _).symm
  have hcp : c ≫ coneProjection f' = coneProjection f ≫ shiftMap u 1 := by
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
    change ((cone f').coordinates ((cone f').coordinates.symm
      (v.toFun ((cone f).coordinates x).1, u.toFun ((cone f).coordinates x).2))).2 =
      u.toFun ((cone f).coordinates x).2
    rw [(cone f').coordinates.apply_symm_apply]
  have hQcq : (toD' A).map q ≫ (toD' A).map w = (toD' A).map c ≫ (toD' A).map q' := by
    rw [← Functor.map_comp, ← Functor.map_comp, hcq]
  have hQcp : (toD' A).map c ≫ (toD' A).map (-coneProjection f') =
      (toD' A).map (-coneProjection f) ≫ (toD' A).map (shiftMap u 1) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1; simp [hcp]
  let e3 : (toD' A).obj (coneModule f) ≅ (toD' A).obj M := @asIso _ _ _ _ ((toD' A).map q) hqi
  let e3' : (toD' A).obj (coneModule f') ≅ (toD' A).obj M' := @asIso _ _ _ _ ((toD' A).map q') hqi'
  have hmor3 : ∀ {X Y : DifferentialGradedModule.{0, 0, 0} A} (h : X ⟶ Y),
      (((quasiIsomorphisms' A).Q).mapTriangle.obj (mappingConeTriangle h)).mor₃ =
        (toD' A).map (-coneProjection h) ≫
          ((quasiIsomorphisms' A).Q).map (eqToHom (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A) ℤ X 1).symm) ≫
          (((quasiIsomorphisms' A).Q).commShiftIso (1 : ℤ)).hom.app ((toHomotopyCategory A).obj X) := by
    intro X Y h; simp [mappingConeTriangle, toD', Category.assoc]
  dsimp only [shortExactDelta]
  rw [← cancel_epi e3.hom]
  rw [← Category.assoc e3.hom ((toD' A).map w)]
  have hL : e3.hom ≫ (toD' A).map w = (toD' A).map c ≫ e3'.hom := hQcq
  rw [hL, Category.assoc ((toD' A).map c)]
  have h1 : e3'.hom ≫ ((@asIso _ _ _ _ ((toD' A).map q') hqi').inv ≫
      (((quasiIsomorphisms' A).Q).mapTriangle.obj (mappingConeTriangle f')).mor₃) =
      (((quasiIsomorphisms' A).Q).mapTriangle.obj (mappingConeTriangle f')).mor₃ :=
    e3'.hom_inv_id_assoc _
  have h2 : e3.hom ≫ (((@asIso _ _ _ _ ((toD' A).map q) hqi).inv ≫
      (((quasiIsomorphisms' A).Q).mapTriangle.obj (mappingConeTriangle f)).mor₃) ≫
      (CategoryTheory.shiftFunctor (derivedCategory' A) 1).map ((toD' A).map u)) =
      (((quasiIsomorphisms' A).Q).mapTriangle.obj (mappingConeTriangle f)).mor₃ ≫
      (CategoryTheory.shiftFunctor (derivedCategory' A) 1).map ((toD' A).map u) := by
    rw [Category.assoc ((@asIso _ _ _ _ ((toD' A).map q) hqi).inv), e3.hom_inv_id_assoc]
  rw [h1, h2, hmor3 f', hmor3 f, ← Category.assoc ((toD' A).map c), hQcp,
    Category.assoc, Category.assoc]
  congr 1
  rw [Category.assoc]
  have hnat_comm := (((quasiIsomorphisms' A).Q).commShiftIso (1 : ℤ)).hom.naturality ((toHomotopyCategory A).map u)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat_comm
  have hnat_eq : (toHomotopyCategory A).map (shiftMap u 1) ≫
      eqToHom (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A) ℤ K' 1).symm =
      eqToHom (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A) ℤ K 1).symm ≫
        (CategoryTheory.shiftFunctor (HomotopyCategory A) 1).map ((toHomotopyCategory A).map u) := by
    rw [← toHomotopyCategory_commShiftIso_hom_app_eq_eqToHom A K' 1,
      ← toHomotopyCategory_commShiftIso_hom_app_eq_eqToHom A K 1]
    exact ((toHomotopyCategory A).commShiftIso 1).hom.naturality u
  calc (toD' A).map (shiftMap u 1) ≫ ((quasiIsomorphisms' A).Q).map
          (eqToHom (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A) ℤ K' 1).symm) ≫
          (((quasiIsomorphisms' A).Q).commShiftIso (1 : ℤ)).hom.app ((toHomotopyCategory A).obj K')
      = ((quasiIsomorphisms' A).Q).map
          ((toHomotopyCategory A).map (shiftMap u 1) ≫
            eqToHom (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A) ℤ K' 1).symm) ≫
          (((quasiIsomorphisms' A).Q).commShiftIso (1 : ℤ)).hom.app ((toHomotopyCategory A).obj K') := by
          rw [← Category.assoc]
          exact congrArg (· ≫ _) (((quasiIsomorphisms' A).Q).map_comp _ _).symm
    _ = ((quasiIsomorphisms' A).Q).map
          (eqToHom (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A) ℤ K 1).symm) ≫
          ((quasiIsomorphisms' A).Q).map
            ((CategoryTheory.shiftFunctor (HomotopyCategory A) 1).map ((toHomotopyCategory A).map u)) ≫
          (((quasiIsomorphisms' A).Q).commShiftIso (1 : ℤ)).hom.app ((toHomotopyCategory A).obj K') := by
          rw [hnat_eq, Functor.map_comp, Category.assoc]
    _ = ((quasiIsomorphisms' A).Q).map
          (eqToHom (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A) ℤ K 1).symm) ≫
          (((quasiIsomorphisms' A).Q).commShiftIso (1 : ℤ)).hom.app ((toHomotopyCategory A).obj K) ≫
          (CategoryTheory.shiftFunctor (derivedCategory' A) 1).map ((toD' A).map u) := by
          rw [hnat_comm]; rfl

/-- Five lemma for additive group homomorphisms between two exact 5-term sequences. -/
theorem five_lemma_add
    {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄] [AddCommGroup A₅]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄] [AddCommGroup B₅]
    (a₁ : A₁ →+ A₂) (a₂ : A₂ →+ A₃) (a₃ : A₃ →+ A₄) (a₄ : A₄ →+ A₅)
    (b₁ : B₁ →+ B₂) (b₂ : B₂ →+ B₃) (b₃ : B₃ →+ B₄) (b₄ : B₄ →+ B₅)
    (f₁ : A₁ →+ B₁) (f₂ : A₂ →+ B₂) (f₃ : A₃ →+ B₃) (f₄ : A₄ →+ B₄) (f₅ : A₅ →+ B₅)
    (ha₂₁ : ∀ x, a₂ (a₁ x) = 0)
    (ha₃ : ∀ x, a₃ x = 0 → ∃ y, a₂ y = x)
    (ha₄ : ∀ x, a₄ x = 0 → ∃ y, a₃ y = x)
    (hb₂ : ∀ x, b₂ x = 0 → ∃ y, b₁ y = x)
    (hb₃ : ∀ x, b₃ x = 0 → ∃ y, b₂ y = x)
    (hb₄₃ : ∀ x, b₄ (b₃ x) = 0)
    (hc₁ : ∀ x, f₂ (a₁ x) = b₁ (f₁ x))
    (hc₂ : ∀ x, f₃ (a₂ x) = b₂ (f₂ x))
    (hc₃ : ∀ x, f₄ (a₃ x) = b₃ (f₃ x))
    (hc₄ : ∀ x, f₅ (a₄ x) = b₄ (f₄ x))
    (hf₁ : Function.Surjective f₁)
    (hf₂ : Function.Bijective f₂)
    (hf₄ : Function.Bijective f₄)
    (hf₅ : Function.Injective f₅) :
    Function.Bijective f₃ := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x₃ hx₃
    have hx₄ : a₃ x₃ = 0 := hf₄.1 (by rw [hc₃, hx₃, map_zero, map_zero])
    obtain ⟨x₂, rfl⟩ := ha₃ x₃ hx₄
    have hfx₂ : b₂ (f₂ x₂) = 0 := by rw [← hc₂, hx₃]
    obtain ⟨y₁, hy₁⟩ := hb₂ (f₂ x₂) hfx₂
    obtain ⟨x₁, rfl⟩ := hf₁ y₁
    have hx₂ : a₁ x₁ = x₂ := hf₂.1 (by rw [hc₁, hy₁])
    rw [← hx₂]; exact ha₂₁ x₁
  · intro y₃
    obtain ⟨x₄, hx₄⟩ := hf₄.2 (b₃ y₃)
    have hx₅ : a₄ x₄ = 0 := hf₅ (by rw [hc₄, hx₄, hb₄₃, map_zero])
    obtain ⟨x₃, hx₃⟩ := ha₄ x₄ hx₅
    have hdiff : b₃ (y₃ - f₃ x₃) = 0 := by rw [map_sub, ← hc₃, hx₃, hx₄, sub_self]
    obtain ⟨y₂, hy₂⟩ := hb₃ _ hdiff
    obtain ⟨x₂, hx₂⟩ := hf₂.2 y₂
    refine ⟨x₃ + a₂ x₂, ?_⟩
    rw [map_add, hc₂, hx₂, hy₂, add_sub_cancel]

end ShortExactFunc

end IntegralARC.PuncturedSquare
