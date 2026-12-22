/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.EvalDualKProj
public import IntegralARC.Crossing.DiagDualLift
public import IntegralARC.Kernel.FreeTwistedExtProj
public import IntegralARC.Kernel.FreeTwistedExtCompact
public import IntegralARC.Kernel.ProjectiveComposition
public import IntegralARC.Kernel.ProjectiveRestriction
public import IntegralARC.Kernel.TensorQuasiIso
public import IntegralARC.Kernel.OrderedWeights
public import IntegralARC.Kernel.DrinfeldQuotientLoc
public import IntegralARC.Kernel.CounitCriterion
public import IntegralARC.Lift.StabilizedLift
public import IntegralARC.ProjectiveLine.Successor
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedEquivalenceBimodule
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomBimodule
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomShiftFunctor
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorShift
public import StacksFrontier.Algebra.DifferentialGraded.Module.CompactFiniteCellFiltration.CompactObjects

/-! # Quasi-isomorphism of `evalDual` from Morita equivalence and `P1DiagDualLift`

Over an arbitrary commutative ring `R : Type`, this file proves:

1. `extHom_quasiIso_of_compact_kProj`: for compact K-projective modules `X₁` (over `oppAlgebra B`)
   and `X₂` (over `B`), the exterior-product Hom map `extHom B X₁ X₂` is a quasi-isomorphism.
2. `kProj_dgExt`, `dgExtMap_quasiIso`, `kProj_ground_p1LocU`, `kProj_ground_twistEnd`,
   `kProj_ground_homDGM_of_compact`: homotopical projectivity of exterior products, the localized
   projective line algebra `p1LocU R true`, twisted endomorphism DG algebras, and Hom complexes out
   of compact K-projective modules.
3. `alpha_quasiIso_of_morita` and `beta_quasiIso_of_morita` (via `morita_opp_of_morita`):
   when `data : TwistCol.Data U α` is strictly weighted and weakly generates `D(U)`, both
   `alpha0 data ≫ homDGMPrecomp q₂` and `beta0 data ≫ homDGMPrecomp q₁` are quasi-isomorphisms.
4. `singleEvalToHom_quasiIso_of_morita`: combines the 4-term square to show
   `singleEvalToHom data ≫ homDGMPostcomp ι` is a quasi-isomorphism.
5. `p1DiagLiftMap`, `p1EvalDualQI_of_kappaQI`, and `exists_p1DiagDualLift_of_morita`:
   for any `L : P1DiagLift R` whose induced map `p1DiagLiftMap R L` is a quasi-isomorphism and
   assuming `IsIso (adjD (p1SuccBim R true)).counit`, concludes `P1EvalDualQI R L` and hence
   `Nonempty (P1DiagDualLift R)`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite
open IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.Env
open IntegralARC.ProjectiveLine TauCeti
open scoped TensorProduct DirectSum GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

local instance (priority := high) edqiAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) edqiModModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

local instance (priority := high) edqiModRModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module A.Aᵐᵒᵖ M.M := M.rmodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

/-! ## Section 4: `rowModToHomDualIso`, `twistEndToHomIso`, and `alpha_quasiIso_of_morita` -/

section AlphaMorita

variable {R : Type} [CommRing R]

/-- Strict right DG `TwistEnd.dga data`-module isomorphism
`rowMod data ≅ homDualModule (TwistEnd.bimodule data (idHom _))`. -/
def rowModToHomDualIso {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α) :
    rowMod data ≅ homDualModule (TwistEnd.bimodule data (DifferentialGradedAlgebra.idHom (TwistEnd.dga data))) :=
  let B := TwistEnd.dga data
  let ME := TwistEnd.bimodule data (DifferentialGradedAlgebra.idHom B)
  let H := homDualPresentation ME
  let toHM (n : ℤ) (y : (rowMod data).grading n) : HomogeneousMap U (TwistCol.module data) (regularModule U) n :=
    ⟨{ toFun := fun x ↦ ∑ a : α, rowEnt data y.1 a * TwistCol.ent data x a
       map_add' := fun _ _ ↦ by simp only [TwistCol.ent_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
       map_smul' := fun c _ ↦ by
         rw [RingHom.id_apply, Finset.smul_sum]
         exact Finset.sum_congr rfl fun a _ ↦ mul_smul_comm c _ _ },
     fun p x hx ↦ Submodule.sum_mem _ fun a _ ↦ by
       have hm := SetLike.mul_mem_graded (y.2 a) (hx a)
       rwa [show n + data.deg a + (p - data.deg a) = p + n by ring] at hm,
     fun u x ↦ by
       change ∑ a, rowEnt data y.1 a * (TwistCol.ent data x a * u) = (∑ a, rowEnt data y.1 a * TwistCol.ent data x a) * u
       rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ (mul_assoc _ _ _).symm⟩
  let toHMEquiv (n : ℤ) : (rowMod data).grading n ≃ₗ[R] HomogeneousMap U (TwistCol.module data) (regularModule U) n :=
    LinearEquiv.ofLinear
      { toFun := toHM n
        map_add' := fun f₁ f₂ ↦ Subtype.ext (LinearMap.ext fun x ↦ by
          change ∑ a, (rowEnt data f₁.1 a + rowEnt data f₂.1 a) * TwistCol.ent data x a =
            (∑ a, rowEnt data f₁.1 a * TwistCol.ent data x a) + ∑ a, rowEnt data f₂.1 a * TwistCol.ent data x a
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ ↦ add_mul _ _ _)
        map_smul' := fun c f ↦ Subtype.ext (LinearMap.ext fun x ↦ by
          change ∑ a, (c • rowEnt data f.1 a) * TwistCol.ent data x a = c • ∑ a, rowEnt data f.1 a * TwistCol.ent data x a
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ ↦ smul_mul_assoc c _ _) }
      { toFun := fun g ↦ ⟨⟨fun a ↦ g.val (TwistCol.gen data a), fun a ↦ by
            have := g.property.2 (data.f a) (TwistCol.gen data a)
            change g.val (op (data.f a) • TwistCol.gen data a) = g.val (TwistCol.gen data a) * data.f a at this
            have hf : op (data.f a) • TwistCol.gen data a = TwistCol.gen data a := (TwistCol.basis data).gen_f a
            rw [← this, hf]⟩, fun a ↦ by
          have := g.property.1 (data.deg a) (TwistCol.gen data a) ((TwistCol.basis data).gen_mem a)
          rwa [add_comm] at this⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (LinearMap.ext fun g ↦ Subtype.ext (LinearMap.ext fun x ↦ by
        change ∑ a, g.val (TwistCol.gen data a) * TwistCol.ent data x a = g.val x
        conv_rhs => rw [← (TwistCol.basis data).expand x, map_sum]
        exact Finset.sum_congr rfl fun a _ ↦ (g.property.2 (TwistCol.ent data x a) (TwistCol.gen data a)).symm))
      (LinearMap.ext fun y ↦ Subtype.ext (Subtype.ext (funext fun a ↦ by
        change ∑ i, rowEnt data y.1 i * TwistCol.ent data (TwistCol.gen data a) i = rowEnt data y.1 a
        rw [Finset.sum_eq_single a (fun i _ hi ↦ by rw [TwistCol.ent_gen, Pi.single_eq_of_ne hi, mul_zero]) (by simp),
          TwistCol.ent_gen, Pi.single_eq_same, rowEnt_f])))
  let fwd : (rowMod data).M →ₗ[R] H.module.M :=
    (DirectSum.toModule R ℤ H.module.M fun n ↦
      (H.module.grading n).subtype.comp ((H.homogeneousEquiv n).symm.toLinearMap.comp (toHMEquiv n).toLinearMap)).comp
      (DirectSum.decomposeLinearEquiv (rowMod data).grading).toLinearMap
  let bwd : H.module.M →ₗ[R] (rowMod data).M :=
    (DirectSum.toModule R ℤ (rowMod data).M fun n ↦
      ((rowMod data).grading n).subtype.comp ((toHMEquiv n).symm.toLinearMap.comp (H.homogeneousEquiv n).toLinearMap)).comp
      (DirectSum.decomposeLinearEquiv H.module.grading).toLinearMap
  have hfwd_of : ∀ {n : ℤ} {y : (rowMod data).M} (hy : y ∈ (rowMod data).grading n),
      fwd y = ((H.homogeneousEquiv n).symm (toHM n ⟨y, hy⟩)).1 := fun {n y} hy ↦ by
    dsimp only [fwd]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_of_mem _ hy, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]; rfl
  Hom.isoOfBijective
    { toFun := fwd
      map_smul := fun y Q ↦ by
        induction y using DirectSum.Decomposition.inductionOn (rowMod data).grading with
        | zero => simp | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
        | @homogeneous n y =>
        induction Q using DirectSum.Decomposition.inductionOn B.grading with
        | zero => simp | add _ _ h₁ h₂ => simp [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
        | @homogeneous m Q =>
          have h1 : fwd (op Q.1 • y.1) ∈ H.module.grading (n + m) := by
            rw [hfwd_of ((rowMod data).smul_mem n m y.1 Q.1 y.2 Q.2)]; exact ((H.homogeneousEquiv _).symm _).2
          have h2 : op Q.1 • fwd y.1 ∈ H.module.grading (n + m) :=
            H.module.smul_mem n m (fwd y.1) Q.1 (by rw [hfwd_of y.2]; exact ((H.homogeneousEquiv n).symm _).2) Q.2
          have hinj := (H.homogeneousEquiv (n + m)).injective (a₁ := ⟨fwd (op Q.1 • y.1), h1⟩) (a₂ := ⟨op Q.1 • fwd y.1, h2⟩)
          refine congrArg Subtype.val (hinj (Subtype.ext (LinearMap.ext fun x ↦ ?_)))
          induction x using DirectSum.Decomposition.inductionOn (TwistCol.module data).grading with
          | zero => simp | add _ _ ha hb => simp [map_add, ha, hb]
          | @homogeneous p x =>
            have hL : H.homogeneousEquiv (n + m) ⟨fwd (op Q.1 • y.1), h1⟩ = toHM (n + m) ⟨op Q.1 • y.1, (rowMod data).smul_mem n m y.1 Q.1 y.2 Q.2⟩ := by
              rw [show (⟨fwd (op Q.1 • y.1), h1⟩ : H.module.grading (n + m)) = (H.homogeneousEquiv (n + m)).symm _ from Subtype.ext (hfwd_of _)]
              exact (H.homogeneousEquiv (n + m)).apply_symm_apply _
            let f := (H.homogeneousEquiv n).symm (toHM n y)
            have hR := H.map_smul n m p f Q x
            have h2' : (⟨op Q.1 • fwd y.1, h2⟩ : H.module.grading (n + m)) = ⟨op Q.1 • f.1, H.module.smul_mem n m f.1 Q.1 f.2 Q.2⟩ :=
              Subtype.ext (congrArg (op Q.1 • ·) (hfwd_of y.2))
            rw [hL, h2', hR]
            simp only [f, LinearEquiv.apply_symm_apply]
            change ∑ a, (∑ c, rowEnt data y.1 c * TwistEnd.val data Q.1 c a) * TwistCol.ent data x.1 a =
              ∑ c, rowEnt data y.1 c * ∑ a, TwistEnd.val data Q.1 c a * TwistCol.ent data x.1 a
            simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
      map_grading := fun n y hy ↦ by
        change fwd y ∈ H.module.grading n
        rw [hfwd_of hy]; exact ((H.homogeneousEquiv n).symm _).2
      map_d := LinearMap.ext fun y ↦ by
        induction y using DirectSum.Decomposition.inductionOn (rowMod data).grading with
        | zero => simp | add _ _ h₁ h₂ => simp [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | @homogeneous n y =>
          change fwd (rowD data y.1) = H.module.d (fwd y.1)
          have h1 : fwd ((rowMod data).d y.1) ∈ H.module.grading (n + 1) := by
            rw [hfwd_of ((rowMod data).d_mem n y.1 y.2)]; exact ((H.homogeneousEquiv _).symm _).2
          have h2 : H.module.d (fwd y.1) ∈ H.module.grading (n + 1) :=
            H.module.d_mem n (fwd y.1) (by rw [hfwd_of y.2]; exact ((H.homogeneousEquiv n).symm _).2)
          refine congrArg Subtype.val ((H.homogeneousEquiv (n + 1)).injective
            (a₁ := ⟨fwd (rowD data y.1), h1⟩) (a₂ := ⟨H.module.d (fwd y.1), h2⟩)
            (Subtype.ext (LinearMap.ext fun x ↦ ?_)))
          have hL : H.homogeneousEquiv (n + 1) ⟨fwd (rowD data y.1), h1⟩ = toHM (n + 1) ⟨rowD data y.1, (rowMod data).d_mem n y.1 y.2⟩ := by
            rw [show (⟨fwd (rowD data y.1), h1⟩ : H.module.grading (n + 1)) = (H.homogeneousEquiv (n + 1)).symm _ from Subtype.ext (hfwd_of _)]
            exact (H.homogeneousEquiv (n + 1)).apply_symm_apply _
          let f := (H.homogeneousEquiv n).symm (toHM n y)
          have h2' : (⟨H.module.d (fwd y.1), h2⟩ : H.module.grading (n + 1)) = H.module.gradedDifferential n f :=
            Subtype.ext (congrArg H.module.d (hfwd_of y.2))
          rw [hL, h2', H.map_d n f]
          simp only [f, LinearEquiv.apply_symm_apply]
          change ∑ a, rowEnt data (rowD data y.1) a * TwistCol.ent data x a =
            U.d (∑ a, rowEnt data y.1 a * TwistCol.ent data x a) -
              DifferentialGraded.gradedSign R n • ∑ c, rowEnt data y.1 c * TwistCol.ent data ((TwistCol.module data).d x) c
          simp only [rowEnt_d_of_mem data y.2, sub_mul, Finset.sum_sub_distrib, map_sum,
            DGA.leibniz_left U (y.2 _), Finset.sum_add_distrib, TwistCol.ent_d, mul_add,
            ede_gradedSign_smul, smul_add, smul_mul_assoc, Finset.smul_sum,
            Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_smul_comm, smul_smul, TwistCol.sgn]
          have hcancel : ∀ a : α, ((n + data.deg a).negOnePow : ℤ) • (rowEnt data y.1 a * U.d (TwistCol.ent data x a)) =
              ((n.negOnePow : ℤ) * (data.deg a).negOnePow) • (rowEnt data y.1 a * U.d (TwistCol.ent data x a)) :=
            fun a ↦ congrArg (· • _) (ede_negOnePow_mul n (data.deg a)).symm
          rw [Finset.sum_congr rfl fun a _ ↦ hcancel a, add_sub_add_right_eq_sub, Finset.sum_comm] }
    (Function.bijective_iff_has_inverse.mpr ⟨bwd, fun y ↦ by
      induction y using DirectSum.Decomposition.inductionOn (rowMod data).grading with
      | zero => simp | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | @homogeneous n y =>
        change bwd (fwd y.1) = y.1
        rw [hfwd_of y.2]; dsimp only [bwd]
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
          DirectSum.decompose_of_mem H.module.grading ((H.homogeneousEquiv n).symm _).2,
          ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
        refine Subtype.ext (funext fun a ↦ ?_)
        change ((H.homogeneousEquiv n) ((H.homogeneousEquiv n).symm (toHM n y))).val (TwistCol.gen data a) = rowEnt data y.1 a
        rw [(H.homogeneousEquiv n).apply_symm_apply]
        change ∑ i, rowEnt data y.1 i * TwistCol.ent data (TwistCol.gen data a) i = rowEnt data y.1 a
        rw [Finset.sum_eq_single a (fun i _ hi ↦ by rw [TwistCol.ent_gen, Pi.single_eq_of_ne hi, mul_zero]) (by simp),
          TwistCol.ent_gen, Pi.single_eq_same, rowEnt_f],
      fun f ↦ by
        change (show (rowMod data).M →ₗ[R] H.module.M from fwd) (bwd f) = f
        induction f using DirectSum.Decomposition.inductionOn H.module.grading with
      | zero => simp | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | @homogeneous n f =>
        have hbf : bwd f.1 = ((toHMEquiv n).symm (H.homogeneousEquiv n f)).1 := by
          dsimp only [bwd]
          rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
            DirectSum.decompose_coe H.module.grading f, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]; rfl
        rw [hbf, hfwd_of ((toHMEquiv n).symm _).2]
        have := (toHMEquiv n).apply_symm_apply (H.homogeneousEquiv n f)
        change ((H.homogeneousEquiv n).symm ((toHMEquiv n) ((toHMEquiv n).symm (H.homogeneousEquiv n f)))).1 = f.1
        rw [this, (H.homogeneousEquiv n).symm_apply_apply]⟩)

/-- `TwistEnd.dga data` is isomorphic as a right DG `B`-module to `(homPresentation M_E M_E.rightModule).module`. -/
def twistEndToHomIso {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α) :
    regularModule (TwistEnd.dga data) ≅
      (homPresentation (TwistEnd.bimodule data (DifferentialGradedAlgebra.idHom (TwistEnd.dga data)))
        (TwistCol.module data)).module :=
  let B := TwistEnd.dga data
  let ME := TwistEnd.bimodule data (DifferentialGradedAlgebra.idHom B)
  let H := homPresentation ME (TwistCol.module data)
  let toHM (n : ℤ) (P : B.grading n) : HomogeneousMap U (TwistCol.module data) (TwistCol.module data) n :=
    ⟨{ toFun := fun x ↦ TwistEnd.mulVec data P.1 x
       map_add' := fun _ _ ↦ TwistCol.ent_ext data (funext fun j ↦ by
         simp only [TwistEnd.ent_mulVec, TwistCol.ent_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
       map_smul' := fun c x ↦ TwistCol.ent_ext data (funext fun j ↦ by
         change ∑ i, TwistEnd.val data P.1 j i * TwistCol.ent data (c • x) i = c • TwistCol.ent data (TwistEnd.mulVec data P.1 x) j
         rw [TwistEnd.ent_mulVec, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul_comm c _ _) },
     fun p x hx j ↦ Submodule.sum_mem _ fun i _ ↦ by
       have hm := SetLike.mul_mem_graded (P.2 j i) (hx i)
       rwa [show n + data.deg i - data.deg j + (p - data.deg i) = p + n - data.deg j by ring] at hm,
     fun u x ↦ TwistCol.ent_ext data (funext fun j ↦ by
       change ∑ i, TwistEnd.val data P.1 j i * (TwistCol.ent data x i * u) = (∑ i, TwistEnd.val data P.1 j i * TwistCol.ent data x i) * u
       rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm)⟩
  let toHMEquiv (n : ℤ) : B.grading n ≃ₗ[R] HomogeneousMap U (TwistCol.module data) (TwistCol.module data) n :=
    LinearEquiv.ofLinear
      { toFun := toHM n
        map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ TwistEnd.mulVec_add data _ _ _)
        map_smul' := fun c P ↦ Subtype.ext (LinearMap.ext fun x ↦ TwistCol.ent_ext data (funext fun j ↦ by
          change ∑ i, (c • TwistEnd.val data P.1 j i) * TwistCol.ent data x i = c • ∑ i, TwistEnd.val data P.1 j i * TwistCol.ent data x i
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_mul_assoc c _ _)) }
      { toFun := fun g ↦ ⟨⟨fun j i ↦ TwistCol.ent data (g.val (TwistCol.gen data i)) j, fun j i ↦
            ⟨TwistCol.f_ent data _ j, by
              have := congrArg (fun w ↦ TwistCol.ent data w j) (g.property.2 (data.f i) (TwistCol.gen data i))
              have hf : op (data.f i) • TwistCol.gen data i = TwistCol.gen data i := (TwistCol.basis data).gen_f i
              rw [hf] at this; exact this.symm⟩⟩,
          fun j i ↦ by
            have := g.property.1 (data.deg i) (TwistCol.gen data i) ((TwistCol.basis data).gen_mem i) j
            rwa [show data.deg i + n - data.deg j = n + data.deg i - data.deg j by ring] at this⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (LinearMap.ext fun g ↦ Subtype.ext (LinearMap.ext fun x ↦ by
        refine TwistCol.ent_ext data (funext fun j ↦ ?_)
        change ∑ i, TwistCol.ent data (g.val (TwistCol.gen data i)) j * TwistCol.ent data x i = TwistCol.ent data (g.val x) j
        conv_rhs => rw [← (TwistCol.basis data).expand x, map_sum, TwistCol.ent_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [g.property.2 ((TwistCol.basis data).coord i x) ((TwistCol.basis data).gen i), TwistCol.ent_smul]; rfl))
      (LinearMap.ext fun P ↦ Subtype.ext (TwistEnd.ext data fun j i ↦ TwistEnd.mulVec_gen data P.1 j i))
  let fwd : B.A →ₗ[R] H.module.M :=
    (DirectSum.toModule R ℤ H.module.M fun n ↦
      (H.module.grading n).subtype.comp ((H.homogeneousEquiv n).symm.toLinearMap.comp (toHMEquiv n).toLinearMap)).comp
      (DirectSum.decomposeLinearEquiv B.grading).toLinearMap
  let bwd : H.module.M →ₗ[R] B.A :=
    (DirectSum.toModule R ℤ B.A fun n ↦
      (B.grading n).subtype.comp ((toHMEquiv n).symm.toLinearMap.comp (H.homogeneousEquiv n).toLinearMap)).comp
      (DirectSum.decomposeLinearEquiv H.module.grading).toLinearMap
  have hfwd_of : ∀ {n : ℤ} {P : B.A} (hP : P ∈ B.grading n),
      fwd P = ((H.homogeneousEquiv n).symm (toHM n ⟨P, hP⟩)).1 := fun {n P} hP ↦ by
    dsimp only [fwd]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_of_mem _ hP, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]; rfl
  Hom.isoOfBijective
    { toFun := fwd
      map_smul := fun P Q ↦ by
        induction P using DirectSum.Decomposition.inductionOn B.grading with
        | zero => simp
        | add P₁ P₂ h₁ h₂ =>
          change fwd ((P₁ + P₂) * Q) = op Q • fwd (P₁ + P₂)
          rw [add_mul, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) h₁ h₂
        | @homogeneous n P =>
        induction Q using DirectSum.Decomposition.inductionOn B.grading with
        | zero => simp
        | add Q₁ Q₂ h₁ h₂ =>
          change fwd (P.1 * (Q₁ + Q₂)) = op (Q₁ + Q₂) • fwd P.1
          rw [mul_add, map_add, MulOpposite.op_add, add_smul]; exact congrArg₂ (· + ·) h₁ h₂
        | @homogeneous m Q =>
          have h1 : fwd (P.1 * Q.1) ∈ H.module.grading (n + m) := by
            rw [hfwd_of (SetLike.mul_mem_graded P.2 Q.2)]; exact ((H.homogeneousEquiv _).symm _).2
          have h2 : op Q.1 • fwd P.1 ∈ H.module.grading (n + m) :=
            H.module.smul_mem n m (fwd P.1) Q.1 (by rw [hfwd_of P.2]; exact ((H.homogeneousEquiv n).symm _).2) Q.2
          refine congrArg Subtype.val ((H.homogeneousEquiv (n + m)).injective
            (a₁ := ⟨fwd (P.1 * Q.1), h1⟩) (a₂ := ⟨op Q.1 • fwd P.1, h2⟩) (Subtype.ext (LinearMap.ext fun x ↦ ?_)))
          induction x using DirectSum.Decomposition.inductionOn (TwistCol.module data).grading with
          | zero => simp | add _ _ ha hb => simp [map_add, ha, hb]
          | @homogeneous p x =>
            have hL : H.homogeneousEquiv (n + m) ⟨fwd (P.1 * Q.1), h1⟩ = toHM (n + m) ⟨P.1 * Q.1, SetLike.mul_mem_graded P.2 Q.2⟩ := by
              rw [show (⟨fwd (P.1 * Q.1), h1⟩ : H.module.grading (n + m)) = (H.homogeneousEquiv (n + m)).symm _ from Subtype.ext (hfwd_of _)]
              exact (H.homogeneousEquiv (n + m)).apply_symm_apply _
            let f := (H.homogeneousEquiv n).symm (toHM n P)
            have h2' : (⟨op Q.1 • fwd P.1, h2⟩ : H.module.grading (n + m)) = ⟨op Q.1 • f.1, H.module.smul_mem n m f.1 Q.1 f.2 Q.2⟩ :=
              Subtype.ext (congrArg (op Q.1 • ·) (hfwd_of P.2))
            rw [hL, h2', H.map_smul n m p f Q x]
            simp only [f, LinearEquiv.apply_symm_apply]
            exact TwistEnd.mulVec_mul data P.1 Q.1 x.1
      map_grading := fun n P hP ↦ by rw [hfwd_of hP]; exact ((H.homogeneousEquiv n).symm _).2
      map_d := LinearMap.ext fun P ↦ by
        induction P using DirectSum.Decomposition.inductionOn B.grading with
        | zero => simp | add _ _ h₁ h₂ => simp [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | @homogeneous n P =>
          have h1 : fwd (B.d P.1) ∈ H.module.grading (n + 1) := by
            rw [hfwd_of (B.d_mem n P.1 P.2)]; exact ((H.homogeneousEquiv _).symm _).2
          have h2 : H.module.d (fwd P.1) ∈ H.module.grading (n + 1) :=
            H.module.d_mem n (fwd P.1) (by rw [hfwd_of P.2]; exact ((H.homogeneousEquiv n).symm _).2)
          refine congrArg Subtype.val ((H.homogeneousEquiv (n + 1)).injective
            (a₁ := ⟨fwd (B.d P.1), h1⟩) (a₂ := ⟨H.module.d (fwd P.1), h2⟩) (Subtype.ext (LinearMap.ext fun x ↦ ?_)))
          have hL : H.homogeneousEquiv (n + 1) ⟨fwd (B.d P.1), h1⟩ = toHM (n + 1) ⟨B.d P.1, B.d_mem n P.1 P.2⟩ := by
            rw [show (⟨fwd (B.d P.1), h1⟩ : H.module.grading (n + 1)) = (H.homogeneousEquiv (n + 1)).symm _ from Subtype.ext (hfwd_of _)]
            exact (H.homogeneousEquiv (n + 1)).apply_symm_apply _
          have hR := H.map_d n ((H.homogeneousEquiv n).symm (toHM n P))
          rw [(H.homogeneousEquiv n).apply_symm_apply] at hR
          rw [show (⟨H.module.d (fwd P.1), h2⟩ : H.module.grading (n + 1)) = H.module.gradedDifferential n ((H.homogeneousEquiv n).symm (toHM n P)) from
            Subtype.ext (by change H.module.d (fwd P.1) = H.module.d _; rw [hfwd_of P.2]), hL, hR]
          change TwistEnd.mulVec data (TwistEnd.dLin data P.1) x =
            (TwistCol.module data).d (TwistEnd.mulVec data P.1 x) -
              DifferentialGraded.gradedSign R n • TwistEnd.mulVec data P.1 ((TwistCol.module data).d x)
          rw [ede_gradedSign_smul]; exact TwistEnd.mulVec_d data P.2 x }
    (Function.bijective_iff_has_inverse.mpr ⟨bwd, fun P ↦ by
      induction P using DirectSum.Decomposition.inductionOn B.grading with
      | zero => simp | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | @homogeneous n P =>
        change bwd (fwd P.1) = P.1
        rw [hfwd_of P.2]; dsimp only [bwd]
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
          DirectSum.decompose_of_mem H.module.grading ((H.homogeneousEquiv n).symm _).2,
          ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
        change ((toHMEquiv n).symm ((H.homogeneousEquiv n) ((H.homogeneousEquiv n).symm (toHM n P)))).1 = P.1
        rw [(H.homogeneousEquiv n).apply_symm_apply]; exact congrArg Subtype.val ((toHMEquiv n).symm_apply_apply P),
      fun f ↦ by
        change (show B.A →ₗ[R] H.module.M from fwd) (bwd f) = f
        induction f using DirectSum.Decomposition.inductionOn H.module.grading with
      | zero => simp | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | @homogeneous n f =>
        have hbf : bwd f.1 = ((toHMEquiv n).symm (H.homogeneousEquiv n f)).1 := by
          dsimp only [bwd]
          rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
            DirectSum.decompose_coe H.module.grading f, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]; rfl
        rw [hbf, hfwd_of ((toHMEquiv n).symm _).2]
        change ((H.homogeneousEquiv n).symm ((toHMEquiv n) ((toHMEquiv n).symm (H.homogeneousEquiv n f)))).1 = f.1
        rw [(toHMEquiv n).apply_symm_apply, (H.homogeneousEquiv n).symm_apply_apply]⟩)

/-- Converse to `CounitCriterion.bijective_rHomD_map`: when `IsIso (adjD N).counit`, any K-projective
resolution `s : S ⟶ homK N (regK C)` induces a bijection `f ↦ cK ≫ f` on `regK C ⟶ Y` (hence
`IsIso cK` in `HomotopyCategory C`) and a bijection `f ↦ s ≫ homK N f`. -/
lemma bijective_counit_comp_of_isIso_counit {A C : DifferentialGradedAlgebra.{0, 0} R}
    (N : Bimodule A C) (hcounit : IsIso (adjD N).counit)
    (hN : kProj C N.rightModule)
    {S : HomotopyCategory A} (hS : (acyclic' A).leftOrthogonal S)
    (s : S ⟶ (homK N).obj (regK C)) [IsIso ((quasiIsomorphisms' A).Q.map s)]
    (Y : HomotopyCategory C) :
    Function.Bijective (fun f : regK C ⟶ Y ↦ s ≫ (homK N).map f) := by
  let QA := (quasiIsomorphisms' A).Q
  let QC := (quasiIsomorphisms' C).Q
  haveI : (rHomD N).Full := (adjD N).fullyFaithfulROfIsIsoCounit.full
  haveI : (rHomD N).Faithful := (adjD N).fullyFaithfulROfIsIsoCounit.faithful
  have hrHom : Function.Bijective ((rHomD N).map : (QC.obj (regK C) ⟶ QC.obj Y) → _) :=
    ⟨fun _ _ h ↦ (rHomD N).map_injective h, (rHomD N).map_surjective⟩
  let e : homK N ⋙ QA ≅ QC ⋙ rHomD N :=
    DerivedHomData.comparisonNatIso A C N.rightModule N.leftAction
      (derivedHomData A C N.rightModule N.leftAction)
      (fun P ↦ bijective_q_map_of_leftOrthogonal hN P)
  have hQC := bijective_q_map_of_leftOrthogonal
    (leftOrthogonal_acyclic_toHomotopyCategory_regularModule (A := C)) Y
  have hQA := bijective_q_map_of_leftOrthogonal hS ((homK N).obj Y)
  have hconj : (rHomD N).map ∘ (QC.map : (regK C ⟶ Y) → _) =
      (fun g ↦ e.inv.app (regK C) ≫ g ≫ e.hom.app Y) ∘ QA.map ∘ (homK N).map := by
    funext f
    have := e.hom.naturality f
    rw [Functor.comp_map, Functor.comp_map] at this
    simp only [Function.comp_apply]; rw [this, Iso.inv_hom_id_app_assoc]
  have hconjB : Function.Bijective (fun g : QA.obj ((homK N).obj (regK C)) ⟶
      QA.obj ((homK N).obj Y) ↦ e.inv.app (regK C) ≫ g ≫ e.hom.app Y) :=
    ((e.app (regK C)).symm.homCongr (e.app Y).symm).symm.bijective
  have hpre : Function.Bijective (fun g : QA.obj ((homK N).obj (regK C)) ⟶
      QA.obj ((homK N).obj Y) ↦ QA.map s ≫ g) :=
    ⟨fun g g' h ↦ (cancel_epi _).1 h, fun g ↦ ⟨inv (QA.map s) ≫ g, by simp⟩⟩
  have hmid : Function.Bijective (QA.map ∘ ((homK N).map : (regK C ⟶ Y) → _)) :=
    (Function.Bijective.of_comp_iff' hconjB _).1 (hconj ▸ hrHom.comp hQC)
  have hcomp : Function.Bijective (QA.map ∘ (fun f : regK C ⟶ Y ↦ s ≫ (homK N).map f)) := by
    rw [show QA.map ∘ (fun f : regK C ⟶ Y ↦ s ≫ (homK N).map f) =
        (fun g ↦ QA.map s ≫ g) ∘ QA.map ∘ (homK N).map from by funext f; simp]
    exact hpre.comp hmid
  exact (Function.Bijective.of_comp_iff' hQA _).1 hcomp

/-- When `data` is strictly weighted and weakly generates `D(U)`, `TwistEnd.bimodule data (idHom _)`
induces a derived equivalence `D(TwistEnd.dga data) ≌ D(U)`. -/
theorem twistEnd_isEquivalence_of_weakGen {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (w : α → ℕ) (hw : ∀ j i, data.δ j i ≠ 0 → w j < w i)
    (hgen : ∀ X : derivedCategory' U,
      (∀ (n : ℤ) (f : (toDerivedCategory' U).obj (TwistCol.module data) ⟶ X⟦n⟧), f = 0) → IsZero X) :
    (derivedTensorFunctor (TwistEnd.bimodule data (DifferentialGradedAlgebra.idHom (TwistEnd.dga data)))).IsEquivalence := by
  let B := TwistEnd.dga data
  let ME := TwistEnd.bimodule data (DifferentialGradedAlgebra.idHom B)
  have hM_kp : kProj U (TwistCol.module data) := TwistCol.leftOrthogonal data w hw
  haveI hM_c : IsCompactObject.{0} ((toDerivedCategory' U).obj ME.rightModule) := TwistCol.isCompact data w hw
  refine isEquivalence_derivedTensorFunctor ME hgen fun k ↦ ?_
  have hQ := bijective_q_map_of_leftOrthogonal hM_kp ((toHomotopyCategory U).obj (shift (TwistCol.module data) k))
  let toK : B.Cohomology k → ((toHomotopyCategory U).obj (TwistCol.module data) ⟶
      (toHomotopyCategory U).obj (shift (TwistCol.module data) k)) :=
    Quotient.lift (fun a ↦ (toHomotopyCategory U).map (ME.cocycleAction k a))
      (fun _ _ h ↦ ME.toHomotopyCategory_map_cocycleAction_eq k _ _ h)
  have hfac : ME.cohomologyEndomorphismComparison k = (quasiIsomorphisms' U).Q.map ∘ toK := by
    funext c; refine Quotient.inductionOn c fun a ↦ rfl
  have hlm : ∀ (m : ℤ) (a : B.grading m) (x : (TwistCol.module data).M),
      (ME.leftMultiplication m a).val x = TwistEnd.mulVec data a.1 x := fun m a x ↦ by
    induction x using DirectSum.Decomposition.inductionOn (TwistCol.module data).grading with
    | zero =>
      rw [map_zero]
      refine (TwistCol.ent_ext data (funext fun j ↦ ?_)).symm
      change ∑ i, TwistEnd.val data a.1 j i * 0 = 0
      exact Finset.sum_eq_zero fun _ _ ↦ mul_zero _
    | add u v hu hv =>
      rw [map_add, hu, hv]
      refine (TwistCol.ent_ext data (funext fun j ↦ ?_)).symm
      change ∑ i, TwistEnd.val data a.1 j i * (TwistCol.ent data u i + TwistCol.ent data v i) =
        (∑ i, TwistEnd.val data a.1 j i * TwistCol.ent data u i) +
          (∑ i, TwistEnd.val data a.1 j i * TwistCol.ent data v i)
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ mul_add _ _ _
    | @homogeneous p y =>
      letI : Module B.A (TwistCol.module data).M := TwistEnd.leftModule data B.idHom
      haveI : IsScalarTower R B.A (TwistCol.module data).M := ⟨fun c b z ↦ TwistCol.ent_ext data (funext fun j ↦ by
        change ∑ i, (c • TwistEnd.val data b j i) * TwistCol.ent data z i = c • ∑ i, TwistEnd.val data b j i * TwistCol.ent data z i
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_mul_assoc c _ _)⟩
      exact (leftMultiplication_apply ME m p a y).trans (bimoduleOfAction_action _ _ _ _ m p a y)
  rw [hfac]; refine hQ.comp ⟨?_, ?_⟩
  · intro c₁ c₂ heq
    refine Quotient.inductionOn₂ c₁ c₂ (fun a₁ a₂ h ↦ Quotient.sound ?_) heq
    obtain ⟨g, hg⟩ := (toHomotopyCategory_map_eq_iff_exists_homogeneousMapDifferential U
      (ME.cocycleAction_toFun k a₁) (ME.cocycleAction_toFun k a₂)).mp h
    let P0 : B.A := ⟨fun j i ↦ TwistCol.ent data (g.val (TwistCol.gen data i)) j, fun j i ↦
      ⟨TwistCol.f_ent data _ j, by
        have := congrArg (fun v ↦ TwistCol.ent data v j) (g.property.2 (data.f i) (TwistCol.gen data i))
        have hf : op (data.f i) • TwistCol.gen data i = TwistCol.gen data i := (TwistCol.basis data).gen_f i
        rw [hf] at this; exact this.symm⟩⟩
    have hP0m : P0 ∈ B.grading (k - 1) := fun j i ↦ by
      have := g.property.1 (data.deg i) (TwistCol.gen data i) ((TwistCol.basis data).gen_mem i) j
      rwa [show data.deg i + (k - 1) - data.deg j = k - 1 + data.deg i - data.deg j by ring] at this
    have hmv0 : ∀ x, TwistEnd.mulVec data P0 x = g.val x := fun x ↦ TwistCol.ent_ext data (funext fun j ↦ by
      change ∑ i, TwistCol.ent data (g.val (TwistCol.gen data i)) j * TwistCol.ent data x i = TwistCol.ent data (g.val x) j
      conv_rhs => rw [← (TwistCol.basis data).expand x, map_sum, TwistCol.ent_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [g.property.2 ((TwistCol.basis data).coord i x) ((TwistCol.basis data).gen i), TwistCol.ent_smul]; rfl)
    refine ⟨⟨P0, hP0m⟩, TwistEnd.ext_mulVec data fun x ↦ ?_⟩
    have hsub : TwistEnd.mulVec data (a₁.1.1 - a₂.1.1) x =
        TwistEnd.mulVec data a₁.1.1 x - TwistEnd.mulVec data a₂.1.1 x :=
      TwistCol.ent_ext data (funext fun j ↦ by
        change ∑ i, (TwistEnd.val data a₁.1.1 j i - TwistEnd.val data a₂.1.1 j i) * TwistCol.ent data x i =
          (∑ i, TwistEnd.val data a₁.1.1 j i * TwistCol.ent data x i) -
            (∑ i, TwistEnd.val data a₂.1.1 j i * TwistCol.ent data x i)
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ sub_mul _ _ _)
    have hdiff : TwistEnd.mulVec data (B.d P0) x = (homogeneousMapDifferential U g).val x := by
      change TwistEnd.mulVec data (TwistEnd.dLin data P0) x = _
      rw [TwistEnd.mulVec_d data hP0m x, hmv0, hmv0]
      change (TwistCol.module data).d (g.val x) - ((k - 1).negOnePow : ℤ) • (show (TwistCol.module data).M from g.val ((TwistCol.module data).d x)) =
        (TwistCol.module data).d (g.val x) - DifferentialGraded.gradedSign R (k - 1) • (show (TwistCol.module data).M from g.val ((TwistCol.module data).d x))
      rw [ede_gradedSign_smul]
    rw [hsub, hdiff, LinearMap.congr_fun hg x, LinearMap.sub_apply, hlm k a₁.1 x, hlm k a₂.1 x]
  · intro fK
    obtain ⟨f, rfl⟩ : ∃ f : TwistCol.module data ⟶ shift (TwistCol.module data) k, (toHomotopyCategory U).map f = fK :=
      Quot.inductionOn fK fun g ↦ ⟨g, rfl⟩
    let g : HomogeneousMap U (TwistCol.module data) (TwistCol.module data) k :=
      ⟨f.toFun, f.map_grading, fun u x ↦ f.map_smul x u⟩
    let P : B.A := ⟨fun j i ↦ TwistCol.ent data (g.val (TwistCol.gen data i)) j, fun j i ↦
      ⟨TwistCol.f_ent data _ j, by
        have := congrArg (fun w ↦ TwistCol.ent data w j) (g.property.2 (data.f i) (TwistCol.gen data i))
        have hf : op (data.f i) • TwistCol.gen data i = TwistCol.gen data i := (TwistCol.basis data).gen_f i; rw [hf] at this; exact this.symm⟩⟩
    have hPm : P ∈ B.grading k := fun j i ↦ by
      have := g.property.1 (data.deg i) (TwistCol.gen data i) ((TwistCol.basis data).gen_mem i) j
      rwa [show data.deg i + k - data.deg j = k + data.deg i - data.deg j by ring] at this
    have hmv : ∀ x, TwistEnd.mulVec data P x = f.toFun x := fun x ↦ TwistCol.ent_ext data (funext fun j ↦ by
      change ∑ i, TwistCol.ent data (f.toFun (TwistCol.gen data i)) j * TwistCol.ent data x i = TwistCol.ent data (f.toFun x) j
      conv_rhs => rw [← (TwistCol.basis data).expand x, map_sum, TwistCol.ent_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [f.map_smul, TwistCol.ent_smul]; rfl)
    have hPd : B.d P = 0 := TwistEnd.ext_mulVec data fun x ↦ by
      rw [show TwistEnd.mulVec data 0 x = 0 from TwistCol.ent_ext data (funext fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ zero_mul _)]
      change TwistEnd.mulVec data (TwistEnd.dLin data P) x = 0
      rw [TwistEnd.mulVec_d data hPm x, hmv, hmv]
      have hdf := LinearMap.congr_fun f.map_d x
      change f.toFun ((TwistCol.module data).d x) = (k.negOnePow : ℤ) • (TwistCol.module data).d (f.toFun x) at hdf
      rw [hdf, smul_smul, ede_negOnePow_sq, one_zsmul, sub_self]
    refine ⟨Quotient.mk _ ⟨⟨P, hPm⟩, hPd⟩, congrArg (toHomotopyCategory U).map
      (DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ ?_))⟩
    exact (LinearMap.congr_fun (ME.cocycleAction_toFun k ⟨⟨P, hPm⟩, hPd⟩) x).trans
      ((hlm k ⟨P, hPm⟩ x).trans (hmv x))

/-- When `data` is strictly weighted and weakly generates `D(U)`, `rowMod data` is compact in `D(B)`,
any K-projective resolution `q₂ : Q₂ ⟶ rowMod data` induces a homotopy equivalence
`c : tensorObj M_E Q₂ ⟶ regularModule U`, and `alpha0 data ≫ homDGMPrecomp q₂` is a quasi-isomorphism. -/
theorem alpha_quasiIso_of_morita {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (w : α → ℕ) (hw : ∀ j i, data.δ j i ≠ 0 → w j < w i)
    (hgen : ∀ X : derivedCategory' U,
      (∀ (n : ℤ) (f : (toDerivedCategory' U).obj (TwistCol.module data) ⟶ X⟦n⟧), f = 0) → IsZero X)
    {Q₂ : DifferentialGradedModule.{0, 0, 0} (TwistEnd.dga data)}
    (q₂ : Q₂ ⟶ rowMod data) (hq₂ : DGMQuasiIso q₂) (hQ₂ : kProj (TwistEnd.dga data) Q₂) :
    IsCompactObject.{0} ((toDerivedCategory' (TwistEnd.dga data)).obj Q₂) ∧
    (∃ c : tensorObj (TwistEnd.bimodule data (DifferentialGradedAlgebra.idHom (TwistEnd.dga data))) Q₂ ⟶ regularModule U,
      IsIso ((toHomotopyCategory U).map c)) ∧
    DGMQuasiIso (alpha0 data ≫ homDGMPrecomp (P := regularModule (TwistEnd.dga data)) q₂) := by
  let B := TwistEnd.dga data
  let ME := TwistEnd.bimodule data (DifferentialGradedAlgebra.idHom B)
  have hM_kp : kProj U (TwistCol.module data) := TwistCol.leftOrthogonal data w hw
  haveI hM_c : IsCompactObject.{0} ((toDerivedCategory' U).obj ME.rightModule) := TwistCol.isCompact data w hw
  haveI heq : (derivedTensorFunctor ME).IsEquivalence := twistEnd_isEquivalence_of_weakGen data w hw hgen
  let eEq : derivedCategory' B ≌ derivedCategory' U := (derivedTensorFunctor ME).asEquivalence
  let hIsoR : eEq.inverse ≅ rHomD ME := eEq.toAdjunction.rightAdjointUniq (adjD ME)
  haveI hcounit : IsIso (adjD ME).counit := by
    refine (NatTrans.isIso_iff_isIso_app _).mpr fun X ↦ ?_
    have hcomp : (derivedTensorFunctor ME).map (hIsoR.hom.app X) ≫ (adjD ME).counit.app X = eEq.counit.app X := by
      simpa [hIsoR] using Adjunction.rightAdjointUniq_hom_app_counit eEq.toAdjunction (adjD ME) X
    have : IsIso ((derivedTensorFunctor ME).map (hIsoR.hom.app X) ≫ (adjD ME).counit.app X) := by
      rw [hcomp]; infer_instance
    exact IsIso.of_isIso_comp_left ((derivedTensorFunctor ME).map (hIsoR.hom.app X)) ((adjD ME).counit.app X)
  -- 1. Compactness of `Q₂` via `rowModToHomDualIso` and `rHomD ME` being an equivalence
  haveI hrEq : (rHomD ME).IsEquivalence := Functor.isEquivalence_of_iso hIsoR
  haveI hUc : IsCompactObject.{0} ((toDerivedCategory' U).obj (regularModule U)) := isCompactObject_q_regularModule U
  haveI hQ₂_iso : IsIso ((toDerivedCategory' B).map (q₂ ≫ (rowModToHomDualIso data).hom)) := by
    rw [Functor.map_comp]
    haveI : IsIso ((toDerivedCategory' B).map q₂) := isIso_q_map_toHomotopyCategory_map q₂ (quasiIso_of_dgmQuasiIso hq₂)
    infer_instance
  let ecomp := DerivedHomData.comparisonNatIso B U ME.rightModule ME.leftAction
    (derivedHomData B U ME.rightModule ME.leftAction) (fun P ↦ bijective_q_map_of_leftOrthogonal hM_kp P)
  haveI : eEq.symm.functor.Additive := Functor.additive_of_preserves_binary_products eEq.symm.functor
  have hRc : IsCompactObject.{0} ((rHomD ME).obj ((toDerivedCategory' U).obj (regularModule U))) :=
    isCompactObject_of_iso (hIsoR.app _).symm (isCompactObject_of_leftAdjoint eEq.symm.toAdjunction (fun _ ↦ inferInstance) hUc)
  let eD := homHomotopyDescent ME.rightModule ME.leftAction
  have hQ₂_c : IsCompactObject.{0} ((toDerivedCategory' B).obj Q₂) :=
    isCompactObject_of_iso
      (asIso ((toDerivedCategory' B).map (q₂ ≫ (rowModToHomDualIso data).hom)) ≪≫
        ((quasiIsomorphisms' B).Q.mapIso (eD.app (regularModule U))).symm ≪≫
        ecomp.app (regK U)) hRc
  -- 2. Homotopy equivalence `c : tensorObj ME Q₂ ⟶ regularModule U`
  let s : Q₂ ⟶ (homPresentation ME (regularModule U)).module := q₂ ≫ (rowModToHomDualIso data).hom
  let sK : (toHomotopyCategory B).obj Q₂ ⟶ (homK ME).obj (regK U) :=
    (toHomotopyCategory B).map s ≫ eD.inv.app (regularModule U)
  let c : tensorObj ME Q₂ ⟶ regularModule U := (tensorHomEquiv ME Q₂ (regularModule U)).symm s
  have : IsIso ((quasiIsomorphisms' B).Q.map sK) := by
    rw [Functor.map_comp]; exact IsIso.comp_isIso' hQ₂_iso (Functor.map_isIso _ _)
  have hbij_c : ∀ Y : HomotopyCategory U, Function.Bijective (fun f : regK U ⟶ Y ↦
      ((adjK ME).homEquiv _ _).symm sK ≫ f) := fun Y ↦ by
    have hb := bijective_counit_comp_of_isIso_counit ME hcounit hM_kp hQ₂ sK Y
    have hEq : (fun f : regK U ⟶ Y ↦ sK ≫ (homK ME).map f) =
        ((adjK ME).homEquiv _ _) ∘ (fun f ↦ ((adjK ME).homEquiv _ _).symm sK ≫ f) := by
      funext f; simp [Adjunction.homEquiv_naturality_right]
    rw [hEq] at hb; exact (Function.Bijective.of_comp_iff' ((adjK ME).homEquiv _ _).bijective _).1 hb
  have hc_eq : ((adjK ME).homEquiv _ _).symm sK =
      (tensorCompFunctor_quotient ME).inv.app Q₂ ≫ (toHomotopyCategory U).map c :=
    Quotient.adjunctionOfSquares_homEquiv_symm (homotopyRel B) (homotopyRel U)
      (tensorCompFunctor_adj_homModuleFunctor ME) (tensorCompFunctor_quotient ME) eD.symm s
  have hc_iso_K : IsIso (((adjK ME).homEquiv _ _).symm sK) := by
    obtain ⟨d, hd⟩ := (hbij_c ((tensorHomotopyFunctor ME).obj ((toHomotopyCategory B).obj Q₂))).2 (𝟙 _)
    refine ⟨⟨d, hd, (hbij_c (regK U)).1 (by dsimp only at hd ⊢; rw [← Category.assoc, hd, Category.id_comp, Category.comp_id])⟩⟩
  have : IsIso ((tensorCompFunctor_quotient ME).inv.app Q₂ ≫ (toHomotopyCategory U).map c) := hc_eq ▸ hc_iso_K
  have hc_iso : IsIso ((toHomotopyCategory U).map c) :=
    IsIso.of_isIso_comp_left ((tensorCompFunctor_quotient ME).inv.app Q₂) ((toHomotopyCategory U).map c)
  refine ⟨hQ₂_c, ⟨c, hc_iso⟩, ?_⟩
  -- 3. `alpha0 data ≫ homDGMPrecomp q₂` is a quasi-isomorphism
  let eEnd (k : ℤ) : shift (regularModule B) k ≅ (homPresentation ME (shift (TwistCol.module data) k)).module :=
    (CategoryTheory.shiftFunctor _ k).mapIso (twistEndToHomIso data) ≪≫
      homPresentationShiftIso B U ME.rightModule ME.leftAction (TwistCol.module data) k
  let adjMap (k : ℤ) (φ : Q₂ ⟶ shift (regularModule B) k) : tensorObj ME Q₂ ⟶ shift (TwistCol.module data) k :=
    (tensorHomEquiv ME Q₂ (shift (TwistCol.module data) k)).symm (φ ≫ (eEnd k).hom)
  have hadj_inj : ∀ (k : ℤ) (φ ψ : Q₂ ⟶ shift (regularModule B) k),
      (toHomotopyCategory U).map (adjMap k φ) = (toHomotopyCategory U).map (adjMap k ψ) →
        (toHomotopyCategory B).map φ = (toHomotopyCategory B).map ψ := fun k φ ψ heq ↦ by
    have hφ := Quotient.adjunctionOfSquares_homEquiv_symm (homotopyRel B) (homotopyRel U)
      (tensorCompFunctor_adj_homModuleFunctor ME) (tensorCompFunctor_quotient ME) eD.symm (φ ≫ (eEnd k).hom)
    have hψ := Quotient.adjunctionOfSquares_homEquiv_symm (homotopyRel B) (homotopyRel U)
      (tensorCompFunctor_adj_homModuleFunctor ME) (tensorCompFunctor_quotient ME) eD.symm (ψ ≫ (eEnd k).hom)
    have hK := ((adjK ME).homEquiv _ _).symm.injective (hφ.trans ((congrArg _ heq).trans hψ.symm))
    have h1 := (cancel_mono (eD.inv.app (shift (TwistCol.module data) k))).1 hK
    rw [Functor.map_comp, Functor.map_comp] at h1
    exact (cancel_mono ((toHomotopyCategory B).map (eEnd k).hom)).1 h1
  let mkU (k : ℤ) (x0 : (TwistCol.module data).M) (hx0 : x0 ∈ (TwistCol.module data).grading k)
      (hdx0 : (TwistCol.module data).d x0 = 0) : regularModule U ⟶ shift (TwistCol.module data) k :=
    { toFun := { toFun := fun r ↦ op r • x0
                 map_add' := fun _ _ ↦ by rw [MulOpposite.op_add, add_smul]
                 map_smul' := fun r _ ↦ by rw [RingHom.id_apply, MulOpposite.op_smul, (TwistCol.module data).isScalarTower.smul_assoc] }
      map_smul := fun r t ↦ by change op (r * t) • x0 = op t • op r • x0; rw [op_mul, mul_smul]
      map_grading := fun n r hr ↦ by
        change op r • x0 ∈ (TwistCol.module data).grading (n + k)
        rw [add_comm]; exact (TwistCol.module data).smul_mem k n x0 r hx0 hr
      map_d := LinearMap.ext fun r ↦ by
        induction r using DirectSum.Decomposition.inductionOn U.grading with
        | zero => simp | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | @homogeneous n r =>
          change op (U.d r.1) • x0 = (k.negOnePow : ℤ) • (TwistCol.module data).d (op r.1 • x0)
          rw [(TwistCol.module data).leibniz k n x0 r.1 hx0 r.2, hdx0, smul_zero, zero_add,
            smul_smul, ede_negOnePow_sq, one_zsmul] }
  let mkA0 (k : ℤ) (x0 : (TwistCol.module data).M) (hx0 : x0 ∈ (TwistCol.module data).grading k)
      (hdx0 : (TwistCol.module data).d x0 = 0) : Q₂ ⟶ shift (regularModule B) k :=
    { toFun := (alpha0Deg data k ⟨x0, hx0⟩).val.comp q₂.toFun
      map_smul := fun z b ↦
        (congrArg (alpha0Deg data k ⟨x0, hx0⟩).val (q₂.map_smul z b)).trans
          ((alpha0Deg data k ⟨x0, hx0⟩).property.2 b (q₂.toFun z))
      map_grading := fun i z hz ↦ (alpha0Deg data k ⟨x0, hx0⟩).property.1 i _ (q₂.map_grading i z hz)
      map_d := LinearMap.ext fun z ↦ by
        induction z using DirectSum.Decomposition.inductionOn Q₂.grading with
        | zero => simp | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | @homogeneous p z =>
          have hqz := q₂.map_grading p z.1 z.2
          have hdq : q₂.toFun (Q₂.d z.1) = rowD data (q₂.toFun z.1) := LinearMap.congr_fun q₂.map_d z.1
          change outerMat data x0 (q₂.toFun (Q₂.d z.1)) = (k.negOnePow : ℤ) • B.d (outerMat data x0 (q₂.toFun z.1))
          rw [hdq, outerMat_d data hx0 hqz, hdx0,
            show outerMat data 0 (q₂.toFun z.1) = 0 from TwistEnd.ext data fun _ _ ↦ zero_mul _, zero_add,
            smul_smul, ede_negOnePow_sq, one_zsmul]; rfl }
  have hadj_mkA0 : ∀ (k : ℤ) (x0 : (TwistCol.module data).M) (hx0 : x0 ∈ (TwistCol.module data).grading k)
      (hdx0 : (TwistCol.module data).d x0 = 0),
      adjMap k (mkA0 k x0 hx0 hdx0) = c ≫ mkU k x0 hx0 hdx0 := fun k x0 hx0 hdx0 ↦
    tensorObj_hom_ext' ME Q₂ _ _ fun z t ↦ by
      induction z using DirectSum.Decomposition.inductionOn Q₂.grading with
      | zero => simp | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂]
      | @homogeneous p z =>
        have hqz := q₂.map_grading p z.1 z.2
        have hA := tensorHomEquiv_symm_pure ME Q₂ ((mkA0 k x0 hx0 hdx0) ≫ (eEnd k).hom) p z t
        have hC := tensorHomEquiv_symm_pure ME Q₂ s p z t
        change (adjMap k (mkA0 k x0 hx0 hdx0)).toFun _ = (mkU k x0 hx0 hdx0).toFun (c.toFun _)
        rw [show (adjMap k (mkA0 k x0 hx0 hdx0)).toFun _ = _ from hA,
          show c.toFun _ = _ from hC]
        have hsh := homPresentationShiftIso_apply B U ME.rightModule ME.leftAction (TwistCol.module data) k p
        have htw : ∀ (n : ℤ) (P : B.A) (hP : P ∈ B.grading n) (t' : (TwistCol.module data).M),
            ((homPresentation ME (TwistCol.module data)).homogeneousEquiv n
              ⟨(twistEndToHomIso data).hom.toFun P, (twistEndToHomIso data).hom.map_grading n P hP⟩).val t' =
              TwistEnd.mulVec data P t' := fun n P hP t' ↦ by
          have hval : (twistEndToHomIso data).hom.toFun P =
              (((homPresentation ME (TwistCol.module data)).homogeneousEquiv n).symm
                ⟨{ toFun := fun x ↦ TwistEnd.mulVec data P x
                   map_add' := fun x₁ x₂ ↦ TwistCol.ent_ext data (funext fun j ↦ by
                     change ∑ i, TwistEnd.val data P j i * (TwistCol.ent data x₁ i + TwistCol.ent data x₂ i) =
                       (∑ i, TwistEnd.val data P j i * TwistCol.ent data x₁ i) + (∑ i, TwistEnd.val data P j i * TwistCol.ent data x₂ i)
                     rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ mul_add _ _ _)
                   map_smul' := fun c x ↦ TwistCol.ent_ext data (funext fun j ↦ by
                     change ∑ i, TwistEnd.val data P j i * TwistCol.ent data (c • x) i = c • TwistCol.ent data (TwistEnd.mulVec data P x) j
                     rw [TwistEnd.ent_mulVec, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul_comm c _ _) },
                 fun q x hx j ↦ Submodule.sum_mem _ fun i _ ↦ by
                   have hm := SetLike.mul_mem_graded (hP j i) (hx i)
                   rwa [show n + data.deg i - data.deg j + (q - data.deg i) = q + n - data.deg j by ring] at hm,
                 fun u x ↦ TwistCol.ent_ext data (funext fun j ↦ by
                   change ∑ i, TwistEnd.val data P j i * (TwistCol.ent data x i * u) = (∑ i, TwistEnd.val data P j i * TwistCol.ent data x i) * u
                   rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm)⟩).1 := by
            dsimp only [twistEndToHomIso, Hom.isoOfBijective]
            rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
              DirectSum.decompose_of_mem B.grading hP, ← DirectSum.lof_eq_of R (M := fun i ↦ ↥(B.grading i))]
            exact DirectSum.toModule_lof (M := fun i ↦ ↥(B.grading i)) R n (⟨P, hP⟩ : B.grading n)
          exact (congrArg (fun u ↦ ((homPresentation ME (TwistCol.module data)).homogeneousEquiv n u).val t')
            (Subtype.ext hval)).trans (congrArg (fun g ↦ g.val t')
              (((homPresentation ME (TwistCol.module data)).homogeneousEquiv n).apply_symm_apply _))
        have hrow : ((homPresentation ME (regularModule U)).homogeneousEquiv p
            ⟨s.toFun z.1, s.map_grading p z.1 z.2⟩).val t =
            ∑ a, rowEnt data (q₂.toFun z.1) a * TwistCol.ent data t a := by
          have hval : s.toFun z.1 =
              (((homDualPresentation ME).homogeneousEquiv p).symm
                ⟨{ toFun := fun x ↦ ∑ a, rowEnt data (q₂.toFun z.1) a * TwistCol.ent data x a
                   map_add' := fun x₁ x₂ ↦ by
                     change ∑ a, rowEnt data (q₂.toFun z.1) a * (TwistCol.ent data x₁ a + TwistCol.ent data x₂ a) =
                       (∑ a, rowEnt data (q₂.toFun z.1) a * TwistCol.ent data x₁ a) + (∑ a, rowEnt data (q₂.toFun z.1) a * TwistCol.ent data x₂ a)
                     rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ ↦ mul_add _ _ _
                   map_smul' := fun c _ ↦ by rw [RingHom.id_apply, Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ ↦ mul_smul_comm c _ _ },
                 fun q x hx ↦ Submodule.sum_mem _ fun a _ ↦ by
                   have hm := SetLike.mul_mem_graded (hqz a) (hx a)
                   rwa [show p + data.deg a + (q - data.deg a) = q + p by ring] at hm,
                 fun u x ↦ by
                   change ∑ a, rowEnt data (q₂.toFun z.1) a * (TwistCol.ent data x a * u) = (∑ a, _) * u
                   rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ (mul_assoc _ _ _).symm⟩).1 := by
            change (rowModToHomDualIso data).hom.toFun (q₂.toFun z.1) = _
            dsimp only [rowModToHomDualIso, Hom.isoOfBijective]
            let RG := fun i ↦ ↥((rowMod data).grading i)
            have hd : DirectSum.decompose (rowMod data).grading (q₂.toFun z.1) =
                DirectSum.lof R ℤ RG p ⟨q₂.toFun z.1, hqz⟩ := by
              rw [DirectSum.decompose_of_mem (rowMod data).grading hqz, DirectSum.lof_eq_of R (M := RG)]
            exact (congrArg (DirectSum.toModule R ℤ (homDualPresentation ME).module.M _) hd).trans
              (DirectSum.toModule_lof (M := RG) R p ⟨q₂.toFun z.1, hqz⟩)
          exact (congrArg (fun u ↦ ((homDualPresentation ME).homogeneousEquiv p u).val t)
            (Subtype.ext hval)).trans (congrArg (fun g ↦ g.val t)
              (((homDualPresentation ME).homogeneousEquiv p).apply_symm_apply _))
        rw [hrow]
        have hL : ∀ t' : (TwistCol.module data).M,
            ((homPresentation ME (shift (TwistCol.module data) k)).homogeneousEquiv p
              ⟨(mkA0 k x0 hx0 hdx0 ≫ (eEnd k).hom).toFun z.1,
                (mkA0 k x0 hx0 hdx0 ≫ (eEnd k).hom).map_grading p z.1 z.2⟩).val t' =
              TwistEnd.mulVec data (outerMat data x0 (q₂.toFun z.1)) t' := fun t' ↦ by
          induction t' using DirectSum.Decomposition.inductionOn (TwistCol.module data).grading with
          | zero =>
            rw [map_zero]; exact (TwistCol.ent_ext data (funext fun j ↦ by
              change ∑ i, TwistEnd.val data _ j i * 0 = 0; simp)).symm
          | add u v hu hv =>
            rw [map_add, hu, hv]; exact (TwistCol.ent_ext data (funext fun j ↦ by
              change ∑ i, TwistEnd.val data _ j i * (TwistCol.ent data u i + TwistCol.ent data v i) =
                (∑ i, TwistEnd.val data _ j i * TwistCol.ent data u i) + (∑ i, TwistEnd.val data _ j i * TwistCol.ent data v i)
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ mul_add _ _ _)).symm
          | @homogeneous q t' =>
            have h1 := hsh q ⟨(twistEndToHomIso data).hom.toFun (outerMat data x0 (q₂.toFun z.1)),
              (twistEndToHomIso data).hom.map_grading (p + k) _ ((alpha0Deg data k ⟨x0, hx0⟩).property.1 p _ hqz)⟩ t'
            exact h1.trans (htw (p + k) _ ((alpha0Deg data k ⟨x0, hx0⟩).property.1 p _ hqz) t'.1)
        exact (hL t).trans (TwistCol.ent_ext data (funext fun j ↦ by
          change ∑ i, (TwistCol.ent data x0 j * rowEnt data (q₂.toFun z.1) i) * TwistCol.ent data t i =
            TwistCol.ent data x0 j * ∑ i, rowEnt data (q₂.toFun z.1) i * TwistCol.ent data t i
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _))
  refine ⟨fun m y hy hdy ↦ ?_, fun m x hx hdx ⟨y, hy, hdy⟩ ↦ ?_⟩
  · -- Surjectivity on `H^m`
    obtain ⟨g, rfl⟩ := hy
    rw [DirectSum.lof_eq_of R (M := fun k ↦ ↥(HomogeneousMap B Q₂ (regularModule B) k)), groundDGM_of_d] at hdy
    have hdg : homogeneousMapDifferential B g = 0 :=
      DirectSum.of_injective (β := fun k ↦ ↥(HomogeneousMap B Q₂ (regularModule B) k)) (m + 1) (hdy.trans (map_zero _).symm)
    obtain ⟨G, hG⟩ := (homogeneousMapDifferential_eq_zero_iff_exists_hom_shift B Q₂ (regularModule B) m g).1 hdg
    let uK : regK U ⟶ (toHomotopyCategory U).obj (shift (TwistCol.module data) m) :=
      inv ((toHomotopyCategory U).map c) ≫ (toHomotopyCategory U).map (adjMap m G)
    obtain ⟨u, hu⟩ : ∃ u : regularModule U ⟶ shift (TwistCol.module data) m, (toHomotopyCategory U).map u = uK :=
      Quot.inductionOn uK fun k ↦ ⟨k, rfl⟩
    let x0 : (TwistCol.module data).M := u.toFun 1
    have hx0m : x0 ∈ (TwistCol.module data).grading m := by
      have := u.map_grading 0 1 (SetLike.one_mem_graded U.grading)
      change u.toFun 1 ∈ (TwistCol.module data).grading (0 + m) at this; rwa [zero_add] at this
    have hx0d : (TwistCol.module data).d x0 = 0 := by
      have := LinearMap.congr_fun u.map_d 1
      change u.toFun (U.d 1) = (m.negOnePow : ℤ) • (TwistCol.module data).d x0 at this
      rw [U.d_one, map_zero] at this
      have := congrArg ((m.negOnePow : ℤ) • ·) this.symm
      simpa [Units.smul_def, smul_smul, ede_negOnePow_sq] using this
    have hu_eq : u = mkU m x0 hx0m hx0d := DifferentialGradedModule.Hom.ext (LinearMap.ext fun r ↦ by
      have := u.map_smul 1 r
      change u.toFun (op r • (1 : U.A)) = op r • x0 at this
      rwa [show op r • (1 : U.A) = r from one_mul r] at this)
    have hA0_eq : (toHomotopyCategory B).map (mkA0 m x0 hx0m hx0d) = (toHomotopyCategory B).map G :=
      hadj_inj m _ _ (by rw [hadj_mkA0 m x0 hx0m hx0d, ← hu_eq, Functor.map_comp, hu]; simp [uK])
    obtain ⟨k, hk⟩ := (toHomotopyCategory_map_eq_iff_exists_homogeneousMapDifferential B
      (show (mkA0 m x0 hx0m hx0d).toFun = (⟨(mkA0 m x0 hx0m hx0d).toFun,
        (mkA0 m x0 hx0m hx0d).map_grading, fun a z ↦ (mkA0 m x0 hx0m hx0d).map_smul z a⟩ :
        HomogeneousMap B Q₂ (regularModule B) m).val from rfl) hG).1 hA0_eq
    let FB := fun r ↦ ↥(HomogeneousMap B Q₂ (regularModule B) r)
    refine ⟨x0, DirectSum.of FB (m - 1) k, hx0m, hx0d, ⟨k, by rw [DirectSum.lof_eq_of R (M := FB)]⟩, ?_⟩
    rw [groundDGM_of_d, DirectSum.lof_eq_of R (M := FB)]
    change DirectSum.of FB (m - 1 + 1) _ =
      (show ⨁ i, FB i from (homDGMPrecomp q₂).toFun ((alpha0 data).toFun x0)) - DirectSum.of FB m g
    rw [alpha0_of_mem data hx0m, homDGMPrecomp_of, ← map_sub (DirectSum.of FB m)]
    have hcast : ∀ {a b : ℤ} (hab : a = b) (u : FB a) (v : FB b),
        u.val = v.val → DirectSum.of FB a u = DirectSum.of FB b v := by rintro a _ rfl u v huv; exact congrArg _ (Subtype.ext huv)
    exact hcast (sub_add_cancel m 1) _ _ hk
  · -- Injectivity on `H^{m+1}`
    obtain ⟨k, rfl⟩ := hy
    let x' : (TwistCol.module data).M := x
    have hx' : x' ∈ (TwistCol.module data).grading (m + 1) := hx
    have hdx' : (TwistCol.module data).d x' = 0 := hdx
    rw [DirectSum.lof_eq_of R (M := fun r ↦ ↥(HomogeneousMap B Q₂ (regularModule B) r)), groundDGM_of_d] at hdy
    change _ = (homDGMPrecomp q₂).toFun ((alpha0 data).toFun x') at hdy
    rw [alpha0_of_mem data hx', homDGMPrecomp_of] at hdy
    have hdk := DirectSum.of_injective (β := fun r ↦ ↥(HomogeneousMap B Q₂ (regularModule B) r)) (m + 1) hdy
    let k' : HomogeneousMap B Q₂ (regularModule B) (m + 1 - 1) := homogeneousMapCongr (add_sub_cancel_right m 1).symm k
    have hA0_zero : (toHomotopyCategory B).map (mkA0 (m + 1) x' hx' hdx') = (toHomotopyCategory B).map 0 :=
      (toHomotopyCategory_map_eq_iff_exists_homogeneousMapDifferential B
        (show (mkA0 (m + 1) x' hx' hdx').toFun = (⟨(mkA0 (m + 1) x' hx' hdx').toFun,
          (mkA0 (m + 1) x' hx' hdx').map_grading, fun a z ↦ (mkA0 (m + 1) x' hx' hdx').map_smul z a⟩ :
          HomogeneousMap B Q₂ (regularModule B) (m + 1)).val from rfl)
        (show (0 : Q₂ ⟶ shift (regularModule B) (m + 1)).toFun = (0 : HomogeneousMap B Q₂ (regularModule B) (m + 1)).val from rfl)).2
        ⟨k', LinearMap.ext fun z ↦ by
          change (regularModule B).d (k.val z) - DifferentialGraded.gradedSign R (m + 1 - 1) • k.val (Q₂.d z) =
            (alpha0Deg data (m + 1) ⟨x', hx'⟩).val (q₂.toFun z) - 0
          rw [add_sub_cancel_right, sub_zero]
          exact LinearMap.congr_fun (congrArg Subtype.val hdk) z⟩
    have hcu0 : (toHomotopyCategory U).map (c ≫ mkU (m + 1) x' hx' hdx') = 0 := by
      have h1 := Quotient.adjunctionOfSquares_homEquiv_symm (homotopyRel B) (homotopyRel U)
        (tensorCompFunctor_adj_homModuleFunctor ME) (tensorCompFunctor_quotient ME) eD.symm (mkA0 (m + 1) x' hx' hdx' ≫ (eEnd (m + 1)).hom)
      rw [← hadj_mkA0 (m + 1) x' hx' hdx']
      apply (cancel_epi ((tensorCompFunctor_quotient ME).inv.app Q₂)).1
      rw [Limits.comp_zero]
      refine h1.symm.trans ?_
      change ((adjK ME).homEquiv _ _).symm
        ((toHomotopyCategory B).map (mkA0 (m + 1) x' hx' hdx' ≫ (eEnd (m + 1)).hom) ≫ eD.inv.app _) = 0
      rw [Functor.map_comp, hA0_zero, Functor.map_zero, Limits.zero_comp, Limits.zero_comp,
        Adjunction.homEquiv_symm_apply, Functor.map_zero, Limits.zero_comp]
    have hu0 : (toHomotopyCategory U).map (mkU (m + 1) x' hx' hdx') = 0 :=
      (cancel_epi ((toHomotopyCategory U).map c)).1 (by rwa [← Functor.map_comp, Limits.comp_zero])
    obtain ⟨s0⟩ := (toHomotopyCategory_map_eq_zero_iff (mkU (m + 1) x' hx' hdx')).1 hu0
    refine ⟨((m + 1).negOnePow : ℤ) • s0.toLinearMap 1, zsmul_mem (show s0.toLinearMap 1 ∈ (TwistCol.module data).grading m by
      have := s0.map_grading 0 1 (SetLike.one_mem_graded U.grading)
      change s0.toLinearMap 1 ∈ (TwistCol.module data).grading (0 - 1 + (m + 1)) at this
      rwa [show (0 : ℤ) - 1 + (m + 1) = m by omega] at this) _, ?_⟩
    have hs := s0.homotopy_eq 1
    change (mkU (m + 1) x' hx' hdx').toFun 1 - 0 =
      ((m + 1).negOnePow : ℤ) • (TwistCol.module data).d (s0.toLinearMap 1) +
        (show (TwistCol.module data).M from s0.toLinearMap (U.d 1)) at hs
    rw [sub_zero, U.d_one, map_zero, add_zero] at hs
    change (TwistCol.module data).d (((m + 1).negOnePow : ℤ) • s0.toLinearMap 1) = x'
    rw [map_zsmul, ← hs]
    exact one_smul U.Aᵐᵒᵖ x'

end AlphaMorita

/-! ## Section 5: `homDualOpp`, `morita_opp_of_morita`, and `beta_quasiIso_of_morita` -/

section BetaMorita

variable {R : Type} [CommRing R]

/-- Degree-`(n, m)` action of `U` on `HomogeneousMap U Y (regularModule U)`. -/
def homDualOppActDeg {U : DifferentialGradedAlgebra.{0, 0} R}
    (Y : DifferentialGradedModule.{0, 0, 0} U) (n m : ℤ) (u : U.grading m)
    (f : HomogeneousMap U Y (regularModule U) n) :
    HomogeneousMap U Y (regularModule U) (n + m) :=
  ⟨{ toFun := fun y ↦ ((n * m).negOnePow : ℤ) • (u.1 * f.val y)
     map_add' := fun _ _ ↦ by rw [map_add, mul_add, smul_add]
     map_smul' := fun c _ ↦ by rw [RingHom.id_apply, map_smul, mul_smul_comm, smul_comm] },
   fun p y hy ↦ zsmul_mem (by
     have := SetLike.mul_mem_graded u.2 (f.property.1 p y hy)
     rwa [show m + (p + n) = p + (n + m) by ring] at this) _,
   fun a y ↦ by
     change ((n * m).negOnePow : ℤ) • (u.1 * f.val (op a • y)) = _ * a
     rw [f.property.2]; change _ = (((n * m).negOnePow : ℤ) • (u.1 * f.val y)) * a
     rw [smul_mul_assoc, mul_assoc]; rfl⟩

/-- `R`-linear action of `U.A` on `⨁ n, HomogeneousMap U Y (regularModule U) n`. -/
def homDualOppAct (U : DifferentialGradedAlgebra.{0, 0} R)
    (Y : DifferentialGradedModule.{0, 0, 0} U) :
    U.A →ₗ[R] Module.End R (⨁ n, ↥(HomogeneousMap U Y (regularModule U) n)) :=
  (DirectSum.toModule R ℤ (Module.End R (⨁ n, ↥(HomogeneousMap U Y (regularModule U) n))) fun m ↦
    { toFun := fun u ↦ DirectSum.toModule R ℤ (⨁ n, ↥(HomogeneousMap U Y (regularModule U) n)) fun n ↦
        (DirectSum.lof R ℤ (fun k ↦ ↥(HomogeneousMap U Y (regularModule U) k)) (n + m)).comp
          ({ toFun := homDualOppActDeg Y n m u
             map_add' := fun f₁ f₂ ↦ Subtype.ext (LinearMap.ext fun y ↦ by
               change ((n * m).negOnePow : ℤ) • (u.1 * (f₁.val y + f₂.val y)) =
                 ((n * m).negOnePow : ℤ) • (u.1 * f₁.val y) + ((n * m).negOnePow : ℤ) • (u.1 * f₂.val y)
               rw [mul_add, smul_add])
             map_smul' := fun c f ↦ Subtype.ext (LinearMap.ext fun y ↦ by
               change ((n * m).negOnePow : ℤ) • (u.1 * (c • f.val y)) = c • (((n * m).negOnePow : ℤ) • (u.1 * f.val y))
               rw [mul_smul_comm, smul_comm]) } :
            ↥(HomogeneousMap U Y (regularModule U) n) →ₗ[R] ↥(HomogeneousMap U Y (regularModule U) (n + m)))
      map_add' := fun u₁ u₂ ↦ DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun f ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.toModule_lof, ← map_add]
        exact congrArg _ (Subtype.ext (LinearMap.ext fun y ↦ by
          change ((n * m).negOnePow : ℤ) • ((u₁.1 + u₂.1) * f.val y) =
            ((n * m).negOnePow : ℤ) • (u₁.1 * f.val y) + ((n * m).negOnePow : ℤ) • (u₂.1 * f.val y)
          rw [add_mul, smul_add]))
      map_smul' := fun c u ↦ DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun f ↦ by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, DirectSum.toModule_lof, ← map_smul]
        exact congrArg _ (Subtype.ext (LinearMap.ext fun y ↦ by
          change ((n * m).negOnePow : ℤ) • ((c • u.1) * f.val y) = ((n * m).negOnePow : ℤ) • (u.1 * (c • f.val y))
          rw [smul_mul_assoc, mul_smul_comm])) }).comp
    (DirectSum.decomposeLinearEquiv U.grading).toLinearMap

lemma homDualOppAct_of {U : DifferentialGradedAlgebra.{0, 0} R}
    (Y : DifferentialGradedModule.{0, 0, 0} U) {n m : ℤ} {u : U.A} (hu : u ∈ U.grading m)
    (f : HomogeneousMap U Y (regularModule U) n) :
    homDualOppAct U Y u (DirectSum.of (fun k ↦ ↥(HomogeneousMap U Y (regularModule U) k)) n f) =
      DirectSum.of (fun k ↦ ↥(HomogeneousMap U Y (regularModule U) k)) (n + m) (homDualOppActDeg Y n m ⟨u, hu⟩ f) := by
  let F := fun k ↦ ↥(HomogeneousMap U Y (regularModule U) k)
  let G := fun i ↦ ↥(U.grading i)
  let ψ : (m' : ℤ) → G m' →ₗ[R] Module.End R (⨁ k, F k) := fun m' ↦
    { toFun := fun v ↦ DirectSum.toModule R ℤ (⨁ k, F k) fun n' ↦
        (DirectSum.lof R ℤ F (n' + m')).comp
          ({ toFun := homDualOppActDeg Y n' m' v
             map_add' := fun f₁ f₂ ↦ Subtype.ext (LinearMap.ext fun y ↦ by
               change ((n' * m').negOnePow : ℤ) • (v.1 * (f₁.val y + f₂.val y)) =
                 ((n' * m').negOnePow : ℤ) • (v.1 * f₁.val y) + ((n' * m').negOnePow : ℤ) • (v.1 * f₂.val y)
               rw [mul_add, smul_add])
             map_smul' := fun c f ↦ Subtype.ext (LinearMap.ext fun y ↦ by
               change ((n' * m').negOnePow : ℤ) • (v.1 * (c • f.val y)) = c • (((n' * m').negOnePow : ℤ) • (v.1 * f.val y))
               rw [mul_smul_comm, smul_comm]) } : F n' →ₗ[R] F (n' + m'))
      map_add' := fun u₁ u₂ ↦ DirectSum.linearMap_ext R fun n' ↦ LinearMap.ext fun f' ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.toModule_lof, ← map_add]
        exact congrArg _ (Subtype.ext (LinearMap.ext fun y ↦ by
          change ((n' * m').negOnePow : ℤ) • ((u₁.1 + u₂.1) * f'.val y) =
            ((n' * m').negOnePow : ℤ) • (u₁.1 * f'.val y) + ((n' * m').negOnePow : ℤ) • (u₂.1 * f'.val y)
          rw [add_mul, smul_add]))
      map_smul' := fun c v ↦ DirectSum.linearMap_ext R fun n' ↦ LinearMap.ext fun f' ↦ by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, DirectSum.toModule_lof, ← map_smul]
        exact congrArg _ (Subtype.ext (LinearMap.ext fun y ↦ by
          change ((n' * m').negOnePow : ℤ) • ((c • v.1) * f'.val y) = ((n' * m').negOnePow : ℤ) • (v.1 * (c • f'.val y))
          rw [smul_mul_assoc, mul_smul_comm])) }
  have h1 : homDualOppAct U Y u = DirectSum.toModule R ℤ (Module.End R (⨁ k, F k)) ψ (DirectSum.lof R ℤ G m ⟨u, hu⟩) := by
    dsimp only [homDualOppAct]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_of_mem U.grading hu, ← DirectSum.lof_eq_of R (M := G)]
  rw [h1, DirectSum.toModule_lof (M := G) (N := Module.End R (⨁ k, F k)) (φ := ψ) R m ⟨u, hu⟩]
  dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← DirectSum.lof_eq_of R (M := F)]
  exact DirectSum.toModule_lof (M := F) R n f

lemma homDualOpp_leibniz (U : DifferentialGradedAlgebra.{0, 0} R)
    (Y : DifferentialGradedModule.{0, 0, 0} U) (n m : ℤ)
    (f : HomogeneousMap U Y (regularModule U) n) {a : (oppAlgebra U).A}
    (ha : a ∈ (oppAlgebra U).grading m) :
    (homDGM U Y (regularModule U)).d (homDualOppAct U Y ((opposite R U).equiv a)
        (DirectSum.of (fun k ↦ ↥(HomogeneousMap U Y (regularModule U) k)) n f)) =
      homDualOppAct U Y ((opposite R U).equiv a) ((homDGM U Y (regularModule U)).d
        (DirectSum.of (fun k ↦ ↥(HomogeneousMap U Y (regularModule U) k)) n f)) +
        (n.negOnePow : ℤ) • homDualOppAct U Y ((opposite R U).equiv ((oppAlgebra U).d a))
          (DirectSum.of (fun k ↦ ↥(HomogeneousMap U Y (regularModule U) k)) n f) := by
  let F := fun k ↦ ↥(HomogeneousMap U Y (regularModule U) k)
  have hof_eq : ∀ {p q : ℤ} (h : p = q) (u : F p) (v : F q), u.val = v.val →
      DirectSum.of F p u = DirectSum.of F q v := by rintro p _ rfl u v huv; exact congrArg _ (Subtype.ext huv)
  have hu := ((opposite R U).mem_grading_iff m a).mp ha
  have hda : (opposite R U).equiv ((oppAlgebra U).d a) = U.d ((opposite R U).equiv a) := by
    have := lo_d U ((opposite R U).equiv a)
    change (oppAlgebra U).d ((opposite R U).equiv.symm ((opposite R U).equiv a)) = _ at this
    rw [(opposite R U).equiv.symm_apply_apply] at this
    rw [this, equiv_lo]
  let g1 := homDualOppActDeg Y (n + 1) m ⟨(opposite R U).equiv a, hu⟩ (homogeneousMapDifferentialₗ U n f)
  let g2 := (n.negOnePow : ℤ) • homDualOppActDeg Y n (m + 1) ⟨U.d ((opposite R U).equiv a), U.d_mem m _ hu⟩ f
  have hg1 : g1.val ∈ HomogeneousMap U Y (regularModule U) (n + m + 1) := by
    let u := g1.val; have hu1 : u ∈ HomogeneousMap U Y (regularModule U) (n + 1 + m) := g1.property
    rwa [show n + 1 + m = n + m + 1 by ring] at hu1
  have hg2 : g2.val ∈ HomogeneousMap U Y (regularModule U) (n + m + 1) := by
    let u := g2.val; have hu2 : u ∈ HomogeneousMap U Y (regularModule U) (n + (m + 1)) := g2.property
    rwa [show n + (m + 1) = n + m + 1 by ring] at hu2
  rw [hda, homDualOppAct_of Y hu, groundDGM_of_d, groundDGM_of_d, homDualOppAct_of Y hu,
    homDualOppAct_of Y (U.d_mem m _ hu), ← map_zsmul (DirectSum.of F (n + (m + 1))),
    hof_eq (show n + 1 + m = n + m + 1 by ring) g1 ⟨g1.val, hg1⟩ rfl,
    hof_eq (show n + (m + 1) = n + m + 1 by ring) g2 ⟨g2.val, hg2⟩ rfl,
    ← map_add (DirectSum.of F (n + m + 1))]
  refine congrArg (DirectSum.of F (n + m + 1)) (Subtype.ext (LinearMap.ext fun y ↦ ?_))
  change U.d (((n * m).negOnePow : ℤ) • ((opposite R U).equiv a * f.val y)) -
      DifferentialGraded.gradedSign R (n + m) • (((n * m).negOnePow : ℤ) • ((opposite R U).equiv a * f.val (Y.d y))) =
    (((n + 1) * m).negOnePow : ℤ) • ((opposite R U).equiv a * (U.d (f.val y) - DifferentialGraded.gradedSign R n • f.val (Y.d y))) +
      (n.negOnePow : ℤ) • (((n * (m + 1)).negOnePow : ℤ) • (U.d ((opposite R U).equiv a) * f.val y))
  simp only [map_zsmul, DGA.leibniz_left U hu, ede_gradedSign_smul, smul_add, smul_sub,
    mul_sub, mul_smul_comm, smul_smul, ede_negOnePow_mul]
  have h1 : (((n * m).negOnePow : ℤ)) = ((n + n * (m + 1)).negOnePow : ℤ) := ede_negOnePow_eq ⟨-n, by ring⟩
  have h2 : (((n * m + m).negOnePow : ℤ)) = (((n + 1) * m).negOnePow : ℤ) := ede_negOnePow_eq ⟨0, by ring⟩
  have h3 : (((n + m + n * m).negOnePow : ℤ)) = (((n + 1) * m + n).negOnePow : ℤ) := ede_negOnePow_eq ⟨0, by ring⟩
  rw [h1, h2, h3]; abel

/-- `homDGM U Y (regularModule U)` equipped with its canonical right DG `oppAlgebra U`-module
structure `(f ◂ lo u) y := (-1)^{|f| |u|} u * f y`. -/
def homDualOpp (U : DifferentialGradedAlgebra.{0, 0} R)
    (Y : DifferentialGradedModule.{0, 0, 0} U) :
    DifferentialGradedModule.{0, 0, 0} (oppAlgebra U) :=
  let F := fun n ↦ ↥(HomogeneousMap U Y (regularModule U) n)
  let M0 := homDGM U Y (regularModule U)
  let actDeg := homDualOppActDeg Y
  let actU := homDualOppAct U Y
  have hact_of : ∀ {n m : ℤ} {u : U.A} (hu : u ∈ U.grading m) (f : F n),
      actU u (DirectSum.of F n f) = DirectSum.of F (n + m) (actDeg n m ⟨u, hu⟩ f) := homDualOppAct_of Y
  have hof_eq : ∀ {a b : ℤ} (h : a = b) (u : F a) (v : F b), u.val = v.val →
      DirectSum.of F a u = DirectSum.of F b v := by rintro a _ rfl u v huv; exact congrArg _ (Subtype.ext huv)
  letI : Module (oppAlgebra U).Aᵐᵒᵖ (⨁ n, F n) :=
    { smul := fun a z ↦ actU ((opposite R U).equiv a.unop) z
      one_smul := fun z ↦ by
        change actU ((opposite R U).equiv 1) z = z; rw [(opposite R U).map_one]
        induction z using DirectSum.induction_on with
        | zero => simp | add _ _ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | of n f =>
          rw [hact_of (SetLike.one_mem_graded U.grading)]
          exact hof_eq (add_zero n) _ _ (LinearMap.ext fun y ↦ by
            change ((n * 0).negOnePow : ℤ) • ((1 : U.A) * f.val y) = f.val y
            simp)
      mul_smul := fun a b z ↦ by
        change actU ((opposite R U).equiv (b.unop * a.unop)) z = actU ((opposite R U).equiv a.unop) (actU ((opposite R U).equiv b.unop) z)
        set a0 := (opposite R U).equiv a.unop; set b0 := (opposite R U).equiv b.unop
        rw [show b.unop = lo U b0 from ((opposite R U).equiv.symm_apply_apply b.unop).symm,
          show a.unop = lo U a0 from ((opposite R U).equiv.symm_apply_apply a.unop).symm]
        induction a0 using DirectSum.Decomposition.inductionOn U.grading with
        | zero => simp | add _ _ h₁ h₂ => simp [map_add, mul_add, h₁, h₂]
        | @homogeneous k a1 =>
        induction b0 using DirectSum.Decomposition.inductionOn U.grading with
        | zero => simp | add _ _ h₁ h₂ => simp [map_add, add_mul, h₁, h₂]
        | @homogeneous m b1 =>
        rw [lo_mul U b1.2 a1.2, Units.smul_def, map_zsmul, equiv_lo, actU.map_smul_of_tower]
        induction z using DirectSum.induction_on with
        | zero => simp | add _ _ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | of n f =>
          change ((m * k).negOnePow : ℤ) • (actU (a1.1 * b1.1) (DirectSum.of F n f)) = _
          rw [hact_of (SetLike.mul_mem_graded a1.2 b1.2), hact_of b1.2, hact_of a1.2, ← map_zsmul (DirectSum.of F (n + (k + m)))]
          refine hof_eq (by ring) _ _ (LinearMap.ext fun y ↦ ?_)
          change ((m * k).negOnePow : ℤ) • (((n * (k + m)).negOnePow : ℤ) • ((a1.1 * b1.1) * f.val y)) =
            (((n + m) * k).negOnePow : ℤ) • (a1.1 * (((n * m).negOnePow : ℤ) • (b1.1 * f.val y)))
          rw [mul_smul_comm, smul_smul, smul_smul, mul_assoc, ede_negOnePow_mul, ede_negOnePow_mul]
          exact congrArg (· • _) (ede_negOnePow_eq ⟨0, by ring⟩)
      smul_zero := fun a ↦ map_zero _
      smul_add := fun a x y ↦ map_add _ x y
      add_smul := fun a b z ↦ by
        change actU ((opposite R U).equiv (a.unop + b.unop)) z = actU _ z + actU _ z
        rw [map_add, map_add, LinearMap.add_apply]
      zero_smul := fun z ↦ by
        change actU ((opposite R U).equiv 0) z = 0
        rw [map_zero, map_zero, LinearMap.zero_apply] }
  letI : IsScalarTower R (oppAlgebra U).Aᵐᵒᵖ (⨁ n, F n) := ⟨fun c a z ↦ by
    change actU ((opposite R U).equiv (c • a.unop)) z = c • actU ((opposite R U).equiv a.unop) z
    rw [map_smul, map_smul]; rfl⟩
  { M := ⨁ n, F n, grading := M0.grading, decomposition := M0.decomposition, d := M0.d, d_comp_d := M0.d_comp_d, d_mem := M0.d_mem
    smul_mem := fun n m z a hz ha ↦ by
      obtain ⟨f, rfl⟩ := hz
      have hu := ((opposite R U).mem_grading_iff m a).mp ha
      exact ⟨actDeg n m ⟨(opposite R U).equiv a, hu⟩ f, by
        change DirectSum.of F (n + m) (actDeg n m ⟨(opposite R U).equiv a, hu⟩ f) =
          actU ((opposite R U).equiv a) (DirectSum.of F n f)
        exact (hact_of hu f).symm⟩
    leibniz := fun n m z a hz ha ↦ by
      obtain ⟨f, rfl⟩ := hz
      exact homDualOpp_leibniz U Y n m f ha }

private lemma homDualOpp_smul_of {U : DifferentialGradedAlgebra.{0, 0} R}
    (Y : DifferentialGradedModule.{0, 0, 0} U)
    {n m : ℤ} (f : HomogeneousMap U Y (regularModule U) n)
    {a : (oppAlgebra U).A} (ha : a ∈ (oppAlgebra U).grading m)
    {z : (homDualOpp U Y).M}
    (hz : z = DirectSum.of (fun k ↦ ↥(HomogeneousMap U Y (regularModule U) k)) n f) :
    op a • z =
      DirectSum.of (fun k ↦ ↥(HomogeneousMap U Y (regularModule U) k)) (n + m)
        ⟨{ toFun := fun y ↦ ((n * m).negOnePow : ℤ) • ((opposite R U).equiv a * f.val y)
           map_add' := fun _ _ ↦ by rw [map_add, mul_add, smul_add]
           map_smul' := fun c _ ↦ by rw [RingHom.id_apply, map_smul, mul_smul_comm, smul_comm] },
         fun p y hy ↦ zsmul_mem (by
           have := SetLike.mul_mem_graded (((opposite R U).mem_grading_iff m a).mp ha) (f.property.1 p y hy)
           rwa [show m + (p + n) = p + (n + m) by ring] at this) _,
         fun b y ↦ by
           change ((n * m).negOnePow : ℤ) • ((opposite R U).equiv a * f.val (op b • y)) = _ * b
           rw [f.property.2]; change _ = (((n * m).negOnePow : ℤ) • ((opposite R U).equiv a * f.val y)) * b
           rw [smul_mul_assoc, mul_assoc]; rfl⟩ := by
  subst hz
  exact homDualOppAct_of Y (((opposite R U).mem_grading_iff m a).mp ha) f

/-- `homDualOpp U` preserves homotopies (contravariantly). -/
private def homDualOppMap {U : DifferentialGradedAlgebra.{0, 0} R}
    {Y₁ Y₂ : DifferentialGradedModule.{0, 0, 0} U} (f : Y₁ ⟶ Y₂) :
    homDualOpp U Y₂ ⟶ homDualOpp U Y₁ :=
  { toFun := (homDGMPrecomp (P := regularModule U) f).toFun
    map_smul := fun z a ↦ by
      induction z using DirectSum.induction_on with
      | zero => simp | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
      | of n g =>
        induction a using DirectSum.Decomposition.inductionOn (oppAlgebra U).grading with
        | zero => simp | add _ _ h₁ h₂ => simp [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
        | @homogeneous m a =>
          let z0 : (homDualOpp U Y₂).M := DirectSum.of (fun k ↦ ↥(HomogeneousMap U Y₂ (regularModule U) k)) n g
          let w0 : (homDualOpp U Y₁).M := (homDGMPrecomp (P := regularModule U) f).toFun z0
          change (homDGMPrecomp (P := regularModule U) f).toFun (op a.1 • z0) = op a.1 • w0
          rw [homDualOpp_smul_of Y₂ g a.2 rfl, homDGMPrecomp_of f (n + m),
            homDualOpp_smul_of Y₁ _ a.2 (homDGMPrecomp_of f n g)]; rfl
    map_grading := (homDGMPrecomp f).map_grading
    map_d := (homDGMPrecomp f).map_d }

private def homDualOpp_iso_reg (U : DifferentialGradedAlgebra.{0, 0} R) :
    homDualOpp U (regularModule U) ≅ regularModule (oppAlgebra U) :=
  let e := homRegIso U (regularModule U)
  Hom.isoOfBijective
    { toFun := (opposite R U).equiv.symm.toLinearMap.comp e.hom.toFun
      map_smul := fun z a ↦ by
        induction z using DirectSum.induction_on with
        | zero => simp | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
        | of n f =>
        induction a using DirectSum.Decomposition.inductionOn (oppAlgebra U).grading with
        | zero => simp | add _ _ h₁ h₂ => simp [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
        | @homogeneous m a =>
          have hu := ((opposite R U).mem_grading_iff m a.1).mp a.2
          have hf1 : f.val 1 ∈ U.grading n := by have := f.property.1 0 1 (SetLike.one_mem_graded U.grading); rwa [zero_add] at this
          have hlo : lo U ((opposite R U).equiv a.1) = a.1 := (opposite R U).equiv.symm_apply_apply a.1
          let F0 := fun r ↦ ↥(HomogeneousMap U (regularModule U) (regularModule U) r)
          have he_of : ∀ (k : ℤ) (g : F0 k), e.hom.toFun (DirectSum.of F0 k g) = g.val 1 := fun k g ↦ by
            dsimp only [e, homRegIso, Hom.isoOfBijective]; rw [← DirectSum.lof_eq_of R (M := F0)]
            exact DirectSum.toModule_lof (M := F0) R k g
          let z0 : (homDualOpp U (regularModule U)).M := DirectSum.of F0 n f
          change lo U (e.hom.toFun (op a.1 • z0)) = lo U (e.hom.toFun z0) * a.1
          rw [homDualOpp_smul_of (regularModule U) f a.2 rfl, he_of, he_of]
          change lo U (((n * m).negOnePow : ℤ) • ((opposite R U).equiv a.1 * f.val 1)) = lo U (f.val 1) * a.1
          rw [show lo U (f.val 1) * a.1 = lo U (f.val 1) * lo U ((opposite R U).equiv a.1) from congrArg _ hlo.symm,
            lo_mul U hf1 hu, map_zsmul, Units.smul_def]
      map_grading := fun n z hz ↦ lo_mem U (e.hom.map_grading n z hz)
      map_d := LinearMap.ext fun z ↦
        (congrArg (lo U) (LinearMap.congr_fun e.hom.map_d z)).trans (lo_d U _).symm }
    ((opposite R U).equiv.symm.bijective.comp (dgm_iso_bijective e))

private def homDualOpp_iso_twistCol {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α) :
    homDualOpp U (TwistCol.module data) ≅ TwistCol.module (twistColDataOpp data) := by
  let d' := twistColDataOpp data
  let F := fun n ↦ ↥(HomogeneousMap U (TwistCol.module data) (regularModule U) n)
  let fwd : (homDualOpp U (TwistCol.module data)).M →ₗ[R] (TwistCol.module d').M :=
    (rowModToOppIso data).hom.toFun.comp (DirectSum.toModule R ℤ (rowMod data).M fun n ↦
      ((rowMod data).grading n).subtype.comp
        ({ toFun := fun (g : F n) ↦ ⟨⟨fun a ↦ g.val (TwistCol.gen data a), fun a ↦ by
              have := g.property.2 (data.f a) (TwistCol.gen data a)
              change g.val (op (data.f a) • TwistCol.gen data a) = g.val (TwistCol.gen data a) * data.f a at this
              have hf : op (data.f a) • TwistCol.gen data a = TwistCol.gen data a := (TwistCol.basis data).gen_f a
              rw [← this, hf]⟩, fun a ↦ by
            have := g.property.1 (data.deg a) (TwistCol.gen data a) ((TwistCol.basis data).gen_mem a)
            rwa [add_comm] at this⟩
           map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : F n →ₗ[R] (rowMod data).grading n))
  have hbij : Function.Bijective fwd := by
    refine (dgm_iso_bijective (rowModToOppIso data)).comp ?_
    exact Function.bijective_iff_has_inverse.mpr ⟨(DirectSum.toModule R ℤ (⨁ k, F k) fun n ↦
      (DirectSum.lof R ℤ F n).comp
        ({ toFun := fun y ↦ ⟨{ toFun := fun x ↦ ∑ a, rowEnt data y.1 a * TwistCol.ent data x a
                               map_add' := fun _ _ ↦ by simp only [TwistCol.ent_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
                               map_smul' := fun c _ ↦ by rw [RingHom.id_apply, Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ ↦ mul_smul_comm c _ _ },
             fun p x hx ↦ Submodule.sum_mem _ fun a _ ↦ by have := SetLike.mul_mem_graded (y.2 a) (hx a); rwa [show n + data.deg a + (p - data.deg a) = p + n by ring] at this,
             fun u x ↦ by change ∑ a, rowEnt data y.1 a * (TwistCol.ent data x a * u) = (∑ a, _) * u; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ (mul_assoc _ _ _).symm⟩
           map_add' := fun u v ↦ Subtype.ext (LinearMap.ext fun x ↦ by
             change ∑ a, (rowEnt data u.1 a + rowEnt data v.1 a) * TwistCol.ent data x a =
               (∑ a, rowEnt data u.1 a * TwistCol.ent data x a) + (∑ a, rowEnt data v.1 a * TwistCol.ent data x a)
             rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ ↦ add_mul _ _ _)
           map_smul' := fun c y ↦ Subtype.ext (LinearMap.ext fun x ↦ by
             change ∑ a, (c • rowEnt data y.1 a) * TwistCol.ent data x a = c • (∑ a, rowEnt data y.1 a * TwistCol.ent data x a)
             rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ ↦ smul_mul_assoc c _ _) } :
          (rowMod data).grading n →ₗ[R] F n)).comp
      (DirectSum.decomposeLinearEquiv (rowMod data).grading).toLinearMap, fun z ↦ by
      induction z using DirectSum.induction_on with
      | zero => simp | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | of n g =>
        have h1 : (DirectSum.toModule R ℤ (rowMod data).M fun k ↦ ((rowMod data).grading k).subtype.comp
            ({ toFun := fun (q : F k) ↦ ⟨⟨fun a ↦ q.val (TwistCol.gen data a), fun a ↦ by
                  have := q.property.2 (data.f a) (TwistCol.gen data a)
                  change q.val (op (data.f a) • TwistCol.gen data a) = q.val (TwistCol.gen data a) * data.f a at this
                  have hf : op (data.f a) • TwistCol.gen data a = TwistCol.gen data a := (TwistCol.basis data).gen_f a
                  rw [← this, hf]⟩, fun a ↦ by
                have := q.property.1 (data.deg a) (TwistCol.gen data a) ((TwistCol.basis data).gen_mem a)
                rwa [add_comm] at this⟩
               map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (funext fun _ ↦ rfl))
               map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (funext fun _ ↦ rfl)) } : F k →ₗ[R] (rowMod data).grading k))
            (DirectSum.of F n g) = ⟨fun a ↦ g.val (TwistCol.gen data a), fun a ↦ by
              have := g.property.2 (data.f a) (TwistCol.gen data a)
              change g.val (op (data.f a) • TwistCol.gen data a) = g.val (TwistCol.gen data a) * data.f a at this
              have hf : op (data.f a) • TwistCol.gen data a = TwistCol.gen data a := (TwistCol.basis data).gen_f a
              rw [← this, hf]⟩ := by
          rw [← DirectSum.lof_eq_of R (M := F)]; exact DirectSum.toModule_lof (M := F) R n g
        dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        erw [h1]
        rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (rowMod data).grading (fun a ↦ by
          have := g.property.1 (data.deg a) (TwistCol.gen data a) ((TwistCol.basis data).gen_mem a); rwa [add_comm] at this),
          ← DirectSum.lof_eq_of R (M := fun i ↦ ↥((rowMod data).grading i))]
        exact (DirectSum.toModule_lof (M := fun i ↦ ↥((rowMod data).grading i)) R n _).trans (congrArg (DirectSum.of F n) (Subtype.ext (LinearMap.ext fun x ↦ by
          change ∑ a, g.val (TwistCol.gen data a) * TwistCol.ent data x a = g.val x
          conv_rhs => rw [← (TwistCol.basis data).expand x, map_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by
            rw [g.property.2 ((TwistCol.basis data).coord a x) ((TwistCol.basis data).gen a)]; rfl))), fun y ↦ by
      induction y using DirectSum.Decomposition.inductionOn (rowMod data).grading with
      | zero => simp | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | @homogeneous n y =>
        dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe (rowMod data).grading y,
          ← DirectSum.lof_eq_of R (M := fun i ↦ ↥((rowMod data).grading i))]
        erw [DirectSum.toModule_lof (M := fun i ↦ ↥((rowMod data).grading i)) R n y]
        dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
        erw [DirectSum.toModule_lof (M := F) R n]
        refine Subtype.ext (funext fun a ↦ ?_)
        change ∑ i, rowEnt data y.1 i * TwistCol.ent data (TwistCol.gen data a) i = rowEnt data y.1 a
        rw [Finset.sum_eq_single a (fun i _ hi ↦ by rw [TwistCol.ent_gen, Pi.single_eq_of_ne hi, mul_zero]) (by simp),
          TwistCol.ent_gen, Pi.single_eq_same, rowEnt_f]⟩
  exact Hom.isoOfBijective
    { toFun := fwd
      map_smul := fun z a ↦ by
        induction z using DirectSum.induction_on with
        | zero => simp | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
        | of n g =>
        induction a using DirectSum.Decomposition.inductionOn (oppAlgebra U).grading with
        | zero => simp | add _ _ h₁ h₂ => simp [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
        | @homogeneous m a =>
          have hu := ((opposite R U).mem_grading_iff m a.1).mp a.2
          have hlo : lo U ((opposite R U).equiv a.1) = a.1 := (opposite R U).equiv.symm_apply_apply a.1
          refine TwistCol.ent_ext d' (funext fun b ↦ ?_)
          have hg_m : ∀ k, g.val (TwistCol.gen data k) ∈ U.grading (n + data.deg k) := fun k ↦ by
            have := g.property.1 (data.deg k) (TwistCol.gen data k) ((TwistCol.basis data).gen_mem k); rwa [add_comm] at this
          let z0 : (homDualOpp U (TwistCol.module data)).M := DirectSum.of F n g
          change TwistCol.ent d' (fwd (op a.1 • z0)) b = TwistCol.ent d' (op a.1 • fwd z0) b
          rw [homDualOpp_smul_of (TwistCol.module data) g a.2 rfl, TwistCol.ent_smul]
          have hfwd_of : ∀ (k : ℤ) (q : F k), fwd (DirectSum.of F k q) =
              (rowModToOppIso data).hom.toFun ⟨fun r ↦ q.val (TwistCol.gen data r), fun r ↦ by
                have := q.property.2 (data.f r) (TwistCol.gen data r)
                change q.val (op (data.f r) • TwistCol.gen data r) = q.val (TwistCol.gen data r) * data.f r at this
                have hf : op (data.f r) • TwistCol.gen data r = TwistCol.gen data r := (TwistCol.basis data).gen_f r
                rw [← this, hf]⟩ := fun k q ↦ by
            dsimp only [fwd]; exact congrArg (rowModToOppIso data).hom.toFun (by
              rw [← DirectSum.lof_eq_of R (M := F)]; exact DirectSum.toModule_lof R k q)
          rw [hfwd_of, hfwd_of]
          refine (rowModToOppIso_ent data (n := n + m) (show (⟨fun r ↦ _, _⟩ : (rowMod data).M) ∈ (rowMod data).grading (n + m) from fun r ↦ zsmul_mem (by
            have := SetLike.mul_mem_graded hu (hg_m r); rwa [show m + (n + data.deg r) = n + m + data.deg r by ring] at this) _) b).trans ?_
          rw [rowModToOppIso_ent data (n := n) (show (⟨fun r ↦ g.val (TwistCol.gen data r), _⟩ : (rowMod data).M) ∈ (rowMod data).grading n from hg_m) b]
          change ((data.deg b * (n + m + data.deg b)).negOnePow : ℤ) • lo U (((n * m).negOnePow : ℤ) • ((opposite R U).equiv a.1 * g.val (TwistCol.gen data b))) =
            (((data.deg b * (n + data.deg b)).negOnePow : ℤ) • lo U (g.val (TwistCol.gen data b))) * a.1
          rw [show _ * a.1 = (((data.deg b * (n + data.deg b)).negOnePow : ℤ) • lo U (g.val (TwistCol.gen data b))) * lo U ((opposite R U).equiv a.1) from congrArg _ hlo.symm,
            map_zsmul, smul_mul_assoc, lo_mul U (hg_m b) hu, Units.smul_def, smul_smul, smul_smul,
            ede_negOnePow_mul, ede_negOnePow_mul]
          exact congrArg (· • _) (ede_negOnePow_eq ⟨0, by ring⟩)
      map_grading := fun n z hz ↦ by
        obtain ⟨g, rfl⟩ := hz
        change fwd (DirectSum.of F n g) ∈ (TwistCol.module d').grading n
        refine (rowModToOppIso data).hom.map_grading n _ ?_
        have htm : (DirectSum.toModule R ℤ (rowMod data).M fun k ↦ ((rowMod data).grading k).subtype.comp
            ({ toFun := fun (q : F k) ↦ ⟨⟨fun a ↦ q.val (TwistCol.gen data a), fun a ↦ by
                  have := q.property.2 (data.f a) (TwistCol.gen data a)
                  change q.val (op (data.f a) • TwistCol.gen data a) = q.val (TwistCol.gen data a) * data.f a at this
                  have hf : op (data.f a) • TwistCol.gen data a = TwistCol.gen data a := (TwistCol.basis data).gen_f a
                  rw [← this, hf]⟩, fun a ↦ by
                have := q.property.1 (data.deg a) (TwistCol.gen data a) ((TwistCol.basis data).gen_mem a)
                rwa [add_comm] at this⟩
               map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (funext fun _ ↦ rfl)), map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (funext fun _ ↦ rfl)) } : F k →ₗ[R] (rowMod data).grading k))
            (DirectSum.lof R ℤ F n g) = ⟨fun a ↦ g.val (TwistCol.gen data a), fun a ↦ by
              have := g.property.2 (data.f a) (TwistCol.gen data a)
              change g.val (op (data.f a) • TwistCol.gen data a) = g.val (TwistCol.gen data a) * data.f a at this
              have hf : op (data.f a) • TwistCol.gen data a = TwistCol.gen data a := (TwistCol.basis data).gen_f a
              rw [← this, hf]⟩ := DirectSum.toModule_lof (M := F) R n g
        exact htm.symm ▸ fun k ↦ by
          have := g.property.1 (data.deg k) (TwistCol.gen data k) ((TwistCol.basis data).gen_mem k); rwa [add_comm] at this
      map_d := LinearMap.ext fun z ↦ by
        induction z using DirectSum.induction_on with
        | zero => simp | add _ _ h₁ h₂ => simp [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | of n g =>
          change fwd ((homDGM U (TwistCol.module data) (regularModule U)).d (DirectSum.of F n g)) =
            (TwistCol.module d').d (fwd (DirectSum.of F n g))
          have hfwd_of : ∀ (k : ℤ) (q : F k), fwd (DirectSum.of F k q) =
              (rowModToOppIso data).hom.toFun ⟨fun r ↦ q.val (TwistCol.gen data r), fun r ↦ by
                have := q.property.2 (data.f r) (TwistCol.gen data r)
                change q.val (op (data.f r) • TwistCol.gen data r) = q.val (TwistCol.gen data r) * data.f r at this
                have hf : op (data.f r) • TwistCol.gen data r = TwistCol.gen data r := (TwistCol.basis data).gen_f r
                rw [← this, hf]⟩ := fun k q ↦ congrArg (rowModToOppIso data).hom.toFun (by
              rw [← DirectSum.lof_eq_of R (M := F)]; exact DirectSum.toModule_lof R k q)
          rw [groundDGM_of_d, hfwd_of, hfwd_of]
          have hg_m : ∀ k, g.val (TwistCol.gen data k) ∈ U.grading (n + data.deg k) := fun k ↦ by
            have := g.property.1 (data.deg k) (TwistCol.gen data k) ((TwistCol.basis data).gen_mem k); rwa [add_comm] at this
          have hdg_m : ∀ k, (homogeneousMapDifferential U g).val (TwistCol.gen data k) ∈ U.grading (n + 1 + data.deg k) := fun k ↦ by
            have := (homogeneousMapDifferential U g).property.1 (data.deg k) (TwistCol.gen data k) ((TwistCol.basis data).gen_mem k); rwa [add_comm] at this
          have hdd := LinearMap.congr_fun (rowModToOppIso data).hom.map_d ⟨fun k ↦ g.val (TwistCol.gen data k), fun k ↦ by
            have := g.property.2 (data.f k) (TwistCol.gen data k)
            change g.val (op (data.f k) • TwistCol.gen data k) = g.val (TwistCol.gen data k) * data.f k at this
            have hf : op (data.f k) • TwistCol.gen data k = TwistCol.gen data k := (TwistCol.basis data).gen_f k
            rw [← this, hf]⟩
          refine TwistCol.ent_ext d' (funext fun b ↦ ?_)
          have hdd' : TwistCol.ent d' ((TwistCol.module d').d ((rowModToOppIso data).hom.toFun ⟨fun r ↦ g.val (TwistCol.gen data r), fun r ↦ by
              have := g.property.2 (data.f r) (TwistCol.gen data r)
              change g.val (op (data.f r) • TwistCol.gen data r) = g.val (TwistCol.gen data r) * data.f r at this
              have hf : op (data.f r) • TwistCol.gen data r = TwistCol.gen data r := (TwistCol.basis data).gen_f r
              rw [← this, hf]⟩)) b =
              TwistCol.ent d' ((rowModToOppIso data).hom.toFun ((rowMod data).d ⟨fun r ↦ g.val (TwistCol.gen data r), fun r ↦ by
              have := g.property.2 (data.f r) (TwistCol.gen data r)
              change g.val (op (data.f r) • TwistCol.gen data r) = g.val (TwistCol.gen data r) * data.f r at this
              have hf : op (data.f r) • TwistCol.gen data r = TwistCol.gen data r := (TwistCol.basis data).gen_f r
              rw [← this, hf]⟩)) b :=
            (congrArg (fun w ↦ TwistCol.ent d' w b) hdd).symm
          rw [hdd']; congr 2; refine Subtype.ext (funext fun b' ↦ ?_)
          let rg : (rowMod data).M := ⟨fun r ↦ g.val (TwistCol.gen data r), fun r ↦ by
            have := g.property.2 (data.f r) (TwistCol.gen data r)
            change g.val (op (data.f r) • TwistCol.gen data r) = g.val (TwistCol.gen data r) * data.f r at this
            have hf : op (data.f r) • TwistCol.gen data r = TwistCol.gen data r := (TwistCol.basis data).gen_f r
            rw [← this, hf]⟩
          refine Eq.trans ?_ (rowEnt_d_of_mem data (n := n) (show rg ∈ (rowMod data).grading n from hg_m) b').symm
          change U.d (g.val (TwistCol.gen data b')) - DifferentialGraded.gradedSign R n • g.val ((TwistCol.module data).d (TwistCol.gen data b')) = _
          rw [ede_gradedSign_smul, TwistCol.d_gen, map_sum]
          congr 2; refine Finset.sum_congr rfl fun a _ ↦ ?_
          exact g.property.2 (data.δ a b') (TwistCol.gen data a) } hbij

private def homDualOpp_shiftIso (U : DifferentialGradedAlgebra.{0, 0} R)
    (Y : DifferentialGradedModule.{0, 0, 0} U) (k : ℤ) :
    homDualOpp U (shift Y k) ≅ shift (homDualOpp U Y) (-k) :=
  let e := homDGMShiftIso U Y (regularModule U) k
  let fwd : homDualOpp U (shift Y k) ⟶ shift (homDualOpp U Y) (-k) :=
    { toFun := e.hom.toFun
      map_smul := fun z a ↦ by
        induction z using DirectSum.induction_on with
        | zero => simp | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
        | of n g =>
        induction a using DirectSum.Decomposition.inductionOn (oppAlgebra U).grading with
        | zero => simp | add _ _ h₁ h₂ => simp [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
        | @homogeneous m a =>
          let z0 : (homDualOpp U (shift Y k)).M :=
            DirectSum.of (fun r ↦ ↥(HomogeneousMap U (shift Y k) (regularModule U) r)) n g
          let w0 : (homDualOpp U Y).M := e.hom.toFun z0
          change e.hom.toFun (op a.1 • z0) = op a.1 • w0
          rw [homDualOpp_smul_of (shift Y k) g a.2 rfl]
          have hw0 : w0 = _ := homDGMShiftIso_of U Y (regularModule U) k n g
          rw [homDGMShiftIso_of, homDualOpp_smul_of Y _ a.2 hw0]
          have haux : ∀ {p q : ℤ} (hpq : p = q) (u : HomogeneousMap U Y (regularModule U) p)
              (v : HomogeneousMap U Y (regularModule U) q), u.val = v.val →
              DirectSum.of (fun r ↦ ↥(HomogeneousMap U Y (regularModule U) r)) p u =
                DirectSum.of (fun r ↦ ↥(HomogeneousMap U Y (regularModule U) r)) q v := by
            rintro p _ rfl u v huv; exact congrArg _ (Subtype.ext huv)
          refine haux (by ring) _ _ (LinearMap.ext fun y ↦ ?_)
          change (((n + m) * k).negOnePow : ℤ) • (((n * m).negOnePow : ℤ) • ((opposite R U).equiv a.1 * g.val y)) =
            (((n - k) * m).negOnePow : ℤ) • ((opposite R U).equiv a.1 * (((n * k).negOnePow : ℤ) • g.val y))
          rw [mul_smul_comm, smul_smul, smul_smul, ede_negOnePow_mul, ede_negOnePow_mul]
          exact congrArg (· • _) (ede_negOnePow_eq ⟨m * k, by ring⟩)
      map_grading := e.hom.map_grading
      map_d := e.hom.map_d }
  Hom.isoOfBijective fwd (dgm_iso_bijective e)

private lemma homDualOppMap_homotopic {U : DifferentialGradedAlgebra.{0, 0} R}
    {Y₁ Y₂ : DifferentialGradedModule.{0, 0, 0} U} {f₁ f₂ : Y₁ ⟶ Y₂} (hh : Homotopic f₁ f₂) :
    Homotopic (homDualOppMap f₁) (homDualOppMap f₂) := by
  obtain ⟨h⟩ := hh
  let F1 := fun k ↦ ↥(HomogeneousMap U Y₁ (regularModule U) k)
  let F2 := fun k ↦ ↥(HomogeneousMap U Y₂ (regularModule U) k)
  let sR : (homDGM U Y₂ (regularModule U)).M →ₗ[R] (homDGM U Y₁ (regularModule U)).M :=
    DirectSum.toModule R ℤ (⨁ k, F1 k) fun n ↦ (DirectSum.lof R ℤ F1 (n - 1)).comp
      ({ toFun := fun g ↦
          ⟨(DifferentialGraded.gradedSign R n) • (g.val.comp (h.toLinearMap.restrictScalars R)),
           fun i x hx ↦ Submodule.smul_mem _ _ (by
             have := g.property.1 (i - 1) (h.toLinearMap x) (h.map_grading i x hx)
             rwa [show i - 1 + n = i + (n - 1) by omega] at this),
           fun b x ↦ by
             change DifferentialGraded.gradedSign R n • g.val (h.toLinearMap (op b • x)) =
               op b • (DifferentialGraded.gradedSign R n • g.val (h.toLinearMap x))
             rw [h.toLinearMap.map_smul, g.property.2, smul_comm]⟩
         map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ smul_add _ _ _)
         map_smul' := fun c _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ smul_comm _ c _) } : F2 n →ₗ[R] F1 (n - 1))
  have hsR_of : ∀ (k : ℤ) (q : F2 k), sR (DirectSum.of F2 k q) = DirectSum.of F1 (k - 1)
      ⟨DifferentialGraded.gradedSign R k • (q.val.comp (h.toLinearMap.restrictScalars R)),
       fun i y hy ↦ Submodule.smul_mem _ _ (by
         have := q.property.1 (i - 1) (h.toLinearMap y) (h.map_grading i y hy)
         rwa [show i - 1 + k = i + (k - 1) by omega] at this),
       fun b y ↦ by
         change DifferentialGraded.gradedSign R k • q.val (h.toLinearMap (op b • y)) =
           op b • (DifferentialGraded.gradedSign R k • q.val (h.toLinearMap y))
         rw [h.toLinearMap.map_smul, q.property.2, smul_comm]⟩ := fun k q ↦ by
    rw [← DirectSum.lof_eq_of R (M := F2)]; exact DirectSum.toModule_lof R k q
  let sL : (homDualOpp U Y₂).M →ₗ[(oppAlgebra U).Aᵐᵒᵖ] (homDualOpp U Y₁).M :=
    { toFun := sR, map_add' := sR.map_add
      map_smul' := fun a z ↦ by
        induction a using MulOpposite.rec' with | h a0 =>
        induction a0 using DirectSum.Decomposition.inductionOn (oppAlgebra U).grading with
        | zero => simp | add _ _ h₁ h₂ => simp [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
        | @homogeneous m a1 =>
        induction z using DirectSum.induction_on with
        | zero => simp | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
        | of n g =>
          have haux : ∀ {p q : ℤ} (hpq : p = q) (u : F1 p) (v : F1 q), u.val = v.val →
              DirectSum.of F1 p u = DirectSum.of F1 q v := by rintro p _ rfl u v huv; exact congrArg _ (Subtype.ext huv)
          let z0 : (homDualOpp U Y₂).M := DirectSum.of F2 n g
          let w0 : (homDualOpp U Y₁).M := sR z0
          change (sR (op a1.1 • z0) : (homDualOpp U Y₁).M) = op a1.1 • w0
          rw [homDualOpp_smul_of Y₂ g a1.2 rfl, hsR_of (n + m), homDualOpp_smul_of Y₁ _ a1.2 (hsR_of n g)]
          refine haux (by ring) _ _ (LinearMap.ext fun y ↦ ?_)
          change DifferentialGraded.gradedSign R (n + m) • (((n * m).negOnePow : ℤ) • ((opposite R U).equiv a1.1 * g.val (h.toLinearMap y))) =
            (((n - 1) * m).negOnePow : ℤ) • ((opposite R U).equiv a1.1 * (DifferentialGraded.gradedSign R n • g.val (h.toLinearMap y)))
          rw [ede_gradedSign_smul, ede_gradedSign_smul, mul_smul_comm, smul_smul, smul_smul,
            ede_negOnePow_mul, ede_negOnePow_mul]
          exact congrArg (· • _) (ede_negOnePow_eq ⟨m, by ring⟩) }
  refine ⟨⟨sL, fun n z hz ↦ by
    obtain ⟨g, rfl⟩ := hz
    exact ⟨_, by
      change DirectSum.lof R ℤ F1 (n - 1) _ = sR (DirectSum.lof R ℤ F2 n g)
      rw [DirectSum.lof_eq_of R (M := F1), DirectSum.lof_eq_of R (M := F2)]
      exact (hsR_of n g).symm⟩,
    fun z ↦ ?_⟩⟩
  change (homDGMPrecomp (P := regularModule U) f₁).toFun z - (homDGMPrecomp (P := regularModule U) f₂).toFun z =
    (homDGM U Y₁ (regularModule U)).d (sR z) + sR ((homDGM U Y₂ (regularModule U)).d z)
  induction z using DirectSum.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add] at hu hv ⊢; rw [add_sub_add_comm, hu, hv]; abel
  | of n g =>
    have hcast : ∀ (a b : ℤ) (hab : a = b) (u : F1 a) (v : F1 b),
        u.val = v.val → DirectSum.of F1 a u = DirectSum.of F1 b v := by
      rintro a _ rfl u v huv; exact congrArg _ (Subtype.ext huv)
    rw [homDGMPrecomp_of, homDGMPrecomp_of, groundDGM_of_d, hsR_of n g, groundDGM_of_d, hsR_of (n + 1),
      hcast (n - 1 + 1) n (sub_add_cancel n 1) _ (homogeneousMapCongr (sub_add_cancel n 1) _) rfl,
      hcast (n + 1 - 1) n (add_sub_cancel_right n 1) _ (homogeneousMapCongr (add_sub_cancel_right n 1) _) rfl,
      ← map_sub (DirectSum.of F1 n), ← map_add (DirectSum.of F1 n)]
    refine congrArg _ (Subtype.ext (LinearMap.ext fun y ↦ ?_))
    change g.val (f₁.toFun y) - g.val (f₂.toFun y) =
      (U.d (DifferentialGraded.gradedSign R n • g.val (h.toLinearMap y)) -
        DifferentialGraded.gradedSign R (n - 1) • (DifferentialGraded.gradedSign R n • g.val (h.toLinearMap (Y₁.d y)))) +
      DifferentialGraded.gradedSign R (n + 1) •
        (U.d (g.val (h.toLinearMap y)) - DifferentialGraded.gradedSign R n • g.val (Y₂.d (h.toLinearMap y)))
    simp only [ede_gradedSign_smul, map_zsmul, smul_sub, smul_smul, ede_negOnePow_mul]
    have hhe := congrArg g.val (h.homotopy_eq y); rw [map_sub, map_add] at hhe
    rw [hhe,
      show (((n - 1 + n).negOnePow : ℤ)) = -1 from by rw [ede_negOnePow_eq (b := 1) ⟨n - 1, by ring⟩]; rfl,
      show (((n + 1 + n).negOnePow : ℤ)) = -1 from by rw [ede_negOnePow_eq (b := 1) ⟨n, by ring⟩]; rfl,
      show (((n + 1).negOnePow : ℤ)) = -(n.negOnePow : ℤ) from by rw [Int.negOnePow_succ]; simp,
      neg_smul, neg_smul, one_zsmul, neg_smul, one_zsmul, sub_neg_eq_add, sub_neg_eq_add]
    abel

private lemma isAdmissibleShortExact_homDualOpp (U : DifferentialGradedAlgebra.{0, 0} R)
    {K L M : DifferentialGradedModule.{0, 0, 0} U} {f : K ⟶ L} {g : L ⟶ M}
    (hses : IsAdmissibleShortExact f g) :
    IsAdmissibleShortExact (homDualOppMap g) (homDualOppMap f) := by
  obtain ⟨r, s, hrf, hgs, hgf, htot⟩ := exists_gradedSplit_of_admissible hses
  obtain ⟨rH, hrH_g, hrH_of⟩ := edq_homDGMPrecomp_split (P := regularModule U) r
  obtain ⟨sH, hsH_g, hsH_of⟩ := edq_homDGMPrecomp_split (P := regularModule U) s
  have hsmul_split : ∀ {N₁ N₂ : DifferentialGradedModule.{0, 0, 0} U} (φ : GradedHom N₁ N₂)
      (ψ : (homDGM U N₂ (regularModule U)).M →ₗ[R] (homDGM U N₁ (regularModule U)).M)
      (hψ : ∀ n u, ψ (DirectSum.of (fun k ↦ ↥(HomogeneousMap U N₂ (regularModule U) k)) n u) =
        DirectSum.of (fun k ↦ ↥(HomogeneousMap U N₁ (regularModule U) k)) n
          ⟨u.val.comp φ.toFun, fun i x hx ↦ u.property.1 i _ (φ.map_grading i x hx),
           fun a x ↦ by simp only [LinearMap.comp_apply, φ.map_smul, u.property.2]⟩),
      ∀ (z : (homDualOpp U N₂).M) (a : (oppAlgebra U).A),
        let w : (homDualOpp U N₁).M := ψ z
        (ψ (op a • z) : (homDualOpp U N₁).M) = op a • w := fun {N₁ N₂} φ ψ hψ z a ↦ by
    dsimp only
    induction z using DirectSum.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
    | of n u =>
    induction a using DirectSum.Decomposition.inductionOn (oppAlgebra U).grading with
    | zero => simp | add _ _ h₁ h₂ => simp [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
    | @homogeneous m a =>
      let z0 : (homDualOpp U N₂).M := DirectSum.of (fun k ↦ ↥(HomogeneousMap U N₂ (regularModule U) k)) n u
      let w0 : (homDualOpp U N₁).M := ψ z0
      change (ψ (op a.1 • z0) : (homDualOpp U N₁).M) = op a.1 • w0
      rw [homDualOpp_smul_of N₂ u a.2 rfl, hψ (n + m), homDualOpp_smul_of N₁ _ a.2 (hψ n u)]; rfl
  have hs_g : ∀ z, sH ((homDualOppMap g).toFun z) = z := fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | of n u => rw [show (homDualOppMap g).toFun _ = _ from homDGMPrecomp_of g n u, hsH_of]
                exact congrArg _ (Subtype.ext (LinearMap.ext fun x ↦ congrArg u.val (hgs x)))
  have hf_r : ∀ z, (homDualOppMap f).toFun (rH z) = z := fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | of n u => rw [hrH_of, show (homDualOppMap f).toFun _ = _ from homDGMPrecomp_of f n _]
                exact congrArg _ (Subtype.ext (LinearMap.ext fun x ↦ congrArg u.val (hrf x)))
  have hfg : ∀ z, (homDualOppMap f).toFun ((homDualOppMap g).toFun z) = 0 := fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | of n u => rw [show (homDualOppMap g).toFun _ = _ from homDGMPrecomp_of g n u,
                    show (homDualOppMap f).toFun _ = _ from homDGMPrecomp_of f n _]
                exact (congrArg _ (Subtype.ext (LinearMap.ext fun x ↦ by change u.val (g.toFun (f.toFun x)) = 0; rw [hgf, map_zero]))).trans (map_zero _)
  have htot' : ∀ z : (homDualOpp U L).M,
      (homDualOppMap g).toFun (sH z) + (show (homDualOpp U L).M from rH ((homDualOppMap f).toFun z)) = z := fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => simp | add _ _ h₁ h₂ => simp only [map_add]; rw [add_add_add_comm, h₁, h₂]
    | of n u =>
      rw [hsH_of, show (homDualOppMap g).toFun _ = _ from homDGMPrecomp_of g n _,
          show (homDualOppMap f).toFun _ = _ from homDGMPrecomp_of f n u, hrH_of, ← map_add (DirectSum.of _ n)]
      exact congrArg _ (Subtype.ext (LinearMap.ext fun x ↦ by
        change u.val (s.toFun (g.toFun x)) + u.val (f.toFun (r.toFun x)) = u.val x
        rw [← map_add, add_comm, htot]))
  exact
    { injective := fun x y h ↦ by simpa [hs_g] using congrArg sH h
      surjective := fun z ↦ ⟨rH z, hf_r z⟩
      exact := Submodule.ext fun y ↦ ⟨by rintro ⟨x, rfl⟩; exact hfg x,
        fun hy ↦ ⟨sH y, by conv_rhs => rw [← htot' y, show (homDualOppMap f).toFun y = 0 from hy, map_zero, add_zero]⟩⟩
      admissibleMono := ⟨⟨sH, hsmul_split s sH hsH_of, hsH_g⟩, hs_g⟩
      admissibleEpi := ⟨⟨rH, hsmul_split r rH hrH_of, hrH_g⟩, hf_r⟩ }

private lemma edq_isAdmissibleShortExact_tensorObj {A B : DifferentialGradedAlgebra.{0, 0} R}
    (N : Bimodule A B) {K L M : DifferentialGradedModule.{0, 0, 0} A} {f : K ⟶ L} {g : L ⟶ M}
    (hses : IsAdmissibleShortExact f g) :
    IsAdmissibleShortExact ((tensorCompFunctor N).map f) ((tensorCompFunctor N).map g) := by
  obtain ⟨r, s, hrf, hgs, hgf, htot⟩ := exists_gradedSplit_of_admissible hses
  let toH {X Y : DifferentialGradedModule.{0, 0, 0} A} (φ : GradedHom X Y) : HomogeneousMap A X Y 0 :=
    ⟨φ.toFun, fun i x hx ↦ by simpa [add_zero] using φ.map_grading i x hx, fun a x ↦ φ.map_smul x a⟩
  let liftG {X Y : DifferentialGradedModule.{0, 0, 0} A} (φ : HomogeneousMap A X Y 0) :
      GradedHom ((tensorCompFunctor N).obj X) ((tensorCompFunctor N).obj Y) :=
    let ψ := (tensorDGFunctor N).functor.map φ
    { toFun := ψ.val
      map_smul := fun x b ↦ ψ.property.2 b x
      map_grading := fun i x hx ↦ by
        have h1 : ψ.val x ∈ (tensorObj N Y).grading (i + 0) := ψ.property.1 i x hx
        rwa [add_zero] at h1 }
  have hcomp {X Y Z : DifferentialGradedModule.{0, 0, 0} A} (u : HomogeneousMap A X Y 0) (v : HomogeneousMap A Y Z 0)
      (w : HomogeneousMap A X Z 0) (h : ∀ x, v.val (u.val x) = w.val x) :
      ∀ x : (tensorObj N X).M, ((tensorDGFunctor N).functor.map v).val (((tensorDGFunctor N).functor.map u).val x) =
        ((tensorDGFunctor N).functor.map w).val x := fun x ↦ by
    have heq : (dgCategory A).comp (show (0 : ℤ) + 0 = 0 from rfl) v u = w := Subtype.ext (LinearMap.ext h)
    have hmc := (tensorDGFunctor N).functor.map_comp (show (0 : ℤ) + 0 = 0 from rfl) v u
    exact (LinearMap.congr_fun (congrArg Subtype.val hmc.symm) x).trans (by rw [heq])
  have hid {X : DifferentialGradedModule.{0, 0, 0} A} (x : (tensorObj N X).M) :
      ((tensorDGFunctor N).functor.map ((dgCategory A).id X)).val x = x :=
    LinearMap.congr_fun (congrArg Subtype.val ((tensorDGFunctor N).functor.map_id X)) x
  let rT := liftG (toH r); let sT := liftG (toH s)
  have hrfT : ∀ x, rT.toFun (((tensorCompFunctor N).map f).toFun x) = x := fun x ↦
    (hcomp (toH (Hom.toGradedHom f)) (toH r) ((dgCategory A).id K) hrf x).trans (hid x)
  have hgsT : ∀ y, ((tensorCompFunctor N).map g).toFun (sT.toFun y) = y := fun y ↦
    (hcomp (toH s) (toH (Hom.toGradedHom g)) ((dgCategory A).id M) hgs y).trans (hid y)
  have hgfT : ∀ x, ((tensorCompFunctor N).map g).toFun (((tensorCompFunctor N).map f).toFun x) = 0 := fun x ↦
    (hcomp (toH (Hom.toGradedHom f)) (toH (Hom.toGradedHom g)) 0 hgf x).trans (by
      have h0 : (tensorDGFunctor N).functor.map (0 : HomogeneousMap A K M 0) = 0 :=
        (tensorDGFunctor N).functor.map_zero
      rw [h0]; rfl)
  have htotT : ∀ y, ((tensorCompFunctor N).map f).toFun (rT.toFun y) + sT.toFun (((tensorCompFunctor N).map g).toFun y) = y := fun y ↦ by
    have h1 := hcomp (toH r) (toH (Hom.toGradedHom f)) ((dgCategory A).comp (show (0 : ℤ) + 0 = 0 from rfl) (toH (Hom.toGradedHom f)) (toH r)) (fun _ ↦ rfl) y
    have h2 := hcomp (toH (Hom.toGradedHom g)) (toH s) ((dgCategory A).comp (show (0 : ℤ) + 0 = 0 from rfl) (toH s) (toH (Hom.toGradedHom g))) (fun _ ↦ rfl) y
    have hsum : (dgCategory A).comp (show (0 : ℤ) + 0 = 0 from rfl) (toH (Hom.toGradedHom f)) (toH r) +
        (dgCategory A).comp (show (0 : ℤ) + 0 = 0 from rfl) (toH s) (toH (Hom.toGradedHom g)) = (dgCategory A).id L :=
      Subtype.ext (LinearMap.ext htot)
    change ((tensorDGFunctor N).functor.map (toH (Hom.toGradedHom f))).val (((tensorDGFunctor N).functor.map (toH r)).val y) +
      ((tensorDGFunctor N).functor.map (toH s)).val (((tensorDGFunctor N).functor.map (toH (Hom.toGradedHom g))).val y) = y
    rw [h1, h2]; exact (LinearMap.congr_fun (congrArg Subtype.val ((tensorDGFunctor N).functor.map_add _ _).symm) y).trans
      (by rw [hsum]; exact hid y)
  exact
    { injective := fun x y h ↦ by rw [← hrfT x, ← hrfT y, h]
      surjective := fun y ↦ ⟨sT.toFun y, hgsT y⟩
      exact := Submodule.ext fun y ↦ ⟨by rintro ⟨x, rfl⟩; exact hgfT x,
        fun hy ↦ ⟨rT.toFun y, by conv_rhs => rw [← htotT y, show ((tensorCompFunctor N).map g).toFun y = 0 from hy, map_zero, add_zero]⟩⟩
      admissibleMono := ⟨rT, hrfT⟩
      admissibleEpi := ⟨sT, hgsT⟩ }

/-- Opposite weak generation: if strictly weighted `data : TwistCol.Data U α` weakly generates
`D(U)`, then `twistColDataOpp data` weakly generates `D(oppAlgebra U)`. -/
theorem morita_opp_of_morita {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (w : α → ℕ) (hw : ∀ j i, data.δ j i ≠ 0 → w j < w i)
    (hgen : ∀ X : derivedCategory' U,
      (∀ (n : ℤ) (f : (toDerivedCategory' U).obj (TwistCol.module data) ⟶ X⟦n⟧), f = 0) → IsZero X) :
    ∀ X : derivedCategory' (oppAlgebra U),
      (∀ (n : ℤ) (f : (toDerivedCategory' (oppAlgebra U)).obj (TwistCol.module (twistColDataOpp data)) ⟶ X⟦n⟧), f = 0) →
        IsZero X := by
  let B := TwistEnd.dga data
  let ME := TwistEnd.bimodule data (DifferentialGradedAlgebra.idHom B)
  obtain ⟨Q₂, q₂, hq₂, ⟨hPQ₂⟩⟩ := exists_propertyP_resolution B (rowMod data)
  have hQ₂_p : kProj B Q₂ := leftOrthogonal_acyclic_of_propertyP hPQ₂
  obtain ⟨hQ₂_c, ⟨c, hc_iso⟩, _⟩ := alpha_quasiIso_of_morita data w hw hgen q₂ (dgmQuasiIso_of_quasiIso hq₂) hQ₂_p
  obtain ⟨P₂, hP₂, iD, rD, hirD⟩ := (isCompactObject_iff_exists_retract_hasFiniteCellFiltration B _).1 hQ₂_c
  have hP₂_p := kProj_of_hasFiniteCellFiltration hP₂
  obtain ⟨i₂, hi₂⟩ := exists_lift_of_kProj hQ₂_p iD
  obtain ⟨r₂, hr₂⟩ := exists_lift_of_kProj hP₂_p rD
  have hir₂ : Homotopic (i₂ ≫ r₂) (𝟙 Q₂) := edq_homotopic_of_map_eq
    ((bijective_q_map_of_leftOrthogonal hQ₂_p ((toHomotopyCategory B).obj Q₂)).1 (by
      change (toDerivedCategory' B).map (i₂ ≫ r₂) = (toDerivedCategory' B).map (𝟙 Q₂)
      rw [Functor.map_comp, CategoryTheory.Functor.map_id, hi₂, hr₂, hirD]))
  -- Lift inverse `d : regularModule U ⟶ tensorObj ME Q₂` of `c` in `K(U)`
  obtain ⟨d, hd⟩ : ∃ d : regularModule U ⟶ tensorObj ME Q₂, (toHomotopyCategory U).map d = inv ((toHomotopyCategory U).map c) :=
    Quot.inductionOn (inv ((toHomotopyCategory U).map c)) fun k ↦ ⟨k, rfl⟩
  let ιU : regularModule U ⟶ tensorObj ME P₂ := d ≫ (tensorCompFunctor ME).map i₂
  let ρU : tensorObj ME P₂ ⟶ regularModule U := (tensorCompFunctor ME).map r₂ ≫ c
  have hretract : Homotopic (ιU ≫ ρU) (𝟙 (regularModule U)) := edq_homotopic_of_map_eq (by
    simp only [ιU, ρU, Category.assoc, Functor.map_comp, hd]
    rw [← Category.assoc ((toHomotopyCategory U).map ((tensorCompFunctor ME).map i₂)),
      show (toHomotopyCategory U).map ((tensorCompFunctor ME).map i₂) ≫ (toHomotopyCategory U).map ((tensorCompFunctor ME).map r₂) = 𝟙 _ by
        rw [← Functor.map_comp, ← Functor.map_comp, ← (toHomotopyCategory U).map_id, ← (tensorCompFunctor ME).map_id]
        exact tensorComp_quotient_respects_homotopy ME Q₂ Q₂ (i₂ ≫ r₂) (𝟙 Q₂) hir₂]
    simp)
  -- `homDualOpp U (tensorObj ME P₂)` is killed by `Hom_{D(Uᵒᵖ)}(-, X[n])`
  intro X hX
  have hkill : ∀ Y : DifferentialGradedModule.{0, 0, 0} B, HasFiniteCellFiltration Y →
      ∀ (n : ℤ) (f : (toDerivedCategory' (oppAlgebra U)).obj (homDualOpp U (tensorObj ME Y)) ⟶ X⟦n⟧), f = 0 :=
    fun Y hY ↦ prop_of_hasFiniteCellFiltration
      (fun Z ↦ ∀ (n : ℤ) (f : (toDerivedCategory' (oppAlgebra U)).obj (homDualOpp U (tensorObj ME Z)) ⟶ X⟦n⟧), f = 0)
      (fun Z hZ n f ↦ by
        have hz : IsZero ((toDerivedCategory' (oppAlgebra U)).obj (homDualOpp U (tensorObj ME Z))) :=
          (toDerivedCategory' (oppAlgebra U)).map_isZero (IsZero.iff_id_eq_zero _ |>.2
            (DifferentialGradedModule.Hom.ext (LinearMap.ext fun a ↦ by
              induction a using DirectSum.induction_on with
              | zero => rfl
              | add _ _ h₁ h₂ => exact (congrArg₂ (· + ·) h₁ h₂).trans (add_zero 0)
              | of m g =>
                have ht0 : IsZero (tensorObj ME Z) := (IsZero.iff_id_eq_zero _).2 (by
                  have hz0 : 𝟙 Z = 0 := hZ.eq_of_src (𝟙 Z) 0
                  change 𝟙 ((tensorCompFunctor ME).obj Z) = 0
                  rw [← (tensorCompFunctor ME).map_id, hz0]
                  exact DifferentialGradedModule.Hom.ext (LinearMap.ext fun w ↦
                    LinearMap.congr_fun (congrArg Subtype.val (tensorDGFunctor ME).functor.map_zero) w))
                rw [show g = 0 from Subtype.ext (LinearMap.ext fun w ↦ by
                  have hw0 : w = 0 := by have := LinearMap.congr_fun (congrArg Hom.toFun (ht0.eq_of_src (𝟙 _) 0)) w; simpa using this
                  rw [hw0, map_zero]; rfl), map_zero]; rfl)))
        exact hz.eq_of_src f 0)
      (fun e h n f ↦ by
        let he : homDualOpp U (tensorObj ME _) ≅ homDualOpp U (tensorObj ME _) :=
          { hom := homDualOppMap ((tensorCompFunctor ME).map e.inv)
            inv := homDualOppMap ((tensorCompFunctor ME).map e.hom)
            hom_inv_id := DifferentialGradedModule.Hom.ext (by
              have := congrArg Hom.toFun (homDGMPrecompIso (P := regularModule U) ((tensorCompFunctor ME).mapIso e)).inv_hom_id; exact this)
            inv_hom_id := DifferentialGradedModule.Hom.ext (by
              have := congrArg Hom.toFun (homDGMPrecompIso (P := regularModule U) ((tensorCompFunctor ME).mapIso e)).hom_inv_id; exact this) }
        exact (cancel_epi ((toDerivedCategory' (oppAlgebra U)).mapIso he).hom).1
          (by rw [Limits.comp_zero]; exact h n (((toDerivedCategory' (oppAlgebra U)).mapIso he).hom ≫ f)))
      (fun k n f ↦ by
        let e1 : tensorObj ME (shift (regularModule B) k) ≅ shift (TwistCol.module data) k :=
          (tensorShiftIso ME (regularModule B) k).val.symm ≪≫ (CategoryTheory.shiftFunctor _ k).mapIso (tensorRegularIso ME).val
        let e0 : homDualOpp U (tensorObj ME (shift (regularModule B) k)) ≅ homDualOpp U (shift (TwistCol.module data) k) :=
          { hom := homDualOppMap e1.inv
            inv := homDualOppMap e1.hom
            hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
              LinearMap.congr_fun (congrArg Hom.toFun (homDGMPrecompIso (P := regularModule U) e1).inv_hom_id) z)
            inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦
              LinearMap.congr_fun (congrArg Hom.toFun (homDGMPrecompIso (P := regularModule U) e1).hom_inv_id) z) }
        let e2 := e0 ≪≫ homDualOpp_shiftIso U (TwistCol.module data) k ≪≫
          (CategoryTheory.shiftFunctor _ (-k)).mapIso (homDualOpp_iso_twistCol data)
        let sh : (toDerivedCategory' (oppAlgebra U)).obj (shift (TwistCol.module (twistColDataOpp data)) (-k)) ≅
            ((toDerivedCategory' (oppAlgebra U)).obj (TwistCol.module (twistColDataOpp data)))⟦-k⟧ :=
          ((toDerivedCategory' (oppAlgebra U)).commShiftIso (-k)).app _
        let g0 := ((toDerivedCategory' (oppAlgebra U)).mapIso e2).inv ≫ f
        have hg0 : g0 = 0 := by
          let T0 := (toDerivedCategory' (oppAlgebra U)).obj (TwistCol.module (twistColDataOpp data))
          let eT : T0 ≅ (T0⟦-k⟧)⟦k⟧ :=
            ((CategoryTheory.shiftFunctorZero (derivedCategory' (oppAlgebra U)) ℤ).app T0).symm ≪≫
              eqToIso (congrArg (fun m : ℤ ↦ T0⟦m⟧) (show (0 : ℤ) = -k + k by omega)) ≪≫
              (CategoryTheory.shiftFunctorAdd (derivedCategory' (oppAlgebra U)) (-k) k).app T0
          have hzero : eT.hom ≫ (CategoryTheory.shiftFunctor (derivedCategory' (oppAlgebra U)) k).map (sh.inv ≫ g0) ≫
              (CategoryTheory.shiftFunctorAdd (derivedCategory' (oppAlgebra U)) n k).inv.app X = 0 := hX (n + k) _
          have hmap : (CategoryTheory.shiftFunctor (derivedCategory' (oppAlgebra U)) k).map (sh.inv ≫ g0) = 0 := by
            exact (cancel_mono ((CategoryTheory.shiftFunctorAdd _ n k).inv.app X)).1
              (by rw [Limits.zero_comp]; exact (cancel_epi eT.hom).1 (by rwa [Limits.comp_zero]))
          have hsg : sh.inv ≫ g0 = 0 :=
            (CategoryTheory.shiftFunctor (derivedCategory' (oppAlgebra U)) k).map_injective (by rwa [Functor.map_zero])
          exact (cancel_epi sh.inv).1 (by rwa [Limits.comp_zero])
        exact (cancel_epi ((toDerivedCategory' (oppAlgebra U)).mapIso e2).inv).1 (by rwa [Limits.comp_zero]))
      (fun f g hses hK hM n φ ↦ by
        have hsesT := edq_isAdmissibleShortExact_tensorObj ME hses
        have hsesH := isAdmissibleShortExact_homDualOpp U hsesT
        have hdist := ((quasiIsomorphisms' (oppAlgebra U)).Q).map_distinguished _
          (associatedTriangle_mem_distTriang (oppAlgebra U) _ _ hsesH)
        obtain ⟨ψ, hψ⟩ := Triangle.yoneda_exact₂ _ hdist φ (hM n _)
        rw [hψ, hK n ψ, Limits.comp_zero]) hY
  have hreg : ∀ (n : ℤ) (f : (toDerivedCategory' (oppAlgebra U)).obj (regularModule (oppAlgebra U)) ⟶ X⟦n⟧), f = 0 := by
    intro n f
    let f' := (toDerivedCategory' (oppAlgebra U)).map (homDualOppMap ιU) ≫
      ((toDerivedCategory' (oppAlgebra U)).mapIso (homDualOpp_iso_reg U)).hom ≫ f
    have hf'0 : f' = 0 := hkill P₂ hP₂ n f'
    have hcomp_hom : (toHomotopyCategory (oppAlgebra U)).map (homDualOppMap ρU ≫ homDualOppMap ιU) =
        𝟙 ((toHomotopyCategory (oppAlgebra U)).obj (homDualOpp U (regularModule U))) := by
      rw [show homDualOppMap ρU ≫ homDualOppMap ιU = homDualOppMap (ιU ≫ ρU) from
          DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦ by
            induction z using DirectSum.induction_on with
            | zero => simp | add _ _ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
            | of m g =>
              let z0 : (homDGM U (regularModule U) (regularModule U)).M :=
                DirectSum.of (fun i ↦ ↥(HomogeneousMap U (regularModule U) (regularModule U) i)) m g
              change (homDGMPrecomp (P := regularModule U) ιU).toFun ((homDGMPrecomp (P := regularModule U) ρU).toFun z0) =
                (homDGMPrecomp (P := regularModule U) (ιU ≫ ρU)).toFun z0
              rw [homDGMPrecomp_of ρU m g, homDGMPrecomp_of ιU m, homDGMPrecomp_of (ιU ≫ ρU) m g]; rfl),
        ← (toHomotopyCategory (oppAlgebra U)).map_id,
        show 𝟙 (homDualOpp U (regularModule U)) = homDualOppMap (𝟙 (regularModule U)) from
          DifferentialGradedModule.Hom.ext (LinearMap.ext fun z ↦ by
            induction z using DirectSum.induction_on with
            | zero => simp | add _ _ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
            | of m g =>
              exact (homDGMPrecomp_of (P := regularModule U) (𝟙 (regularModule U)) m g).symm)]
      exact (CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel (oppAlgebra U)) _ _).2
        (homDualOppMap_homotopic hretract)
    have hcomp_d : (toDerivedCategory' (oppAlgebra U)).map (homDualOppMap ρU) ≫
        (toDerivedCategory' (oppAlgebra U)).map (homDualOppMap ιU) = 𝟙 _ := by
      rw [← Functor.map_comp]
      exact (congrArg (quasiIsomorphisms' (oppAlgebra U)).Q.map hcomp_hom).trans
        (CategoryTheory.Functor.map_id _ _)
    have hcomp := congrArg (((toDerivedCategory' (oppAlgebra U)).mapIso (homDualOpp_iso_reg U)).inv ≫
      (toDerivedCategory' (oppAlgebra U)).map (homDualOppMap ρU) ≫ ·) hf'0
    simp only [f', ← Category.assoc, Limits.comp_zero] at hcomp
    rw [Category.assoc (((toDerivedCategory' (oppAlgebra U)).mapIso (homDualOpp_iso_reg U)).inv),
      hcomp_d, Category.comp_id, Iso.inv_hom_id, Category.id_comp] at hcomp
    exact hcomp
  exact (ObjectProperty.isWeakTriangulatedGenerator_singleton_iff_forall_hom_eq_zero _).1
    (isWeakTriangulatedGenerator_q_regularModule (oppAlgebra U)) X hreg

/-- Dual companion to `alpha_quasiIso_of_morita`: `beta0 data ≫ homDGMPrecomp q₁` is a QI and `Q₁` is compact. -/
theorem beta_quasiIso_of_morita {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (w : α → ℕ) (hw : ∀ j i, data.δ j i ≠ 0 → w j < w i)
    (hgen : ∀ X : derivedCategory' U,
      (∀ (n : ℤ) (f : (toDerivedCategory' U).obj (TwistCol.module data) ⟶ X⟦n⟧), f = 0) → IsZero X)
    {Q₁ : DifferentialGradedModule.{0, 0, 0} (oppAlgebra (TwistEnd.dga data))}
    (q₁ : Q₁ ⟶ colOppMod data) (hq₁ : DGMQuasiIso q₁)
    (hQ₁ : kProj (oppAlgebra (TwistEnd.dga data)) Q₁) :
    IsCompactObject.{0} ((toDerivedCategory' (oppAlgebra (TwistEnd.dga data))).obj Q₁) ∧
    DGMQuasiIso (beta0 data ≫ homDGMPrecomp (P := regularModule (oppAlgebra (TwistEnd.dga data))) q₁) := by
  let d' := twistColDataOpp data
  let γ := twistEndOppHom data
  let γi := twistEndOppInv data
  let w' : α → ℕ := fun i ↦ Finset.univ.sup w - w i
  have hw' : ∀ j i, d'.δ j i ≠ 0 → w' j < w' i := twistColDataOpp_weight data w hw
  have hgen' := morita_opp_of_morita data w hw hgen
  let Q₁' := restrictScalars γ Q₁
  let q₁' : Q₁' ⟶ rowMod d' := (restrictScalarsFunctor γ).map q₁ ≫ (colToRowOppIso data).hom
  have hγ_inv : γi.comp γ = DifferentialGradedAlgebra.idHom _ := dgaHom_ext fun x ↦ twistEndOppInv_comp_hom data x
  have hγ_hom : γ.comp γi = DifferentialGradedAlgebra.idHom _ := dgaHom_ext fun x ↦ twistEndOppHom_comp_inv data x
  have hQ₁'_p : kProj (TwistEnd.dga d') Q₁' :=
    leftOrthogonal_restrictScalars_of_inverse' γi γ
      (fun x ↦ twistEndOppHom_comp_inv data x) (fun x ↦ twistEndOppInv_comp_hom data x) Q₁ hQ₁
  have hq₁' : DGMQuasiIso q₁' :=
    dgmQuasiIso_comp ((dgmQuasiIso_restrict γ).2 hq₁) (dgmQuasiIso_of_iso (colToRowOppIso data))
  obtain ⟨hQ₁'_c, _, hα'⟩ := alpha_quasiIso_of_morita d' w' hw' hgen' q₁' hq₁' hQ₁'_p
  refine ⟨?_, ?_⟩
  · -- Transport compactness of `Q₁'` back along the equivalence `derivedRestriction γ`
    let eqv : derivedCategory' (oppAlgebra (TwistEnd.dga data)) ≌ derivedCategory' (TwistEnd.dga d') :=
      CategoryTheory.Equivalence.mk (derivedRestriction γ) (derivedRestriction γi)
        ((derivedRestrictionIdIso _).symm ≪≫ eqToIso (congrArg derivedRestriction hγ_hom.symm) ≪≫ (derivedRestrictionComp γi γ).symm)
        (derivedRestrictionComp γ γi ≪≫ eqToIso (congrArg derivedRestriction hγ_inv) ≪≫ derivedRestrictionIdIso _)
    have : eqv.symm.functor.Additive := Functor.additive_of_preserves_binary_products eqv.symm.functor
    exact isCompactObject_of_iso (eqv.unitIso.app _ ≪≫
      eqv.inverse.mapIso (derivedRestrictionObjIso γ Q₁))
      (isCompactObject_of_leftAdjoint eqv.symm.toAdjunction (fun _ ↦ inferInstance) hQ₁'_c)
  · have hsq : (beta0 data ≫ homDGMPrecomp q₁) ≫
        (homDGMTwistOppIso data (Iso.refl Q₁')).hom =
        (rowModToOppIso data).hom ≫ (alpha0 d' ≫ homDGMPrecomp q₁') := by
      rw [Category.assoc, homDGMTwistOppIso_precomp data q₁ (colToRowOppIso data),
        ← Category.assoc, beta0_comp_homDGMTwistOppIso data, Category.assoc]
    exact dgmQuasiIso_of_comp_right (dgmQuasiIso_of_iso (homDGMTwistOppIso data (Iso.refl Q₁')))
      (hsq.symm ▸ dgmQuasiIso_comp (dgmQuasiIso_of_iso (rowModToOppIso data)) hα')

end BetaMorita

/-! ## Section 6: `singleEvalToHom_quasiIso_of_morita` and `exists_p1DiagDualLift_of_morita` -/

section MainTheorem

variable {R : Type} [CommRing R]

/-- **Single-unit QI from Morita equivalence:** if `U` is `kProj (groundDGA R)` and strictly
weighted `data : TwistCol.Data U α` weakly generates `D(U)`, then
`singleEvalToHom data ≫ homDGMPostcomp ι` is a quasi-isomorphism for any K-injective replacement `ι`
of `regEnv (TwistEnd.dga data)`. -/
theorem singleEvalToHom_quasiIso_of_morita {U : DifferentialGradedAlgebra.{0, 0} R}
    {α : Type} [Fintype α] [DecidableEq α] (data : TwistCol.Data U α)
    (w : α → ℕ) (hw : ∀ j i, data.δ j i ≠ 0 → w j < w i)
    (hU : kProj (groundDGA R) (restrictScalars (baseHom U) (regularModule U)))
    (hgen : ∀ X : derivedCategory' U,
      (∀ (n : ℤ) (f : (toDerivedCategory' U).obj (TwistCol.module data) ⟶ X⟦n⟧), f = 0) → IsZero X)
    {I : DifferentialGradedModule.{0, 0, 0} (E (TwistEnd.dga data))}
    (ι : regEnv (TwistEnd.dga data) ⟶ I) (hι : DGMQuasiIso ι)
    (hI : (acyclic' (E (TwistEnd.dga data))).rightOrthogonal
      ((toHomotopyCategory (E (TwistEnd.dga data))).obj I)) :
    DGMQuasiIso (singleEvalToHom data ≫ homDGMPostcomp ι) := by
  let B := TwistEnd.dga data
  let M₁ := colOppMod data
  let M₂ := rowMod data
  obtain ⟨Q₁, q₁, hq₁, ⟨hPQ₁⟩⟩ := exists_propertyP_resolution (oppAlgebra B) M₁
  obtain ⟨Q₂, q₂, hq₂, ⟨hPQ₂⟩⟩ := exists_propertyP_resolution B M₂
  have hQ₁_p : kProj (oppAlgebra B) Q₁ := leftOrthogonal_acyclic_of_propertyP hPQ₁
  have hQ₂_p : kProj B Q₂ := leftOrthogonal_acyclic_of_propertyP hPQ₂
  obtain ⟨hQ₂_c, _, hα⟩ := alpha_quasiIso_of_morita data w hw hgen q₂ (dgmQuasiIso_of_quasiIso hq₂) hQ₂_p
  obtain ⟨hQ₁_c, hβ⟩ := beta_quasiIso_of_morita data w hw hgen q₁ (dgmQuasiIso_of_quasiIso hq₁) hQ₁_p
  have hB_g := kProj_ground_twistEnd data w hw hU
  have hBop_g := kProj_ground_opp hB_g
  have hM₂_g := kProj_ground_rowMod data w hw hU
  have hQ₁_g := kProj_restrict (baseHom (oppAlgebra B)) hBop_g hQ₁_p
  have hM₁_g : kProj (groundDGA R) (restrictScalars (baseHom (oppAlgebra B)) M₁) :=
    let e : restrictScalars (baseHom U) (TwistCol.module data) ≅ restrictScalars (baseHom (oppAlgebra B)) M₁ :=
      { hom := { toFun := LinearMap.id
                 map_smul := fun x r ↦ by rw [ede_smul_ground, ede_smul_ground]; rfl
                 map_grading := fun _ _ h ↦ h, map_d := rfl }
        inv := { toFun := LinearMap.id
                 map_smul := fun x r ↦ by rw [ede_smul_ground, ede_smul_ground]; rfl
                 map_grading := fun _ _ h ↦ h, map_d := rfl } }
    kProj_of_iso e (kProj_restrict (baseHom U) hU (TwistCol.leftOrthogonal data w hw))
  have hHomQ₂_g := kProj_ground_homDGM_of_compact hB_g Q₂ hQ₂_c hQ₂_p
  have hαβ : DGMQuasiIso (extGroundMap (alpha0 data ≫ homDGMPrecomp q₂) (beta0 data ≫ homDGMPrecomp q₁)) :=
    extGroundMap_quasiIso _ hα _ hβ hHomQ₂_g hM₂_g
  have hextQ : DGMQuasiIso (extHom B Q₁ Q₂) :=
    extHom_quasiIso_of_compact_kProj B Q₁ Q₂ hQ₁_c hQ₁_p hQ₂_c hQ₂_p
  have hpostQ : DGMQuasiIso (homDGMPostcomp (N := dgExtModule Q₁ Q₂) ι) :=
    homDGMPostcomp_quasiIso_of_leftOrthogonal (kProj_dgExt hQ₁_p hQ₂_p) ι hι
  have hQ₂_g := kProj_restrict (baseHom B) hB_g hQ₂_p
  have hq12 : DGMQuasiIso (dgExtMap q₁ q₂) :=
    dgExtMap_quasiIso q₁ (dgmQuasiIso_of_quasiIso hq₁) q₂ (dgmQuasiIso_of_quasiIso hq₂) hM₁_g hQ₂_g
  have hpreI : DGMQuasiIso (homDGMPrecomp (P := I) (dgExtMap q₁ q₂)) :=
    homDGMPrecomp_quasiIso_of_rightOrthogonal (dgExtMap q₁ q₂) hq12 hI
  -- Outer square: `(extGroundMap (α₀, β₀) ≫ extHom M₁ M₂ ≫ post ι) ≫ pre (q₁ ⊠ q₂) = extGroundMap (α₀ ≫ pre q₂, β₀ ≫ pre q₁) ≫ extHom Q₁ Q₂ ≫ post ι`
  have hsq : (extGroundMap (alpha0 data) (beta0 data) ≫ extHom B M₁ M₂ ≫ homDGMPostcomp ι) ≫
        homDGMPrecomp (dgExtMap q₁ q₂) =
      extGroundMap (alpha0 data ≫ homDGMPrecomp q₂) (beta0 data ≫ homDGMPrecomp q₁) ≫
        extHom B Q₁ Q₂ ≫ homDGMPostcomp ι := by
    simp only [Category.assoc]
    rw [← homDGMPrecomp_comp_postcomp, ← Category.assoc (extHom B M₁ M₂), extHom_natural B q₁ q₂,
      Category.assoc, ← Category.assoc (extGroundMap (alpha0 data) (beta0 data)), ← extGroundMap_comp]
  have htop : DGMQuasiIso (extGroundMap (alpha0 data) (beta0 data) ≫ extHom B M₁ M₂ ≫ homDGMPostcomp ι) :=
    dgmQuasiIso_of_comp_right hpreI (hsq.symm ▸ dgmQuasiIso_comp hαβ (dgmQuasiIso_comp hextQ hpostQ))
  have hfac := congrArg (· ≫ homDGMPostcomp ι) (extHom_comp_alpha0_beta0 data)
  simp only [Category.assoc] at hfac
  rw [homDGMPrecomp_comp_postcomp, ← Category.assoc (singleEvalToHom data)] at hfac
  have hL : DGMQuasiIso ((singleEvalToHom data ≫ homDGMPostcomp ι) ≫ homDGMPrecomp (twistBimRegIso data).hom) :=
    dgmQuasiIso_of_comp_left (dgmQuasiIso_of_iso ((restrictScalarsFunctor _).mapIso (twistBimRegIso data)))
      (hfac.symm ▸ dgmQuasiIso_comp (dgmQuasiIso_of_iso (dgExtRestrictBaseIso M₁ M₂)) htop)
  exact dgmQuasiIso_of_comp_right (dgmQuasiIso_of_iso (homDGMPrecompIso (twistBimRegIso data))) hL

/-- The `Env.E (TwistEnd.dga (p1SuccDataU R true))`-linear map induced by a `P1DiagLift R`. -/
def p1DiagLiftMap (R : Type) [CommRing R] (L : P1DiagLift R) :
    TwistCol.module (TwistCol.push (envMap (p1DualRho R)) (p1DiagResData R)) ⟶
      twistBimDGM (p1SuccDataU R true) (TwistCol.module (p1DiagResDataUT R)) :=
  twistColLiftMap (ψ := p1DualLocU R) L.toLift (p1DiagResData_f R)

/-- Weak generation of `D(p1LocU R true)` by `TwistCol.module (p1SuccDataU R true)` from invertibility
of the counit of `adjD (p1SuccBim R true)`. -/
lemma p1Succ_weakGen_of_counit (R : Type) [CommRing R]
    (hcounit : IsIso (adjD (p1SuccBim R true)).counit) :
    ∀ X : derivedCategory' (p1LocU R true),
      (∀ (n : ℤ) (f : (toDerivedCategory' (p1LocU R true)).obj (TwistCol.module (p1SuccDataU R true)) ⟶ X⟦n⟧), f = 0) →
        IsZero X := by
  let N := p1SuccBim R true
  let V := p1LocV R true
  let U := p1LocU R true
  intro X hX
  have hzero : IsZero ((rHomD N).obj X) := by
    refine (ObjectProperty.isWeakTriangulatedGenerator_singleton_iff_forall_hom_eq_zero _).1
      (isWeakTriangulatedGenerator_q_regularModule V) ((rHomD N).obj X) fun n g ↦ ?_
    haveI : (rHomD N).CommShift ℤ := (adjD N).rightAdjointCommShift ℤ
    let g1 := g ≫ ((rHomD N).commShiftIso n).inv.app X
    let g2 := (derivedTensorRegularIso N).inv ≫ ((adjD N).homEquiv _ _).symm g1
    have hg2 : g2 = 0 := hX n g2
    have hg1 : g1 = 0 := ((adjD N).homEquiv _ _).symm.injective (by
      rw [show ((adjD N).homEquiv _ _).symm 0 = 0 from by simp [Adjunction.homEquiv_counit]]
      exact (cancel_epi (derivedTensorRegularIso N).inv).1 (by rwa [Limits.comp_zero]))
    exact (cancel_mono (((rHomD N).commShiftIso n).inv.app X)).1 (by rwa [Limits.zero_comp])
  exact IsZero.of_iso ((derivedTensorFunctor N).map_isZero hzero) (asIso ((adjD N).counit.app X)).symm

/-- **`P1EvalDualQI R L`** from `DGMQuasiIso (p1DiagLiftMap R L)` and invertibility of the counit of
`adjD (p1SuccBim R true)`. -/
theorem p1EvalDualQI_of_kappaQI (R : Type) [CommRing R] (L : P1DiagLift R)
    (hκQI : DGMQuasiIso (p1DiagLiftMap R L))
    (hcounit : IsIso (adjD (p1SuccBim R true)).counit) :
    P1EvalDualQI R L := by
  obtain ⟨I, ι, hι, hI⟩ := exists_rightOrthogonal_acyclic (regEnv (TwistEnd.dga (p1SuccDataU R true)))
  exact evalDualQI_of_single (ψ := p1DualLocU R) L.toLift (p1DiagResData_f R)
    p1DiagRank (p1DiagResData_delta_rank R) hκQI ι hι hI
    (singleEvalToHom_quasiIso_of_morita (p1SuccDataU R true) SuccIdx.wt (p1SuccDataU_wt R true)
      (kProj_ground_p1LocU R) (p1Succ_weakGen_of_counit R hcounit) ι hι hI)

/-- **Existence of `P1DiagDualLift R`** from `L : P1DiagLift R` with `DGMQuasiIso (p1DiagLiftMap R L)`
and `IsIso (adjD (p1SuccBim R true)).counit` (accepting `hunit` only when callers prefer the symmetric
Morita signature; see `p1EvalDualQI_of_kappaQI` where only `hcounit` is required). -/
theorem exists_p1DiagDualLift_of_morita (R : Type) [CommRing R] (L : P1DiagLift R)
    (hκQI : DGMQuasiIso (p1DiagLiftMap R L))
    (hcounit : IsIso (adjD (p1SuccBim R true)).counit) :
    Nonempty (P1DiagDualLift R) :=
  exists_p1DiagDualLift_of_evalDualQI R L (p1EvalDualQI_of_kappaQI R L hκQI hcounit)

end MainTheorem

end IntegralARC.Crossing
