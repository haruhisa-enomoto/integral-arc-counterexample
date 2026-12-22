/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.DerivedHom

/-! # Base change for the complex of graded homomorphisms

For a finite vertex-cell source and a degreewise finite free target,
each group of graded maps is finite free and commutes with base change.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TauCeti TauCeti.PathAlgebra MulOpposite
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Kernel hiding GradedComplex
open IntegralARC.Lift IntegralARC.Line IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.Env IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare
open IntegralARC.BaseChange
open scoped TensorProduct DirectSum GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

attribute [local instance 10000] altAlgModHigh altModModHigh

/-- Forget the grading and the action, retaining the integral linear map. -/
def gradedMapZ {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {P M : DifferentialGradedModule.{0, 0, 0} A} {s : ℤ}
    (φ : HomogeneousMap A P M s) : AsAb P.M →ₗ[ℤ] AsAb M.M :=
  AsAb.wrap.toLinearMap ∘ₗ φ.1 ∘ₗ AsAb.wrap.symm.toLinearMap

/-- Base-change of a single degree-`s` homogeneous map `φ : P → M` along `ℤ → R`. -/
def bcHomSingle (R : Type 0) [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {P M : DifferentialGradedModule.{0, 0, 0} A} {s : ℤ}
    (φ : HomogeneousMap A P M s) :
    HomogeneousMap (baseChangeDGA R A) (baseChangeDGMod R P) (baseChangeDGMod R M) s :=
  let fT := (gradedMapZ φ).baseChange R
  let f : (baseChangeDGMod R P).M →ₗ[R] (baseChangeDGMod R M).M :=
    (BaseDGModCarrier.toTensorEquiv (R := R) (M := M)).symm.toLinearMap.comp
      (fT.comp (BaseDGModCarrier.toTensorEquiv (R := R) (M := P)).toLinearMap)
  ⟨f,
   fun n u hu ↦ by
    obtain ⟨t, ht⟩ := (BaseDGModCarrier.gradingEquiv (R := R) (M := P) n).surjective ⟨u, hu⟩
    have hu_eq : u = (BaseDGModCarrier.gradingEquiv (R := R) (M := P) n t).1 :=
      (congrArg Subtype.val ht).symm
    rw [hu_eq]
    clear ht hu_eq u hu
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      simp only [map_add, Submodule.coe_add] at h₁ h₂ ⊢
      exact Submodule.add_mem _ h₁ h₂
    | tmul r x =>
      rcases x with ⟨⟨x, hx⟩⟩
      change (⟨r ⊗ₜ[ℤ] ⟨φ.1 x⟩⟩ : BaseDGModCarrier R M) ∈ BaseDGModCarrier.grading R M (n + s)
      exact BaseDGModCarrier.tmul_mem_grading r (φ.2.1 n x hx),
   fun a u ↦ by
    obtain ⟨t, rfl⟩ := (BaseDGModCarrier.toTensorEquiv (R := R) (M := P)).symm.surjective u
    induction a using TensorProduct.inductionOn with
    | add a₁ a₂ h₁ h₂ =>
      simp only [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
    | tmul r₁ a =>
      obtain ⟨a⟩ := a
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
      | tmul r₂ x =>
        obtain ⟨x⟩ := x
        let _ := P.rmodule; let _ := M.rmodule
        change f (op (r₁ ⊗ₜ[ℤ] (⟨a⟩ : AsRing A.A)) • (⟨r₂ ⊗ₜ[ℤ] ⟨x⟩⟩ : BaseDGModCarrier R P)) =
          op (r₁ ⊗ₜ[ℤ] (⟨a⟩ : AsRing A.A)) • f (⟨r₂ ⊗ₜ[ℤ] ⟨x⟩⟩ : BaseDGModCarrier R P)
        rw [BaseDGModCarrier.op_tmul_smul_tmul]
        change (⟨(r₁ * r₂) ⊗ₜ[ℤ] ⟨φ.1 (op a • x)⟩⟩ : BaseDGModCarrier R M) =
          op (r₁ ⊗ₜ[ℤ] (⟨a⟩ : AsRing A.A)) • (⟨r₂ ⊗ₜ[ℤ] ⟨φ.1 x⟩⟩ : BaseDGModCarrier R M)
        rw [BaseDGModCarrier.op_tmul_smul_tmul, φ.2.2 a x]⟩

lemma bcHomSingle_tmul (R : Type 0) [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {P M : DifferentialGradedModule.{0, 0, 0} A} {s : ℤ}
    (φ : HomogeneousMap A P M s) (r : R) (x : P.M) :
    (bcHomSingle R φ).1 (⟨r ⊗ₜ[ℤ] ⟨x⟩⟩ : BaseDGModCarrier R P) =
      (⟨r ⊗ₜ[ℤ] ⟨φ.1 x⟩⟩ : BaseDGModCarrier R M) := rfl

/-- `R`-linear base-change map on homogeneous maps `R ⊗[ℤ] Hom^s_A(P, M) → Hom^s_{R⊗A}(R⊗P, R⊗M)`. -/
def bcHomMap (R : Type 0) [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    (P M : DifferentialGradedModule.{0, 0, 0} A) (s : ℤ) :
    (R ⊗[ℤ] AsAb (HomogeneousMap A P M s)) →ₗ[R]
      HomogeneousMap (baseChangeDGA R A) (baseChangeDGMod R P) (baseChangeDGMod R M) s :=
  LinearMap.liftBaseChangeEquiv R <| AddMonoidHom.toIntLinearMap <|
    AddMonoidHom.mk' (fun φ ↦ bcHomSingle R φ.val) (fun φ ψ ↦ by
      have h : gradedMapZ (φ.val + ψ.val) = gradedMapZ φ.val + gradedMapZ ψ.val := rfl
      apply Subtype.ext
      simp only [bcHomSingle, AsAb.val_add, h, LinearMap.baseChange_add,
        LinearMap.add_comp, LinearMap.comp_add]
      rfl)

lemma bcHomMap_tmul (R : Type 0) [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {P M : DifferentialGradedModule.{0, 0, 0} A} {s : ℤ}
    (r : R) (φ : HomogeneousMap A P M s) :
    bcHomMap R P M s (r ⊗ₜ[ℤ] ⟨φ⟩) = r • bcHomSingle R φ := rfl

/-- Degree-`s` differential of `homGradedComplex A P M` viewed on `AsAb (HomogeneousMap A P M s)`. -/
def homDiffZ {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    (P M : DifferentialGradedModule.{0, 0, 0} A) (s : ℤ) :
    AsAb (HomogeneousMap A P M s) →ₗ[ℤ] AsAb (HomogeneousMap A P M (s + 1)) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun φ ↦ ⟨(homGradedComplex A P M).d s φ.val⟩
      map_zero' := AsAb.ext (map_zero _)
      map_add' := fun _ _ ↦ AsAb.ext (map_add _ _ _) }

lemma homDiffZ_comp {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    (P M : DifferentialGradedModule.{0, 0, 0} A) (s : ℤ) :
    (homDiffZ P M (s + 1)).comp (homDiffZ P M s) = 0 := by
  apply LinearMap.ext; rintro ⟨φ⟩; apply AsAb.ext
  exact (homGradedComplex A P M).d_comp s φ

lemma bcHomMap_d (R : Type 0) [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    (P M : DifferentialGradedModule.{0, 0, 0} A) (s : ℤ)
    (u : R ⊗[ℤ] AsAb (HomogeneousMap A P M s)) :
    bcHomMap R P M (s + 1) ((homDiffZ P M s).lTensor R u) =
      (homGradedComplex (baseChangeDGA R A) (baseChangeDGMod R P) (baseChangeDGMod R M)).d s
        (bcHomMap R P M s u) := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul r φ =>
    obtain ⟨φ⟩ := φ
    change bcHomMap R P M (s + 1) (r ⊗ₜ[ℤ] ⟨(homGradedComplex A P M).d s φ⟩) =
      (homGradedComplex _ _ _).d s (bcHomMap R P M s (r ⊗ₜ[ℤ] ⟨φ⟩))
    rw [bcHomMap_tmul, bcHomMap_tmul, map_smul]
    congr 1; apply Subtype.ext; apply LinearMap.ext; intro w
    obtain ⟨t, rfl⟩ := (BaseDGModCarrier.toTensorEquiv (R := R) (M := P)).symm.surjective w
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      simp only [map_add] at h₁ h₂ ⊢
      exact congrArg₂ (· + ·) h₁ h₂
    | tmul r' x =>
      obtain ⟨x⟩ := x
      let _ := M.module; let _ := P.module; let _ := M.rmodule; let _ := P.rmodule
      have hsymm : (BaseDGModCarrier.toTensorEquiv (R := R) (M := P)).symm (r' ⊗ₜ[ℤ] ⟨x⟩) =
          ⟨r' ⊗ₜ[ℤ] ⟨x⟩⟩ := rfl
      rw [hsymm, bcHomSingle_tmul]
      change (⟨r' ⊗ₜ[ℤ] ⟨((homGradedComplex A P M).d s φ).1 x⟩⟩ : BaseDGModCarrier R M) =
        BaseDGModCarrier.diff R M ⟨r' ⊗ₜ[ℤ] ⟨φ.1 x⟩⟩ -
          gradedSign R s • (bcHomSingle R φ).1 (BaseDGModCarrier.diff R P ⟨r' ⊗ₜ[ℤ] ⟨x⟩⟩)
      rw [BaseDGModCarrier.diff_tmul, BaseDGModCarrier.diff_tmul, bcHomSingle_tmul]
      have hdZ : ((homGradedComplex A P M).d s φ).1 x = M.d (φ.1 x) - (s.negOnePow : ℤ) • φ.1 (P.d x) := by
        erw [← Units.smul_def, ← gradedSign_smul_eq (R := ℤ)]; rfl
      rw [hdZ, gradedSign_smul_eq, Units.smul_def]
      apply BaseDGModCarrier.ext
      change r' ⊗ₜ[ℤ] (⟨M.d (φ.1 x)⟩ - (s.negOnePow : ℤ) • ⟨φ.1 (P.d x)⟩ : AsAb M.M) =
        r' ⊗ₜ[ℤ] ⟨M.d (φ.1 x)⟩ - (s.negOnePow : ℤ) • (r' ⊗ₜ[ℤ] ⟨φ.1 (P.d x)⟩)
      rw [TensorProduct.tmul_sub, TensorProduct.tmul_smul]

/-- For a finite vertex-cell module `P` over a `FiniteDirectedDGA ℤ` `D` and a degreewise
finite-free DG `D`-module `M`, each `AsAb (HomogeneousMap D P M s)` is finite free over `ℤ`
and `bcHomMap R P M s` is bijective for every commutative ring `R : Type 0`. -/
lemma homMap_free_finite_and_bc_bijective (D : FiniteDirectedDGA ℤ)
    {P M : DifferentialGradedModule.{0, 0, 0} D.toDGA}
    (hP : D.HasFiniteVertexCell P)
    (hMff : ∀ q : ℤ, Module.Free ℤ (AsAb (M.grading q)) ∧ Module.Finite ℤ (AsAb (M.grading q)))
    (s : ℤ) :
    (Module.Free ℤ (AsAb (HomogeneousMap D.toDGA P M s)) ∧
     Module.Finite ℤ (AsAb (HomogeneousMap D.toDGA P M s))) ∧
    ∀ (R : Type 0) [CommRing R], Function.Bijective (bcHomMap R P M s) := by
  let _ := P.rmodule; let _ := M.rmodule
  let _ : ∀ q, Module.Free ℤ (AsAb (M.grading q)) := fun q ↦ (hMff q).1
  let _ : ∀ q, Module.Finite ℤ (AsAb (M.grading q)) := fun q ↦ (hMff q).2
  obtain ⟨m, v, sh, e, hdeg⟩ := hP.gradedBasis
  let g (j : Fin m) : P.M :=
    e.symm (Pi.single j ⟨D.idem (v j), D.idem_self (v j)⟩)
  have hg_mem : ∀ j : Fin m, g j ∈ P.grading (-sh j) := fun j ↦ by
    rw [hdeg]; intro k
    change (e (e.symm (Pi.single j ⟨D.idem (v j), D.idem_self (v j)⟩)) k).1 ∈
      D.toDGA.grading (-sh j + sh k)
    rw [e.apply_symm_apply]
    by_cases hkj : k = j
    · subst hkj; rw [Pi.single_eq_same, neg_add_cancel]; exact D.idem_deg0 (v k)
    · rw [Pi.single_eq_of_ne hkj]; exact Submodule.zero_mem _
  have hg_idem : ∀ j : Fin m, op (D.idem (v j)) • g j = g j := fun j ↦ by
    apply e.injective
    rw [e.map_smul, e.apply_symm_apply]
    funext k; rw [Pi.smul_apply]; apply Subtype.ext
    change (Pi.single (M := fun t ↦ (D.vertexProj (v t)).M) j
        ⟨D.idem (v j), D.idem_self (v j)⟩ k).1 * D.idem (v j) = _
    by_cases hkj : k = j
    · subst hkj; simp [D.idem_self]
    · simp [Pi.single_eq_of_ne hkj]
  have hx_expand : ∀ x : P.M, x = ∑ j : Fin m, op (e x j).1 • g j := fun x ↦ by
    apply e.injective; rw [map_sum]; funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · rw [e.map_smul, e.apply_symm_apply, Pi.smul_apply, Pi.single_eq_same]
      apply Subtype.ext
      change (e x k).1 = D.idem (v k) * (e x k).1
      exact (e x k).2.symm
    · intro j _ hjk
      rw [e.map_smul, e.apply_symm_apply, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hjk),
        smul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  -- Idempotent-fixed submodule `F j ⊆ AsAb (M.grading (s - sh j))`.
  let projZ (j : Fin m) : AsAb (M.grading (s - sh j)) →ₗ[ℤ] AsAb (M.grading (s - sh j)) :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun u ↦ ⟨⟨op (D.idem (v j)) • u.val.1, by
          have hm := M.smul_mem (s - sh j) 0 u.val.1 (D.idem (v j)) u.val.2 (D.idem_deg0 (v j))
          rwa [add_zero] at hm⟩⟩
        map_zero' := AsAb.ext (Subtype.ext (smul_zero _))
        map_add' := fun u₁ u₂ ↦ AsAb.ext (Subtype.ext (smul_add _ _ _)) }
  have hprojZ_idem : ∀ (j : Fin m) (u : AsAb (M.grading (s - sh j))),
      projZ j (projZ j u) = projZ j u := fun j u ↦ by
    apply AsAb.ext; apply Subtype.ext
    change op (D.idem (v j)) • op (D.idem (v j)) • u.val.1 = op (D.idem (v j)) • u.val.1
    rw [smul_smul, ← MulOpposite.op_mul, D.idem_self]
  let F (j : Fin m) : Submodule ℤ (AsAb (M.grading (s - sh j))) :=
    { carrier := {u | projZ j u = u}
      add_mem' := fun ha hb ↦ by change projZ j (_ + _) = _; rw [map_add, ha, hb]
      zero_mem' := map_zero _
      smul_mem' := fun c u hu ↦ by change projZ j (c • u) = c • u; rw [map_smul, hu] }
  -- Retraction `retF j : AsAb (M.grading (s - sh j)) →ₗ[ℤ] F j`.
  let retF (j : Fin m) : AsAb (M.grading (s - sh j)) →ₗ[ℤ] F j :=
    { toFun := fun u ↦ ⟨projZ j u, hprojZ_idem j u⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c u ↦ Subtype.ext (map_smul _ _ _) }
  -- `AsAb (HomogeneousMap D.toDGA P M s) ≃ₗ[ℤ] ∀ j, F j`.
  let evalZ : AsAb (HomogeneousMap D.toDGA P M s) →ₗ[ℤ] ((j : Fin m) → F j) :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun φ j ↦ ⟨⟨⟨φ.val.1 (g j), by
          have hm := φ.val.2.1 (-sh j) (g j) (hg_mem j)
          rwa [neg_add_eq_sub] at hm⟩⟩, by
          apply AsAb.ext; apply Subtype.ext
          change op (D.idem (v j)) • φ.val.1 (g j) = φ.val.1 (g j)
          rw [← φ.val.2.2, hg_idem]⟩
        map_zero' := funext fun _ ↦ Subtype.ext (AsAb.ext (Subtype.ext rfl))
        map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (AsAb.ext (Subtype.ext rfl)) }
  let mkZFun (w : (j : Fin m) → F j) : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) P.M M.M
      P.addCommGroup.toAddCommMonoid M.addCommGroup.toAddCommMonoid P.module M.module :=
    let gAdd : P.M →+ M.M :=
      { toFun := fun x ↦ ∑ j : Fin m, op (e x j).1 • (w j).1.val.1
        map_zero' := by simp [map_zero, MulOpposite.op_zero, zero_smul]
        map_add' := fun x y ↦ by
          simp only [map_add, Pi.add_apply]
          refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans Finset.sum_add_distrib
          change op ((e x j).1 + (e y j).1) • (w j).1.val.1 = _
          rw [MulOpposite.op_add, add_smul] }
    { toFun := gAdd
      map_add' := gAdd.map_add
      map_smul' := fun c x ↦ by
        change gAdd (@HSMul.hSMul ℤ P.M P.M (@instHSMul ℤ _ P.module.toSMul) c x) =
          @HSMul.hSMul ℤ M.M M.M (@instHSMul ℤ _ M.module.toSMul) c (gAdd x)
        rw [← zsmul_eq_module_smul P.module, ← zsmul_eq_module_smul M.module, map_zsmul] }
  let mkZ : ((j : Fin m) → F j) →ₗ[ℤ] AsAb (HomogeneousMap D.toDGA P M s) :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun w ↦
          ⟨⟨mkZFun w,
            fun n x hx ↦ by
              change ∑ j : Fin m, op (e x j).1 • (w j).1.val.1 ∈ M.grading (n + s)
              apply Submodule.sum_mem; intro j _
              have hej := (hdeg n x).mp hx j
              have hm := M.smul_mem (s - sh j) (n + sh j) (w j).1.val.1 (e x j).1
                (w j).1.val.2 hej
              rwa [show s - sh j + (n + sh j) = n + s by omega] at hm,
            fun a x ↦ by
              change ∑ j : Fin m, op (e (op a • x) j).1 • (w j).1.val.1 =
                op a • ∑ j : Fin m, op (e x j).1 • (w j).1.val.1
              rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro j _
              rw [e.map_smul, Pi.smul_apply]
              change op ((e x j).1 * a) • (w j).1.val.1 = op a • op (e x j).1 • (w j).1.val.1
              rw [MulOpposite.op_mul, mul_smul]⟩⟩
        map_zero' := AsAb.ext (Subtype.ext (LinearMap.ext fun _ ↦ by
          change ∑ j : Fin m, op _ • (0 : M.M) = 0; simp [smul_zero]))
        map_add' := fun w₁ w₂ ↦ AsAb.ext (Subtype.ext (LinearMap.ext fun x ↦ by
          change ∑ j : Fin m, op (e x j).1 • ((w₁ j).1.val.1 + (w₂ j).1.val.1) = _
          simp only [smul_add, Finset.sum_add_distrib]; rfl)) }
  have eZ_left : ∀ φ, mkZ (evalZ φ) = φ := by
    rintro ⟨φ⟩; apply AsAb.ext; apply Subtype.ext; apply LinearMap.ext; intro x
    change ∑ j : Fin m, op (e x j).1 • φ.1 (g j) = φ.1 x
    conv_rhs => rw [hx_expand x, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (φ.2.2 _ _).symm
  have eZ_right : ∀ w, evalZ (mkZ w) = w := fun w ↦ by
    funext k; apply Subtype.ext; apply AsAb.ext; apply Subtype.ext
    change ∑ j : Fin m, op (e (g k) j).1 • (w j).1.val.1 = (w k).1.val.1
    rw [Finset.sum_eq_single k]
    · simp only [g, e.apply_symm_apply, Pi.single_eq_same]
      exact congrArg (fun u : AsAb (M.grading (s - sh k)) ↦ u.val.1) (w k).2
    · intro j _ hjk
      have h0 : (e (g k) j).1 = 0 := by simp [g, e.apply_symm_apply, Pi.single_eq_of_ne hjk]
      rw [h0, MulOpposite.op_zero, zero_smul]
    · intro h; exact absurd (Finset.mem_univ k) h
  let eZ : AsAb (HomogeneousMap D.toDGA P M s) ≃ₗ[ℤ] ((j : Fin m) → F j) :=
    LinearEquiv.ofLinearMap mkZ evalZ (LinearMap.ext eZ_left) (LinearMap.ext eZ_right) |> LinearEquiv.symm
  have hFff : ∀ j : Fin m, Module.Finite ℤ (F j) ∧ Module.Free ℤ (F j) :=
    fun j ↦ submodule_finite_free_int (F j)
  let _ : ∀ j, Module.Finite ℤ (F j) := fun j ↦ (hFff j).1
  let _ : ∀ j, Module.Free ℤ (F j) := fun j ↦ (hFff j).2
  refine ⟨⟨Module.Free.of_equiv eZ.symm, Module.Finite.equiv eZ.symm⟩, fun R _ ↦ ?_⟩
  -- For any commutative ring `R`, exhibit the explicit inverse of `bcHomMap R P M s`.
  let _ := (baseChangeDGMod R P).rmodule; let _ := (baseChangeDGMod R M).rmodule
  let gR (j : Fin m) : (baseChangeDGMod R P).M := ⟨(1 : R) ⊗ₜ[ℤ] ⟨g j⟩⟩
  let inclF (j : Fin m) : (R ⊗[ℤ] F j) →ₗ[R] (baseChangeDGMod R M).M :=
    (BaseDGModCarrier.grading R M (s - sh j)).subtype.comp
      ((BaseDGModCarrier.gradingEquiv (R := R) (M := M) (s - sh j)).toLinearMap.comp
        ((F j).subtype.baseChange R))
  let projR (j : Fin m) :
      HomogeneousMap (baseChangeDGA R D.toDGA) (baseChangeDGMod R P) (baseChangeDGMod R M) s →ₗ[R]
        (R ⊗[ℤ] F j) :=
    { toFun := fun ψ ↦
        (retF j).baseChange R
          ((BaseDGModCarrier.gradingEquiv (R := R) (M := M) (s - sh j)).symm
            ⟨ψ.1 (gR j), by
              have hm := ψ.2.1 (-sh j) (gR j) (BaseDGModCarrier.tmul_mem_grading 1 (hg_mem j))
              rwa [neg_add_eq_sub] at hm⟩)
      map_add' := fun ψ₁ ψ₂ ↦ by
        simp only [← map_add]; congr 1
      map_smul' := fun r ψ ↦ by
        simp only [RingHom.id_apply, ← map_smul]; congr 1 }
  let toPi : (R ⊗[ℤ] ((j : Fin m) → F j)) →ₗ[R] ((j : Fin m) → (R ⊗[ℤ] F j)) :=
    { toFun := fun t j ↦ (LinearMap.proj j).baseChange R t
      map_add' := fun t₁ t₂ ↦ funext fun j ↦ map_add _ _ _
      map_smul' := fun r t ↦ funext fun j ↦ map_smul _ _ _ }
  let fromPi : ((j : Fin m) → (R ⊗[ℤ] F j)) →ₗ[R] (R ⊗[ℤ] ((j : Fin m) → F j)) :=
    { toFun := fun f ↦ ∑ j : Fin m, (LinearMap.single ℤ (fun k ↦ F k) j).baseChange R (f j)
      map_add' := fun f₁ f₂ ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ by
        simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
  let projAll : HomogeneousMap (baseChangeDGA R D.toDGA) (baseChangeDGMod R P)
      (baseChangeDGMod R M) s →ₗ[R] ((j : Fin m) → (R ⊗[ℤ] F j)) :=
    { toFun := fun ψ j ↦ projR j ψ
      map_add' := fun ψ₁ ψ₂ ↦ funext fun j ↦ (projR j).map_add ψ₁ ψ₂
      map_smul' := fun r ψ ↦ funext fun j ↦ (projR j).map_smul r ψ }
  let inv : HomogeneousMap (baseChangeDGA R D.toDGA) (baseChangeDGMod R P) (baseChangeDGMod R M) s →ₗ[R]
      (R ⊗[ℤ] AsAb (HomogeneousMap D.toDGA P M s)) :=
    (eZ.symm.toLinearMap.baseChange R).comp (fromPi.comp projAll)
  have hinj : Function.LeftInverse inv (bcHomMap R P M s) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | tmul r φ =>
      obtain ⟨φ⟩ := φ
      rw [bcHomMap_tmul, map_smul]
      have hproj : ∀ j : Fin m, projR j (bcHomSingle R φ) = (1 : R) ⊗ₜ[ℤ] (eZ ⟨φ⟩ j) := by
        intro j
        have hge : (BaseDGModCarrier.gradingEquiv (R := R) (M := M) (s - sh j)).symm
              ⟨(bcHomSingle R φ).1 (gR j), by
                have hm := (bcHomSingle R φ).2.1 (-sh j) (gR j)
                  (BaseDGModCarrier.tmul_mem_grading 1 (hg_mem j))
                rwa [neg_add_eq_sub] at hm⟩ =
            (1 : R) ⊗ₜ[ℤ] (⟨⟨φ.1 (g j), by
              have hm := φ.2.1 (-sh j) (g j) (hg_mem j); rwa [neg_add_eq_sub] at hm⟩⟩ :
              AsAb (M.grading (s - sh j))) := by
          apply (BaseDGModCarrier.gradingEquiv (R := R) (M := M) (s - sh j)).injective
          rw [LinearEquiv.apply_symm_apply]; rfl
        change (retF j).baseChange R _ = _
        rw [hge, LinearMap.baseChange_tmul]
        congr 1; apply Subtype.ext; exact (eZ ⟨φ⟩ j).2
      have h1 : inv (bcHomSingle R φ) = (1 : R) ⊗ₜ[ℤ] ⟨φ⟩ := by
        change eZ.symm.toLinearMap.baseChange R
          (∑ j : Fin m, (LinearMap.single ℤ (fun k ↦ F k) j).baseChange R (projR j (bcHomSingle R φ))) = _
        simp only [hproj, LinearMap.baseChange_tmul, map_sum, ← TensorProduct.tmul_sum]
        congr 1; rw [← map_sum]
        simp only [LinearMap.single_apply, Finset.univ_sum_single (eZ ⟨φ⟩)]
        exact eZ.symm_apply_apply ⟨φ⟩
      rw [h1, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hsurj : Function.RightInverse inv (bcHomMap R P M s) := by
    intro ψ
    apply Subtype.ext; apply LinearMap.ext; intro u
    obtain ⟨t, rfl⟩ := (BaseDGModCarrier.toTensorEquiv (R := R) (M := P)).symm.surjective u
    -- First show `inclF j (projR j ψ) = ψ.1 (gR j)`.
    have hrec : ∀ j : Fin m, inclF j (projR j ψ) = ψ.1 (gR j) := by
      intro j
      let y := (BaseDGModCarrier.gradingEquiv (R := R) (M := M) (s - sh j)).symm
        ⟨ψ.1 (gR j), by
          have hm := ψ.2.1 (-sh j) (gR j) (BaseDGModCarrier.tmul_mem_grading 1 (hg_mem j))
          rwa [neg_add_eq_sub] at hm⟩
      have hcomm : ∀ z : R ⊗[ℤ] AsAb (M.grading (s - sh j)),
          inclF j ((retF j).baseChange R z) =
            op ((1 : R) ⊗ₜ[ℤ] (⟨D.idem (v j)⟩ : AsRing D.toDGA.A)) •
              (BaseDGModCarrier.gradingEquiv (R := R) (M := M) (s - sh j) z).1 := by
        intro z
        induction z using TensorProduct.inductionOn with
        | add z₁ z₂ h₁ h₂ => simp only [map_add, Submodule.coe_add, smul_add, h₁, h₂]
        | tmul r₁ w =>
          rcases w with ⟨⟨w, hw⟩⟩
          change (⟨r₁ ⊗ₜ[ℤ] ⟨op (D.idem (v j)) • w⟩⟩ : BaseDGModCarrier R M) =
            op ((1 : R) ⊗ₜ[ℤ] (⟨D.idem (v j)⟩ : AsRing D.toDGA.A)) • (⟨r₁ ⊗ₜ[ℤ] ⟨w⟩⟩ : BaseDGModCarrier R M)
          rw [BaseDGModCarrier.op_tmul_smul_tmul, one_mul]
      change inclF j ((retF j).baseChange R y) = ψ.1 (gR j)
      rw [hcomm y]
      have hy : (BaseDGModCarrier.gradingEquiv (R := R) (M := M) (s - sh j) y).1 = ψ.1 (gR j) :=
        congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _)
      rw [hy, ← ψ.2.2]
      congr 1; rw [show op ((1 : R) ⊗ₜ[ℤ] (⟨D.idem (v j)⟩ : AsRing D.toDGA.A)) • gR j = gR j from by
        change op ((1 : R) ⊗ₜ[ℤ] (⟨D.idem (v j)⟩ : AsRing D.toDGA.A)) •
          (⟨(1 : R) ⊗ₜ[ℤ] ⟨g j⟩⟩ : BaseDGModCarrier R P) = _
        rw [BaseDGModCarrier.op_tmul_smul_tmul, one_mul, hg_idem]]
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      simp only [map_add] at h₁ h₂ ⊢
      exact congrArg₂ (· + ·) h₁ h₂
    | tmul r' x =>
      obtain ⟨x⟩ := x
      -- Show `(bcHomMap R P M s (inv ψ)).1 ⟨r' ⊗ₜ ⟨x⟩⟩ = ∑ j, op (r' ⊗ₜ ⟨(e x j).1⟩) • inclF j (projR j ψ)`.
      have heval : ∀ (j : Fin m) (z : R ⊗[ℤ] F j),
          (bcHomMap R P M s (eZ.symm.toLinearMap.baseChange R
              ((LinearMap.single ℤ (fun k ↦ F k) j).baseChange R z))).1
            (⟨r' ⊗ₜ[ℤ] ⟨x⟩⟩ : BaseDGModCarrier R P) =
            op (r' ⊗ₜ[ℤ] (⟨(e x j).1⟩ : AsRing D.toDGA.A)) • inclF j z := by
        intro j z
        induction z using TensorProduct.inductionOn with
        | add z₁ z₂ h₁ h₂ =>
          simp only [map_add, Submodule.coe_add, LinearMap.add_apply, smul_add] at h₁ h₂ ⊢
          exact congrArg₂ (· + ·) h₁ h₂
        | tmul r₁ w =>
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, bcHomMap_tmul]
          change r₁ • (bcHomSingle R (mkZ (Pi.single j w)).val).1 ⟨r' ⊗ₜ[ℤ] ⟨x⟩⟩ =
            op (r' ⊗ₜ[ℤ] (⟨(e x j).1⟩ : AsRing D.toDGA.A)) • (⟨r₁ ⊗ₜ[ℤ] ⟨w.1.val.1⟩⟩ : BaseDGModCarrier R M)
          rw [bcHomSingle_tmul, BaseDGModCarrier.op_tmul_smul_tmul]
          have hsum : (mkZ (Pi.single j w)).val.1 x = op (e x j).1 • w.1.val.1 := by
            change ∑ k : Fin m, op (e x k).1 • (Pi.single (M := fun t ↦ F t) j w k).1.val.1 = _
            rw [Finset.sum_eq_single j]
            · rw [Pi.single_eq_same]
            · intro k _ hkj; rw [Pi.single_eq_of_ne hkj]; exact smul_zero _
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [hsum]; apply BaseDGModCarrier.ext
          rw [BaseDGModCarrier.val_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_comm]
      change (bcHomMap R P M s (eZ.symm.toLinearMap.baseChange R
          (∑ j : Fin m, (LinearMap.single ℤ (fun k ↦ F k) j).baseChange R (projR j ψ)))).1
        (⟨r' ⊗ₜ[ℤ] ⟨x⟩⟩ : BaseDGModCarrier R P) = ψ.1 (⟨r' ⊗ₜ[ℤ] ⟨x⟩⟩ : BaseDGModCarrier R P)
      simp only [map_sum, Submodule.coe_sum, LinearMap.sum_apply, heval, hrec, ← ψ.2.2]
      rw [← map_sum]; congr 1
      have hxp : (∑ j : Fin m, op (r' ⊗ₜ[ℤ] (⟨(e x j).1⟩ : AsRing D.toDGA.A)) • gR j) =
          ⟨r' ⊗ₜ[ℤ] ⟨x⟩⟩ := by
        apply BaseDGModCarrier.ext
        have hterm : ∀ j : Fin m,
            op (r' ⊗ₜ[ℤ] (⟨(e x j).1⟩ : AsRing D.toDGA.A)) • gR j =
              (⟨r' ⊗ₜ[ℤ] ⟨op (e x j).1 • g j⟩⟩ : BaseDGModCarrier R P) := fun j ↦ by
          change op _ • (⟨(1 : R) ⊗ₜ[ℤ] ⟨g j⟩⟩ : BaseDGModCarrier R P) = _
          rw [BaseDGModCarrier.op_tmul_smul_tmul, mul_one]
        simp_rw [hterm]
        change (∑ j : Fin m, (⟨r' ⊗ₜ[ℤ] ⟨op (e x j).1 • g j⟩⟩ : BaseDGModCarrier R P)).val = _
        have hvs : ∀ (S : Finset (Fin m)) (f : Fin m → BaseDGModCarrier R P),
            (∑ j ∈ S, f j).val = ∑ j ∈ S, (f j).val := by
          intro S f; induction S using Finset.induction_on with
          | empty => rfl
          | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, BaseDGModCarrier.val_add, ih]
        rw [hvs, ← TensorProduct.tmul_sum]; congr 1; apply AsAb.ext
        conv_rhs => rw [hx_expand x]
        have hva : ∀ (S : Finset (Fin m)) (f : Fin m → AsAb P.M),
            (∑ j ∈ S, f j).val = ∑ j ∈ S, (f j).val := by
          intro S f; induction S using Finset.induction_on with
          | empty => rfl
          | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AsAb.val_add, ih]
        exact hva Finset.univ _
      exact hxp
  exact ⟨hinj.injective, hsurj.surjective⟩

end IntegralARC.Crossing
