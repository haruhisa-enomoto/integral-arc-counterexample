/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.FieldHom
public import IntegralARC.Crossing.GraphSpecialization

/-! # The crossing calculation on field fibres

Transport the calculation over a field to the fibres of a single integral
family of vertex-cell resolutions. These are the Hom and scalar conditions
used in the returning orbit.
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

/-! ### Transport to `FieldMarkConditions` and scalar derived endomorphisms -/

/-- A `StrictDGAIso A B` induces an equivalence `D(B) ≌ D(A)` via `derivedRestriction e.fwd`. -/
def derivedEquivOfStrictDGAIso {R : Type 0} [CommRing R]
    {A B : DifferentialGradedAlgebra.{0, 0} R} (e : StrictDGAIso A B) :
    derivedCategory' B ≌ derivedCategory' A :=
  CategoryTheory.Equivalence.mk (derivedRestriction e.fwd) (derivedRestriction e.inv)
    ((derivedRestrictionIdIso B).symm ≪≫ eqToIso (by rw [e.comp_fwd_inv]) ≪≫
      (derivedRestrictionComp e.inv e.fwd).symm)
    (derivedRestrictionComp e.fwd e.inv ≪≫ eqToIso (by rw [e.comp_inv_fwd]) ≪≫
      derivedRestrictionIdIso A)

/-- `graphModPin ℤ n` is finite free over `ℤ`. -/
lemma graphModPin_free_finite_int (n : ℕ) :
    Module.Free ℤ (graphModPin ℤ n).M ∧ Module.Finite ℤ (graphModPin ℤ n).M := by
  let _ : Module ℤ (graphModPin ℤ n).M := (graphModPin ℤ n).module
  have h : (graphModPin ℤ n).M =
      (∀ v : Fin 8, (Fin (graphDim0 n v) → ℤ) × (Fin (graphDim1 n v) → ℤ)) := rfl
  exact ⟨inferInstance, inferInstance⟩

/-- `crossingGraphMod ℤ n` is finite free over `ℤ` (both totally and in every degree) and
torsion-free. -/
lemma crossingGraphMod_free_finite_int (n : ℕ) :
    Module.Free ℤ (crossingGraphMod ℤ n).M ∧ Module.Finite ℤ (crossingGraphMod ℤ n).M ∧
    TorsionFreeDG (crossingGraphMod ℤ n) ∧
    ∀ q : ℤ, Module.Free ℤ (AsAb ((crossingGraphMod ℤ n).grading q)) ∧
      Module.Finite ℤ (AsAb ((crossingGraphMod ℤ n).grading q)) := by
  have ⟨hLf, hLfin⟩ := graphModPin_free_finite_int n
  have hf : Module.Free ℤ (crossingGraphMod ℤ n).M :=
    inferInstanceAs (Module.Free ℤ ((graphModPin ℤ n).M ⊗[ℤ] (graphModPin ℤ n).M))
  have hfin : Module.Finite ℤ (crossingGraphMod ℤ n).M :=
    inferInstanceAs (Module.Finite ℤ ((graphModPin ℤ n).M ⊗[ℤ] (graphModPin ℤ n).M))
  have htf : TorsionFreeDG (crossingGraphMod ℤ n) := by
    intro m x hm hx
    have : Module.IsTorsionFree ℤ (crossingGraphMod ℤ n).M := inferInstance
    rw [← natCast_zsmul] at hx
    rcases smul_eq_zero.mp hx with h0 | h0
    · exact absurd (Int.ofNat_eq_zero.mp h0) hm.ne'
    · exact h0
  refine ⟨hf, hfin, htf, fun q ↦ ?_⟩
  have ⟨h1, h2⟩ := submodule_finite_free_int ((crossingGraphMod ℤ n).grading q)
  let e : AsAb ((crossingGraphMod ℤ n).grading q) ≃ₗ[ℤ] (crossingGraphMod ℤ n).grading q :=
    AddEquiv.toIntLinearEquiv
      { toFun := AsAb.val, invFun := AsAb.mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl }
  exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩

/-- Every `HasFiniteVertexCell` module over a `FiniteDirectedDGA ℤ` is finite free in every degree
and torsion-free. -/
lemma hasFiniteVertexCell_grading_free_finite_int (D : FiniteDirectedDGA ℤ)
    {P : DifferentialGradedModule.{0, 0, 0} D.toDGA} (hP : D.HasFiniteVertexCell P) :
    TorsionFreeDG P ∧
    ∀ q : ℤ, Module.Free ℤ (AsAb (P.grading q)) ∧ Module.Finite ℤ (AsAb (P.grading q)) := by
  have ⟨hf, hfin, _⟩ := hasFiniteVertexCell_free_finite_bounded D hP
  have htf : TorsionFreeDG P := by
    intro m x hm hx
    have : Module.IsTorsionFree ℤ P.M := inferInstance
    rw [← natCast_zsmul, zsmul_eq_module_smul P.module] at hx
    rcases smul_eq_zero.mp hx with h0 | h0
    · exact absurd (Int.ofNat_eq_zero.mp h0) hm.ne'
    · exact h0
  refine ⟨htf, fun q ↦ ?_⟩
  let eP : AsAb P.M ≃ₗ[ℤ] P.M :=
    { toFun := AsAb.val, invFun := AsAb.mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl,
      map_smul' := fun c x ↦ zsmul_eq_module_smul P.module c x.val }
  have hPfree : Module.Free ℤ (AsAb P.M) := Module.Free.of_equiv eP.symm
  have hPfin : Module.Finite ℤ (AsAb P.M) := Module.Finite.equiv eP.symm
  let S' : Submodule ℤ (AsAb P.M) :=
    { carrier := {x | x.val ∈ P.grading q}
      add_mem' := fun ha hb ↦ Submodule.add_mem _ ha hb
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun c x hx ↦ by
        change c • x.val ∈ P.grading q
        rw [zsmul_eq_module_smul P.module c x.val]; exact Submodule.smul_mem _ c hx }
  have ⟨h1, h2⟩ := submodule_finite_free_int S'
  let e : AsAb (P.grading q) ≃ₗ[ℤ] S' :=
    AddEquiv.toIntLinearEquiv
      { toFun := fun x ↦ ⟨⟨x.val.1⟩, x.val.2⟩, invFun := fun x ↦ ⟨⟨x.1.val, x.2⟩⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩

/-- Degree-`n` differential of a `ℤ`-DG module as a `ℤ`-linear map on `AsAb (M.grading n)`. -/
def degDiffZ {A : DifferentialGradedAlgebra.{0, 0} ℤ} (M : DifferentialGradedModule.{0, 0, 0} A)
    (n : ℤ) : AsAb (M.grading n) →ₗ[ℤ] AsAb (M.grading (n + 1)) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x ↦ ⟨⟨M.d x.val.1, M.d_mem n x.val.1 x.val.2⟩⟩
      map_zero' := AsAb.ext (Subtype.ext (map_zero M.d))
      map_add' := fun x y ↦ AsAb.ext (Subtype.ext (map_add M.d x.val.1 y.val.1)) }

/-- A quasi-isomorphism between degreewise finite-free `ℤ`-DG modules stays a quasi-isomorphism
after base change to **every** commutative ring `R : Type 0`. -/
theorem baseChangeDGModMap_isQuasiIso_of_free {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {V Y : DifferentialGradedModule.{0, 0, 0} A} (f : V ⟶ Y)
    (hf : QuasiIso ((forgetToCochainComplex A).map f))
    (hVtf : TorsionFreeDG V) (hYtf : TorsionFreeDG Y)
    (hVff : ∀ q, Module.Free ℤ (AsAb (V.grading q)) ∧ Module.Finite ℤ (AsAb (V.grading q)))
    (hYff : ∀ q, Module.Free ℤ (AsAb (Y.grading q)) ∧ Module.Finite ℤ (AsAb (Y.grading q)))
    (R : Type 0) [CommRing R] :
    QuasiIso ((forgetToCochainComplex (baseChangeDGA R A)).map (baseChangeDGModMap R f)) := by
  let _ : ∀ q, Module.Free ℤ (AsAb (V.grading q)) := fun q ↦ (hVff q).1
  let _ : ∀ q, Module.Finite ℤ (AsAb (V.grading q)) := fun q ↦ (hVff q).2
  let _ : ∀ q, Module.Free ℤ (AsAb (Y.grading q)) := fun q ↦ (hYff q).1
  let _ : ∀ q, Module.Finite ℤ (AsAb (Y.grading q)) := fun q ↦ (hYff q).2
  -- Form the mapping-cone complex `C_n = AsAb (V.grading (n + 1)) × AsAb (Y.grading n)`.
  let C (n : ℤ) := AsAb (V.grading (n + 1)) × AsAb (Y.grading n)
  let dC (n : ℤ) : C n →ₗ[ℤ] C (n + 1) :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun p ↦
          (⟨⟨-(V.d p.1.val.1), Submodule.neg_mem _ (V.d_mem _ _ p.1.val.2)⟩⟩,
           ⟨⟨f.toFun p.1.val.1 + Y.d p.2.val.1,
             Submodule.add_mem _ (f.map_grading _ _ p.1.val.2) (Y.d_mem _ _ p.2.val.2)⟩⟩)
        map_zero' := Prod.ext (AsAb.ext (Subtype.ext (by change -(V.d 0) = 0; rw [map_zero, neg_zero])))
          (AsAb.ext (Subtype.ext (by change f.toFun 0 + Y.d 0 = 0; rw [map_zero, map_zero, add_zero])))
        map_add' := fun p q ↦ Prod.ext
          (AsAb.ext (Subtype.ext (by
            change -(V.d (p.1.val.1 + q.1.val.1)) = -(V.d p.1.val.1) + -(V.d q.1.val.1)
            rw [map_add, neg_add])))
          (AsAb.ext (Subtype.ext (by
            change f.toFun (p.1.val.1 + q.1.val.1) + Y.d (p.2.val.1 + q.2.val.1) =
              (f.toFun p.1.val.1 + Y.d p.2.val.1) + (f.toFun q.1.val.1 + Y.d q.2.val.1)
            rw [map_add, map_add]; abel))) }
  have hdC_sq : ∀ n : ℤ, (dC (n + 1)).comp (dC n) = 0 := fun n ↦ by
    apply LinearMap.ext; rintro ⟨⟨⟨v, hv⟩⟩, ⟨⟨y, hy⟩⟩⟩
    apply Prod.ext
    · apply AsAb.ext; apply Subtype.ext
      change -(V.d (-(V.d v))) = 0
      rw [map_neg, neg_neg]; exact LinearMap.congr_fun V.d_comp_d v
    · apply AsAb.ext; apply Subtype.ext
      change f.toFun (-(V.d v)) + Y.d (f.toFun v + Y.d y) = 0
      rw [map_neg, map_add, show Y.d (Y.d y) = 0 from LinearMap.congr_fun Y.d_comp_d y, add_zero,
        f_d f v, neg_add_cancel]
  -- Equivalence `S ⊗[ℤ] C n ≃ₗ[S] (baseChangeDGMod S V).grading (n + 1) × (baseChangeDGMod S Y).grading n`.
  let eC (S : Type 0) [CommRing S] (n : ℤ) :
      (S ⊗[ℤ] C n) ≃ₗ[S]
        ((baseChangeDGMod S V).grading (n + 1) × (baseChangeDGMod S Y).grading n) :=
    (TensorProduct.prodRight ℤ S S _ _).trans
      ((BaseDGModCarrier.gradingEquiv (R := S) (M := V) (n + 1)).prodCongr
        (BaseDGModCarrier.gradingEquiv (R := S) (M := Y) n))
  have heC_d : ∀ (S : Type 0) [CommRing S] (n : ℤ) (u : S ⊗[ℤ] C n),
      let p := eC S n u
      let q := eC S (n + 1) ((dC n).lTensor S u)
      q.1.1 = -((baseChangeDGMod S V).d p.1.1) ∧
      q.2.1 = (baseChangeDGModMap S f).toFun p.1.1 + (baseChangeDGMod S Y).d p.2.1 := by
    intro S _ n u
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ =>
      dsimp only at h₁ h₂ ⊢
      simp only [map_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add, h₁.1, h₁.2, h₂.1, h₂.2,
        neg_add]
      exact ⟨trivial, by abel⟩
    | tmul s p =>
      rcases p with ⟨⟨⟨v, hv⟩⟩, ⟨⟨y, hy⟩⟩⟩
      constructor
      · change (⟨s ⊗ₜ[ℤ] ⟨-(V.d v)⟩⟩ : BaseDGModCarrier S V) = -(⟨s ⊗ₜ[ℤ] ⟨V.d v⟩⟩ : BaseDGModCarrier S V)
        apply BaseDGModCarrier.ext; exact TensorProduct.tmul_neg s (⟨V.d v⟩ : AsAb V.M)
      · change (⟨s ⊗ₜ[ℤ] ⟨f.toFun v + Y.d y⟩⟩ : BaseDGModCarrier S Y) =
          (baseChangeDGModMap S f).toFun ⟨s ⊗ₜ[ℤ] ⟨v⟩⟩ + ⟨s ⊗ₜ[ℤ] ⟨Y.d y⟩⟩
        rw [baseChangeDGModMap_tmul]
        apply BaseDGModCarrier.ext
        exact TensorProduct.tmul_add (R := ℤ) s (⟨f.toFun v⟩ : AsAb Y.M) ⟨Y.d y⟩
  have hqi_iff : ∀ (S : Type 0) [CommRing S],
      IsQuasiIsomorphism (baseChangeDGModMap S f) ↔
        ∀ m : ℤ, LinearMap.range ((dC m).lTensor S) = LinearMap.ker ((dC (m + 1)).lTensor S) := by
    intro S _
    constructor
    · intro hqi m
      apply le_antisymm
      · rintro _ ⟨u, rfl⟩
        change ((dC (m + 1)).lTensor S) (((dC m).lTensor S) u) = 0
        rw [← LinearMap.lTensor_comp_apply, hdC_sq m, LinearMap.lTensor_zero, LinearMap.zero_apply]
      · intro u hu
        change ((dC (m + 1)).lTensor S) u = 0 at hu
        have ⟨h1, h2⟩ := heC_d S (m + 1) u
        rw [hu, map_zero] at h1 h2
        have h1' : (baseChangeDGMod S V).d (eC S (m + 1) u).1.1 = 0 := neg_eq_zero.mp h1.symm
        have h2' : (baseChangeDGModMap S f).toFun (eC S (m + 1) u).1.1 =
            (baseChangeDGMod S Y).d (-(eC S (m + 1) u).2.1) := by
          rw [map_neg]; exact eq_neg_of_add_eq_zero_left h2.symm
        have hv' : (eC S (m + 1) u).1.1 ∈ (baseChangeDGMod S V).grading ((m + 1) + 1) :=
          (eC S (m + 1) u).1.2
        have hy' : -(eC S (m + 1) u).2.1 ∈ (baseChangeDGMod S Y).grading (m + 1) :=
          Submodule.neg_mem _ (eC S (m + 1) u).2.2
        have hy'' : -(eC S (m + 1) u).2.1 ∈ (baseChangeDGMod S Y).grading (m + 1 + 1 - 1) := by
          rw [add_sub_cancel_right]; exact hy'
        obtain ⟨w0, hw0, hdw0⟩ := (hqi (m + 1 + 1)).2 _ hv' h1' ⟨_, hy'', h2'.symm⟩
        have hw0' : w0 ∈ (baseChangeDGMod S V).grading (m + 1) := by
          rw [add_sub_cancel_right] at hw0; exact hw0
        have hc0 : (baseChangeDGMod S Y).d (-(eC S (m + 1) u).2.1 - (baseChangeDGModMap S f).toFun w0) = 0 := by
          rw [map_sub, show (baseChangeDGMod S Y).d ((baseChangeDGModMap S f).toFun w0) =
            (baseChangeDGModMap S f).toFun ((baseChangeDGMod S V).d w0) from
              (LinearMap.congr_fun (baseChangeDGModMap S f).map_d w0).symm, hdw0, h2', sub_self]
        obtain ⟨x0, hx0, hdx0, z0, hz0, hdz0⟩ := (hqi (m + 1)).1 _
          (Submodule.sub_mem _ hy' ((baseChangeDGModMap S f).map_grading _ _ hw0')) hc0
        let a := w0 + x0
        have ha : a ∈ (baseChangeDGMod S V).grading (m + 1) := Submodule.add_mem _ hw0' hx0
        let b := -z0
        have hb : b ∈ (baseChangeDGMod S Y).grading (m + 1 - 1) := Submodule.neg_mem _ hz0
        have hda : (baseChangeDGMod S V).d a = (eC S (m + 1) u).1.1 := by
          simp only [a, map_add, hdw0, hdx0, add_zero]
        have hfa : (baseChangeDGModMap S f).toFun a = -(eC S (m + 1) u).2.1 + (baseChangeDGMod S Y).d b := by
          simp only [a, b, map_add, map_neg, hdz0]; abel
        have hm' : m + 1 - 1 = m := by omega
        have hb' : b ∈ (baseChangeDGMod S Y).grading m := hm' ▸ hb
        refine ⟨(eC S m).symm (⟨-a, Submodule.neg_mem _ ha⟩, ⟨b, hb'⟩), (eC S (m + 1)).injective ?_⟩
        have ⟨hq1, hq2⟩ := heC_d S m ((eC S m).symm (⟨-a, Submodule.neg_mem _ ha⟩, ⟨b, hb'⟩))
        rw [LinearEquiv.apply_symm_apply] at hq1 hq2
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change ((eC S (m + 1)) (((dC m).lTensor S) _)).1.1 = _
          rw [hq1]; change -((baseChangeDGMod S V).d (-a)) = _
          rw [map_neg, neg_neg, hda]
        · change ((eC S (m + 1)) (((dC m).lTensor S) _)).2.1 = _
          rw [hq2]; change (baseChangeDGModMap S f).toFun (-a) + (baseChangeDGMod S Y).d b = _
          rw [map_neg, hfa, neg_add, neg_neg, add_assoc, neg_add_cancel, add_zero]
    · intro hex n
      have hhex := hex (n - 1)
      have hn : n - 1 + 1 = n := sub_add_cancel n 1
      constructor
      · intro y hy hdy
        let u : S ⊗[ℤ] C (n - 1 + 1) := (eC S (n - 1 + 1)).symm (0, ⟨y, hn.symm ▸ hy⟩)
        have hu_ker : u ∈ LinearMap.ker ((dC (n - 1 + 1)).lTensor S) := by
          change ((dC (n - 1 + 1)).lTensor S) u = 0
          apply (eC S (n - 1 + 1 + 1)).injective
          rw [map_zero]
          have ⟨h1, h2⟩ := heC_d S (n - 1 + 1) u
          simp only [u, LinearEquiv.apply_symm_apply,
            Submodule.coe_zero, map_zero, neg_zero, zero_add, hdy] at h1 h2
          exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
        rw [← hhex] at hu_ker
        obtain ⟨w, hw⟩ := hu_ker
        have ⟨hq1, hq2⟩ := heC_d S (n - 1) w
        rw [hw] at hq1 hq2
        simp only [u, LinearEquiv.apply_symm_apply, Submodule.coe_zero] at hq1 hq2
        refine ⟨(eC S (n - 1) w).1.1, by convert (eC S (n - 1) w).1.2 using 2; omega,
          neg_eq_zero.mp hq1.symm, ⟨(eC S (n - 1) w).2.1, (eC S (n - 1) w).2.2, ?_⟩⟩
        exact eq_sub_of_add_eq' hq2.symm
      · intro v hv hdv ⟨y, hy, hfy⟩
        have hn2 : n - 2 + 1 = n - 1 := by omega
        let u : S ⊗[ℤ] C (n - 2 + 1) :=
          (eC S (n - 2 + 1)).symm (⟨v, by convert hv using 2; omega⟩, ⟨-y, Submodule.neg_mem _ (hn2.symm ▸ hy)⟩)
        have hu_ker : u ∈ LinearMap.ker ((dC (n - 2 + 1)).lTensor S) := by
          change ((dC (n - 2 + 1)).lTensor S) u = 0
          apply (eC S (n - 2 + 1 + 1)).injective
          rw [map_zero]
          have ⟨h1, h2⟩ := heC_d S (n - 2 + 1) u
          simp only [u, LinearEquiv.apply_symm_apply, hdv, neg_zero, map_neg, hfy, add_neg_cancel] at h1 h2
          exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
        rw [← hex (n - 2)] at hu_ker
        obtain ⟨w, hw⟩ := hu_ker
        have ⟨hq1, _⟩ := heC_d S (n - 2) w
        rw [hw] at hq1
        simp only [u, LinearEquiv.apply_symm_apply] at hq1
        refine ⟨-(eC S (n - 2) w).1.1, Submodule.neg_mem _ (hn2 ▸ (eC S (n - 2) w).1.2), ?_⟩
        rw [map_neg]; exact hq1.symm
  have hf_iso : IsQuasiIsomorphism f := isQuasiIsomorphism_of_quasiIso f hf
  refine quasiIso_of_isQuasiIsomorphism _ ((hqi_iff R).mpr fun m ↦ ?_)
  exact exact_lTensor_of_exact_zmod (dC m) (dC (m + 1)) (hdC_sq m)
    (fun p hp ↦ by
      have : Fact p.Prime := ⟨hp⟩
      exact (hqi_iff (ZMod p)).mp (isQuasiIsomorphism_baseChange_zmod p f hf_iso hVtf hYtf) m) R

/-- The derived isomorphism from a vertex-cell resolution survives every
base change, since the source and target have free terms. -/
def crossingGraphResIso (R : Type) [CommRing R] {i : ℕ}
    {P : DifferentialGradedModule.{0, 0, 0} (crossingFD ℤ).toDGA}
    (hP : (crossingFD ℤ).HasFiniteVertexCell P) (q : P ⟶ crossingGraphMod ℤ i)
    (hq : QuasiIso ((forgetToCochainComplex (crossingFD ℤ).toDGA).map q)) :
    (toDerivedCategory' (baseChangeDGA R (crossingFD ℤ).toDGA)).obj (baseChangeDGMod R P) ≅
    (toDerivedCategory' (baseChangeDGA R (crossingFD ℤ).toDGA)).obj
      (baseChangeDGMod R (crossingGraphMod ℤ i)) := by
  obtain ⟨hPtf, hPff⟩ := hasFiniteVertexCell_grading_free_finite_int (crossingFD ℤ) hP
  obtain ⟨_, _, hItf, hIff⟩ := crossingGraphMod_free_finite_int i
  let Q := toDerivedCategory' (baseChangeDGA R (crossingFD ℤ).toDGA)
  have : IsIso (Q.map (baseChangeDGModMap R q)) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr
      (baseChangeDGModMap_isQuasiIso_of_free q hq hPtf hItf hPff hIff R)
  exact asIso (Q.map (baseChangeDGModMap R q))

/-- Transport of `Hom_{D(crossingFD R)}(U_i, U_j⟦l⟧)` to `D(baseChangeDGA R (crossingFD ℤ))`
for any commutative ring `R : Type` `[CommRing R]`. -/
def crossingDerivedHomEquivBC (R : Type) [CommRing R] (i j : ℕ) (l : ℤ) :
    ((toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R i) ⟶
      ((toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R j))⟦l⟧) ≃
    ((toDerivedCategory' (baseChangeDGA R (crossingFD ℤ).toDGA)).obj
        (baseChangeDGMod R (crossingGraphMod ℤ i)) ⟶
      ((toDerivedCategory' (baseChangeDGA R (crossingFD ℤ).toDGA)).obj
        (baseChangeDGMod R (crossingGraphMod ℤ j)))⟦l⟧) :=
  let eB := bcCrossingIso R
  let eqD := derivedEquivOfStrictDGAIso eB
  let objIso (n : ℕ) : (toDerivedCategory' (baseChangeDGA R (crossingFD ℤ).toDGA)).obj
        (baseChangeDGMod R (crossingGraphMod ℤ n)) ≅
      eqD.functor.obj ((toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R n)) :=
    (toDerivedCategory' _).mapIso (bcCrossingGraphModIso R n) ≪≫
      toDerivedRestrictIsoR R eB.fwd (crossingGraphMod R n)
  eqD.fullyFaithfulFunctor.homEquiv.trans
    (Iso.homCongr (objIso i).symm
      (((derivedRestriction eB.fwd).commShiftIso l).app _ ≪≫
        (CategoryTheory.shiftFunctor _ l).mapIso (objIso j).symm))

/-- The equivalence identifying the two crossing algebras preserves the
specified scalar endomorphisms. -/
theorem crossingScalarEnd_iff (R : Type) [CommRing R] (i : ℕ) :
    Function.Bijective (fun c : R ↦
      (toDerivedCategory' (crossingFD R).toDGA).map (dgSmulR R c (crossingGraphMod R i))) ↔
    Function.Bijective (fun c : R ↦
      (toDerivedCategory' (baseChangeDGA R (crossingFD ℤ).toDGA)).map
        (dgSmulR R c (baseChangeDGMod R (crossingGraphMod ℤ i)))) := by
  let Bz := (crossingFD ℤ).toDGA
  let U := crossingGraphMod ℤ i
  let eB := bcCrossingIso R
  let eqD := derivedEquivOfStrictDGAIso eB
  let objIso : (toDerivedCategory' (baseChangeDGA R Bz)).obj (baseChangeDGMod R U) ≅
      eqD.functor.obj ((toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R i)) :=
    (toDerivedCategory' _).mapIso (bcCrossingGraphModIso R i) ≪≫
      toDerivedRestrictIsoR R eB.fwd (crossingGraphMod R i)
  let e2 : ((toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R i) ⟶
        (toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R i)) ≃
      ((toDerivedCategory' (baseChangeDGA R Bz)).obj (baseChangeDGMod R U) ⟶
        (toDerivedCategory' (baseChangeDGA R Bz)).obj (baseChangeDGMod R U)) :=
    eqD.fullyFaithfulFunctor.homEquiv.trans (Iso.homCongr objIso.symm objIso.symm)
  have hcomp2 : ∀ c : R, e2 ((toDerivedCategory' (crossingFD R).toDGA).map
        (dgSmulR R c (crossingGraphMod R i))) =
      (toDerivedCategory' (baseChangeDGA R Bz)).map (dgSmulR R c (baseChangeDGMod R U)) := by
    intro c
    dsimp only [e2, Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply, objIso]
    rw [Iso.homCongr_apply, Iso.symm_inv, Iso.symm_hom, Iso.trans_hom, Iso.trans_inv]
    have hnat := (toDerivedRestrictIsoR_naturality R eB.fwd
      (dgSmulR R c (crossingGraphMod R i))).symm
    rw [Category.assoc, ← Category.assoc ((toDerivedRestrictIsoR R eB.fwd _).hom)]
    erw [hnat]
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    change (toDerivedCategory' (baseChangeDGA R Bz)).map (bcCrossingGraphModIso R i).hom ≫
      (toDerivedCategory' (baseChangeDGA R Bz)).map
        ((restrictScalarsFunctor eB.fwd).map (dgSmulR R c (crossingGraphMod R i))) ≫
      (toDerivedCategory' (baseChangeDGA R Bz)).map (bcCrossingGraphModIso R i).inv = _
    rw [← (toDerivedCategory' (baseChangeDGA R Bz)).map_comp,
      ← (toDerivedCategory' (baseChangeDGA R Bz)).map_comp]
    congr 1; apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
    change (bcCrossingGraphModIso R i).inv.toFun (c • (bcCrossingGraphModIso R i).hom.toFun x) = c • x
    rw [map_smul]; congr 1
    exact LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun
      (bcCrossingGraphModIso R i).hom_inv_id) x
  rw [← Function.Bijective.of_comp_iff' e2.bijective]
  exact iff_of_eq (congrArg Function.Bijective (funext hcomp2))

/-- Over any field `k : Type` `[Field k]`, the base-changed crossing graph module satisfies
Proposition 4.7 inside `D(baseChangeDGA k (crossingFD ℤ).toDGA)`. -/
theorem crossingGraphMod_bc_field_props (k : Type) [Field k] :
    (∀ i j : ℕ, i ≠ j → ∀ l : ℤ,
      Subsingleton ((toDerivedCategory' (baseChangeDGA k (crossingFD ℤ).toDGA)).obj
          (baseChangeDGMod k (crossingGraphMod ℤ i)) ⟶
        ((toDerivedCategory' (baseChangeDGA k (crossingFD ℤ).toDGA)).obj
          (baseChangeDGMod k (crossingGraphMod ℤ j)))⟦l⟧)) ∧
    (∀ i : ℕ, ∀ l : ℤ, l ≠ 0 → l ≠ -1 →
      Subsingleton ((toDerivedCategory' (baseChangeDGA k (crossingFD ℤ).toDGA)).obj
          (baseChangeDGMod k (crossingGraphMod ℤ i)) ⟶
        ((toDerivedCategory' (baseChangeDGA k (crossingFD ℤ).toDGA)).obj
          (baseChangeDGMod k (crossingGraphMod ℤ i)))⟦l⟧)) ∧
    (∀ i : ℕ, Function.Bijective (fun c : k ↦
      (toDerivedCategory' (baseChangeDGA k (crossingFD ℤ).toDGA)).map
        (dgSmul c (baseChangeDGMod k (crossingGraphMod ℤ i))))) ∧
    (∀ i : ℕ, ¬ IsZero ((toDerivedCategory' (baseChangeDGA k (crossingFD ℤ).toDGA)).obj
      (baseChangeDGMod k (crossingGraphMod ℤ i)))) := by
  have hsc (i : ℕ) := (crossingScalarEnd_iff k i).mp (crossingGraphMod_scalarEnd_bijective_field k i)
  refine ⟨fun i j hij l ↦ (crossingDerivedHomEquivBC k i j l).subsingleton_congr.mp
      (crossingGraphMod_hom_subsingleton_ne_field k i j hij l),
    fun i l h0 h1 ↦ (crossingDerivedHomEquivBC k i i l).subsingleton_congr.mp
      (crossingGraphMod_hom_subsingleton_diag_field k i l h0 h1),
    hsc, fun i hz ↦ ?_⟩
  exact zero_ne_one ((hsc i).1 (hz.eq_of_src _ _))

/-- **Field mark conditions** for any family of finite vertex-cell resolutions `U n ⟶ U_n` over
`crossingFD ℤ`, specialized to any field `k : Type` `[Field k]` (including `ℚ` and `ZMod p`). -/
theorem crossingGraphRes_fieldMarkConditions (k : Type) [Field k]
    (U : ℕ → DifferentialGradedModule.{0, 0, 0} (crossingFD ℤ).toDGA)
    (hU : ∀ n, (crossingFD ℤ).HasFiniteVertexCell (U n))
    (qU : ∀ n, U n ⟶ crossingGraphMod ℤ n)
    (hqU : ∀ n, QuasiIso ((forgetToCochainComplex (crossingFD ℤ).toDGA).map (qU n))) :
    FieldMarkConditions k (crossingFD ℤ) U := by
  let qIso (n : ℕ) := crossingGraphResIso k (hU n) (qU n) (hqU n)
  obtain ⟨hne, hdiag, _, hnz⟩ := crossingGraphMod_bc_field_props k
  exact
    { nonzero := fun hz ↦ hnz 0 (hz.of_iso (qIso 0).symm)
      self := fun j hj ↦ subsingleton_hom_of_iso (qIso 0).symm
        ((CategoryTheory.shiftFunctor _ j).mapIso (qIso 0).symm) (hdiag 0 j (by omega) (by omega))
      laterToFirst := fun n hn j ↦ subsingleton_hom_of_iso (qIso n).symm
        ((CategoryTheory.shiftFunctor _ j).mapIso (qIso 0).symm) (hne n 0 (by omega) j) }

/-- **Scalar derived endomorphisms** for any finite vertex-cell resolution `U ⟶ crossingGraphMod ℤ n`
over any field `k : Type` `[Field k]` (including `ℚ` and `ZMod p`). -/
theorem crossingGraphRes_scalarEnd_bijective (k : Type) [Field k] (n : ℕ)
    (U : DifferentialGradedModule.{0, 0, 0} (crossingFD ℤ).toDGA)
    (hU : (crossingFD ℤ).HasFiniteVertexCell U)
    (qU : U ⟶ crossingGraphMod ℤ n)
    (hqU : QuasiIso ((forgetToCochainComplex (crossingFD ℤ).toDGA).map qU)) :
    Function.Bijective (fun c : k ↦
      (toDerivedCategory' (baseChangeDGA k (crossingFD ℤ).toDGA)).map
        (dgSmul c (baseChangeDGMod k U))) := by
  let Q := toDerivedCategory' (baseChangeDGA k (crossingFD ℤ).toDGA)
  let e := crossingGraphResIso k hU qU hqU
  let post := Iso.homCongr (Iso.refl (Q.obj (baseChangeDGMod k U))) e
  let pre := Iso.homCongr e.symm (Iso.refl (Q.obj (baseChangeDGMod k (crossingGraphMod ℤ n))))
  rw [← Function.Bijective.of_comp_iff' post.bijective]
  have h := pre.bijective.comp ((crossingGraphMod_bc_field_props k).2.2.1 n)
  refine (congrArg Function.Bijective (funext fun c ↦ ?_)).mp h
  simp only [Function.comp_apply, pre, post, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
    Iso.refl_inv, Category.comp_id, Category.id_comp]
  change Q.map (baseChangeDGModMap k qU) ≫ Q.map _ = Q.map _ ≫ Q.map (baseChangeDGModMap k qU)
  rw [← Q.map_comp, ← Q.map_comp]
  congr 1
  exact DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦
    ((baseChangeDGModMap k qU).toFun.map_smul c x).symm)

end IntegralARC.Crossing
