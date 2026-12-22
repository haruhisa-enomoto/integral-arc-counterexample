module

public import IntegralARC.Kernel.RightTestKill
public import IntegralARC.Kernel.ProjectiveComposition
public import StacksFrontier.Algebra.DifferentialGraded.Module.LeftOrthogonalAcyclicGeneral

/-! # Restriction of projective resolutions over the enveloping algebra

For a finite directed DG algebra over a PID, restriction from its enveloping algebra
sends homotopically projective objects to homotopically projective objects. First we
prove this for the regular object by taking the exterior product over the ground ring.
Then tensor with this restricted regular bimodule computes restriction on all objects.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory IntegralARC.Lift MulOpposite
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

variable {R : Type} [CommRing R]

section Ground

variable [IsDomain R] [IsPrincipalIdealRing R]
  {C N : DifferentialGradedModule.{0, 0, 0} (groundDGA R)} [Module.Free R C.M] [Module.Finite R C.M]

/-- Solve the null-homotopy equation one degree further down. -/
theorem ground_homotopy_step (hN : N.toCochainComplex.Acyclic) (g : C ⟶ N) (q : ℤ)
    (h : C.M →ₗ[R] N.M) (hd : ∀ n x, x ∈ C.grading n → h x ∈ N.grading (n - 1))
    (he : ∀ n, q < n → ∀ x ∈ C.grading n, g.toFun x = N.d (h x) + h (C.d x)) :
    ∃ H : C.M →ₗ[R] N.M, (∀ n x, x ∈ C.grading n → H x ∈ N.grading (n - 1)) ∧
      ∀ n, q ≤ n → ∀ x ∈ C.grading n, g.toFun x = N.d (H x) + H (C.d x) := by
  classical
  let b := Module.Free.chooseBasis R (C.grading q)
  let r := (g.toFun - h.comp C.d).comp (C.grading q).subtype
  have hr (x : C.grading q) : r x ∈ N.grading (q - 1 + 1) := by
    rw [sub_add_cancel]
    refine Submodule.sub_mem _ (g.map_grading _ _ x.2) ?_
    have hd' := hd _ _ (C.d_mem _ _ x.2)
    rw [add_sub_cancel_right] at hd'
    exact hd'
  have hc (x : C.grading q) : N.d (r x) = 0 := by
    change N.d (g.toFun x.1 - h (C.d x.1)) = 0
    have hg : g.toFun (C.d x.1) = N.d (g.toFun x.1) := LinearMap.congr_fun g.map_d _
    have hdd : C.d (C.d x.1) = 0 := LinearMap.congr_fun C.d_comp_d _
    have e := he _ (lt_add_one q) _ (C.d_mem _ _ x.2)
    rw [map_sub, ← hg, e, hdd, map_zero, add_zero, sub_self]
  choose y hy hdy using fun i ↦ exists_d_eq_of_acyclic hN _ _ (hr (b i)) (hc (b i))
  let t := b.constr R (fun i ↦ (⟨y i, hy i⟩ : N.grading (q - 1)))
  let l := (N.grading (q - 1)).subtype.comp t
  have hl : N.d.comp l = r := by
    apply b.ext
    intro i
    simp only [l, t, LinearMap.comp_apply, Module.Basis.constr_basis, Submodule.subtype_apply]
    exact hdy i
  let p := (DirectSum.component R ℤ (fun i ↦ ↥(C.grading i)) q).comp
    (DirectSum.decomposeLinearEquiv C.grading).toLinearMap
  let H := h + (l - h.comp (C.grading q).subtype).comp p
  have hnew (x : C.grading q) : H x.1 = l x := by
    have hp : p x.1 = x := Subtype.ext (DirectSum.decompose_of_mem_same C.grading x.2)
    simp [H, hp]
  have hold {m : ℤ} (hm : m ≠ q) {x} (hx : x ∈ C.grading m) : H x = h x := by
    have hp : p x = 0 := Subtype.ext (DirectSum.decompose_of_mem_ne C.grading hx hm)
    simp [H, hp]
  refine ⟨H, fun n x hx ↦ ?_, fun n hn x hx ↦ ?_⟩
  · by_cases hn : n = q
    · subst n
      rw [hnew ⟨x, hx⟩]
      exact (t ⟨x, hx⟩).2
    · rw [hold hn hx]
      exact hd _ _ hx
  · rw [hold (by omega : n + 1 ≠ q) (C.d_mem _ _ hx)]
    rcases hn.eq_or_lt with rfl | hn
    · rw [hnew ⟨x, hx⟩]
      have eq : N.d (l ⟨x, hx⟩) = g.toFun x - h (C.d x) := LinearMap.congr_fun hl ⟨x, hx⟩
      rw [eq, sub_add_cancel]
    · rw [hold hn.ne' hx]
      exact he n hn x hx

theorem kProj_ground_of_bounded (C : DifferentialGradedModule.{0, 0, 0} (groundDGA R))
    [Module.Free R C.M] [Module.Finite R C.M] {lo hi : ℤ} (hb : ∀ n, n < lo ∨ hi < n → C.grading n = ⊥) :
    kProj (groundDGA R) C := by
  refine (General.leftOrthogonal_acyclic_iff _).2 fun N hN g ↦ ?_
  have aux (k : ℕ) : ∃ h : C.M →ₗ[R] N.M, (∀ n x, x ∈ C.grading n → h x ∈ N.grading (n - 1)) ∧
      ∀ n, hi - k < n → ∀ x ∈ C.grading n, g.toFun x = N.d (h x) + h (C.d x) := by
    induction k with
    | zero =>
      refine ⟨0, by simp, fun n hn x hx ↦ ?_⟩
      rw [hb n (.inr (by omega)), Submodule.mem_bot] at hx
      simp [hx]
    | succ k ih =>
      obtain ⟨h, hd, he⟩ := ih
      obtain ⟨H, hD, hE⟩ := ground_homotopy_step hN g _ h hd he
      exact ⟨H, hD, fun n hn ↦ hE n (by omega)⟩
  obtain ⟨h, hd, he⟩ := aux (hi - lo + 1).toNat
  let H : C.M →ₗ[(groundDGA R).Aᵐᵒᵖ] N.M :=
    { toFun := h
      map_add' := map_add h
      map_smul' := fun a x ↦ by
        let r : R := a.unop
        have ha : a = op (algebraMap R (groundDGA R).A r) := rfl
        rw [ha, op_algebraMap_smul, map_smul, RingHom.id_apply, op_algebraMap_smul] }
  refine (General.isNullHomotopic_iff_homotopic_zero g).mp ⟨H, hd, fun x ↦ ?_⟩
  change g.toFun x = N.d (h x) + h (C.d x)
  induction x using DirectSum.Decomposition.inductionOn C.grading with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | @homogeneous n x =>
    by_cases hn : n < lo
    · obtain ⟨x, hx⟩ := x
      rw [hb n (.inl hn), Submodule.mem_bot] at hx
      simp [hx]
    · exact he n (by omega) _ x.2

end Ground

variable {A : DifferentialGradedAlgebra.{0, 0} R}

/-- Exterior product with a projective ground complex preserves projectivity. -/
theorem kProj_extG {C : DifferentialGradedModule.{0, 0, 0} (groundDGA R)}
    (hC : kProj (groundDGA R) C) {S : DifferentialGradedModule.{0, 0, 0} A}
    (hS : kProj A S) : kProj A (extG C S) := by
  let φ := inclRightDGA (groundDGA R) A
  let J := dgExtLeftBimodule (groundDGA R) S
  have hJ : kProj A (Bimodule.restrictRight φ J).rightModule :=
    (acyclic' A).leftOrthogonal.prop_of_iso
      ((toHomotopyCategory A).mapIso ((regExtIso S).symm ≪≫ (restrictScalarsFunctor φ).mapIso
        ((tensorObj_dgExtLeftBimodule_iso (regularModule (groundDGA R)) S).symm ≪≫
          (tensorRegularIso J).val))) hS
  exact (acyclic' A).leftOrthogonal.prop_of_iso
    ((toHomotopyCategory A).mapIso ((tensorCompFunctorRestrictRightIso' φ J).app C ≪≫
      (restrictScalarsFunctor φ).mapIso (tensorObj_dgExtLeftBimodule_iso C S)))
    (kProj_tensor _ hJ hC)

/-- Restriction along a DG algebra map whose target is homotopically projective
over the source preserves homotopical projectivity. -/
theorem kProj_restrict {B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    (hφ : kProj A (restrictScalars φ (regularModule B)))
    {M : DifferentialGradedModule.{0, 0, 0} B} (hM : kProj B M) :
    kProj A (restrictScalars φ M) :=
  (acyclic' A).leftOrthogonal.prop_of_iso
    ((toHomotopyCategory A).mapIso ((tensorRegularRightNatIso φ).app M))
    (kProj_tensor (regularRight φ) hφ hM)

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- Projectivity on restriction to the second tensor factor. -/
theorem kProj_restrict_tensor (E : FiniteDirectedDGA R)
    {M : DifferentialGradedModule.{0, 0, 0} (tensorProduct E.toDGA A)}
    (hM : kProj (tensorProduct E.toDGA A) M) :
    kProj A (restrictScalars (inclRightDGA E.toDGA A) M) := by
  refine kProj_restrict _ ?_ hM
  let C := restrictScalars (baseHom E.toDGA) (regularModule E.toDGA)
  have : Module.Free R C.M := Module.Free.of_basis E.basis
  have : Module.Finite R C.M := Module.Finite.of_basis E.basis
  obtain ⟨lo, hi, hb⟩ := (hasFiniteVertexCell_regularModule E).bounded
  have hC : kProj (groundDGA R) C := kProj_ground_of_bounded C (lo := lo) (hi := hi) hb
  have hA : kProj A (regularModule A) := leftOrthogonal_acyclic_toHomotopyCategory_regularModule A
  let e := (restrictExtIso (baseHom E.toDGA) (regularModule E.toDGA) (regularModule A)).symm ≪≫
    (restrictScalarsFunctor (inclRightDGA E.toDGA A)).mapIso (dgExtModule_regular_iso E.toDGA A)
  exact (acyclic' A).leftOrthogonal.prop_of_iso ((toHomotopyCategory A).mapIso e)
    (kProj_extG hC hA)

/-- The right module of a projective enveloping-algebra resolution is projective. -/
theorem kProj_bimOf (B : FiniteDirectedDGA R)
    {M : DifferentialGradedModule.{0, 0, 0} B.envelopingFD.toDGA}
    (hM : kProj B.envelopingFD.toDGA M) : kProj B.toDGA (bimOf M).rightModule :=
  kProj_restrict_tensor (A := B.toDGA) B.oppFD hM

end IntegralARC.Kernel
