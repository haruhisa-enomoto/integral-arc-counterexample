module

public import IntegralARC.Kernel.ConjugateKernel
public import IntegralARC.Kernel.RegradeConditions
public import IntegralARC.Kernel.RegradeEquivalence
public import IntegralARC.Kernel.StabOrbit
public import IntegralARC.Lift.NonposResolution

/-! # The endpoint for a finite kernel before regrading

A finite pair kernel between successive marks suffices when the marks have the
required fieldwise Hom groups and finite nonpositive representatives. Regrading
the entire diagram at once lets the construction of the kernel use the original
degrees throughout.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory IntegralARC.Lift IntegralARC.Line
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

/-- **The fieldwise mark conditions pass along derived isomorphisms of finite cells.** -/
theorem FieldMarkConditions.of_iso {k : Type} [Field k] {D : FiniteDirectedDGA ℤ}
    (hk : BCQuasi k D.toDGA) {Y Y' : ℕ → DifferentialGradedModule.{0, 0, 0} D.toDGA}
    (h : FieldMarkConditions k D Y) (hY : ∀ n, D.HasFiniteVertexCell (Y n))
    (hY' : ∀ n, D.HasFiniteVertexCell (Y' n))
    (e : ∀ n, (toDerivedCategory' D.toDGA).obj (Y' n) ≅ (toDerivedCategory' D.toDGA).obj (Y n)) :
    FieldMarkConditions k D Y' :=
  let E : ∀ n, fMark k D (Y' n) ≅ fMark k D (Y n) := fun n ↦
    bcDerivedIso k hk (hY' n).leftOrthogonal_acyclic (torsionFreeDG_of_cell D (hY' n))
      (torsionFreeDG_of_cell D (hY n)) (e n)
  { nonzero := fun hz ↦ h.nonzero (hz.of_iso (E 0).symm)
    self := fun j hj ↦ subsingleton_hom_of_iso (E 0).symm
      ((CategoryTheory.shiftFunctor _ j).mapIso (E 0).symm) (h.self j hj)
    laterToFirst := fun n hn j ↦ subsingleton_hom_of_iso (E n).symm
      ((CategoryTheory.shiftFunctor _ j).mapIso (E 0).symm) (h.laterToFirst n hn j) }

variable {A : FiniteDirectedDGA ℤ}

local instance (priority := high) {B : DifferentialGradedAlgebra.{0,0} ℤ}
    (M : DifferentialGradedModule.{0,0,0} B) : Module ℤ M.M := M.module

theorem nonpos_regrade {M : DifferentialGradedModule.{0,0,0} A.toDGA} (h : A.IsNonposMod M) :
    A.nonposRegrade.IsNonposMod (A.regradeEvenMod A.nonposShift M) := by
  intro p hp
  rw [Submodule.eq_bot_iff]
  intro x hx
  let x' : M.M := x
  change x' = 0
  rw [← FiniteDirectedDGA.sum_op_idem_smul (A := A) x']
  apply Finset.sum_eq_zero
  intro i _
  have hi : A.nonposShift i ≤ 0 := by
    simp only [FiniteDirectedDGA.nonposShift]
    have h1 : (0 : ℤ) ≤ max 0 A.maxDeg + 1 := by have := le_max_left 0 A.maxDeg; omega
    have h2 : (0 : ℤ) ≤ (i : ℕ) := by positivity
    nlinarith
  have h' : MulOpposite.op (A.idem i) • x' ∈ M.grading (p - 2 * A.nonposShift i) := hx i
  rwa [h _ (by omega), Submodule.mem_bot] at h'

/-- A replacement after regrading, uniformly bounded above by zero. -/
theorem exists_nonpos_regraded_model {X M : DifferentialGradedModule.{0,0,0} A.toDGA}
    (hf : Module.Finite ℤ M.M) (hn : A.IsNonposMod M)
    (q : X ⟶ M) (hq : IsIso ((toDerivedCategory' A.toDGA).map q)) :
    ∃ Y : DifferentialGradedModule.{0,0,0} A.nonposRegrade.toDGA,
      A.nonposRegrade.HasFiniteVertexCell Y ∧ A.nonposRegrade.IsNonposMod Y ∧
      Nonempty ((toDerivedCategory' A.nonposRegrade.toDGA).obj Y ≅
        (toDerivedCategory' A.nonposRegrade.toDGA).obj (A.regradeEvenMod A.nonposShift X)) := by
  let N := A.regradeEvenMod A.nonposShift M
  have : Module.Finite ℤ N.M := hf
  obtain ⟨lo, hi, hb⟩ := bounded_of_moduleFinite N
  obtain ⟨Y, f, hY, hYn, hq'⟩ := A.nonposRegrade.exists_nonpos_finiteVertexCell_qiso
    (fun p hp ↦ A.nonposRegrade_grading_eq_bot p hp) N
    (hasBoundedFGCohomology_of_finite _ N hb) (nonpos_regrade hn).noPosCohom
  let e := (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr hq'
  let e' := isIso_Q_regrade (s := A.nonposShift) q hq
  exact ⟨Y, hY, hYn, ⟨@asIso _ _ _ _ _ e ≪≫ (@asIso _ _ _ _ _ e').symm⟩⟩

/-- Regrade the kernel and replace the marks by nonpositive models.
It suffices to prove the extra condition on shifts of any finite cell model
of the regraded first mark. -/
theorem PairKernel.exists_returningOrbit {X : ℕ → DifferentialGradedModule.{0,0,0} A.toDGA}
    (h : PairKernel A X (fun n ↦ X (n+1)))
    (hX : ∀ n, A.HasFiniteVertexCell (X n))
    (hn : ∀ n, ∃ (M : DifferentialGradedModule.{0,0,0} A.toDGA) (q : X n ⟶ M),
      Module.Finite ℤ M.M ∧ A.IsNonposMod M ∧ IsIso ((toDerivedCategory' A.toDGA).map q))
    (hr : FieldMarkConditions ℚ A X)
    (hp : ∀ p : ℕ, [Fact p.Prime] → FieldMarkConditions (ZMod p) A X)
    (P : MarkProperty)
    (hP : ∀ Y : DifferentialGradedModule.{0, 0, 0} A.nonposRegrade.toDGA,
      A.nonposRegrade.HasFiniteVertexCell Y →
      ((toDerivedCategory' A.nonposRegrade.toDGA).obj Y ≅
        (toDerivedCategory' A.nonposRegrade.toDGA).obj (A.regradeEvenMod A.nonposShift (X 0))) →
      ∀ m : ℤ, P A.nonposRegrade (DifferentialGradedModule.shift Y m)) :
    ∃ I : IntegralReturningOrbit, I.supJ < I.infP ∧ P I.D I.P := by
  let B := A.nonposRegrade
  let V := fun n ↦ A.regradeEvenMod A.nonposShift (X n)
  have hV (n : ℕ) : B.HasFiniteVertexCell (V n) := (hX n).regrade A _
  have ex (n : ℕ) : ∃ Y : DifferentialGradedModule.{0,0,0} B.toDGA,
      B.HasFiniteVertexCell Y ∧ B.IsNonposMod Y ∧
      Nonempty ((toDerivedCategory' B.toDGA).obj Y ≅ (toDerivedCategory' B.toDGA).obj (V n)) := by
    obtain ⟨M, q, hf, hn', hq⟩ := hn n
    exact exists_nonpos_regraded_model hf hn' q hq
  choose Y hY hN e using ex
  let w := fun n ↦ (e n).some
  let a := fun n ↦ regradeAtProj A A.nonposShift (hX n).leftOrthogonal_acyclic ≪≫ (w n).symm
  have h' : PairKernel B Y (fun n ↦ Y (n+1)) :=
    h.conjugate (regradeBimodule_cell A _) (regradeDualBasis A _) (regrade_isEquivalence A _)
      a (fun n ↦ a (n+1))
  obtain ⟨K, hK, g⟩ := h'
  obtain ⟨d, hd⟩ := A.exists_isSupportedIn_nonposRegrade
  let T : ShiftOrbitData :=
    { D := B
      d₀ := d
      supported := hd
      K := K
      kernelCell := hK
      Y := Y
      markCell := hY
      advance := fun n ↦ ⟨homDualTensorIso K hK (hY n) ≪≫ (g n).2.some⟩
      back := fun n ↦ ⟨(tensorDerivedIso _ (hY (n+1)).leftOrthogonal_acyclic).symm ≪≫
        (g n).1.some⟩
      top := 0
      slope := 0
      markTop := fun n j hj ↦ hN n j (by simpa using hj)
      rational := FieldMarkConditions.of_iso bcQuasi_rat
        (hr.regrade ℚ A.nonposShift hX hV) hV hY w
      prime := fun p _ ↦ FieldMarkConditions.of_iso (bcQuasi_zmod p)
        ((hp p).regrade (ZMod p) A.nonposShift hX hV) hV hY w }
  exact T.exists_returningOrbit P (hP (Y 0) (hY 0) (w 0))

end IntegralARC.Kernel
