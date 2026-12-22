module

public import IntegralARC.Kernel.ShiftKernel
public import IntegralARC.Line.SquareZeroExt
public import Mathlib.LinearAlgebra.DirectSum.Basis

/-! # Degree bounds and finiteness of the Hom dual

The Hom dual `Hom_B(T, B)` vanishes in degree `n` when no degree `p` of `T` has `B` nonzero in
degree `p + n`. Over a principal ideal domain it is finite free when `T` and `B` are finite free
and only finitely many degrees survive. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
open DifferentialGraded.Bimodule

variable {R : Type} [CommRing R] {A B : DifferentialGradedAlgebra.{0, 0} R}

local instance (priority := high) dgModModuleHighHD
    {C : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} C) :
    Module R M.M := M.module

local instance (priority := high) dgaModuleHighHD (C : DifferentialGradedAlgebra.{0, 0} R) :
    Module R C.A := C.isAlg.toModule

theorem homDual_grading_eq_bot (T : Bimodule A B) (n : ℤ)
    (h : ∀ p, T.rightModule.grading p = ⊥ ∨ B.grading (p + n) = ⊥) :
    (homDualBimodule T).rightModule.grading n = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have h0 : (homDualPresentation T).homogeneousEquiv n ⟨x, hx⟩ = 0 := by
    apply homogeneousMap_ext
    intro p y
    rcases h p with h | h
    · have hy : (y : T.rightModule.M) = 0 := by
        have : (y : T.rightModule.M) ∈ T.rightModule.grading p := y.2
        simpa [h] using this
      rw [hy, map_zero, map_zero]
    · have := ((homDualPresentation T).homogeneousEquiv n ⟨x, hx⟩).2.1 p y y.2
      change _ ∈ B.grading (p + n) at this
      rw [h, Submodule.mem_bot] at this
      exact this.trans (by simp)
  have := ((homDualPresentation T).homogeneousEquiv n).injective (h0.trans (map_zero _).symm)
  exact congrArg Subtype.val this

section Finite

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- Each degree of the Hom dual is finite free. -/
theorem homDual_grading_free_finite (T : Bimodule A B) [Module.Free R T.rightModule.M]
    [Module.Finite R T.rightModule.M] [Module.Free R B.A] [Module.Finite R B.A] (n : ℤ) :
    Module.Free R ((homDualBimodule T).rightModule.grading n) ∧
      Module.Finite R ((homDualBimodule T).rightModule.grading n) := by
  let e := (homDualPresentation T).homogeneousEquiv n
  have hF : Module.Finite R (HomogeneousMap B T.rightModule (regularModule B) n) :=
    inferInstance
  have hT : Module.Free R (HomogeneousMap B T.rightModule (regularModule B) n) :=
    inferInstance
  exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩

/-- The Hom dual is finite free when only finitely many degrees survive. -/
theorem homDual_free_finite (T : Bimodule A B) [Module.Free R T.rightModule.M]
    [Module.Finite R T.rightModule.M] [Module.Free R B.A] [Module.Finite R B.A] (S : Finset ℤ)
    (hS : ∀ n ∉ S, (homDualBimodule T).rightModule.grading n = ⊥) :
    Module.Free R (homDualBimodule T).rightModule.M ∧
      Module.Finite R (homDualBimodule T).rightModule.M := by
  let X := (homDualBimodule T).rightModule
  have hfree : ∀ n, Module.Free R (X.grading n) := fun n ↦ (homDual_grading_free_finite T n).1
  have hfin : ∀ n, Module.Finite R (X.grading n) := fun n ↦ (homDual_grading_free_finite T n).2
  have htop : (⊤ : Submodule R X.M) = ⨆ n ∈ S, X.grading n := by
    rw [← (DirectSum.Decomposition.isInternal X.grading).submodule_iSup_eq_top]
    apply le_antisymm
    · refine iSup_le fun n ↦ ?_
      by_cases hn : n ∈ S
      · exact le_biSup X.grading hn
      · rw [hS n hn]; exact bot_le
    · exact iSup₂_le fun n _ ↦ le_iSup X.grading n
  have hfinite : Module.Finite R X.M := by
    refine ⟨?_⟩
    rw [htop]
    exact Submodule.fg_biSup S X.grading (fun n _ ↦ Module.Finite.iff_fg.mp (hfin n))
  refine ⟨?_, hfinite⟩
  have := hfree
  exact Module.Free.of_equiv (DirectSum.decomposeLinearEquiv X.grading).symm

end Finite

end IntegralARC.Kernel
