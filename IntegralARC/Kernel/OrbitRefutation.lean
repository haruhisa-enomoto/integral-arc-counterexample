/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.PairEndpoint
public import IntegralARC.Kernel.StabConditions
public import IntegralARC.Line.OrbitRefutation

/-! # Ordinary ARC consequences of the kernel constructions

The orbit constructions give strict separation for free. The ordinary ARC
consequence uses neither that improvement nor any scalar endomorphism condition.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory IntegralARC.Lift IntegralARC.Line
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule

universe u in
/-- **The refutation from unshifted integral orbit data.** -/
theorem ShiftOrbitData.commRingRefutation (S : ShiftOrbitData) : CommRingRefutation.{u} := by
  obtain ⟨I, _, _⟩ := S.exists_returningOrbit (fun _ _ ↦ True) (fun _ ↦ trivial)
  exact I.commRingRefutation

universe u in
/-- **The refutation from stabilized kernel data.** -/
theorem StabOrbitData.commRingRefutation (S : StabOrbitData) : CommRingRefutation.{u} := by
  obtain ⟨I, _, _⟩ := S.exists_returningOrbit (fun _ _ ↦ True) (fun _ ↦ trivial)
  exact I.commRingRefutation

variable {A : FiniteDirectedDGA ℤ}

local instance (priority := high) {B : DifferentialGradedAlgebra.{0,0} ℤ}
    (M : DifferentialGradedModule.{0,0,0} B) : Module ℤ M.M := M.module

universe u in
/-- **From a finite kernel for successive marked pairs to the refutation.** -/
theorem PairKernel.commRingRefutation {X : ℕ → DifferentialGradedModule.{0,0,0} A.toDGA}
    (h : PairKernel A X (fun n ↦ X (n+1)))
    (hX : ∀ n, A.HasFiniteVertexCell (X n))
    (hn : ∀ n, ∃ (M : DifferentialGradedModule.{0,0,0} A.toDGA) (q : X n ⟶ M),
      Module.Finite ℤ M.M ∧ A.IsNonposMod M ∧ IsIso ((toDerivedCategory' A.toDGA).map q))
    (hr : FieldMarkConditions ℚ A X)
    (hp : ∀ p : ℕ, [Fact p.Prime] → FieldMarkConditions (ZMod p) A X) :
    CommRingRefutation.{u} := by
  obtain ⟨I, _, _⟩ := h.exists_returningOrbit hX hn hr hp (fun _ _ ↦ True) (fun _ _ _ _ ↦ trivial)
  exact I.commRingRefutation

end IntegralARC.Kernel
