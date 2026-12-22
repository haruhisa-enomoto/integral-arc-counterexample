module

public import IntegralARC.Line.IntegralReturningOrbit

/-! # The strict returning orbit

The geometric construction supplies exactly this data. Strict separation
and scalar derived endomorphisms let the stable character construction
produce a rank-one augmentation.
-/

@[expose] public noncomputable section

namespace IntegralARC.Line

open CategoryTheory DifferentialGraded DifferentialGradedModule

universe u

variable {k : Type u} [Field k]

/-- Scalar multiplication by `c : k` as an endomorphism of a right DG `A`-module `X`. -/
def dgSmul {A : DifferentialGradedAlgebra.{u, u} k} (c : k)
    (X : DifferentialGradedModule.{u, u, u} A) : X ⟶ X where
  toFun :=
    letI : Module k X.M := X.module
    c • LinearMap.id
  map_smul x a := by
    let _ : Module k X.M := X.module
    let _ : Module (MulOpposite A.A) X.M := X.rmodule
    let _ : IsScalarTower k (MulOpposite A.A) X.M := X.isScalarTower
    change c • (MulOpposite.op a • x) = MulOpposite.op a • (c • x)
    exact smul_comm c (MulOpposite.op a) x
  map_grading n x hx := by
    let _ : Module k X.M := X.module
    exact (X.grading n).smul_mem c hx
  map_d := by
    let _ : Module k X.M := X.module
    ext x
    change c • X.d x = X.d (c • x)
    exact (map_smul X.d c x).symm

/-- An integral returning orbit with **strict** degree separation `supJ < infP` and scalar
derived endomorphisms `End_{D(D_k)}(baseChangeDGMod k P) ≃ k` over `ℚ` and every `ZMod p`. -/
structure StrictIntegralReturningOrbit extends IntegralReturningOrbit where
  strictSeparation : supJ < infP
  rationalScalarEnd : Function.Bijective (fun c : ℚ ↦
    (toDerivedCategory' (baseChangeDGA ℚ D.toDGA)).map (dgSmul c (baseChangeDGMod ℚ P)))
  primeScalarEnd : ∀ (p : ℕ) [Fact p.Prime], Function.Bijective (fun c : ZMod p ↦
    (toDerivedCategory' (baseChangeDGA (ZMod p) D.toDGA)).map
      (dgSmul c (baseChangeDGMod (ZMod p) P)))

end IntegralARC.Line
