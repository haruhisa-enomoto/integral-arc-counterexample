module

public import IntegralARC.Lift.SquareZeroBaseChange
public import IntegralARC.Line.PrimeFieldOrbit

/-! # The integral square-zero witness from fiberwise degree-gap orbits -/

@[expose] public noncomputable section

open DifferentialGraded DifferentialGradedModule
open IntegralARC.Lift

namespace IntegralARC.Line

universe u

section Fiber

variable (k : Type) [Field k]
variable (B : DifferentialGradedAlgebra.{0, 0} ℤ) (J : Bimodule B B)
variable (P : DifferentialGradedModule.{0, 0, 0} B) (d : ℕ)
variable [IsSupportedIn (baseChangeDGA k (squareZeroExt B J)) d]
variable [LineAlg.IsSupportedInMod (baseChangeDGMod k (SquareZeroExt.inflate B J P)) d]
variable [IsSupportedIn (baseChangeDGA k B) d]
variable [IsSupportedIn (squareZeroExt (baseChangeDGA k B) (baseChangeBimodule k J)) d]

/-- A degree-gap orbit whose initial representative is the base change of the integral
module gives the certificate for the prescribed square-zero fiber. -/
theorem DegreeGapPresentation.of_squareZero_baseChange
    (D : DegreeGapOrbitData (baseChangeDGA k B) (baseChangeBimodule k J) d)
    (hP : D.P = baseChangeDGMod k P)
    (hB : Module.Finite k (baseChangeDGA k B).A)
    (hJ : Module.Finite k (baseChangeBimodule k J).rightModule.M)
    (hM : Module.Finite k D.P.M) :
    Nonempty (DegreeGapPresentation k d (LineAlg (baseChangeDGA k (squareZeroExt B J)) d)
      (LineAlg.ofDG (d := d) (baseChangeDGMod k (SquareZeroExt.inflate B J P)))) := by
  let Tk := baseChangeDGA k (squareZeroExt B J)
  let X := baseChangeDGMod k (SquareZeroExt.inflate B J P)
  let C := baseChangeDGA k B
  let K := baseChangeBimodule k J
  let eA : LineAlg Tk d ≃ₐ[k] LineAlg (squareZeroExt C K) d := baseChangeSquareZeroLineEquiv (d := d) k B J
  have moduleComparison (Q : DifferentialGradedModule C) (hQ : Q = baseChangeDGMod k P)
      [LineAlg.IsSupportedInMod (SquareZeroExt.inflate C K Q) d] :
      ∃ e : LineAlg.OfDG d X ≃+ LineAlg.OfDG d (SquareZeroExt.inflate C K Q),
        ∀ (a : LineAlg Tk d) (x : LineAlg.OfDG d X), e (a • x) = eA a • e x := by
    subst Q
    exact ⟨LineAlg.ofDGAddEquiv (baseChangeInflateAddEquiv k B J P),
      baseChangeInflateLineAddEquiv_map_smul k B J P⟩
  let : LineAlg.IsSupportedInMod (SquareZeroExt.inflate C K D.P) d := D.hP_supp
  obtain ⟨e, he⟩ := moduleComparison D.P hP
  exact ⟨{
    base := C
    coefficient := K
    orbit := D
    baseFinite := hB
    coefficientFinite := hJ
    markFinite := hM
    algebraEquiv := eA.toRingEquiv
    moduleEquiv := e
    map_smul := he }⟩

end Fiber

end IntegralARC.Line
