module

public import IntegralARC.Line.IntegralReturningOrbit
public import IntegralARC.Lift.TensorCellProjective

/-! # Field orbits from an integral cell orbit

An orbit of finite cell modules over `ℤ`, advanced by the Hom dual of a kernel and returned by
the kernel up to derived isomorphism, gives after scalar extension an orbit over every field.
Derived isomorphisms between homotopically projective modules are homotopy equivalences, which
scalar extension preserves; scalar extension commutes with the tensor product, and on a cell the
derived tensor product is the plain one.
-/

@[expose] public noncomputable section

namespace IntegralARC.Line

open CategoryTheory CategoryTheory.Limits
open DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule
open IntegralARC.Lift

section Transfer

variable (k : Type) [CommRing k] (D : FiniteDirectedDGA ℤ)

/-- **Tensor on an integral cell after scalar extension.** A derived isomorphism
`J ⊗ U ≅ V` of integral finite cells gives `J_k ⊗ᴸ U_k ≅ V_k`. -/
def derivedTensorBaseChangeIso (J : Bimodule D.toDGA D.toDGA)
    (hJ : (acyclic' D.toDGA).leftOrthogonal ((toHomotopyCategory D.toDGA).obj J.rightModule))
    {U V : DifferentialGradedModule.{0, 0, 0} D.toDGA}
    (hU : D.HasFiniteVertexCell U) (hV : D.HasFiniteVertexCell V)
    (e : (toDerivedCategory' D.toDGA).obj (tensorObj' J U) ≅ (toDerivedCategory' D.toDGA).obj V) :
    (derivedTensorFunctor (baseChangeBimodule k J)).obj
        ((toDerivedCategory' (baseChangeDGA k D.toDGA)).obj (baseChangeDGMod k U)) ≅
      (toDerivedCategory' (baseChangeDGA k D.toDGA)).obj (baseChangeDGMod k V) :=
  let N := baseChangeBimodule k J
  let Uk := baseChangeDGMod k U
  have hUk : (acyclic' (baseChangeDGA k D.toDGA)).leftOrthogonal
      ((toHomotopyCategory (baseChangeDGA k D.toDGA)).obj Uk) :=
    FiniteDirectedDGA.HasFiniteVertexCell.leftOrthogonal_acyclic (baseChangeFD k D)
      (baseChangeDGMod_hasFiniteVertexCell k D hU)
  haveI : IsIso ((derivedTensorFunctorCounit N).app
      ((toHomotopyCategory (baseChangeDGA k D.toDGA)).obj Uk)) :=
    isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal N _ hUk
  asIso ((derivedTensorFunctorCounit N).app
      ((toHomotopyCategory (baseChangeDGA k D.toDGA)).obj Uk)) ≪≫
    (quasiIsomorphisms' (baseChangeDGA k D.toDGA)).Q.mapIso
      ((tensorCompFunctor_quotient N).symm.app Uk) ≪≫
    (toDerivedCategory' (baseChangeDGA k D.toDGA)).mapIso (tensorBaseChangeIso k U J).symm ≪≫
    baseChangeDerivedIso k (leftOrthogonal_tensorObj_of_cell D J hJ hU)
      (FiniteDirectedDGA.HasFiniteVertexCell.leftOrthogonal_acyclic D hV) e

end Transfer

/-! ### Integral cell orbits -/

/-- An integral orbit of finite cells for the kernel `T` with first mark `P`: the Hom dual of
the kernel advances the orbit and the kernel returns it, up to derived isomorphism over `ℤ`.
The marks vanish in positive degrees. -/
structure IntegralCellOrbit (D : FiniteDirectedDGA ℤ) (T : Bimodule D.toDGA D.toDGA)
    (P : DifferentialGradedModule.{0, 0, 0} D.toDGA) where
  U : ℕ → DifferentialGradedModule.{0, 0, 0} D.toDGA
  cell : ∀ n, D.HasFiniteVertexCell (U n)
  initial : (toDerivedCategory' D.toDGA).obj (U 0) ≅ (toDerivedCategory' D.toDGA).obj P
  advance : ∀ n, (toDerivedCategory' D.toDGA).obj (tensorObj' (homDualBimodule T) (U n)) ≅
    (toDerivedCategory' D.toDGA).obj (U (n + 1))
  back : ∀ n, (toDerivedCategory' D.toDGA).obj (tensorObj' T (U (n + 1))) ≅
    (toDerivedCategory' D.toDGA).obj (U n)
  nonpositive : ∀ n (j : ℤ), 0 < j → (U n).grading j = ⊥

namespace IntegralCellOrbit

variable {D : FiniteDirectedDGA ℤ} {T : Bimodule D.toDGA D.toDGA}
  {P : DifferentialGradedModule.{0, 0, 0} D.toDGA} (O : IntegralCellOrbit D T P)

/-- The marks over a field. -/
abbrev fieldMark (k : Type) [CommRing k] (n : ℕ) : derivedCategory' (baseChangeDGA k D.toDGA) :=
  (toDerivedCategory' (baseChangeDGA k D.toDGA)).obj (baseChangeDGMod k (O.U n))

/-- **The field orbit of an integral cell orbit.** Given the Hom conditions over the field, the
scalar extensions of the integral marks form a returning orbit. -/
def toFieldReturningOrbit (k : Type) [Field k] (hT : D.HasFiniteVertexCell T.rightModule)
    (hDual : (acyclic' D.toDGA).leftOrthogonal
      ((toHomotopyCategory D.toDGA).obj (homDualBimodule T).rightModule))
    (hP : D.HasFiniteVertexCell P)
    (nonzero : ¬ IsZero (O.fieldMark k 0))
    (dedekindFinite : ∀ n, IsDedekindFiniteMonoid (End (O.fieldMark k n)))
    (self : ∀ j : ℤ, 0 < j →
      Subsingleton ((toDerivedCategory' (baseChangeDGA k D.toDGA)).obj (baseChangeDGMod k P) ⟶
        ((toDerivedCategory' (baseChangeDGA k D.toDGA)).obj (baseChangeDGMod k P))⟦j⟧))
    (laterToFirst : ∀ (n : ℕ), 0 < n → ∀ j : ℤ,
      Subsingleton (O.fieldMark k n ⟶
        ((toDerivedCategory' (baseChangeDGA k D.toDGA)).obj (baseChangeDGMod k P))⟦j⟧)) :
    FieldReturningOrbit k D T P where
  E := O.fieldMark k
  initial := baseChangeDerivedIso k
    (FiniteDirectedDGA.HasFiniteVertexCell.leftOrthogonal_acyclic D (O.cell 0))
    (FiniteDirectedDGA.HasFiniteVertexCell.leftOrthogonal_acyclic D hP) O.initial
  nonzero := nonzero
  advance n :=
    ((derivedTensor_baseChangeHomDual_iso_derivedHom k D T hT).app (O.fieldMark k n)).symm ≪≫
      derivedTensorBaseChangeIso k D (homDualBimodule T) hDual (O.cell n) (O.cell (n + 1))
        (O.advance n)
  back n := derivedTensorBaseChangeIso k D T
    (FiniteDirectedDGA.HasFiniteVertexCell.leftOrthogonal_acyclic D hT) (O.cell (n + 1)) (O.cell n)
    (O.back n)
  dedekindFinite := dedekindFinite
  nonpositive n := ⟨baseChangeDGMod k (O.U n),
    fun j hj ↦ baseChangeDGMod_grading_eq_bot k _ (O.nonpositive n j hj), ⟨Iso.refl _⟩⟩
  self := self
  laterToFirst := laterToFirst

end IntegralCellOrbit

end IntegralARC.Line
