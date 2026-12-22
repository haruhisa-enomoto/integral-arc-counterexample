module

public import IntegralARC.Line.IntegralCellOrbit
public import IntegralARC.Lift.BaseChangeQuasiIso

/-! # Field orbits without a projective Hom dual

The advancing tensor `Tᵛ ⊗ Uₙ` need not be homotopically projective. It is torsion-free, and a
derived isomorphism from a finite cell to a torsion-free module survives scalar extension to
`ℚ` and to `ZMod p` (`Lift.bcDerivedIso`). This replaces the projectivity of the Hom dual in
`IntegralCellOrbit.toFieldReturningOrbit`. -/

@[expose] public noncomputable section

namespace IntegralARC.Line

open CategoryTheory CategoryTheory.Limits
open DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule
open IntegralARC.Lift

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

section Transfer

variable (k : Type) [CommRing k] (D : FiniteDirectedDGA ℤ)

/-- A finite cell over `ℤ` is torsion-free. -/
theorem torsionFreeDG_of_cell {U : DifferentialGradedModule.{0, 0, 0} D.toDGA}
    (hU : D.HasFiniteVertexCell U) : TorsionFreeDG U := by
  intro m x hm hx
  have := hU.free_finite.1
  let _ : Module ℤ U.M := U.module
  let b := Module.Free.chooseBasis ℤ U.M
  have h1 : m • b.repr x = 0 := by rw [← map_nsmul, hx, map_zero]
  have h2 : b.repr x = 0 := by
    ext i
    have := congrArg (fun c ↦ c i) h1
    simp only [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, nsmul_eq_mul] at this
    simpa [hm.ne'] using this
  exact b.repr.injective (h2.trans (map_zero _).symm)

/-- Torsion-freeness passes along isomorphisms. -/
theorem torsionFreeDG_of_iso {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    {X Y : DifferentialGradedModule.{0, 0, 0} A} (e : X ≅ Y) (hY : TorsionFreeDG Y) :
    TorsionFreeDG X := by
  intro m x hm hx
  have h : e.hom.toFun (m • x) = m • e.hom.toFun x := map_nsmul e.hom.toFun m x
  have h2 : e.hom.toFun x = 0 := hY m _ hm (by rw [← h, hx, map_zero])
  have h3 : e.inv.toFun (e.hom.toFun x) = x := by
    change (e.hom ≫ e.inv).toFun x = x
    rw [e.hom_inv_id]
    rfl
  rw [← h3, h2, map_zero]

/-- A module of homogeneous maps into a torsion-free module is torsion-free. -/
theorem torsionFreeDG_homModule {A B : DifferentialGradedAlgebra.{0, 0} ℤ}
    {N P : DifferentialGradedModule.{0, 0, 0} B} {L : BimoduleStructure A B N}
    (H : HomModuleData A B N P L) (hP : TorsionFreeDG P) : TorsionFreeDG H.module := by
  classical
  intro m x hm hx
  have hcomp : ∀ n, (DirectSum.decompose H.module.grading x n : H.module.M) = 0 := by
    intro n
    let c := DirectSum.decompose H.module.grading x n
    have hc : m • c = 0 := by
      have h0 : DirectSum.decompose H.module.grading (m • x) =
          m • DirectSum.decompose H.module.grading x :=
        map_nsmul (DirectSum.decomposeAddEquiv H.module.grading) m x
      have := congrArg (fun d ↦ d n) h0
      simp only [hx, DirectSum.decompose_zero] at this
      exact this.symm
    have hφ : H.homogeneousEquiv n c = 0 := by
      apply homogeneousMap_ext
      intro p y
      have h1 : m • (H.homogeneousEquiv n c).val y = 0 := by
        have := congrArg (fun φ ↦ (φ : HomogeneousMap B N P n).val y)
          (map_nsmul (H.homogeneousEquiv n) m c)
        simp only [hc, map_zero] at this
        exact this.symm
      rw [hP m _ hm h1]
      rfl
    have : c = 0 := (H.homogeneousEquiv n).injective (hφ.trans (map_zero _).symm)
    exact congrArg Subtype.val this
  rw [← DirectSum.sum_support_decompose H.module.grading x]
  exact Finset.sum_eq_zero fun n _ ↦ hcomp n

/-- The Hom-dual tensor with a finite cell is torsion-free. -/
theorem torsionFreeDG_homDualTensor (T : Bimodule D.toDGA D.toDGA)
    (hT : D.HasFiniteVertexCell T.rightModule) {U : DifferentialGradedModule.{0, 0, 0} D.toDGA}
    (hU : D.HasFiniteVertexCell U) : TorsionFreeDG (tensorObj' (homDualBimodule T) U) :=
  torsionFreeDG_of_iso (evalHomIso_of_hasFiniteVertexCell D T hT U)
    (torsionFreeDG_homModule _ (torsionFreeDG_of_cell D hU))

/-- **Tensor on an integral cell after scalar extension, for a torsion-free tensor.** -/
def derivedTensorBaseChangeIso' (hk : BCQuasi k D.toDGA) (J : Bimodule D.toDGA D.toDGA)
    {U V : DifferentialGradedModule.{0, 0, 0} D.toDGA}
    (hU : D.HasFiniteVertexCell U) (hV : D.HasFiniteVertexCell V)
    (hJU : TorsionFreeDG (tensorObj' J U))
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
    (bcDerivedIso k hk (FiniteDirectedDGA.HasFiniteVertexCell.leftOrthogonal_acyclic D hV)
      (torsionFreeDG_of_cell D hV) hJU e.symm).symm

end Transfer

namespace IntegralCellOrbit

variable {D : FiniteDirectedDGA ℤ} {T : Bimodule D.toDGA D.toDGA}
  {P : DifferentialGradedModule.{0, 0, 0} D.toDGA} (O : IntegralCellOrbit D T P)

/-- **The field orbit of an integral cell orbit, for a torsion-free advancing tensor.** -/
def toFieldReturningOrbit' (k : Type) [Field k] (hk : BCQuasi k D.toDGA)
    (hT : D.HasFiniteVertexCell T.rightModule)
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
      derivedTensorBaseChangeIso' k D hk (homDualBimodule T) (O.cell n) (O.cell (n + 1))
        (torsionFreeDG_homDualTensor D T hT (O.cell n)) (O.advance n)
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
