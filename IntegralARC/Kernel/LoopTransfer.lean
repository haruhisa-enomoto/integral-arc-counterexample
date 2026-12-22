module

public import IntegralARC.Kernel.LoopColumn
public import IntegralARC.Kernel.ColumnUnit

/-! # Transferring the column comparison through inversion of closed loops -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule
  IntegralARC.Lift

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [CommRing k] {R : DifferentialGradedAlgebra.{0,0} k}
  {P : Type} [Fintype P] [DecidableEq P] {ε : P → R.A}
  (hε0 : ∀ p, ε p ∈ R.grading 0) (hεi : ∀ p, ε p * ε p = ε p) (hεd : ∀ p, R.d (ε p) = 0)

section

variable {B : DifferentialGradedAlgebra.{0,0} k} (ρ : B.A →ₐ[k] Matrix P P R.A)
  (hcut : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = ρ a * Matrix.diagonal ε)
  (hgr : ∀ m a, a ∈ B.grading m → ρ a ∈ mxGr R m)
  (hd : CutD R (ε := ε) ρ)

local notation "Nb" => colBim R hε0 hεi hεd ρ hgr hd hcut
local notation "CV" => colV R hε0 hεi hεd

/-- The column formula without a finiteness assumption on the source quiver. -/
theorem colV_action (a : B.A) (y : (Nb).rightModule.M) :
    CV (lact (Nb) a y) = Matrix.mulVec (ρ a) (CV y) := by
  induction a using DirectSum.Decomposition.inductionOn B.grading with
  | zero =>
    simp only [map_zero, LinearMap.zero_apply, Matrix.zero_mulVec]
    rfl
  | add a a' ha ha' =>
    simp only [map_add, LinearMap.add_apply, Matrix.add_mulVec, ← ha, ← ha']
    rfl
  | @homogeneous m a =>
  induction y using DirectSum.Decomposition.inductionOn (Nb).rightModule.grading with
  | zero =>
    simp only [map_zero]
    exact (Matrix.mulVec_zero _).symm
  | add y y' hy hy' =>
    simp only [map_add]
    exact (map_add (colVHom R hε0 hεi hεd) _ _).trans (by
      rw [colVHom_apply, colVHom_apply, hy, hy']
      exact (Matrix.mulVec_add _ _ _).symm.trans
        (congrArg _ (map_add (colVHom R hε0 hεi hεd) y y').symm))
  | @homogeneous q y =>
    let _ : Module B.A (colModule R hε0 hεi hεd).M :=
      colActModule R hεi ρ hcut
    have _ : IsScalarTower k B.A (colModule R hε0 hεi hεd).M :=
      colAct_isScalarTower R hεi ρ hcut
    have key := bimoduleOfAction_action (colModule R hε0 hεi hεd)
      (colAct_mem R hεi ρ hcut hgr)
      (fun m _ a x ha _ ↦ colAct_leibniz R hε0 hεi hεd ρ hcut hgr hd m a x ha)
      (colAct_comm R hεi ρ hcut) m q a y
    have h2 : lact (Nb) (a : B.A) (y : (Nb).rightModule.M) =
        ((show (Nb).rightModule.grading (q + m) from
          ((Nb).leftAction.val.action m a).v q (q + m) (by omega) y) : (Nb).rightModule.M) := by
      rw [lact, leftActionTotal_apply]
      exact totalizeCochain_apply_of_eq _ _ m q (q + m) rfl _ y
    rw [h2]
    erw [key]
    rfl

end

namespace LoopTests

variable {n : ℕ} [Q : Quiver.{0} (Fin n)] {ι : Type} {D : QuiverDGData k (n := n)}
  (t : LoopTests D ι) (E : QuiverEvaluation k n (Matrix P P R.A))
  (hcut : ∀ a, Matrix.diagonal ε * E.algHom a * Matrix.diagonal ε = E.algHom a * Matrix.diagonal ε)
  (hcut' : ∀ a, Matrix.diagonal ε * E.algHom a * Matrix.diagonal ε = Matrix.diagonal ε * E.algHom a)
  (hgr : ∀ m a, a ∈ D.algebra.grading m → E.algHom a ∈ mxGr R m)
  (hd : CutD R (ε := ε) (B := D.algebra) E.algHom)
  (ht : ∀ i, E.algHom (t.x i) = E.idem (t.v i))

abbrev column :=
  colBim R hε0 hεi hεd (B := t.alg) (t.rho E) (t.rho_gr E hgr)
    (t.rho_d E hcut hcut' hgr hd ht) (t.rho_cut E hcut)

local notation "old" => colBim R hε0 hεi hεd (B := D.algebra) E.algHom hgr hd hcut
local notation "extP" => column hε0 hεi hεd t E hcut hcut' hgr hd ht

theorem action_incl (a : D.algebra.A) (y : (extP).rightModule.M) :
    lact (extP) (t.incl.toAlgebraHom a) y = lact (old) a y := by
  apply colV_ext R hε0 hεi hεd
  erw [colV_action, colV_action, t.rho_incl]

variable (hn : NonposLetters D)

include hn in
theorem unit_quasiIso [IsIso (adjD (old)).counit]
    (hr : Line.IsNonpositiveDGA R)
    (hdens : ∀ H : DifferentialGradedModule.{0,0,0} t.alg, (∀ n : ℤ, n ≠ 0 → H.grading n = ⊥) →
      ∃ X : derivedCategory' R, Nonempty
        ((toDerivedCategory' _).obj (restrictScalars t.incl H) ≅ (rHomD (old)).obj X)) :
    QuasiIso ((forgetToCochainComplex t.alg).map
      (Column.unit hε0 hεi hεd (t.rho E) (t.rho_cut E hcut) (t.rho_cut' E hcut')
        (t.rho_gr E hgr) (t.rho_d E hcut hcut' hgr hd ht))) := by
  let i : (extP).rightModule ≅ (old).rightModule := Iso.refl _
  have hi : ∀ a y, i.hom.toFun (lact (extP) (t.incl.toAlgebraHom a) y) =
      lact (old) a (i.hom.toFun y) := action_incl hε0 hεi hεd t E hcut hcut' hgr hd ht
  have := colRestrict_counit t.incl (old) (extP) i hi (t.epi hn)
  refine Column.unit_quasiIso _ _ _ _ _ _ _ _ (t.nonpos hn) hr ?_
  intro H h
  obtain ⟨X, ⟨e⟩⟩ := hdens H h
  exact colRestrict_density t.incl (old) (extP) i hi (t.epi hn) _
    ⟨X, ⟨(derivedRestrictionFactorization t.incl).app ((toHomotopyCategory t.alg).obj H) ≪≫
      (quasiIsomorphisms' _).Q.mapIso ((restrictScalarsHomotopyFunctorIso t.incl).app H) ≪≫ e⟩⟩

end LoopTests

end IntegralARC.Kernel
