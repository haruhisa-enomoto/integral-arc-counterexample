module

public import IntegralARC.Kernel.RegularUnit
public import IntegralARC.Kernel.RowsOver

/-! # The unit in matrix coordinates

The entry of the unit at row i and column j is the matrix entry cut by
the two vertex idempotents. Nonpositive target and ordinary density imply
that this matrix map is a quasi-isomorphism when the counit is invertible.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.Column

open CategoryTheory DifferentialGraded DifferentialGradedModule
  DifferentialGraded.Bimodule IntegralARC.Line MulOpposite

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

variable {k : Type} [CommRing k] {R : DifferentialGradedAlgebra.{0,0} k}
  {Pos : Type} [Fintype Pos] [DecidableEq Pos] {ε : Pos → R.A}
  (hε0 : ∀ p, ε p ∈ R.grading 0) (hεi : ∀ p, ε p * ε p = ε p) (hεd : ∀ p, R.d (ε p) = 0)
  {B : DifferentialGradedAlgebra.{0,0} k} (ρ : B.A →ₐ[k] Matrix Pos Pos R.A)
  (hcut : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = ρ a * Matrix.diagonal ε)
  (hcut' : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = Matrix.diagonal ε * ρ a)
  (hgr : ∀ m a, a ∈ B.grading m → ρ a ∈ mxGr R m)
  (hd : CutD R (ε := ε) ρ)

local notation "N" => colModule R hε0 hεi hεd
local notation "P" => colBim R hε0 hεi hεd ρ hgr hd hcut
local notation "Rows" => RowsOver.module (N) hε0 hεi hεd ρ hcut' hgr hd
local notation "get" => RowsOver.ent (N) hε0 hεi hεd ρ hcut' hgr hd
local notation "isoH" => RowsOver.homIso (N) hε0 hεi hεd ρ hcut' hgr hd hcut
local notation "CV" => colV R hε0 hεi hεd
local notation "CG" => colGen R hε0 hεi hεd

def unit : regularModule B ⟶ Rows := regularUnit (P) ≫ (isoH).inv

local notation "u" => unit hε0 hεi hεd ρ hcut hcut' hgr hd

def entry (p q : Pos) : (Rows).M →ₗ[k] R.A where
  toFun z := CV (get z q) p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem entry_d (p q : Pos) (z : (Rows).M) :
    entry hε0 hεi hεd ρ hcut' hgr hd p q ((Rows).d z) =
      R.d (entry hε0 hεi hεd ρ hcut' hgr hd p q z) := rfl

theorem nonpos (hr : IsNonpositiveDGA R) (n : ℤ) (hn : 0 < n) :
    (Rows).grading n = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  apply RowsOver.ent_ext
  funext q
  apply colV_ext
  funext p
  have h : CV (get x q) p ∈ R.grading n := hx q p
  rw [hr n hn, Submodule.mem_bot] at h
  exact h

theorem unit_quasiIso [IsIso (adjD (P)).counit] (hb : IsNonpositiveDGA B)
    (hr : IsNonpositiveDGA R)
    (hdens : ∀ H : DifferentialGradedModule.{0,0,0} B, (∀ n : ℤ, n ≠ 0 → H.grading n = ⊥) →
      ∃ X : derivedCategory' R, Nonempty ((toDerivedCategory' B).obj H ≅ (rHomD (P)).obj X)) :
    QuasiIso ((forgetToCochainComplex B).map (u)) :=
  regularUnit_quasiIso (P) (colModule_leftOrthogonal R hε0 hεi hεd) hb hdens
    (nonpos hε0 hεi hεd ρ hcut' hgr hd hr) (isoH)

theorem unit_one (p : Pos) :
    get ((u).toFun 1) p = CG p := by
  let z : (regularModule B).grading 0 := ⟨1, SetLike.GradedOne.one_mem⟩
  have h := HomModuleData.compare_homogeneousEquiv
    (RowsOver.homData (N) hε0 hεi hεd ρ hcut' hgr hd hcut)
    (homPresentation (P) (N)) 0 ⟨(u).toFun z.1, (u).map_grading 0 _ z.2⟩
  have hc := congrArg (fun a ↦ a.val (CG p)) h
  have he : (u) ≫ (isoH).hom = regularUnit (P) := by erw [unit, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  have he' := (regularUnit_apply (P) 0 z (CG p)).trans
    (LinearMap.congr_fun (leftActionTotal_one B R (P).rightModule (P).leftAction.val) (CG p))
  change ((homPresentation (P) (N)).homogeneousEquiv 0
    ⟨((u) ≫ (isoH).hom).toFun z.1, ((u) ≫ (isoH).hom).map_grading 0 _ z.2⟩).val (CG p) =
      ∑ q, op (CV (CG p) q) • get ((u).toFun z.1) q at hc
  erw [he, he', colGen_val, Finset.sum_eq_single p
    (fun q _ hq ↦ by rw [Pi.single_eq_of_ne hq, op_zero, zero_smul]) (by simp),
    Pi.single_eq_same, RowsOver.ent_mem] at hc
  exact hc.symm

theorem unit_entry (a : B.A) (p q : Pos) :
    entry hε0 hεi hεd ρ hcut' hgr hd p q ((u).toFun a) = ε p * ρ a p q := by
  have h := (u).map_smul (1 : B.A) a
  change (u).toFun (1 * a) = _ at h
  rw [one_mul] at h
  change CV (get ((u).toFun a) q) p = _
  rw [h, RowsOver.ent_smul, colV_sum, Finset.sum_apply]
  simp only [colV_smul]
  rw [Finset.sum_eq_single p (fun i _ hi ↦ by erw [unit_one, colGen_val, Pi.single_eq_of_ne' hi, zero_mul])
    (by simp)]
  erw [unit_one, colGen_val, Pi.single_eq_same]

end IntegralARC.Kernel.Column
