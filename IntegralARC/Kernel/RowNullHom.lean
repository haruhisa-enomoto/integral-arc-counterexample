module

public import IntegralARC.Kernel.RowModule
public import IntegralARC.Kernel.MatrixCone
public import IntegralARC.Lift.QuiverDiagonalGraded

/-! # Closed maps out of the row module are null-homotopic

Over a path algebra whose paths out of each vertex have bounded degrees, the row module of
vertex idempotents is a finite sum of corners `R e_v`. A closed graded map out of a corner into an
acyclic complex is null-homotopic for either sign convention (`exists_eq_d_add` and the parity
twist), hence so is a closed map out of the row module (`row_nullHom`). So the small cone of the
row module over a ranked source is homotopically projective (`rowResolution_leftOrthogonal`).
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule MulOpposite TauCeti TauCeti.PathAlgebra
  IntegralARC.Lift

/-- A DG module as a graded complex. -/
def GradedComplex.ofDG {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}
    (Y : DifferentialGradedModule.{0, 0, 0} A) : GradedComplex k where
  M := Y.M
  grading := Y.grading
  indep := (DirectSum.Decomposition.isInternal Y.grading).submodule_iSupIndep
  d := Y.d
  d_d z := LinearMap.congr_fun Y.d_comp_d z
  d_mem := Y.d_mem

theorem GradedComplex.ofDG_acyclic {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}
    {Y : DifferentialGradedModule.{0, 0, 0} A} (hY : Y.toCochainComplex.Acyclic) :
    (GradedComplex.ofDG Y).Acyclic :=
  fun m z hz hdz ↦ exists_d_eq_of_acyclic hY m z hz hdz

variable {k : Type} [CommRing k] {n : ℕ} [Quiver.{0} (Fin n)] (D : QuiverDGData k (n := n))

local notation "P" => pathAlgebra k (Fin n)
local notation "e" => vertexIdempotent k

attribute [local instance] dgModuleP dgTowerP

/-- **Closed maps out of a corner are null-homotopic**, for either sign. -/
theorem corner_nullHom {Z : GradedComplex k} (hZ : Z.Acyclic) {v : Fin n} {top : ℤ}
    (hbound : ∀ x : Quiver.TotalPath (Fin n), x.1 = v → pathWt D x ≤ top)
    {u : (regularModule D.algebra).M →ₗ[k] Z.M}
    (hue : ∀ y, u (op (e v) • y) = u y) {m : ℤ}
    (hdeg : ∀ (q : ℤ) (y : (regularModule D.algebra).M),
      y ∈ (regularModule D.algebra).grading q → u y ∈ Z.grading (q + m))
    (ε : ℤˣ) (hcl : ∀ y, Z.d (u y) = (ε : ℤ) • u ((regularModule D.algebra).d y)) :
    ∃ H : (regularModule D.algebra).M →ₗ[k] Z.M, (∀ y, H (op (e v) • y) = H y) ∧
      (∀ (q : ℤ) (y : (regularModule D.algebra).M),
        y ∈ (regularModule D.algebra).grading q → H y ∈ Z.grading (q + (m - 1))) ∧
      ∀ y, u y = Z.d (H y) + (ε : ℤ) • H ((regularModule D.algebra).d y) := by
  have hY : (acyclic' D.algebra).leftOrthogonal
      ((toHomotopyCategory D.algebra).obj (regularModule D.algebra)) :=
    leftOrthogonal_acyclic_of_iso D.algebra ((shiftZeroIso D.algebra).app (regularModule D.algebra))
      (leftOrthogonal_acyclic_toHomotopyCategory_shift_regularModule D.algebra 0)
  rcases Int.units_eq_one_or (ε * m.negOnePow) with h | h
  · have hε : ε = m.negOnePow := by
      have := congrArg (· * m.negOnePow) h
      simpa [mul_assoc, ← sq, Int.units_sq] using this
    subst hε
    exact exists_eq_d_add (regularModule D.algebra) hY hZ hbound hue hdeg hcl
  · -- twist by the parity involution
    let Y := regularModule D.algebra
    have hε : (ε : ℤ) = -(m.negOnePow : ℤ) := by
      have := congrArg (fun t : ℤˣ ↦ ((t * m.negOnePow : ℤˣ) : ℤ)) h
      simp only [mul_assoc, ← sq, Int.units_sq, mul_one] at this
      rw [this, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul]
    have hpp : ∀ y, parity Y (parity Y y) = y := by
      intro y
      induction y using DirectSum.Decomposition.inductionOn Y.grading with
      | zero => simp
      | @homogeneous q y =>
        rw [parity_of_mem Y y.2, map_zsmul, parity_of_mem Y y.2, smul_smul, ← Units.val_mul,
          ← sq, Int.units_sq, Units.val_one, one_smul]
      | add y y' hy hy' => rw [map_add, map_add, hy, hy']
    obtain ⟨H, hHe, hHd, hH⟩ := exists_eq_d_add Y hY hZ hbound (u := u ∘ₗ parity Y)
      (fun y ↦ by
        simp only [LinearMap.comp_apply]
        rw [parity_smul Y (e_deg v), hue])
      (fun q y hy ↦ hdeg q _ (parity_mem Y hy))
      (fun y ↦ by
        simp only [LinearMap.comp_apply]
        rw [hcl, parity_d, map_neg, hε, smul_neg, neg_smul])
    refine ⟨H ∘ₗ parity Y, fun y ↦ ?_, fun q y hy ↦ hHd q _ (parity_mem Y hy), fun y ↦ ?_⟩
    · simp only [LinearMap.comp_apply]
      rw [parity_smul Y (e_deg v), hHe]
    · have := hH (parity Y y)
      simp only [LinearMap.comp_apply, hpp] at this
      rw [this, LinearMap.comp_apply, LinearMap.comp_apply]
      change _ = _ + _ • H (parity Y (Y.d y))
      rw [parity_d, map_neg, smul_neg, hε, neg_smul, neg_neg]

section RowSec

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] {ε : Pos → D.algebra.A}
  (hε0 : ∀ p, ε p ∈ D.algebra.grading 0) (hεi : ∀ p, ε p * ε p = ε p)
  (hεd : ∀ p, D.algebra.d (ε p) = 0)
  {B : DifferentialGradedAlgebra.{0, 0} k} (ρ : B.A →ₐ[k] Matrix Pos Pos D.algebra.A)
  (hcut' : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = Matrix.diagonal ε * ρ a)
  (hgr : ∀ m a, a ∈ B.grading m → ρ a ∈ mxGr D.algebra m)
  (hd : CutD D.algebra (ε := ε) ρ)

local notation "Row" => rowModule D.algebra hε0 hεi hεd ρ hcut' hgr hd
local notation "RV" => rowV D.algebra hε0 hεi hεd ρ hcut' hgr hd

/-- The row with one entry, as a linear map. -/
def rowSingleL (p : Pos) : (regularModule D.algebra).M →ₗ[k] (Row).M where
  toFun r := rowSingle D.algebra hεi p r
  map_add' r s := rowSingle_add D.algebra hεi p r s
  map_smul' c r := by
    apply Subtype.ext
    change (Pi.single p ((c • r) * ε p) : Pos → D.algebra.A) = c • Pi.single p (r * ε p)
    rw [smul_mul_assoc, Pi.single_smul]

theorem rowV_rowSingleL (p : Pos) (r : (regularModule D.algebra).M) :
    RV (rowSingleL D hε0 hεi hεd ρ hcut' hgr hd p r) = Pi.single p (r * ε p) := rfl

/-- An entry of a row, as a linear map. -/
def rowEntryL (p : Pos) : (Row).M →ₗ[k] (regularModule D.algebra).M where
  toFun x := RV x p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rowV_sum {ι : Type*} (s : Finset ι) (f : ι → (Row).M) :
    RV (∑ i ∈ s, f i) = ∑ i ∈ s, RV (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

theorem sum_rowSingleL (x : (Row).M) :
    ∑ p, rowSingleL D hε0 hεi hεd ρ hcut' hgr hd p (RV x p) = x := by
  apply rowV_ext
  funext q
  have hx := rowV_mem D.algebra hε0 hεi hεd ρ hcut' hgr hd x q
  rw [rowV_sum, Finset.sum_apply, Finset.sum_eq_single q]
  · change (Pi.single q (RV x q * ε q) : Pos → D.algebra.A) q = _
    rw [Pi.single_eq_same, hx]
  · intro b _ hb
    change (Pi.single b (RV x b * ε b) : Pos → D.algebra.A) q = 0
    rw [Pi.single_eq_of_ne' hb]
  · simp

theorem d_rowSingleL (p : Pos) (r : (regularModule D.algebra).M) :
    (Row).d (rowSingleL D hε0 hεi hεd ρ hcut' hgr hd p r) =
      rowSingleL D hε0 hεi hεd ρ hcut' hgr hd p ((regularModule D.algebra).d r) := by
  apply rowV_ext
  funext q
  rw [rowV_d, rowV_rowSingleL, rowV_rowSingleL]
  by_cases h : q = p
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same, DGA.d_mul_closed D.algebra (hε0 q) (hεd q)]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

/-- **Closed maps out of the row module into an acyclic complex are null-homotopic**, when the
idempotents are vertex idempotents at vertices with bounded paths. -/
theorem row_nullHom (w : Pos → Fin n) (hw : ∀ p, ε p = e (w p))
    (hbound : ∀ p, ∃ top : ℤ, ∀ x : Quiver.TotalPath (Fin n), x.1 = w p → pathWt D x ≤ top)
    {Z : GradedComplex k} (hZ : Z.Acyclic) {m : ℤ} (σ : ℤˣ) (u : (Row).M →ₗ[k] Z.M)
    (hdeg : ∀ (q : ℤ) (x : (Row).M), x ∈ (Row).grading q → u x ∈ Z.grading (q + m))
    (hcl : ∀ x, Z.d (u x) = (σ : ℤ) • u ((Row).d x)) :
    ∃ H : (Row).M →ₗ[k] Z.M,
      (∀ (q : ℤ) (x : (Row).M), x ∈ (Row).grading q → H x ∈ Z.grading (q + (m - 1))) ∧
      ∀ x, u x = Z.d (H x) + (σ : ℤ) • H ((Row).d x) := by
  have hp : ∀ p : Pos, ∃ H : (regularModule D.algebra).M →ₗ[k] Z.M,
      (∀ (q : ℤ) (y : (regularModule D.algebra).M),
        y ∈ (regularModule D.algebra).grading q → H y ∈ Z.grading (q + (m - 1))) ∧
      ∀ y, u (rowSingleL D hε0 hεi hεd ρ hcut' hgr hd p y) =
        Z.d (H y) + (σ : ℤ) • H ((regularModule D.algebra).d y) := by
    intro p
    obtain ⟨top, htop⟩ := hbound p
    obtain ⟨H, -, hHd, hH⟩ := corner_nullHom D hZ htop
      (u := u ∘ₗ rowSingleL D hε0 hεi hεd ρ hcut' hgr hd p)
      (fun y ↦ by
        simp only [LinearMap.comp_apply]
        congr 1
        apply rowV_ext
        rw [rowV_rowSingleL, rowV_rowSingleL]
        change (Pi.single p ((y * e (w p)) * ε p) : Pos → D.algebra.A) = _
        rw [mul_assoc, ← hw, hεi])
      (fun q y hy ↦ hdeg q _ (rowSingle_mem D.algebra hε0 hεi p hy)) σ
      (fun y ↦ by
        simp only [LinearMap.comp_apply]
        rw [hcl, d_rowSingleL])
    exact ⟨H, hHd, hH⟩
  choose H hHd hH using hp
  refine ⟨∑ p, H p ∘ₗ rowEntryL D hε0 hεi hεd ρ hcut' hgr hd p, fun q x hx ↦ ?_, fun x ↦ ?_⟩
  · rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun p _ ↦ hHd p q _ (hx p)
  · conv_lhs => rw [← sum_rowSingleL D hε0 hεi hεd ρ hcut' hgr hd x]
    simp only [map_sum, hH, LinearMap.sum_apply, LinearMap.comp_apply,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    rfl

/-- **The small cone of the row module is homotopically projective** over a ranked source. -/
theorem rowResolution_leftOrthogonal {ns : ℕ} [Quiver.{0} (Fin ns)]
    [∀ i j : Fin ns, DecidableEq (i ⟶ j)] (Ds : QuiverDGData k (n := ns))
    (ρ : Ds.algebra.A →ₐ[k] Matrix Pos Pos D.algebra.A)
    (hcut' : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = Matrix.diagonal ε * ρ a)
    (hgr : ∀ m a, a ∈ Ds.algebra.grading m → ρ a ∈ mxGr D.algebra m)
    (hd : CutD D.algebra (ε := ε) ρ)
    (w : Pos → Fin n) (hw : ∀ p, ε p = e (w p))
    (hbound : ∀ p, ∃ top : ℤ, ∀ x : Quiver.TotalPath (Fin n), x.1 = w p → pathWt D x ≤ top)
    (μ : (Σ i j : Fin ns, i ⟶ j) → ℕ)
    (hμ : ∀ b : (Σ i j : Fin ns, i ⟶ j), Ds.algebra.d (ofArrow b.2.2) ∈
      QuiverDGData.rankSpan k (fun c ↦ μ c < μ b))
    (N : ℕ) (hN : ∀ b, μ b < N) :
    (acyclic' Ds.algebra).leftOrthogonal ((toHomotopyCategory Ds.algebra).obj
      (Ds.rightDiagonalResolution (rowModule D.algebra hε0 hεi hεd ρ hcut' hgr hd))) := by
  refine Ds.tensorDiagonal_leftOrthogonal_of_nullHom _ (fun Y hY ↦ ?_) μ hμ N hN
  intro m σ u hu hcl
  obtain ⟨H, hHd, hH⟩ := row_nullHom D hε0 hεi hεd ρ hcut' hgr hd w hw hbound
    (GradedComplex.ofDG_acyclic hY) σ u hu (fun x ↦ by change Y.d (u x) = _; rw [hcl x, Units.smul_def]; rfl)
  exact ⟨H, hHd, fun x ↦ (hH x).trans (by rw [Units.smul_def]; rfl)⟩

end RowSec

end IntegralARC.Kernel
