module

public import IntegralARC.Kernel.TwistCol
public import IntegralARC.Kernel.RowsOver
public import IntegralARC.Kernel.Env
public import IntegralARC.Kernel.ConeValues
public import IntegralARC.Kernel.ListCounit

/-! # A free bimodule model of the tensor with a column bimodule

Let positions `p` carry closed degree-zero idempotents `ε p` of a DG algebra `R`, sorted into the
blocks `blk p` of the vertices of a source quiver. The free `R`-bimodule on the cells

* `(p', p)` with `blk p' = blk p`, in degree `0` (vertex cells), and
* `(b, p', p)` for an arrow `b : i → j` with `blk p' = j`, `blk p = i`, in degree `|b| - 1`
  (arrow cells)

is a finite semifree right module over `Rᵉ = Rᵒᵖ ⊗ R` once a differential `δ` is given on the
cells (`data`). It models `S ⊗_B P` for the small cone `S` of the rows and the columns `P`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.ListModel

open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule MulOpposite
open DifferentialGraded.Bimodule Env

variable {k : Type} [CommRing k] (R : DifferentialGradedAlgebra.{0, 0} k)
  {Pos : Type} (ε : Pos → R.A)
  {ns : ℕ} (blk : Pos → Fin ns) {BA : Type}
  (bs bt : BA → Fin ns) (bdeg : BA → ℤ)

/-- The cells: vertex cells `(p', p)` and arrow cells `(b, p', p)`. -/
abbrev Cell (Pos BA : Type) := (Pos × Pos) ⊕ (BA × Pos × Pos)

/-- The idempotent of a cell; zero off the blocks. -/
def fCell : Cell Pos BA → (E R).A
  | .inl (p', p) => if blk p' = blk p then pt R (ε p') (ε p) else 0
  | .inr (b, p', p) => if blk p' = bt b ∧ blk p = bs b then pt R (ε p') (ε p) else 0

/-- The degree of a cell. -/
def degCell : Cell Pos BA → ℤ
  | .inl _ => 0
  | .inr (b, _, _) => bdeg b - 1

variable {ε} (hε0 : ∀ p, ε p ∈ R.grading 0) (hεi : ∀ p, ε p * ε p = ε p)
  (hεd : ∀ p, R.d (ε p) = 0)

include hε0 in
theorem pt_eps_mem (p' p : Pos) : pt R (ε p') (ε p) ∈ (E R).grading 0 := by
  simpa using pt_mem R (hε0 p') (hε0 p)

include hε0 in
theorem fCell_mem (c : Cell Pos BA) : fCell R ε blk bs bt c ∈ (E R).grading 0 := by
  rcases c with ⟨p', p⟩ | ⟨b, p', p⟩ <;> simp only [fCell] <;> split_ifs <;>
    first | exact pt_eps_mem R hε0 _ _ | exact Submodule.zero_mem _

include hε0 hεi in
theorem pt_eps_idem (p' p : Pos) : pt R (ε p') (ε p) * pt R (ε p') (ε p) = pt R (ε p') (ε p) := by
  rw [pt_mul_of_zero R (hε0 p') (hε0 p), hεi, hεi]

include hε0 hεi in
theorem fCell_idem (c : Cell Pos BA) :
    fCell R ε blk bs bt c * fCell R ε blk bs bt c = fCell R ε blk bs bt c := by
  rcases c with ⟨p', p⟩ | ⟨b, p', p⟩
  · simp only [fCell]
    split_ifs
    · exact pt_eps_idem R hε0 hεi _ _
    · exact zero_mul _
  · simp only [fCell]
    split_ifs
    · exact pt_eps_idem R hε0 hεi _ _
    · exact zero_mul _

include hεd in
theorem pt_eps_d (p' p : Pos) : (E R).d (pt R (ε p') (ε p)) = 0 := by
  rw [pt_d_of_closed R _ (hεd _), hεd, pt_zero_left]

include hεd in
theorem fCell_d (c : Cell Pos BA) : (E R).d (fCell R ε blk bs bt c) = 0 := by
  rcases c with ⟨p', p⟩ | ⟨b, p', p⟩
  · simp only [fCell]
    split_ifs
    · exact pt_eps_d R hεd _ _
    · exact map_zero (E R).d
  · simp only [fCell]
    split_ifs
    · exact pt_eps_d R hεd _ _
    · exact map_zero (E R).d

variable [Fintype Pos] [DecidableEq Pos] [Fintype BA] [DecidableEq BA]

variable (ε) in
/-- A differential on the cells. -/
structure Delta where
  δ : Cell Pos BA → Cell Pos BA → (E R).A
  δ_mem : ∀ j i, δ j i ∈ (E R).grading (degCell bdeg i - degCell bdeg j + 1)
  δ_left : ∀ j i, fCell R ε blk bs bt j * δ j i = δ j i
  δ_right : ∀ j i, δ j i * fCell R ε blk bs bt i = δ j i
  mc : ∀ j l, ∑ i, δ j i * δ i l + ((degCell bdeg j).negOnePow : ℤ) • (E R).d (δ j l) = 0

variable {R blk bs bt bdeg}

/-- The finite semifree `Rᵉ`-module of the cells. -/
def data (Δ : Delta R ε blk bs bt bdeg) : TwistCol.Data (E R) (Cell Pos BA) where
  deg := degCell bdeg
  f := fCell R ε blk bs bt
  f_mem := fCell_mem R blk bs bt hε0
  f_idem := fCell_idem R blk bs bt hε0 hεi
  f_d := fCell_d R blk bs bt hεd
  δ := Δ.δ
  δ_mem := Δ.δ_mem
  δ_left := Δ.δ_left
  δ_right := Δ.δ_right
  mc := Δ.mc

/-- The model as a right DG module over `Rᵉ`. -/
abbrev modE (Δ : Delta R ε blk bs bt bdeg) : DifferentialGradedModule.{0, 0, 0} (E R) :=
  TwistCol.module (data hε0 hεi hεd Δ)

/-- The model as a right DG module over `R`. -/
abbrev modR (Δ : Delta R ε blk bs bt bdeg) : DifferentialGradedModule.{0, 0, 0} R :=
  ofTensorRightModule R R (modE hε0 hεi hεd Δ)

variable (Δ : Delta R ε blk bs bt bdeg)

/-- The entries of an element of the model, read over `R`. -/
def entN (w : (modR hε0 hεi hεd Δ).M) : Cell Pos BA → (E R).A :=
  TwistCol.ent (data hε0 hεi hεd Δ) w

theorem entN_ext {w w' : (modR hε0 hεi hεd Δ).M}
    (h : entN hε0 hεi hεd Δ w = entN hε0 hεi hεd Δ w') : w = w' :=
  TwistCol.ent_ext (data hε0 hεi hεd Δ) h

theorem entN_add (w w' : (modR hε0 hεi hεd Δ).M) :
    entN hε0 hεi hεd Δ (w + w') = entN hε0 hεi hεd Δ w + entN hε0 hεi hεd Δ w' := rfl

theorem entN_sum {α : Type*} (s : Finset α) (g : α → (modR hε0 hεi hεd Δ).M) :
    entN hε0 hεi hεd Δ (∑ a ∈ s, g a) = ∑ a ∈ s, entN hε0 hεi hεd Δ (g a) :=
  TwistCol.ent_sum (data hε0 hεi hεd Δ) s g

theorem entN_smul (c : k) (w : (modR hε0 hεi hεd Δ).M) :
    entN hε0 hεi hεd Δ (c • w) = c • entN hε0 hεi hεd Δ w := rfl

theorem entN_zsmul (c : ℤ) (w : (modR hε0 hεi hεd Δ).M) :
    entN hε0 hεi hεd Δ (c • w) = c • entN hε0 hεi hεd Δ w :=
  TwistCol.ent_zsmul (data hε0 hεi hεd Δ) c w

theorem entN_rsmul (b : R.A) (w : (modR hε0 hεi hεd Δ).M) (c : Cell Pos BA) :
    entN hε0 hεi hεd Δ (op b • w) c = entN hε0 hεi hεd Δ w c * pt R 1 b := by
  change TwistCol.ent (data hε0 hεi hεd Δ)
    (op ((tensorIncludeRightHom (oppAlgebra R) R).toAlgebraHom b) •
      (show (modE hε0 hεi hεd Δ).M from w)) c = _
  rw [TwistCol.ent_smul, includeRight_eq]
  rfl

theorem entN_d (w : (modR hε0 hεi hεd Δ).M) (c : Cell Pos BA) :
    entN hε0 hεi hεd Δ ((modR hε0 hεi hεd Δ).d w) c =
      ∑ c', Δ.δ c c' * entN hε0 hεi hεd Δ w c' +
        ((degCell bdeg c).negOnePow : ℤ) • (E R).d (entN hε0 hεi hεd Δ w c) := rfl

theorem fCell_entN (w : (modR hε0 hεi hεd Δ).M) (c : Cell Pos BA) :
    fCell R ε blk bs bt c * entN hε0 hεi hεd Δ w c = entN hε0 hεi hεd Δ w c :=
  TwistCol.f_ent (data hε0 hεi hεd Δ) w c

theorem mem_gradingN_iff {n : ℤ} {w : (modR hε0 hεi hεd Δ).M} :
    w ∈ (modR hε0 hεi hεd Δ).grading n ↔
      ∀ c, entN hε0 hεi hεd Δ w c ∈ (E R).grading (n - degCell bdeg c) := Iff.rfl

/-- The element with entries `fCell c * g c`. -/
def mkN (g : Cell Pos BA → (E R).A) : (modR hε0 hεi hεd Δ).M :=
  (⟨fun c ↦ fCell R ε blk bs bt c * g c, fun c ↦ by
    change fCell R ε blk bs bt c * (fCell R ε blk bs bt c * g c) = _
    rw [← mul_assoc, fCell_idem R blk bs bt hε0 hεi]⟩ : TwistCol.sub (data hε0 hεi hεd Δ))

theorem entN_mkN (g : Cell Pos BA → (E R).A) (c : Cell Pos BA) :
    entN hε0 hεi hεd Δ (mkN hε0 hεi hεd Δ g) c = fCell R ε blk bs bt c * g c := rfl

end IntegralARC.Kernel.ListModel
