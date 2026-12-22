module

public import IntegralARC.Kernel.ListModel

/-! # The small cone of the rows into the rows over the cell model

Keep the setting of `Kernel/ListCounit.lean`: a column bimodule `P` of a matrix representation
`ρ` of a source `B` over a target `R`, with the vertex idempotents of `B` represented by the
diagonal blocks `blk p = v` after cutting by `ε` (`hρe`). Let `M` be the cell model of `Kernel/ListModel.lean` for the
arrows of `B`, with a differential `Δ` vanishing on the vertex cells.

The vertex value `f(x)_p = ∑_{p'} g_{(p', p)} · (x_{p'} ⊗ ε_p)` and the arrow values
`q_b(x)_p = ∑_{p'} g_{(b, p', p)} · ((-1)^{|b||x|} x_{p'} ⊗ ε_p)` are maps from the rows into the
rows over `M`, which present `Hom_R(P, M)`. They intertwine the vertex idempotents and the vertex
value is closed (`fval_d`).
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.ListModel

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
  DifferentialGradedAlgebra MulOpposite TauCeti TauCeti.PathAlgebra IntegralARC.Lift Env

set_option backward.isDefEq.respectTransparency false

/-- The source vertex of an arrow. -/
abbrev arrS {ns : ℕ} [Quiver.{0} (Fin ns)] (b : Σ i j : Fin ns, i ⟶ j) : Fin ns := b.1

/-- The target vertex of an arrow. -/
abbrev arrT {ns : ℕ} [Quiver.{0} (Fin ns)] (b : Σ i j : Fin ns, i ⟶ j) : Fin ns := b.2.1

/-- The degree of an arrow. -/
abbrev arrD {k : Type} [CommRing k] {ns : ℕ} [Quiver.{0} (Fin ns)] (Ds : QuiverDGData k (n := ns))
    (b : Σ i j : Fin ns, i ⟶ j) : ℤ := Ds.degree b.2.2

variable {k : Type} [CommRing k] {n : ℕ} [Quiver.{0} (Fin n)] (D : QuiverDGData k (n := n))
  {Pos : Type} [Fintype Pos] [DecidableEq Pos] {ε : Pos → D.algebra.A}
  (hε0 : ∀ p, ε p ∈ D.algebra.grading 0) (hεi : ∀ p, ε p * ε p = ε p)
  (hεd : ∀ p, D.algebra.d (ε p) = 0)
  {ns : ℕ} [Quiver.{0} (Fin ns)] [∀ i j : Fin ns, DecidableEq (i ⟶ j)]
  [∀ i j : Fin ns, Fintype (i ⟶ j)]
  (Ds : QuiverDGData k (n := ns))
  (ρ : Ds.algebra.A →ₐ[k] Matrix Pos Pos D.algebra.A)
  (hcut : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = ρ a * Matrix.diagonal ε)
  (hcut' : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = Matrix.diagonal ε * ρ a)
  (hgr : ∀ m a, a ∈ Ds.algebra.grading m → ρ a ∈ mxGr D.algebra m)
  (hd : CutD D.algebra (ε := ε) ρ)
  {blk : Pos → Fin ns}
  (hρe : ∀ v, Matrix.diagonal ε * ρ (vertexIdempotent k v) =
      (Matrix.diagonal fun p ↦ if blk p = v then ε p else 0) ∧
    ρ (vertexIdempotent k v) * Matrix.diagonal ε =
      Matrix.diagonal fun p ↦ if blk p = v then ε p else 0)
  (Δ : Delta D.algebra ε blk arrS arrT (arrD Ds))

local notation "Row" => rowModule D.algebra hε0 hεi hεd ρ hcut' hgr hd
local notation "RV" => rowV D.algebra hε0 hεi hεd ρ hcut' hgr hd
local notation "Xd" => Ds.diagonalBimoduleOfRight (Row)
local notation "NM" => modR hε0 hεi hεd Δ
local notation "EN" => entN hε0 hεi hεd Δ
local notation "YR" => RowsOver.module (NM) hε0 hεi hεd ρ hcut' hgr hd
local notation "EY" => RowsOver.ent (NM) hε0 hεi hεd ρ hcut' hgr hd
local notation "FC" => fCell D.algebra ε blk arrS arrT

local instance : Module D.algebra.Aᵐᵒᵖ (NM).M := (NM).rmodule
local instance : Module Ds.algebra.Aᵐᵒᵖ (Row).M := (Row).rmodule
local instance : Module Ds.algebra.Aᵐᵒᵖ (YR).M := (YR).rmodule
local instance : IsScalarTower k Ds.algebra.Aᵐᵒᵖ (YR).M := (YR).isScalarTower
local instance : IsScalarTower k D.algebra.Aᵐᵒᵖ (NM).M := (NM).isScalarTower

/-- The vertex value at a position: entries `x_{p'} ⊗ ε_p` on the vertex cells `(p', p)`. -/
def vtxE (x : Pos → D.algebra.A) (p : Pos) : (NM).M :=
  mkN hε0 hεi hεd Δ (Sum.elim (fun t ↦ if t.2 = p then pt D.algebra (x t.1) (ε p) else 0)
    fun _ ↦ 0)

/-- The arrow value at a position: entries `(-1)^{|b||x|} x_{p'} ⊗ ε_p` on the cells
`(b, p', p)`. -/
def arrE (b : Σ i j : Fin ns, i ⟶ j) (x : Pos → D.algebra.A) (p : Pos) : (NM).M :=
  mkN hε0 hεi hεd Δ (Sum.elim (fun _ ↦ 0) fun t ↦
    if t.1 = b ∧ t.2.2 = p then pt D.algebra (tw D.algebra (Ds.degree b.2.2) (x t.2.1)) (ε p)
    else 0)

theorem entN_vtxE_inl (x : Pos → D.algebra.A) (p p' p₀ : Pos) :
    EN (vtxE D hε0 hεi hεd Ds Δ x p) (.inl (p', p₀)) =
      FC (.inl (p', p₀)) * if p₀ = p then pt D.algebra (x p') (ε p) else 0 := rfl

theorem entN_vtxE_inr (x : Pos → D.algebra.A) (p : Pos) (t) :
    EN (vtxE D hε0 hεi hεd Ds Δ x p) (.inr t) = 0 := mul_zero _

theorem entN_arrE_inl (b : Σ i j : Fin ns, i ⟶ j) (x : Pos → D.algebra.A) (p : Pos) (t) :
    EN (arrE D hε0 hεi hεd Ds Δ b x p) (.inl t) = 0 := mul_zero _

theorem entN_arrE_inr (b : Σ i j : Fin ns, i ⟶ j) (x : Pos → D.algebra.A) (p : Pos) (b' p' p₀) :
    EN (arrE D hε0 hεi hεd Ds Δ b x p) (.inr (b', p', p₀)) =
      FC (.inr (b', p', p₀)) * if b' = b ∧ p₀ = p then
        pt D.algebra (tw D.algebra (Ds.degree b.2.2) (x p')) (ε p) else 0 := rfl

theorem vtxE_add (x y : Pos → D.algebra.A) (p : Pos) :
    vtxE D hε0 hεi hεd Ds Δ (x + y) p =
      vtxE D hε0 hεi hεd Ds Δ x p + vtxE D hε0 hεi hεd Ds Δ y p := by
  apply entN_ext; funext c
  rw [entN_add, Pi.add_apply]
  rcases c with ⟨p', p₀⟩ | t
  · rw [entN_vtxE_inl, entN_vtxE_inl, entN_vtxE_inl, ← mul_add]
    split_ifs
    · rw [Pi.add_apply, pt_add_left]
    · rw [add_zero]
  · rw [entN_vtxE_inr, entN_vtxE_inr, entN_vtxE_inr, add_zero]

theorem vtxE_smul (c : k) (x : Pos → D.algebra.A) (p : Pos) :
    vtxE D hε0 hεi hεd Ds Δ (c • x) p = c • vtxE D hε0 hεi hεd Ds Δ x p := by
  apply entN_ext; funext w
  rw [entN_smul, Pi.smul_apply]
  rcases w with ⟨p', p₀⟩ | t
  · rw [entN_vtxE_inl, entN_vtxE_inl, ← mul_smul_comm]
    split_ifs
    · rw [Pi.smul_apply, pt_smul_left]
    · rw [smul_zero]
  · rw [entN_vtxE_inr, entN_vtxE_inr, smul_zero]

theorem arrE_add (b : Σ i j : Fin ns, i ⟶ j) (x y : Pos → D.algebra.A) (p : Pos) :
    arrE D hε0 hεi hεd Ds Δ b (x + y) p =
      arrE D hε0 hεi hεd Ds Δ b x p + arrE D hε0 hεi hεd Ds Δ b y p := by
  apply entN_ext; funext c
  rw [entN_add, Pi.add_apply]
  rcases c with t | ⟨b', p', p₀⟩
  · rw [entN_arrE_inl, entN_arrE_inl, entN_arrE_inl, add_zero]
  · rw [entN_arrE_inr, entN_arrE_inr, entN_arrE_inr, ← mul_add]
    split_ifs
    · rw [Pi.add_apply, map_add, pt_add_left]
    · rw [add_zero]

theorem arrE_smul (b : Σ i j : Fin ns, i ⟶ j) (c : k) (x : Pos → D.algebra.A) (p : Pos) :
    arrE D hε0 hεi hεd Ds Δ b (c • x) p = c • arrE D hε0 hεi hεd Ds Δ b x p := by
  apply entN_ext; funext w
  rw [entN_smul, Pi.smul_apply]
  rcases w with t | ⟨b', p', p₀⟩
  · rw [entN_arrE_inl, entN_arrE_inl, smul_zero]
  · rw [entN_arrE_inr, entN_arrE_inr, ← mul_smul_comm]
    split_ifs
    · rw [Pi.smul_apply, map_smul, pt_smul_left]
    · rw [smul_zero]

include hεi in
theorem vtxE_eps (x : Pos → D.algebra.A) (p : Pos) :
    op (ε p) • vtxE D hε0 hεi hεd Ds Δ x p = vtxE D hε0 hεi hεd Ds Δ x p := by
  apply entN_ext; funext c
  rw [entN_rsmul]
  rcases c with ⟨p', p₀⟩ | t
  · rw [entN_vtxE_inl, mul_assoc]
    split_ifs
    · rw [pt_mul_pt_one, hεi]
    · rw [zero_mul]
  · rw [entN_vtxE_inr, zero_mul]

include hεi in
theorem arrE_eps (b : Σ i j : Fin ns, i ⟶ j) (x : Pos → D.algebra.A) (p : Pos) :
    op (ε p) • arrE D hε0 hεi hεd Ds Δ b x p = arrE D hε0 hεi hεd Ds Δ b x p := by
  apply entN_ext; funext c
  rw [entN_rsmul]
  rcases c with t | ⟨b', p', p₀⟩
  · rw [entN_arrE_inl, zero_mul]
  · rw [entN_arrE_inr, mul_assoc]
    split_ifs
    · rw [pt_mul_pt_one, hεi]
    · rw [zero_mul]

/-- The vertex values, as rows over the model. -/
def fval : Xd →ₗ[k] (YR).M where
  toFun x := RowsOver.mk (NM) hε0 hεi hεd ρ hcut' hgr hd
    (fun p ↦ vtxE D hε0 hεi hεd Ds Δ (RV x) p) fun p ↦ vtxE_eps D hε0 hεi hεd Ds Δ _ p
  map_add' x y := by
    apply RowsOver.ent_ext; funext p
    exact vtxE_add D hε0 hεi hεd Ds Δ _ _ p
  map_smul' c x := by
    apply RowsOver.ent_ext; funext p
    exact vtxE_smul D hε0 hεi hεd Ds Δ c _ p

/-- The arrow values, as rows over the model. -/
def qval (b : Σ i j : Fin ns, i ⟶ j) : Xd →ₗ[k] (YR).M where
  toFun x := RowsOver.mk (NM) hε0 hεi hεd ρ hcut' hgr hd
    (fun p ↦ arrE D hε0 hεi hεd Ds Δ b (RV x) p) fun p ↦ arrE_eps D hε0 hεi hεd Ds Δ b _ p
  map_add' x y := by
    apply RowsOver.ent_ext; funext p
    exact arrE_add D hε0 hεi hεd Ds Δ b _ _ p
  map_smul' c x := by
    apply RowsOver.ent_ext; funext p
    exact arrE_smul D hε0 hεi hεd Ds Δ b c _ p

theorem ent_fval (x : Xd) (p : Pos) :
    EY (fval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ x) p = vtxE D hε0 hεi hεd Ds Δ (RV x) p := rfl

theorem ent_qval (b : Σ i j : Fin ns, i ⟶ j) (x : Xd) (p : Pos) :
    EY (qval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ b x) p = arrE D hε0 hεi hεd Ds Δ b (RV x) p := rfl

theorem tw_mem (e : ℤ) {m : ℤ} {x : D.algebra.A} (hx : x ∈ D.algebra.grading m) :
    tw D.algebra e x ∈ D.algebra.grading m := by
  rw [tw_of_mem _ e hx]; exact Submodule.smul_of_tower_mem _ _ hx

include hε0 in
theorem fval_hasDeg : Ds.HasDeg Xd (YR) 0 (fval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ) := by
  intro m x hx p c
  change EN (vtxE D hε0 hεi hεd Ds Δ (RV x) p) c ∈ _
  rcases c with ⟨p', p₀⟩ | t
  · rw [entN_vtxE_inl]
    have h1 := fCell_mem D.algebra blk arrS arrT hε0 (.inl (p', p₀))
    split_ifs
    · have h2 := pt_mem D.algebra (hx p') (hε0 p)
      have := SetLike.mul_mem_graded h1 h2
      convert this using 2
      · change m + 0 - 0 = 0 + (m + 0); ring
      · rfl
    · rw [mul_zero]; exact Submodule.zero_mem _
  · rw [entN_vtxE_inr]; exact Submodule.zero_mem _

include hε0 in
theorem qval_hasDeg (b : Σ i j : Fin ns, i ⟶ j) :
    Ds.HasDeg Xd (YR) (Ds.degree b.2.2 + (0 - 1)) (qval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ b) := by
  intro m x hx p c
  change EN (arrE D hε0 hεi hεd Ds Δ b (RV x) p) c ∈ _
  rcases c with t | ⟨b', p', p₀⟩
  · rw [entN_arrE_inl]; exact Submodule.zero_mem _
  · rw [entN_arrE_inr]
    have h1 := fCell_mem D.algebra blk arrS arrT hε0 (.inr (b', p', p₀))
    split_ifs with hb
    · obtain ⟨rfl, -⟩ := hb
      have h2 := pt_mem D.algebra (tw_mem D (Ds.degree b'.2.2) (hx p')) (hε0 p)
      have := SetLike.mul_mem_graded h1 h2
      convert this using 2
      · change m + (Ds.degree b'.2.2 + (0 - 1)) - (Ds.degree b'.2.2 - 1) = 0 + (m + 0); ring
      · rfl
    · rw [mul_zero]; exact Submodule.zero_mem _

include hρe in
theorem rowV_vertex (i : Fin ns) (x : Xd) (p : Pos) :
    RV (op (vertexIdempotent k i : Ds.algebra.A) • x) p =
      if blk p = i then RV x p else 0 := by
  change (Matrix.vecMul (RV x) (ρ (vertexIdempotent k i))) p = _
  have hx : RV x = Matrix.vecMul (RV x) (Matrix.diagonal ε) := by
    funext q; rw [Matrix.vecMul_diagonal, rowV_mem D.algebra hε0 hεi hεd ρ hcut' hgr hd x q]
  rw [hx, Matrix.vecMul_vecMul, (hρe i).1, Matrix.vecMul_diagonal, ← hx]
  split_ifs
  · exact rowV_mem D.algebra hε0 hεi hεd ρ hcut' hgr hd x p
  · exact mul_zero _

include hρe in
theorem ent_vertex_smul (i : Fin ns) (y : (YR).M) (q : Pos) :
    EY (op (vertexIdempotent k i : Ds.algebra.A) • y) q = if blk q = i then EY y q else 0 := by
  have hy : ∀ p, op (ρ (vertexIdempotent k i : Ds.algebra.A) p q) • EY y p =
      op ((Matrix.diagonal ε * ρ (vertexIdempotent k i)) p q) • EY y p := fun p ↦ by
    rw [Matrix.diagonal_mul, op_mul, mul_smul, RowsOver.ent_mem (NM) hε0 hεi hεd ρ hcut' hgr hd y p]
  rw [RowsOver.ent_smul, Finset.sum_congr rfl fun p _ ↦ hy p, (hρe i).1, Finset.sum_eq_single q]
  · rw [Matrix.diagonal_apply_eq]
    split_ifs
    · exact RowsOver.ent_mem (NM) hε0 hεi hεd ρ hcut' hgr hd y q
    · rw [op_zero, zero_smul]
  · intro p _ hp; rw [Matrix.diagonal_apply_ne _ hp, op_zero, zero_smul]
  · simp

include hρe in
theorem fval_vertex (i : Fin ns) (x : Xd) :
    op (vertexIdempotent k i : Ds.algebra.A) • fval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ x =
      fval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ (op (vertexIdempotent k i : Ds.algebra.A) • x) := by
  apply RowsOver.ent_ext; funext q
  rw [ent_vertex_smul D hε0 hεi hεd Ds ρ hcut' hgr hd hρe Δ, ent_fval, ent_fval]
  apply entN_ext; funext c
  rcases c with ⟨p', p₀⟩ | t
  · rw [entN_vtxE_inl, rowV_vertex D hε0 hεi hεd Ds ρ hcut' hgr hd hρe]
    by_cases hq : blk q = i
    · rw [if_pos hq, entN_vtxE_inl]
      simp only [fCell]
      split_ifs <;> simp_all [pt_zero_left]
    · rw [if_neg hq]
      change 0 = _
      simp only [fCell]
      split_ifs <;> simp_all [pt_zero_left]
  · rw [entN_vtxE_inr]
    split_ifs
    · rw [entN_vtxE_inr]
    · rfl

include hρe in
theorem qval_vertex (b : Σ i j : Fin ns, i ⟶ j) (x : Xd) :
    op (vertexIdempotent k b.1 : Ds.algebra.A) •
        qval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ b
          (op (vertexIdempotent k b.2.1 : Ds.algebra.A) • x) =
      qval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ b x := by
  apply RowsOver.ent_ext; funext q
  rw [ent_vertex_smul D hε0 hεi hεd Ds ρ hcut' hgr hd hρe Δ, ent_qval, ent_qval]
  apply entN_ext; funext c
  rcases c with t | ⟨b', p', p₀⟩
  · rw [entN_arrE_inl]
    split_ifs
    · rw [entN_arrE_inl]
    · rfl
  · by_cases hq : blk q = b.1
    · rw [if_pos hq, entN_arrE_inr, entN_arrE_inr, rowV_vertex D hε0 hεi hεd Ds ρ hcut' hgr hd hρe]
      simp only [fCell]
      split_ifs <;> simp_all [pt_zero_left]
    · rw [if_neg hq, entN_arrE_inr]
      change 0 = _
      simp only [fCell]
      split_ifs <;> simp_all [pt_zero_left]

theorem DGA.d_closed_mul {R : DifferentialGradedAlgebra.{0, 0} k} {e : R.A} (he : e ∈ R.grading 0)
    (hde : R.d e = 0) (b : R.A) : R.d (e * b) = e * R.d b := by
  induction b using DirectSum.Decomposition.inductionOn R.grading with
  | zero => simp
  | homogeneous b =>
    rw [R.leibniz 0 _ e b.1 he b.2, hde, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one,
      one_smul]
  | add b c hb hc => rw [mul_add, map_add, hb, hc, map_add, mul_add]

include hε0 hεd in
theorem d_vtxE (hδv : ∀ c p' p, Δ.δ c (.inl (p', p)) = 0) (x : Pos → D.algebra.A) (p : Pos) :
    (NM).d (vtxE D hε0 hεi hεd Ds Δ x p) =
      vtxE D hε0 hεi hεd Ds Δ (fun p' ↦ D.algebra.d (x p')) p := by
  apply entN_ext; funext c
  rw [entN_d, Finset.sum_eq_zero]
  · rw [zero_add]
    rcases c with ⟨p', p₀⟩ | t
    · rw [entN_vtxE_inl, entN_vtxE_inl]
      change ((0 : ℤ).negOnePow : ℤ) • _ = _
      rw [Int.negOnePow_zero, Units.val_one, one_smul,
        DGA.d_closed_mul (fCell_mem D.algebra blk arrS arrT hε0 _)
          (fCell_d D.algebra blk arrS arrT hεd _)]
      split_ifs
      · rw [pt_d_of_closed D.algebra _ (hεd p)]
      · rw [map_zero]
    · rw [entN_vtxE_inr, entN_vtxE_inr, map_zero, smul_zero]
  · intro c' _
    rcases c' with ⟨p', p₀⟩ | t
    · rw [hδv, zero_mul]
    · rw [entN_vtxE_inr, mul_zero]

include hε0 hεd in
theorem fval_d (hδv : ∀ c p' p, Δ.δ c (.inl (p', p)) = 0) (x : Xd) :
    (YR).d (fval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ x) =
      fval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ ((Row).d x) := by
  apply RowsOver.ent_ext; funext p
  rw [RowsOver.ent_d, ent_fval, ent_fval, d_vtxE D hε0 hεi hεd Ds Δ hδv]
  rfl

local notation "Res" => Ds.tensorDiagonalResolution (Xd)
local notation "Nb" => colBim D.algebra hε0 hεi hεd ρ hgr hd hcut

/-- The arrow condition `(A)` of `coneClosed_of_values` for the values on the model. -/
def ArrowCond : Prop :=
  ∀ (b : Σ i j : Fin ns, i ⟶ j) (m : ℤ) (x : Xd), x ∈ (Xd).grading m →
    op (vertexIdempotent k b.2.1 : Ds.algebra.A) • x = x →
    (YR).d (qval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ b x) =
      fval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ (op (ofArrow b.2.2 : Ds.algebra.A) • x) -
        op (ofArrow b.2.2 : Ds.algebra.A) • fval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ x -
        qval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ b ((Row).d x) -
          (m.negOnePow : ℤ) • Ds.arrowExt (Xd) (YR) (qval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ) x
            (Ds.algebra.d (ofArrow b.2.2))

variable (hδv : ∀ c p' p, Δ.δ c (.inl (p', p)) = 0)
  (hA : ArrowCond D hε0 hεi hεd Ds ρ hcut' hgr hd Δ)

/-- The closed map from the small cone of the rows into the rows over the model. -/
def coneToRows : Res ⟶ YR :=
  Ds.coneHom (Xd) (YR) (Ds.extendTensorDiagonal' (Xd) (YR) 0
      (fval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ) (qval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ)
      (fval_hasDeg D hε0 hεi hεd Ds ρ hcut' hgr hd Δ)
      (qval_hasDeg D hε0 hεi hεd Ds ρ hcut' hgr hd Δ))
    (Ds.coneClosed_of_values (Xd) (YR) (fval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ)
      (qval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ)
      (fval_hasDeg D hε0 hεi hεd Ds ρ hcut' hgr hd Δ)
      (qval_hasDeg D hε0 hεi hεd Ds ρ hcut' hgr hd Δ)
      (fval_vertex D hε0 hεi hεd Ds ρ hcut' hgr hd hρe Δ)
      (qval_vertex D hε0 hεi hεd Ds ρ hcut' hgr hd hρe Δ)
      (fval_d D hε0 hεi hεd Ds ρ hcut' hgr hd Δ hδv) hA)

/-- The comparison `S ⊗_B P → M`: the adjoint of `coneToRows`. -/
def toModel : (tensorCompFunctor (Nb)).obj (Res) ⟶ NM :=
  (tensorHomEquiv (Nb) (Res) (NM)).symm
    (coneToRows D hε0 hεi hεd Ds ρ hcut' hgr hd hρe Δ hδv hA ≫
      (RowsOver.homIso (NM) hε0 hεi hεd ρ hcut' hgr hd hcut).hom)

local notation "CV" => colV D.algebra hε0 hεi hεd
local notation "CR" => coneToRows D hε0 hεi hεd Ds ρ hcut' hgr hd hρe Δ hδv hA

/-- **The comparison on pure tensors.** -/
theorem toModel_pure (p : ℤ) (z : (Res).grading p) (y : (Nb).rightModule.M) :
    (toModel D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA).toFun
        ((tensorPure (Nb) (Res)).toLinearMap (z : (Res).M) y) =
      ∑ q, op (CV y q) • EY ((CR).toFun (z : (Res).M)) q := by
  rw [toModel, tensorHomEquiv_symm_pure]
  have h := HomModuleData.compare_homogeneousEquiv
    (RowsOver.homData (NM) hε0 hεi hεd ρ hcut' hgr hd hcut)
    (homPresentation (Nb) (NM)) p
    ⟨(CR).toFun (z : (Res).M), (CR).map_grading p _ z.2⟩
  exact congrArg (fun f ↦ f.val y) h

theorem coneToRows_vertex (x : Xd) :
    (CR).toFun (Ds.coneVertexInput (Xd) x) = fval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ x := by
  rw [coneToRows, QuiverDGData.coneHom_apply, Ds.coneVertexInput_apply,
    Ds.extendTensorDiagonal'_vertex]
  exact Ds.extendTensorVertex_generator_of_intertwines (Xd) _
    (fval_vertex D hε0 hεi hεd Ds ρ hcut' hgr hd hρe Δ) x

theorem coneToRows_arrow {i j : Fin ns} (a : i ⟶ j) (x : Xd) :
    (CR).toFun (Ds.coneArrowInput (Xd) (ofArrow a) x) =
      qval D hε0 hεi hεd Ds ρ hcut' hgr hd Δ ⟨i, j, a⟩ x := by
  rw [coneToRows, QuiverDGData.coneHom_apply, Ds.coneArrowInput_apply,
    Ds.extendTensorDiagonal'_arrow]
  exact Ds.arrowExt_arrow (Xd) (YR) _ (qval_vertex D hε0 hεi hεd Ds ρ hcut' hgr hd hρe Δ) a x

end IntegralARC.Kernel.ListModel
