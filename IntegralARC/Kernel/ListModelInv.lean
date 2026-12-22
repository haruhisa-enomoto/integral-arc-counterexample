module

public import IntegralARC.Kernel.ListModelMap
public import IntegralARC.Kernel.RetractTensor

/-! # The comparison with the cell model is bijective

The comparison `S ⊗_B P → M` of `Kernel/ListModelMap.lean` has an inverse on the cells: the cell
`(p', p)` with coefficient `r ⊗ s` comes from `(x_{p'} r ⊗ V) ⊗ (ε_p s)` and the arrow cell
`(b, p', p)` from the suspended arrow input. So it is an isomorphism, and a quasi-isomorphism.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.ListModel

open CategoryTheory DifferentialGradedModule DifferentialGraded DifferentialGraded.Bimodule
  DifferentialGradedAlgebra MulOpposite TauCeti TauCeti.PathAlgebra IntegralARC.Lift Env

set_option backward.isDefEq.respectTransparency false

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

local notation "Nb" => colBim D.algebra hε0 hεi hεd ρ hgr hd hcut
local notation "CV" => colV D.algebra hε0 hεi hεd

/-- **The left action on columns is matrix multiplication.** -/
theorem colV_lact (a : Ds.algebra.A) (y : (Nb).rightModule.M) :
    CV (lact (Nb) a y) = Matrix.mulVec (ρ a) (CV y) := by
  induction a using DirectSum.Decomposition.inductionOn Ds.algebra.grading with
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
    exact (map_add (colVHom D.algebra hε0 hεi hεd) _ _).trans (by
      rw [colVHom_apply, colVHom_apply, hy, hy']
      exact (Matrix.mulVec_add _ _ _).symm.trans
        (congrArg _ (map_add (colVHom D.algebra hε0 hεi hεd) y y').symm))
  | @homogeneous q y =>
    let _ : Module Ds.algebra.A (colModule D.algebra hε0 hεi hεd).M :=
      colActModule D.algebra hεi ρ hcut
    have _ : IsScalarTower k Ds.algebra.A (colModule D.algebra hε0 hεi hεd).M :=
      colAct_isScalarTower D.algebra hεi ρ hcut
    have key := bimoduleOfAction_action (colModule D.algebra hε0 hεi hεd)
      (colAct_mem D.algebra hεi ρ hcut hgr)
      (fun m _ a x ha _ ↦ colAct_leibniz D.algebra hε0 hεi hεd ρ hcut hgr hd m a x ha)
      (colAct_comm D.algebra hεi ρ hcut) m q a y
    have h2 : lact (Nb) (a : Ds.algebra.A) (y : (Nb).rightModule.M) =
        ((show (Nb).rightModule.grading (q + m) from
          ((Nb).leftAction.val.action m a).v q (q + m) (by omega) y) : (Nb).rightModule.M) := by
      rw [lact, leftActionTotal_apply]
      exact totalizeCochain_apply_of_eq _ _ m q (q + m) rfl _ y
    rw [h2]
    erw [key]
    rfl

/-- A column with one entry, as a linear map. -/
def colSingleL (p : Pos) : D.algebra.A →ₗ[k] (Nb).rightModule.M where
  toFun s := colSingle D.algebra hεi p s
  map_add' r s := colSingle_add D.algebra hεi p r s
  map_smul' c r := by
    apply Subtype.ext
    change (Pi.single p (ε p * (c • r)) : Pos → D.algebra.A) = c • Pi.single p (ε p * r)
    rw [mul_smul_comm, Pi.single_smul]

theorem colV_colSingleL (p : Pos) (s : D.algebra.A) :
    CV (colSingleL D hε0 hεi hεd Ds ρ hcut hgr hd p s) = Pi.single p (ε p * s) := rfl

theorem sum_colSingleL (y : (Nb).rightModule.M) :
    ∑ p, colSingleL D hε0 hεi hεd Ds ρ hcut hgr hd p (CV y p) = y := by
  apply colV_ext D.algebra hε0 hεi hεd
  funext q
  rw [colV_sum, Finset.sum_apply, Finset.sum_eq_single q]
  · rw [colV_colSingleL, Pi.single_eq_same, colV_mem]
  · intro b _ hb
    rw [colV_colSingleL, Pi.single_eq_of_ne' hb]
  · simp

/-- The pure tensors are balanced for every element of the source. -/
theorem tensorPure_balance_any (M : DifferentialGradedModule.{0, 0, 0} Ds.algebra)
    (a : Ds.algebra.A) (x : M.M) (y : (Nb).rightModule.M) :
    letI : Module Ds.algebra.Aᵐᵒᵖ M.M := M.rmodule
    (tensorPure (Nb) M).toLinearMap (op a • x) y =
      (tensorPure (Nb) M).toLinearMap x (lact (Nb) a y) := by
  letI : Module Ds.algebra.Aᵐᵒᵖ M.M := M.rmodule
  induction a using DirectSum.Decomposition.inductionOn Ds.algebra.grading with
  | zero => simp
  | add a a' ha ha' =>
    rw [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply, ha, ha']
    simp only [lact, map_add, LinearMap.add_apply]
  | @homogeneous m a => exact tensorPure_balance_total (Nb) M a x y

section Model

variable {blk : Pos → Fin ns}
  (hρe : ∀ v, Matrix.diagonal ε * ρ (vertexIdempotent k v) =
      (Matrix.diagonal fun p ↦ if blk p = v then ε p else 0) ∧
    ρ (vertexIdempotent k v) * Matrix.diagonal ε =
      Matrix.diagonal fun p ↦ if blk p = v then ε p else 0)
  (Δ : Delta D.algebra ε blk arrS arrT (arrD Ds))
  (hδv : ∀ c p' p, Δ.δ c (.inl (p', p)) = 0)
  (hA : ArrowCond D hε0 hεi hεd Ds ρ hcut' hgr hd Δ)

local notation "Row" => rowModule D.algebra hε0 hεi hεd ρ hcut' hgr hd
local notation "RV" => rowV D.algebra hε0 hεi hεd ρ hcut' hgr hd
local notation "RS" => rowSingleL D hε0 hεi hεd ρ hcut' hgr hd
local notation "CS" => colSingleL D hε0 hεi hεd Ds ρ hcut hgr hd
local notation "Xd" => Ds.diagonalBimoduleOfRight (Row)
local notation "NM" => modR hε0 hεi hεd Δ
local notation "EN" => entN hε0 hεi hεd Δ
local notation "YR" => RowsOver.module (NM) hε0 hεi hεd ρ hcut' hgr hd
local notation "EY" => RowsOver.ent (NM) hε0 hεi hεd ρ hcut' hgr hd
local notation "Res" => Ds.tensorDiagonalResolution (Xd)
local notation "FC" => fCell D.algebra ε blk arrS arrT
local notation "JJ" => toModel D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA
local notation "CR" => coneToRows D hε0 hεi hεd Ds ρ hcut' hgr hd hρe Δ hδv hA
set_option quotPrecheck false in
local notation "TP" => (tensorPure (Nb) (Res)).toLinearMap

local instance : Module D.algebra.Aᵐᵒᵖ (NM).M := (NM).rmodule
local instance : IsScalarTower k D.algebra.Aᵐᵒᵖ (NM).M := (NM).isScalarTower
local instance : Module Ds.algebra.Aᵐᵒᵖ (Row).M := (Row).rmodule
local instance : Module Ds.algebra.Aᵐᵒᵖ (YR).M := (YR).rmodule
local instance : IsScalarTower k Ds.algebra.Aᵐᵒᵖ (YR).M := (YR).isScalarTower

/-- The comparison on pure tensors, for every element of the small cone. -/
theorem toModel_pure' (z : (Res).M) (y : (Nb).rightModule.M) :
    (JJ).toFun (TP z y) = ∑ q, op (CV y q) • EY ((CR).toFun z) q := by
  induction z using DirectSum.Decomposition.inductionOn (Res).grading with
  | zero =>
    rw [map_zero, LinearMap.zero_apply, map_zero, map_zero]
    change (0 : (NM).M) = ∑ q, op (CV y q) • (0 : (NM).M)
    simp
  | add z z' hz hz' =>
    have h : ∀ u v : (YR).M, ∀ q, EY (u + v) q = EY u q + EY v q := fun _ _ _ ↦ rfl
    simp only [map_add, LinearMap.add_apply, hz, hz', h, smul_add, Finset.sum_add_distrib]
  | @homogeneous p z => exact toModel_pure D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA p z y

theorem sum_colSingle_smul (s : D.algebra.A) (p : Pos) (m : Pos → (NM).M) :
    ∑ q, op (CV (CS p s) q) • m q = op (ε p * s) • m p := by
  rw [Finset.sum_eq_single p]
  · rw [colV_colSingleL, Pi.single_eq_same]
  · intro q _ hq; rw [colV_colSingleL, Pi.single_eq_of_ne hq, op_zero, zero_smul]
  · simp

omit [Fintype Pos] [DecidableEq Pos] [∀ i j : Fin ns, DecidableEq (i ⟶ j)]
  [∀ i j : Fin ns, Fintype (i ⟶ j)] in
include hε0 hεi in
theorem fCell_cut_inl (p' p : Pos) (r s : D.algebra.A) :
    FC (.inl (p', p)) * pt D.algebra (r * ε p') (ε p * s) = FC (.inl (p', p)) * pt D.algebra r s := by
  simp only [fCell]
  split_ifs
  · rw [pt_mul_of_zero D.algebra (hε0 p') (hε0 p), pt_mul_of_zero D.algebra (hε0 p') (hε0 p),
      mul_assoc, hεi, ← mul_assoc, hεi]
  · rw [zero_mul, zero_mul]

omit [Fintype Pos] [DecidableEq Pos] [∀ i j : Fin ns, DecidableEq (i ⟶ j)]
  [∀ i j : Fin ns, Fintype (i ⟶ j)] in
include hε0 hεi in
theorem fCell_cut_inr (b : Σ i j : Fin ns, i ⟶ j) (p' p : Pos) (r s : D.algebra.A) :
    FC (.inr (b, p', p)) * pt D.algebra (r * ε p') (ε p * s) =
      FC (.inr (b, p', p)) * pt D.algebra r s := by
  simp only [fCell]
  split_ifs
  · rw [pt_mul_of_zero D.algebra (hε0 p') (hε0 p), pt_mul_of_zero D.algebra (hε0 p') (hε0 p),
      mul_assoc, hεi, ← mul_assoc, hεi]
  · rw [zero_mul, zero_mul]

/-- **The comparison on a vertex cell.** -/
theorem toModel_vertexCell (p' p : Pos) (r s : D.algebra.A) :
    (JJ).toFun (TP (Ds.coneVertexInput (Xd) (RS p' r)) (CS p s)) =
      mkN hε0 hεi hεd Δ (Pi.single (.inl (p', p)) (pt D.algebra r s)) := by
  rw [toModel_pure', coneToRows_vertex, sum_colSingle_smul]
  apply entN_ext; funext c
  rw [entN_rsmul, ent_fval, entN_mkN]
  rcases c with ⟨p'', p₀⟩ | t
  · rw [entN_vtxE_inl, mul_assoc, rowV_rowSingleL]
    by_cases hc : p'' = p' ∧ p₀ = p
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [↓reduceIte]
      rw [Pi.single_eq_same, Pi.single_eq_same, pt_mul_pt_one, ← mul_assoc, hεi,
        fCell_cut_inl D hε0 hεi]
    · simp only [Pi.single_apply, Sum.inl.injEq, Prod.mk.injEq]
      split_ifs <;> simp_all [pt_zero_left]
  · rw [entN_vtxE_inr, zero_mul, Pi.single_eq_of_ne (by rintro ⟨⟩), mul_zero]

/-- **The comparison on an arrow cell.** -/
theorem toModel_arrowCell (b : Σ i j : Fin ns, i ⟶ j) (p' p : Pos) (r s : D.algebra.A) :
    (JJ).toFun (TP (Ds.coneArrowInput (Xd) (ofArrow b.2.2)
        (RS p' (tw D.algebra (Ds.degree b.2.2) r))) (CS p s)) =
      mkN hε0 hεi hεd Δ (Pi.single (.inr (b, p', p)) (pt D.algebra r s)) := by
  obtain ⟨i, j, a⟩ := b
  rw [toModel_pure', coneToRows_arrow, sum_colSingle_smul]
  apply entN_ext; funext c
  rw [entN_rsmul, ent_qval, entN_mkN]
  rcases c with t | ⟨b', p'', p₀⟩
  · rw [entN_arrE_inl, zero_mul, Pi.single_eq_of_ne (by rintro ⟨⟩), mul_zero]
  · rw [entN_arrE_inr, mul_assoc, rowV_rowSingleL]
    by_cases hc : b' = ⟨i, j, a⟩ ∧ p'' = p' ∧ p₀ = p
    · obtain ⟨rfl, rfl, rfl⟩ := hc
      simp only [and_self, ↓reduceIte]
      rw [Pi.single_eq_same, Pi.single_eq_same, tw_mul_of_zero D.algebra _ _ (hε0 _), tw_tw,
        pt_mul_pt_one, ← mul_assoc, hεi, fCell_cut_inr D hε0 hεi]
    · simp only [Pi.single_apply, Sum.inr.injEq, Prod.mk.injEq]
      split_ifs <;> simp_all [pt_zero_left]

set_option quotPrecheck false in
local notation "TT" => (tensorCompFunctor (Nb)).obj (Res)

/-- The pure tensor of a cell, as a bilinear map of its two coefficients. -/
def cellPure : Cell Pos (Σ i j : Fin ns, i ⟶ j) →
    D.algebra.A →ₗ[k] D.algebra.A →ₗ[k] (TT).M :=
  Sum.elim (fun t ↦ (TP).compl₁₂ ((Ds.coneVertexInput (Xd)) ∘ₗ RS t.1) (CS t.2))
    fun t ↦ (TP).compl₁₂ ((Ds.coneArrowInput (Xd) (ofArrow t.1.2.2)) ∘ₗ RS t.2.1 ∘ₗ
      tw D.algebra (Ds.degree t.1.2.2)) (CS t.2.2)

/-- The inverse of the comparison on one cell. -/
def cellInv (c : Cell Pos (Σ i j : Fin ns, i ⟶ j)) : (E D.algebra).A →ₗ[k] (TT).M :=
  liftE D.algebra (cellPure D hε0 hεi hεd Ds ρ hcut hcut' hgr hd c)

/-- The element with one entry, as a linear map. -/
def mkNL (c : Cell Pos (Σ i j : Fin ns, i ⟶ j)) : (E D.algebra).A →ₗ[k] (NM).M where
  toFun u := mkN hε0 hεi hεd Δ (Pi.single c u)
  map_add' u v := by
    apply entN_ext; funext c'
    rw [entN_add, Pi.add_apply, entN_mkN, entN_mkN, entN_mkN, Pi.single_add, Pi.add_apply,
      mul_add]
  map_smul' a u := by
    apply entN_ext; funext c'
    rw [entN_smul, Pi.smul_apply, entN_mkN, entN_mkN, Pi.single_smul, Pi.smul_apply,
      RingHom.id_apply, mul_smul_comm]

theorem toModel_cellInv (c : Cell Pos (Σ i j : Fin ns, i ⟶ j)) :
    (JJ).toFun ∘ₗ cellInv D hε0 hεi hεd Ds ρ hcut hcut' hgr hd c = mkNL D hε0 hεi hεd Ds Δ c := by
  apply linearMap_ext_pt
  intro r s
  rw [LinearMap.comp_apply, cellInv, liftE_pt]
  rcases c with ⟨p', p⟩ | ⟨b, p', p⟩
  · exact toModel_vertexCell D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA p' p r s
  · exact toModel_arrowCell D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA b p' p r s

/-- **The inverse of the comparison.** -/
def invLin : (NM).M →ₗ[k] (TT).M :=
  ∑ c, cellInv D hε0 hεi hεd Ds ρ hcut hcut' hgr hd c ∘ₗ TwistCol.coord (data hε0 hεi hεd Δ) c

theorem toModel_invLin (w : (NM).M) :
    (JJ).toFun (invLin D hε0 hεi hεd Ds ρ hcut hcut' hgr hd Δ w) = w := by
  rw [invLin, LinearMap.sum_apply, map_sum]
  have h : ∀ c, (JJ).toFun ((cellInv D hε0 hεi hεd Ds ρ hcut hcut' hgr hd c ∘ₗ
      TwistCol.coord (data hε0 hεi hεd Δ) c) w) = mkNL D hε0 hεi hεd Ds Δ c (EN w c) := fun c ↦
    LinearMap.congr_fun (toModel_cellInv D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA c) _
  refine (Finset.sum_congr rfl fun c _ ↦ h c).trans ?_
  apply entN_ext; funext c
  rw [entN_sum, Finset.sum_apply, Finset.sum_eq_single c]
  · change EN (mkN hε0 hεi hεd Δ (Pi.single c (EN w c))) c = _
    rw [entN_mkN, Pi.single_eq_same, fCell_entN]
  · intro c' _ hc
    change EN (mkN hε0 hεi hεd Δ (Pi.single c' (EN w c'))) c = 0
    rw [entN_mkN, Pi.single_eq_of_ne hc.symm, mul_zero]
  · simp

local instance : Module Ds.algebra.Aᵐᵒᵖ (Res).M := (Res).rmodule

theorem invLin_mkNL (c : Cell Pos (Σ i j : Fin ns, i ⟶ j)) (u : (E D.algebra).A) :
    invLin D hε0 hεi hεd Ds ρ hcut hcut' hgr hd Δ (mkNL D hε0 hεi hεd Ds Δ c u) =
      cellInv D hε0 hεi hεd Ds ρ hcut hcut' hgr hd c (FC c * u) := by
  rw [invLin, LinearMap.sum_apply, Finset.sum_eq_single c]
  · change cellInv D hε0 hεi hεd Ds ρ hcut hcut' hgr hd c (EN (mkN hε0 hεi hεd Δ (Pi.single c u)) c) = _
    rw [entN_mkN, Pi.single_eq_same]
  · intro c' _ hc
    change cellInv D hε0 hεi hεd Ds ρ hcut hcut' hgr hd c'
      (EN (mkN hε0 hεi hεd Δ (Pi.single c u)) c') = 0
    rw [entN_mkN, Pi.single_eq_of_ne hc, mul_zero, map_zero]
  · simp

theorem rowSingleL_cut (p' : Pos) (r : D.algebra.A) : RS p' (r * ε p') = RS p' r := by
  apply rowV_ext D.algebra hε0 hεi hεd ρ hcut' hgr hd
  rw [rowV_rowSingleL, rowV_rowSingleL, mul_assoc, hεi]

theorem colSingleL_cut (p : Pos) (s : D.algebra.A) : CS p (ε p * s) = CS p s := by
  apply colV_ext D.algebra hε0 hεi hεd
  rw [colV_colSingleL, colV_colSingleL, ← mul_assoc, hεi]

include hρe in
theorem rowSingleL_idem (p' : Pos) (r : D.algebra.A) :
    op (vertexIdempotent k (blk p') : Ds.algebra.A) • RS p' r = RS p' r := by
  apply rowV_ext D.algebra hε0 hεi hεd ρ hcut' hgr hd
  funext q
  rw [rowV_vertex D hε0 hεi hεd Ds ρ hcut' hgr hd hρe]
  split_ifs with h
  · rfl
  · rw [rowV_rowSingleL, Pi.single_eq_of_ne (fun hq ↦ h (by rw [hq]))]

include hρe in
theorem lact_colSingleL_ne (v : Fin ns) (p : Pos) (h : blk p ≠ v) (s : D.algebra.A) :
    lact (Nb) (vertexIdempotent k v : Ds.algebra.A) (CS p s) = 0 := by
  apply colV_ext D.algebra hε0 hεi hεd
  rw [colV_lact D hε0 hεi hεd Ds ρ hcut hgr hd]
  have hy : CV (CS p s) = Matrix.mulVec (Matrix.diagonal ε) (CV (CS p s)) := by
    funext q; rw [Matrix.mulVec_diagonal, colV_mem]
  rw [hy, Matrix.mulVec_mulVec, (hρe v).2]
  funext q
  simp only [Matrix.mulVec_diagonal]
  change (if blk q = v then ε q else 0) * (Pi.single p (ε p * s) : Pos → D.algebra.A) q = 0
  by_cases hq : q = p
  · subst hq; rw [if_neg h, zero_mul]
  · rw [Pi.single_eq_of_ne hq, mul_zero]

theorem coneVertexInput_idem (v : Fin ns) (x : Xd) :
    Ds.coneVertexInput (Xd) (op (vertexIdempotent k v : Ds.algebra.A) • x) =
      op (vertexIdempotent k v : Ds.algebra.A) • Ds.coneVertexInput (Xd) x := by
  rw [Ds.coneVertexInput_apply, Ds.coneVertexInput_apply]
  change _ = (Ds.tensorRightAction (Xd) Ds.diagonalVertex (op (vertexIdempotent k v)) _,
    Ds.tensorRightAction (Xd) Ds.diagonalArrow (op (vertexIdempotent k v)) 0)
  have h0 : Ds.tensorRightAction (Xd) Ds.diagonalArrow (op (vertexIdempotent k v)) 0 = 0 := by
    let := (DGBimoduleCat.tensorObj (Xd) Ds.diagonalArrow).moduleOp
    exact smul_zero _
  rw [h0, Ds.vertexGenerator_idem]

theorem coneArrowInput_source {i j : Fin ns} (a : i ⟶ j) (x : Xd) :
    Ds.coneArrowInput (Xd) (ofArrow a) x =
      op (vertexIdempotent k i : Ds.algebra.A) • Ds.coneArrowInput (Xd) (ofArrow a) x := by
  rw [Ds.coneArrowInput_apply]
  change _ = (Ds.tensorRightAction (Xd) Ds.diagonalVertex (op (vertexIdempotent k i)) 0,
    Ds.tensorRightAction (Xd) Ds.diagonalArrow (op (vertexIdempotent k i)) _)
  have h0 : Ds.tensorRightAction (Xd) Ds.diagonalVertex (op (vertexIdempotent k i)) 0 = 0 := by
    let := (DGBimoduleCat.tensorObj (Xd) Ds.diagonalVertex).moduleOp
    exact smul_zero _
  rw [h0, ← Ds.arrowGenerator_source]

theorem coneArrowInput_target {i j : Fin ns} (a : i ⟶ j) (x : Xd) :
    Ds.coneArrowInput (Xd) (ofArrow a) x =
      Ds.coneArrowInput (Xd) (ofArrow a) (op (vertexIdempotent k j : Ds.algebra.A) • x) := by
  rw [Ds.coneArrowInput_apply, Ds.coneArrowInput_apply, Ds.arrowGenerator_target]

include hρe in
theorem rowSingleL_idem_ne (v : Fin ns) (p' : Pos) (h : blk p' ≠ v) (r : D.algebra.A) :
    op (vertexIdempotent k v : Ds.algebra.A) • RS p' r = 0 := by
  apply rowV_ext D.algebra hε0 hεi hεd ρ hcut' hgr hd
  funext q
  rw [rowV_vertex D hε0 hεi hεd Ds ρ hcut' hgr hd hρe]
  split_ifs with hq
  · rw [rowV_rowSingleL, Pi.single_eq_of_ne (fun e ↦ h (by subst e; exact hq))]; rfl
  · rfl

/-- The inverse undoes the comparison on a vertex input. -/
theorem invLin_vertexCell (p' p : Pos) (r s : D.algebra.A) :
    invLin D hε0 hεi hεd Ds ρ hcut hcut' hgr hd Δ
        ((JJ).toFun (TP (Ds.coneVertexInput (Xd) (RS p' r)) (CS p s))) =
      TP (Ds.coneVertexInput (Xd) (RS p' r)) (CS p s) := by
  rw [toModel_vertexCell D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA]
  change invLin D hε0 hεi hεd Ds ρ hcut hcut' hgr hd Δ (mkNL D hε0 hεi hεd Ds Δ _ _) = _
  rw [invLin_mkNL]
  by_cases h : blk p' = blk p
  · simp only [fCell, h, and_self, eq_self_iff_true, ↓reduceIte]
    rw [pt_mul_of_zero D.algebra (hε0 p') (hε0 p), cellInv, liftE_pt]
    change TP (Ds.coneVertexInput (Xd) (RS p' (r * ε p'))) (CS p (ε p * s)) = _
    rw [rowSingleL_cut D hε0 hεi hεd Ds ρ hcut' hgr hd, colSingleL_cut D hε0 hεi hεd Ds ρ hcut hgr hd]
  · simp only [fCell, h, ↓reduceIte]
    rw [zero_mul, map_zero, ← rowSingleL_idem D hε0 hεi hεd Ds ρ hcut' hgr hd hρe p' r,
      coneVertexInput_idem, tensorPure_balance_any,
      lact_colSingleL_ne D hε0 hεi hεd Ds ρ hcut hgr hd hρe (blk p') p (Ne.symm h), map_zero]

/-- The inverse undoes the comparison on an arrow input. -/
theorem invLin_arrowCell (b : Σ i j : Fin ns, i ⟶ j) (p' p : Pos) (r s : D.algebra.A) :
    invLin D hε0 hεi hεd Ds ρ hcut hcut' hgr hd Δ
        ((JJ).toFun (TP (Ds.coneArrowInput (Xd) (ofArrow b.2.2) (RS p' r)) (CS p s))) =
      TP (Ds.coneArrowInput (Xd) (ofArrow b.2.2) (RS p' r)) (CS p s) := by
  conv_lhs => rw [← tw_tw D.algebra (Ds.degree b.2.2) r]
  rw [toModel_arrowCell D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA]
  change invLin D hε0 hεi hεd Ds ρ hcut hcut' hgr hd Δ (mkNL D hε0 hεi hεd Ds Δ _ _) = _
  rw [invLin_mkNL]
  by_cases h : blk p' = arrT b ∧ blk p = arrS b
  · simp only [fCell, h, and_self, eq_self_iff_true, ↓reduceIte]
    rw [pt_mul_of_zero D.algebra (hε0 p') (hε0 p), cellInv, liftE_pt]
    change TP (Ds.coneArrowInput (Xd) (ofArrow b.2.2)
      (RS p' (tw D.algebra (Ds.degree b.2.2) (tw D.algebra (Ds.degree b.2.2) r * ε p'))))
        (CS p (ε p * s)) = _
    rw [tw_mul_of_zero D.algebra _ _ (hε0 p'), tw_tw, rowSingleL_cut D hε0 hεi hεd Ds ρ hcut' hgr hd,
      colSingleL_cut D hε0 hεi hεd Ds ρ hcut hgr hd]
  · simp only [fCell, h, ↓reduceIte]
    rw [zero_mul, map_zero]
    obtain ⟨i, j, a⟩ := b
    by_cases hj : blk p' = j
    · have hi : blk p ≠ i := fun hi ↦ h ⟨hj, hi⟩
      rw [coneArrowInput_source, tensorPure_balance_any,
        lact_colSingleL_ne D hε0 hεi hεd Ds ρ hcut hgr hd hρe i p hi, map_zero]
    · rw [coneArrowInput_target, rowSingleL_idem_ne D hε0 hεi hεd Ds ρ hcut' hgr hd hρe j p' hj,
        map_zero, map_zero, LinearMap.zero_apply]

theorem invLin_vertex (x : Xd) (y : (Nb).rightModule.M) :
    invLin D hε0 hεi hεd Ds ρ hcut hcut' hgr hd Δ
        ((JJ).toFun (TP (Ds.coneVertexInput (Xd) x) y)) = TP (Ds.coneVertexInput (Xd) x) y := by
  rw [← sum_rowSingleL D hε0 hεi hεd ρ hcut' hgr hd x,
    ← sum_colSingleL D hε0 hεi hεd Ds ρ hcut hgr hd y]
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun p' _ ↦
    invLin_vertexCell D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA p' p _ _

theorem invLin_arrow (b : Σ i j : Fin ns, i ⟶ j) (x : Xd) (y : (Nb).rightModule.M) :
    invLin D hε0 hεi hεd Ds ρ hcut hcut' hgr hd Δ
        ((JJ).toFun (TP (Ds.coneArrowInput (Xd) (ofArrow b.2.2) x) y)) =
      TP (Ds.coneArrowInput (Xd) (ofArrow b.2.2) x) y := by
  rw [← sum_rowSingleL D hε0 hεi hεd ρ hcut' hgr hd x,
    ← sum_colSingleL D hε0 hεi hεd Ds ρ hcut hgr hd y]
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun p' _ ↦
    invLin_arrowCell D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA b p' p _ _

/-- Maps out of the columns are a right module over the source through the left action. -/
@[instance_reducible]
def homActModule : Module Ds.algebra.Aᵐᵒᵖ ((Nb).rightModule.M →ₗ[k] (TT).M) where
  smul b φ := φ ∘ₗ lact (Nb) b.unop
  one_smul φ := LinearMap.ext fun y ↦ by
    change φ (lact (Nb) 1 y) = φ y
    rw [lact, leftActionTotal_one, LinearMap.id_apply]
  mul_smul b c φ := LinearMap.ext fun y ↦ by
    change φ (lact (Nb) (c.unop * b.unop) y) = φ (lact (Nb) c.unop (lact (Nb) b.unop y))
    rw [lact_mul]
  smul_zero b := rfl
  smul_add b φ ψ := rfl
  add_smul b c φ := LinearMap.ext fun y ↦ by
    change φ (lact (Nb) (b.unop + c.unop) y) = φ (lact (Nb) b.unop y) + φ (lact (Nb) c.unop y)
    simp only [lact, map_add, LinearMap.add_apply]
  zero_smul φ := LinearMap.ext fun y ↦ by
    change φ (lact (Nb) 0 y) = 0
    simp only [lact, map_zero, LinearMap.zero_apply]

/-- The defect of the inverse on pure tensors. -/
def defect : (Res).M →ₗ[k] (Nb).rightModule.M →ₗ[k] (TT).M :=
  (TP).compr₂ (invLin D hε0 hεi hεd Ds ρ hcut hcut' hgr hd Δ ∘ₗ (JJ).toFun - LinearMap.id)

theorem defect_apply (z : (Res).M) (y : (Nb).rightModule.M) :
    defect D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA z y =
      invLin D hε0 hεi hεd Ds ρ hcut hcut' hgr hd Δ ((JJ).toFun (TP z y)) -
        (show (TT).M from TP z y) := rfl

theorem defect_smul (a : Ds.algebra.A) (z : (Res).M) :
    letI := homActModule D hε0 hεi hεd Ds ρ hcut hcut' hgr hd
    defect D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA (op a • z) =
      op a • defect D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA z := by
  letI := homActModule D hε0 hεi hεd Ds ρ hcut hcut' hgr hd
  apply LinearMap.ext; intro y
  change _ = defect D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA z (lact (Nb) a y)
  rw [defect_apply, defect_apply, tensorPure_balance_any]

theorem defect_eq_zero : defect D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA = 0 := by
  letI := homActModule D hε0 hεi hεd Ds ρ hcut hcut' hgr hd
  set Ψ := defect D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA with hΨ
  let V := DGBimoduleCat.tensorObj (Xd) Ds.diagonalVertex
  let T := DGBimoduleCat.tensorObj (Xd) Ds.diagonalArrow
  have hV : Ψ.comp (LinearMap.inl k V T) = 0 := by
    apply Ds.tensoredVertex_hom_eq_zero (Xd)
    · intro b z
      have h0 : Ds.tensorRightAction (Xd) Ds.diagonalArrow b 0 = 0 := by
        let := (DGBimoduleCat.tensorObj (Xd) Ds.diagonalArrow).moduleOp
        exact smul_zero _
      have h := defect_smul D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA b.unop (z, 0)
      rw [op_unop] at h
      change Ψ (Ds.tensorRightAction (Xd) Ds.diagonalVertex b z,
        Ds.tensorRightAction (Xd) Ds.diagonalArrow b 0) = _ at h
      rw [h0] at h
      exact h
    · intro x
      apply LinearMap.ext; intro y
      change defect D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA
        (Ds.coneVertexInput (Xd) x) y = 0
      rw [defect_apply, invLin_vertex D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA, sub_self]
  have hT : Ψ.comp (LinearMap.inr k V T) = 0 := by
    apply Ds.tensoredArrow_hom_eq_zero (Xd)
    · intro b z
      have h0 : Ds.tensorRightAction (Xd) Ds.diagonalVertex b 0 = 0 := by
        let := (DGBimoduleCat.tensorObj (Xd) Ds.diagonalVertex).moduleOp
        exact smul_zero _
      have h := defect_smul D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA b.unop (0, z)
      rw [op_unop] at h
      change Ψ (Ds.tensorRightAction (Xd) Ds.diagonalVertex b 0,
        Ds.tensorRightAction (Xd) Ds.diagonalArrow b z) = _ at h
      rw [h0] at h
      exact h
    · intro i j a x
      apply LinearMap.ext; intro y
      change defect D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA
        (Ds.coneArrowInput (Xd) (ofArrow a) x) y = 0
      have := invLin_arrow D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA ⟨i, j, a⟩ x y
      rw [defect_apply]
      exact sub_eq_zero.mpr this
  exact LinearMap.prod_ext hV hT

/-- **The inverse undoes the comparison.** -/
theorem invLin_toModel (t : (TT).M) :
    invLin D hε0 hεi hεd Ds ρ hcut hcut' hgr hd Δ ((JJ).toFun t) = t := by
  have h := tensorObj_linearMap_ext (Nb) (Res)
    (invLin D hε0 hεi hεd Ds ρ hcut hcut' hgr hd Δ ∘ₗ (JJ).toFun) LinearMap.id fun z y ↦ by
      have := LinearMap.congr_fun (LinearMap.congr_fun
        (defect_eq_zero D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA) z) y
      rw [defect_apply] at this
      exact sub_eq_zero.mp this
  exact LinearMap.congr_fun h t

/-- **The comparison `S ⊗_B P → M` is an isomorphism.** -/
theorem isIso_toModel : IsIso (JJ) :=
  DifferentialGradedModule.isIso_of_bijective _
    ⟨Function.LeftInverse.injective
      (invLin_toModel D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA),
     Function.RightInverse.surjective
      (toModel_invLin D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA)⟩

theorem quasiIso_toModel :
    QuasiIso ((forgetToCochainComplex D.algebra).map (JJ)) := by
  have := isIso_toModel D hε0 hεi hεd Ds ρ hcut hcut' hgr hd hρe Δ hδv hA
  infer_instance

end Model

end IntegralARC.Kernel.ListModel
