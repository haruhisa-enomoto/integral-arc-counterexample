/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.DrinfeldQuotientLoc
public import IntegralARC.Kernel.AntiLocalization
public import IntegralARC.Kernel.OrderedWeights
public import IntegralARC.Kernel.LocalizeMatrix
public import IntegralARC.Lift.CellBaseChange

/-! # Compact localization for Drinfeld DG quotients

For an ordered quiver DG presentation `D : OrderedQuiverDGData R (n := n)` with finitely many
arrows and a family `T : ι → DrinfeldTest D.toQuiverDGData`, this file establishes:

1. `drinTestMod_hasFiniteVertexCell`: each twisted complex `(T k).toTwistCol.module` has a finite
   vertex-projective cell structure (by induction on `(T k).size` via
   `hasFiniteVertexCell_of_gradedSplitSES`), hence is compact and homotopically projective.
2. `drinHom_compactLocalization`: `CompactLocalization (drinHom T)` — restrictions are local via
   the explicit Drinfeld generators `h_{k, a, b}`, and local `K`-projective modules lift strictly
   to `drinAlg T` by downward induction on `a : Fin (T k).size` using `VertexProjective Y`.
3. `drinHom_compactLocalization_opp`: `CompactLocalization (DifferentialGradedAlgebra.oppHom
   (drinHom T))`, transported across `DrinfeldTest.opp` and `AntiHom.Inverse.localization`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule MulOpposite TauCeti TauCeti.PathAlgebra
  IntegralARC.Lift
open scoped BigOperators

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

private lemma negOnePow_add_val (a b : ℤ) :
    ((a + b).negOnePow : ℤ) = (a.negOnePow : ℤ) * (b.negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Units.val_mul]

private lemma negOnePow_sub_val (a b : ℤ) :
    ((a - b).negOnePow : ℤ) = (a.negOnePow : ℤ) * (b.negOnePow : ℤ) := by
  rw [Int.negOnePow_sub, Units.val_mul]

private lemma negOnePow_neg_val (a : ℤ) : ((-a).negOnePow : ℤ) = (a.negOnePow : ℤ) := by
  rw [Int.negOnePow_neg]

private lemma negOnePow_mul_sq (a : ℤ) : ((a * a).negOnePow : ℤ) = (a.negOnePow : ℤ) := by
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (k + k) * (k + k) = 2 * (2 * k * k) by ring, show k + k = 2 * k by ring,
      Int.negOnePow_two_mul, Int.negOnePow_two_mul]
  · rw [show (2 * k + 1) * (2 * k + 1) = 2 * (2 * k * k + 2 * k) + 1 by ring,
      Int.negOnePow_two_mul_add_one, Int.negOnePow_two_mul_add_one]

/-! ## Section 1: Finite vertex-cell structure on `DrinfeldTest` modules -/

section Cell

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]

/-- Drop the last generator of a nonempty strictly upper triangular `DrinfeldTest`. -/
def DrinfeldTest.init {D : QuiverDGData R (n := n)} (t : DrinfeldTest D) {m : ℕ}
    (hm : t.size = m + 1) : DrinfeldTest D where
  size := m
  v i := t.v (i.castSucc.cast hm.symm)
  deg i := t.deg (i.castSucc.cast hm.symm)
  δ j i := t.δ (j.castSucc.cast hm.symm) (i.castSucc.cast hm.symm)
  δ_mem j i := t.δ_mem _ _
  δ_left j i := t.δ_left _ _
  δ_right j i := t.δ_right _ _
  δ_tri j i h := t.δ_tri _ _ (by simpa using h)
  mc j l := by
    rcases t with ⟨sz, v, deg, δ, δ_mem, δ_left, δ_right, δ_tri, mc⟩
    dsimp only at hm ⊢
    subst hm
    have h := mc j.castSucc l.castSucc
    rw [Fin.sum_univ_castSucc] at h
    have hz : δ (Fin.last m) l.castSucc = 0 := δ_tri _ _ (by simp [Nat.le_of_lt l.2])
    simpa [hz] using h

/-- Every strictly upper triangular `DrinfeldTest` module has a finite vertex-projective cell
structure over `D.finiteDirectedDGA`. -/
theorem drinTestMod_hasFiniteVertexCell [∀ i j : Fin n, Finite (i ⟶ j)]
    (D : OrderedQuiverDGData R (n := n)) (t : DrinfeldTest D.toQuiverDGData) :
    D.finiteDirectedDGA.HasFiniteVertexCell (TwistCol.module t.toTwistCol) := by
  let A := D.finiteDirectedDGA
  suffices ∀ (m : ℕ) (t : DrinfeldTest D.toQuiverDGData), t.size = m →
      A.HasFiniteVertexCell (TwistCol.module t.toTwistCol) from this t.size t rfl
  intro m
  induction m with
  | zero =>
    intro t hm
    refine FiniteDirectedDGA.HasFiniteVertexCell.of_subsingleton ⟨fun x y ↦ ?_⟩
    apply TwistCol.ent_ext
    funext i
    exact Fin.elim0 (hm ▸ i)
  | succ m ih =>
    intro t hm
    rcases t with ⟨sz, v, deg, δ, δ_mem, δ_left, δ_right, δ_tri, mc⟩
    dsimp only at hm
    subst hm
    let t : DrinfeldTest D.toQuiverDGData :=
      ⟨m + 1, v, deg, δ, δ_mem, δ_left, δ_right, δ_tri, mc⟩
    let t' : DrinfeldTest D.toQuiverDGData := t.init rfl
    let U : DifferentialGradedModule.{0, 0, 0} A.toDGA := TwistCol.module t'.toTwistCol
    let V : DifferentialGradedModule.{0, 0, 0} A.toDGA := TwistCol.module t.toTwistCol
    let Qm : DifferentialGradedModule.{0, 0, 0} A.toDGA :=
      (A.vertexProj (v (Fin.last m))).shift (-deg (Fin.last m))
    have hU : A.HasFiniteVertexCell U := ih t' rfl
    have hQ : A.HasFiniteVertexCell Qm :=
      (FiniteDirectedDGA.HasFiniteVertexCell.vertexProj (A := A) (v (Fin.last m))).shift _
    have hlast_zero : ∀ i : Fin (m + 1), δ (Fin.last m) i = 0 := fun i ↦
      δ_tri _ _ (Nat.le_of_lt_succ i.2)
    let e : V.M ≃ₗ[R] U.M × Qm.M :=
      { toFun := fun x ↦
          (⟨fun i ↦ x.1 i.castSucc, fun i ↦ x.2 i.castSucc⟩,
            ⟨x.1 (Fin.last m), x.2 (Fin.last m)⟩)
        invFun := fun p ↦
          ⟨fun i ↦ if h : i.1 < m then p.1.1 ⟨i.1, h⟩ else p.2.1, fun i ↦ by
            dsimp only
            split_ifs with h
            · exact p.1.2 ⟨i.1, h⟩
            · have hi : i = Fin.last m := Fin.ext (show i.1 = m by
                have := i.2; dsimp only [t] at this; omega)
              subst hi; exact p.2.2⟩
        left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by
          change (if h : i.1 < m then x.1 ⟨i.1, Nat.lt_succ_of_lt h⟩ else x.1 (Fin.last m)) = x.1 i
          split_ifs with h
          · rfl
          · have := i.2; dsimp only [t] at this
            exact congrArg (fun k ↦ x.1 k) (Fin.ext (show m = i.1 by omega)))
        right_inv := fun ⟨u, q⟩ ↦ Prod.ext
          (Subtype.ext (funext fun i ↦ dif_pos i.2))
          (Subtype.ext (dif_neg (Nat.lt_irrefl m)))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine hasFiniteVertexCell_of_gradedSplitSES hU hQ e ?_ ?_ ?_ ?_
    · intro x a; rfl
    · intro p x
      constructor
      · intro hx
        refine ⟨fun i ↦ hx i.castSucc, ?_⟩
        change x.1 (Fin.last m) ∈ gradeBy R D.degree (p + -deg (Fin.last m))
        rw [← sub_eq_add_neg]; exact hx (Fin.last m)
      · rintro ⟨h1, h2⟩
        refine Fin.lastCases ?_ h1
        change x.1 (Fin.last m) ∈ gradeBy R D.degree (p + -deg (Fin.last m)) at h2
        rwa [← sub_eq_add_neg] at h2
    · intro u
      let dA : Fin (m + 1) → Fin (m + 1) → A.toDGA.A := δ
      let uv : Fin m → A.toDGA.A := u.1
      refine Prod.ext (Subtype.ext (funext fun j ↦ ?_)) (Subtype.ext ?_)
      · change ∑ i : Fin (m + 1), dA j.castSucc i * (if h : i.1 < m then uv ⟨i.1, h⟩ else 0) +
            ((deg j.castSucc).negOnePow : ℤ) • A.toDGA.d (if h : j.castSucc.1 < m then uv ⟨j.castSucc.1, h⟩ else 0) =
            ∑ i : Fin m, dA j.castSucc i.castSucc * uv i +
            ((deg j.castSucc).negOnePow : ℤ) • A.toDGA.d (uv j)
        rw [Fin.sum_univ_castSucc, dite_eq_right_iff.mpr (by simp), mul_zero, add_zero]
        have hdj : (if h : j.castSucc.1 < m then uv ⟨j.castSucc.1, h⟩ else 0) = uv j := dif_pos j.2
        rw [hdj]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : i.castSucc.1 < m := i.2
        rw [show (if h : i.castSucc.1 < m then uv ⟨i.castSucc.1, h⟩ else 0) = uv i from
          dif_pos hi]
      · dsimp only [e]
        change ∑ i : Fin (m + 1), dA (Fin.last m) i * (if h : i.1 < m then uv ⟨i.1, h⟩ else 0) +
            ((deg (Fin.last m)).negOnePow : ℤ) • A.toDGA.d (if h : (Fin.last m).1 < m then uv ⟨(Fin.last m).1, h⟩ else 0) = 0
        simp only [show ∀ i, dA (Fin.last m) i = 0 from hlast_zero,
          zero_mul, Finset.sum_const_zero, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
          map_zero, smul_zero, add_zero]
    · intro q
      let dA : Fin (m + 1) → Fin (m + 1) → A.toDGA.A := δ
      let qv : A.toDGA.A := q.1
      apply Subtype.ext
      dsimp only [e]
      change ∑ i : Fin (m + 1), dA (Fin.last m) i * (if h : i.1 < m then 0 else qv) +
          ((deg (Fin.last m)).negOnePow : ℤ) • A.toDGA.d (if h : (Fin.last m).1 < m then 0 else qv) =
          (-deg (Fin.last m)).negOnePow • A.toDGA.d qv
      simp only [show ∀ i, dA (Fin.last m) i = 0 from hlast_zero,
        zero_mul, Finset.sum_const_zero, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
        zero_add, Units.smul_def, negOnePow_neg_val]

end Cell

/-! ## Section 2: Hom complex and locality for `drinHom T` -/

section HomComplex

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)] {D : QuiverDGData R (n := n)}

attribute [local instance] dgModuleP dgTowerP

local notation "P" => pathAlgebra R (Fin n)
local notation "e" => vertexIdempotent R

/-- Graded piece of the Hom complex `Hom_D(t, Y)` in degree `p`: `y a ∈ Y^{deg a + p} e_{v a}`. -/
def twistHomGr (Y : DifferentialGradedModule.{0, 0, 0} D.algebra) (t : DrinfeldTest D)
    (p : ℤ) : Submodule R (Fin t.size → Y.M) where
  carrier := {y | ∀ a, y a ∈ Y.grading (t.deg a + p) ∧ op (e (t.v a)) • y a = y a}
  add_mem' {x y} hx hy a := ⟨Submodule.add_mem _ (hx a).1 (hy a).1, by
    simp only [Pi.add_apply, smul_add, (hx a).2, (hy a).2]⟩
  zero_mem' a := ⟨Submodule.zero_mem _, smul_zero _⟩
  smul_mem' r x hx a := ⟨Submodule.smul_mem _ r (hx a).1, by
    simp only [Pi.smul_apply, smul_comm _ r, (hx a).2]⟩

/-- The `R`-linear differential on `Fin t.size → Y.M` acting on degree `p` by
`(d y) b = Y.d (y b) - (-1)^p ∑_c op (δ c b) • y c`. -/
def twistHomD (Y : DifferentialGradedModule.{0, 0, 0} D.algebra) (t : DrinfeldTest D) :
    (Fin t.size → Y.M) →ₗ[R] (Fin t.size → Y.M) where
  toFun y b := Y.d (y b) - ∑ c, op (t.δ c b) • (dSign D t c • parity Y (y c))
  map_add' x y := funext fun b ↦ by
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' r x := funext fun b ↦ by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_sub, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [smul_comm (dSign D t c) r, smul_comm (op (t.δ c b)) r]

theorem twistHomD_apply_of_mem (Y : DifferentialGradedModule.{0, 0, 0} D.algebra)
    (t : DrinfeldTest D) {p : ℤ} {y : Fin t.size → Y.M} (hy : y ∈ twistHomGr Y t p)
    (b : Fin t.size) :
    twistHomD Y t y b = Y.d (y b) - (p.negOnePow : ℤ) • ∑ c, op (t.δ c b) • y c := by
  change Y.d (y b) - ∑ c, op (t.δ c b) • (dSign D t c • parity Y (y c)) = _
  rw [Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [parity_of_mem Y (hy c).1, smul_smul, dSign, negOnePow_add_val, ← mul_assoc, negOnePow_sq,
    one_mul, smul_comm]

theorem twistHomD_mem (Y : DifferentialGradedModule.{0, 0, 0} D.algebra) (t : DrinfeldTest D)
    {p : ℤ} {y : Fin t.size → Y.M} (hy : y ∈ twistHomGr Y t p) :
    twistHomD Y t y ∈ twistHomGr Y t (p + 1) := fun b ↦ by
  rw [twistHomD_apply_of_mem Y t hy b]
  refine ⟨Submodule.sub_mem _ (Y.mem_grading_congr (by ring) (Y.d_mem _ _ (hy b).1))
    (Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun c _ ↦ ?_)), ?_⟩
  · exact Y.mem_grading_congr (by ring) (Y.smul_mem _ _ _ _ (hy c).1 (t.δ_mem c b))
  · rw [smul_sub, ← d_smul_of_closed Y (e_deg _) (e_closed _), (hy b).2, smul_comm, Finset.smul_sum]
    congr 2
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← mul_smul, ← op_mul, t.δ_right c b]

theorem twistHomD_d_of_mem (Y : DifferentialGradedModule.{0, 0, 0} D.algebra) (t : DrinfeldTest D)
    {p : ℤ} {y : Fin t.size → Y.M} (hy : ∀ a, y a ∈ Y.grading (t.deg a + p)) :
    twistHomD Y t (twistHomD Y t y) = 0 := by
  have hy1 : ∀ c, twistHomD Y t y c ∈ Y.grading (t.deg c + (p + 1)) := fun c ↦ by
    change Y.d (y c) - ∑ j, op (t.δ j c) • (dSign D t j • parity Y (y j)) ∈ _
    refine Submodule.sub_mem _ (Y.mem_grading_congr (by ring) (Y.d_mem _ _ (hy c)))
      (Submodule.sum_mem _ fun j _ ↦ ?_)
    exact Y.mem_grading_congr (by ring)
      (Y.smul_mem _ _ _ _ (Submodule.smul_of_tower_mem _ _ (parity_mem Y (hy j))) (t.δ_mem j c))
  have happ (q : ℤ) (z : Fin t.size → Y.M) (hz : ∀ a, z a ∈ Y.grading (t.deg a + q))
      (b : Fin t.size) :
      twistHomD Y t z b = Y.d (z b) - (q.negOnePow : ℤ) • ∑ c, op (t.δ c b) • z c := by
    change Y.d (z b) - ∑ c, op (t.δ c b) • (dSign D t c • parity Y (z c)) = _
    rw [Finset.smul_sum]; congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [parity_of_mem Y (hz c), smul_smul, dSign, negOnePow_add_val, ← mul_assoc, negOnePow_sq,
      one_mul, smul_comm]
  funext b
  rw [Pi.zero_apply, happ (p + 1) _ hy1 b, happ p _ hy b]
  have hdy : Y.d (Y.d (y b) - (p.negOnePow : ℤ) • ∑ c, op (t.δ c b) • y c) =
      -((p.negOnePow : ℤ) • ∑ c, Y.d (op (t.δ c b) • y c)) := by
    rw [map_sub, map_zsmul, map_sum,
      show Y.d (Y.d (y b)) = 0 from LinearMap.congr_fun Y.d_comp_d _, zero_sub]
  rw [hdy]
  simp only [happ p _ hy, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum,
    Int.negOnePow_succ, Units.val_neg, neg_smul]
  have hleib : ∀ c, Y.d (op (t.δ c b) • y c) = op (t.δ c b) • Y.d (y c) +
      ((t.deg c + p).negOnePow : ℤ) • (op (D.algebra.d (t.δ c b)) • y c) :=
    fun c ↦ Y.leibniz _ _ _ _ (hy c) (t.δ_mem c b)
  simp_rw [hleib, smul_add, Finset.sum_add_distrib, smul_smul, negOnePow_add_val]
  have hsign : ∀ c, (p.negOnePow : ℤ) * (((t.deg c).negOnePow : ℤ) * (p.negOnePow : ℤ)) =
      ((t.deg c).negOnePow : ℤ) := fun c ↦ by
    calc (p.negOnePow : ℤ) * (((t.deg c).negOnePow : ℤ) * (p.negOnePow : ℤ))
        = (p.negOnePow : ℤ) * (p.negOnePow : ℤ) * ((t.deg c).negOnePow : ℤ) := by ring
      _ = ((t.deg c).negOnePow : ℤ) := by rw [negOnePow_sq, one_mul]
  simp only [hsign, smul_comm (op _) (p.negOnePow : ℤ), Finset.smul_sum, smul_smul, negOnePow_sq,
    one_smul]
  have hdbl : ∑ c, ∑ j, op (t.δ c b) • op (t.δ j c) • y j =
      ∑ j, op (∑ c, t.δ j c * t.δ c b) • y j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.op_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [op_mul, mul_smul]
  have hmc : ∑ j, (op (∑ c, t.δ j c * t.δ c b) • y j +
      ((t.deg j).negOnePow : ℤ) • op (D.algebra.d (t.δ j b)) • y j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [← smul_assoc, ← add_smul]
      change op (∑ c, t.δ j c * t.δ c b +
        ((t.deg j).negOnePow : ℤ) • liftDerivation R D.degree D.boundary (t.δ j b)) • y j = 0
      rw [t.mc j b, op_zero, zero_smul]
  rw [Finset.sum_add_distrib] at hmc
  simp only [mul_smul, Finset.sum_neg_distrib, neg_add, sub_neg_eq_add]
  change -(∑ c, (p.negOnePow : ℤ) • op (t.δ c b) • Y.d (y c)) +
        -(∑ c, ((t.deg c).negOnePow : ℤ) • op (D.algebra.d (t.δ c b)) • y c) -
      (-(∑ c, (p.negOnePow : ℤ) • op (t.δ c b) • Y.d (y c)) +
        ∑ c, ∑ j, op (t.δ c b) • op (t.δ j c) • y j) = 0
  rw [hdbl, show ∀ a b c : Y.M, -a + -b - (-a + c) = -(c + b) from fun _ _ _ ↦ by abel,
    hmc, neg_zero]

/-- The Hom complex `Hom_D(t, Y)` as a `GradedComplex R`. -/
@[reducible] def twistHomCx (Y : DifferentialGradedModule.{0, 0, 0} D.algebra) (t : DrinfeldTest D) :
    GradedComplex R where
  M := Fin t.size → Y.M
  grading := twistHomGr Y t
  indep := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s z hz hsum m hm
    funext a
    have hsum' : ∑ p ∈ s, z p a = 0 := by simpa [Finset.sum_apply] using congrArg (· a) hsum
    have := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
      (DirectSum.Decomposition.isInternal Y.grading).submodule_iSupIndep
      (s.image (t.deg a + ·)) (fun q ↦ z (q - t.deg a) a) (fun q hq ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        simpa using (hz p hp a).1) (by
        rw [Finset.sum_image (fun p _ q _ h ↦ by simpa using h)]
        simpa using hsum') (t.deg a + m) (Finset.mem_image_of_mem _ hm)
    simpa using this
  d := twistHomD Y t
  d_d y := by
    have hy : y = ∑ a : Fin t.size, Pi.single a (y a) := by
      funext b; simp [Finset.sum_apply, Pi.single_apply]
    rw [hy, map_sum, map_sum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    induction y a using DirectSum.Decomposition.inductionOn Y.grading with
    | zero => simp
    | add u v hu hv =>
      have : (Pi.single a (u + v) : Fin t.size → Y.M) = Pi.single a u + Pi.single a v := by
        funext b; by_cases h : b = a <;> simp [Pi.single_apply, h]
      rw [this, map_add, map_add, hu, hv, add_zero]
    | @homogeneous q u =>
      refine twistHomD_d_of_mem Y t (p := q - t.deg a) fun b ↦ ?_
      by_cases h : b = a
      · subst h; simp [u.2]
      · simp [Pi.single_eq_of_ne h]
  d_mem _ _ hy := twistHomD_mem Y t hy

/-- The `R`-linear map `t.toTwistCol.module → Y` given by `x ↦ ∑ a, op (ent x a) • y a`. -/
def twistEval (Y : DifferentialGradedModule.{0, 0, 0} D.algebra) (t : DrinfeldTest D)
    (y : Fin t.size → Y.M) : (TwistCol.module t.toTwistCol).M →ₗ[R] Y.M where
  toFun x := ∑ a, op (TwistCol.ent t.toTwistCol x a) • y a
  map_add' x z := by
    simp only [TwistCol.ent_add, Pi.add_apply, MulOpposite.op_add, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change op (r • TwistCol.ent t.toTwistCol x a) • y a = _
    rw [op_smul, smul_assoc]

theorem twistEval_mem (Y : DifferentialGradedModule.{0, 0, 0} D.algebra) (t : DrinfeldTest D)
    {p : ℤ} {y : Fin t.size → Y.M} (hy : y ∈ twistHomGr Y t p) :
    twistEval Y t y ∈ HomogeneousMap D.algebra (TwistCol.module t.toTwistCol) Y p := by
  refine ⟨fun q x hx ↦ ?_, fun r x ↦ ?_⟩
  · change ∑ a, op (TwistCol.ent t.toTwistCol x a) • y a ∈ _
    exact Submodule.sum_mem _ fun a _ ↦
      Y.mem_grading_congr (by omega)
        (Y.smul_mem (t.deg a + p) (q - t.deg a) (y a) _ (hy a).1 (hx a))
  · change ∑ a, op (TwistCol.ent t.toTwistCol (op r • x) a) • y a =
      op r • ∑ a, op (TwistCol.ent t.toTwistCol x a) • y a
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [TwistCol.ent_smul, op_mul, mul_smul]

theorem twistEval_hom_d (Y : DifferentialGradedModule.{0, 0, 0} D.algebra) (t : DrinfeldTest D)
    {p : ℤ} {y : Fin t.size → Y.M} (hy : y ∈ twistHomGr Y t p)
    {q : ℤ} {x : (TwistCol.module t.toTwistCol).M}
    (hx : x ∈ (TwistCol.module t.toTwistCol).grading q) :
    Y.d (twistEval Y t y x) - (p.negOnePow : ℤ) • twistEval Y t y ((TwistCol.module t.toTwistCol).d x) =
      twistEval Y t (twistHomD Y t y) x := by
  simp only [twistEval, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.smul_sum]
  have hleib : ∀ a, Y.d (op (TwistCol.ent t.toTwistCol x a) • y a) =
      op (TwistCol.ent t.toTwistCol x a) • Y.d (y a) +
      ((t.deg a + p).negOnePow : ℤ) • (op (D.algebra.d (TwistCol.ent t.toTwistCol x a)) • y a) :=
    fun a ↦ Y.leibniz _ _ _ _ (hy a).1 (hx a)
  simp only [hleib, Finset.sum_add_distrib, TwistCol.ent_d, MulOpposite.op_add, add_smul, smul_add,
    op_zsmul, smul_comm (TwistCol.sgn t.toTwistCol _) (op _),
    TwistCol.sgn, negOnePow_add_val]
  have hs : ∀ a, ((t.deg a).negOnePow : ℤ) * (p.negOnePow : ℤ) =
      (p.negOnePow : ℤ) * ((t.deg a).negOnePow : ℤ) := fun _ ↦ mul_comm _ _
  simp only [hs]
  have hdbl : ∑ j, (p.negOnePow : ℤ) • ∑ i, op (t.δ j i * TwistCol.ent t.toTwistCol x i) • y j =
      ∑ i, op (TwistCol.ent t.toTwistCol x i) • ((p.negOnePow : ℤ) • ∑ j, op (t.δ j i) • y j) := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [op_mul, mul_smul, smul_comm]
  have hsum1 : ∀ x1, op (∑ x2, t.δ x1 x2 * TwistCol.ent t.toTwistCol x x2) • y x1 =
      ∑ x2, op (t.δ x1 x2 * TwistCol.ent t.toTwistCol x x2) • y x1 := fun x1 ↦ by
    rw [Finset.op_sum, Finset.sum_smul]
  have hsum2 : ∀ x1, op (((t.deg x1).negOnePow : ℤ) • D.algebra.d (TwistCol.ent t.toTwistCol x x1)) • y x1 =
      ((t.deg x1).negOnePow : ℤ) • op (D.algebra.d (TwistCol.ent t.toTwistCol x x1)) • y x1 := fun x1 ↦ by
    change (((t.deg x1).negOnePow : ℤ) • op (D.algebra.d (TwistCol.ent t.toTwistCol x x1))) • y x1 = _
    rw [smul_assoc]
  simp_rw [show t.toTwistCol.δ = t.δ from rfl, show t.toTwistCol.deg = t.deg from rfl,
    hsum1, hsum2, smul_smul]
  simp_rw [twistHomD_apply_of_mem Y t hy, smul_sub, Finset.sum_sub_distrib, ← hdbl]
  abel

theorem twistHomCx_acyclic_of_local (Y : DifferentialGradedModule.{0, 0, 0} D.algebra)
    (t : DrinfeldTest D)
    (hloc : ∀ (m : ℤ) (F : TwistCol.module t.toTwistCol ⟶ Y.shift m),
      (toHomotopyCategory D.algebra).map F = 0) :
    (twistHomCx Y t).Acyclic := by
  intro m z hz hdz
  let p := m + 1
  have hz' : z ∈ twistHomGr Y t p := hz
  let fMap : (TwistCol.module t.toTwistCol).M →ₗ[R] (Y.shift p).M := twistEval Y t z
  have hf_mem := twistEval_mem Y t hz'
  let F : TwistCol.module t.toTwistCol ⟶ Y.shift p :=
    { toFun := fMap
      map_smul := fun x a ↦ hf_mem.2 a x
      map_grading := fun q x hx ↦ hf_mem.1 q x hx
      map_d := LinearMap.ext fun x ↦ by
        induction x using DirectSum.Decomposition.inductionOn
            (TwistCol.module t.toTwistCol).grading with
        | zero => simp
        | add u v hu hv => simp only [map_add] at *; rw [LinearMap.comp_apply] at *; simpa using congrArg₂ (· + ·) hu hv
        | @homogeneous q x =>
          rw [LinearMap.comp_apply, LinearMap.comp_apply]
          change twistEval Y t z ((TwistCol.module t.toTwistCol).d x.1) =
              p.negOnePow • Y.d (twistEval Y t z x.1)
          rw [Units.smul_def]
          have h := twistEval_hom_d Y t hz' x.2
          rw [show twistHomD Y t z = 0 from hdz] at h
          have h0 : twistEval Y t 0 x.1 = 0 := by simp [twistEval]
          rw [h0, sub_eq_zero] at h
          rw [h, smul_smul, negOnePow_sq, one_smul] }
  have hF0 : (toHomotopyCategory D.algebra).map F =
      (toHomotopyCategory D.algebra).map (0 : TwistCol.module t.toTwistCol ⟶ Y.shift p) := by
    rw [hloc p F, Functor.map_zero]
  obtain ⟨c, hc⟩ := (toHomotopyCategory_map_eq_iff_exists_homogeneousMapDifferential D.algebra
    (f := ⟨twistEval Y t z, hf_mem⟩) (g := 0) rfl rfl).mp hF0
  have hpm : p - 1 = m := by omega
  let w : Fin t.size → Y.M := fun a ↦ c.1 (TwistCol.gen t.toTwistCol a)
  have hw : w ∈ twistHomGr Y t m := fun a ↦ by
    refine ⟨Y.mem_grading_congr (by dsimp [TwistCol.basis, DrinfeldTest.toTwistCol]; omega)
        (c.2.1 _ _ ((TwistCol.basis t.toTwistCol).gen_mem a)), ?_⟩
    exact (c.2.2 _ _).symm.trans (congrArg c.1 ((TwistCol.basis t.toTwistCol).gen_f a))
  refine ⟨w, hw, ?_⟩
  have hcw : c.1 = twistEval Y t w := LinearMap.ext fun x ↦ by
    conv_lhs => rw [← (TwistCol.basis t.toTwistCol).expand x]
    simp only [map_sum, c.2.2]
    rfl
  funext a
  have hca := LinearMap.congr_fun hc (TwistCol.gen t.toTwistCol a)
  change Y.d (c.1 _) - DifferentialGraded.gradedSign R (p - 1) • c.1 _ =
      twistEval Y t z (TwistCol.gen t.toTwistCol a) - 0 at hca
  rw [sub_zero, ← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul, hcw, hpm,
    twistEval_hom_d Y t hw (x := TwistCol.gen t.toTwistCol a)
      ((TwistCol.basis t.toTwistCol).gen_mem a)] at hca
  have hev : ∀ u : Fin t.size → Y.M, u ∈ twistHomGr Y t p →
      twistEval Y t u (TwistCol.gen t.toTwistCol a) = u a := fun u hu ↦ by
    simp only [twistEval, LinearMap.coe_mk, AddHom.coe_mk, TwistCol.ent_gen,
      Pi.single_apply, apply_ite op, op_zero, zero_smul, ite_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact (hu a).2
  rw [hev _ (twistHomD_mem Y t hw), hev z hz'] at hca
  exact hca

theorem toHomotopyCategory_eq_zero_of_twistHomCx_acyclic
    (Y : DifferentialGradedModule.{0, 0, 0} D.algebra) (t : DrinfeldTest D)
    (hac : (twistHomCx Y t).Acyclic) (p : ℤ) (F : TwistCol.module t.toTwistCol ⟶ Y.shift p) :
    (toHomotopyCategory D.algebra).map F = 0 := by
  let z : Fin t.size → Y.M := fun a ↦ F.toFun (TwistCol.gen t.toTwistCol a)
  have hz : z ∈ twistHomGr Y t p := fun a ↦
    ⟨F.map_grading _ _ ((TwistCol.basis t.toTwistCol).gen_mem a),
      (F.map_smul _ _).symm.trans (congrArg F.toFun ((TwistCol.basis t.toTwistCol).gen_f a))⟩
  have hF : F.toFun = twistEval Y t z := LinearMap.ext fun x ↦ by
    conv_lhs => rw [← (TwistCol.basis t.toTwistCol).expand x]
    simp only [map_sum, F.map_smul]
    rfl
  have hdz : twistHomD Y t z = 0 := by
    funext a
    have h := twistEval_hom_d Y t hz (x := TwistCol.gen t.toTwistCol a)
      ((TwistCol.basis t.toTwistCol).gen_mem a)
    have hev : twistEval Y t (twistHomD Y t z) (TwistCol.gen t.toTwistCol a) = twistHomD Y t z a := by
      simp only [twistEval, LinearMap.coe_mk, AddHom.coe_mk, TwistCol.ent_gen,
        Pi.single_apply, apply_ite op, op_zero, zero_smul, ite_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      exact (twistHomD_mem Y t hz a).2
    rw [Pi.zero_apply, ← hev, ← h, ← hF, sub_eq_zero]
    have hfd := LinearMap.congr_fun F.map_d (TwistCol.gen t.toTwistCol a)
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hfd
    change F.toFun _ = p.negOnePow • Y.d (F.toFun _) at hfd
    rw [Units.smul_def] at hfd
    rw [hfd, smul_smul, negOnePow_sq, one_smul]
  obtain ⟨w, hw, hdw⟩ := hac (p - 1) z (by rwa [sub_add_cancel]) hdz
  have h0 : (toHomotopyCategory D.algebra).map F =
      (toHomotopyCategory D.algebra).map (0 : TwistCol.module t.toTwistCol ⟶ Y.shift p) := by
    refine (toHomotopyCategory_map_eq_iff_exists_homogeneousMapDifferential D.algebra
      (f := ⟨twistEval Y t z, twistEval_mem Y t hz⟩) (g := 0) hF rfl).mpr
      ⟨⟨twistEval Y t w, twistEval_mem Y t hw⟩, LinearMap.ext fun x ↦ ?_⟩
    induction x using DirectSum.Decomposition.inductionOn
        (TwistCol.module t.toTwistCol).grading with
    | zero => simp
    | add u v hu hv =>
      change Y.d _ - _ = _ at hu hv ⊢
      simp only [map_add, smul_add, sub_zero] at hu hv ⊢
      rw [show ∀ a b c d : Y.M, (a + b) - (c + d) = (a - c) + (b - d) from fun _ _ _ _ ↦ by abel,
        hu, hv]
    | @homogeneous q x =>
      change Y.d (twistEval Y t w x.1) - DifferentialGraded.gradedSign R (p - 1) •
          twistEval Y t w _ = twistEval Y t z x.1 - 0
      rw [sub_zero, ← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul,
        twistEval_hom_d Y t hw x.2]
      exact congrArg (fun u ↦ twistEval Y t u x.1) hdw
  rwa [Functor.map_zero] at h0

/-! ### Part 2a: Restrictions from `drinAlg T` have acyclic Hom complexes -/

/-- For any `drinAlg T`-module `X`, the Hom complex `Hom_D(T k, restrict X)` is acyclic, via the
explicit contracting homotopy `u b = (-1)^{m+1} ∑_a op (h_{k, a, b}) • z a`. -/
theorem twistHomCx_restrict_acyclic {ι : Type} (T : ι → DrinfeldTest D)
    (X : DifferentialGradedModule.{0, 0, 0} (drinAlg T)) (k : ι) :
    (twistHomCx (restrictScalars (drinHom T) X) (T k)).Acyclic := by
  let rmod : Module (drinAlg T).Aᵐᵒᵖ X.M := X.rmodule
  let sm : (drinAlg T).A → X.M → X.M := fun a x ↦ @SMul.smul _ _ rmod.toSMul (op a) x
  have sub_sm : ∀ a b x, sm (a - b) x = sm a x - sm b x := fun a b x ↦ by
    have : op (a - b) = op a - op b := MulOpposite.op_sub a b
    exact (congrArg (fun u ↦ @SMul.smul _ _ rmod.toSMul u x) this).trans
      (by letI := rmod; exact sub_smul (op a) (op b) x)
  have zero_sm : ∀ x, sm 0 x = 0 := fun x ↦ by
    exact (congrArg (fun u ↦ @SMul.smul _ _ rmod.toSMul u x) MulOpposite.op_zero).trans
      (by letI := rmod; exact zero_smul _ x)
  have sm_mul : ∀ a b x, sm (a * b) x = sm b (sm a x) := fun a b x ↦ by
    exact (congrArg (fun u ↦ @SMul.smul _ _ rmod.toSMul u x) (MulOpposite.op_mul a b)).trans
      (by letI := rmod; exact mul_smul (op b) (op a) x)
  have sm_zsmul : ∀ (c : ℤ) a x, sm (c • a) x = c • sm a x := fun c a x ↦ by
    have : op (c • a) = c • op a := rfl
    exact (congrArg (fun u ↦ @SMul.smul _ _ rmod.toSMul u x) this).trans
      (by letI := rmod; exact smul_assoc c (op a) x)
  have sm_zsmul_r : ∀ (c : ℤ) a x, sm a (c • x) = c • sm a x := fun c a x ↦ by
    letI := rmod; exact smul_comm (op a) c x
  have sm_sum : ∀ (s : Finset (Fin (T k).size)) (f : Fin (T k).size → (drinAlg T).A) x,
      sm (∑ i ∈ s, f i) x = ∑ i ∈ s, sm (f i) x := fun s f x ↦ by
    exact (congrArg (fun u ↦ @SMul.smul _ _ rmod.toSMul u x) (Finset.op_sum s f)).trans
      (by letI := rmod; exact Finset.sum_smul)
  have sm_sum_r : ∀ (a : (drinAlg T).A) (f : Fin (T k).size → X.M),
      sm a (∑ i : Fin (T k).size, f i) = ∑ i : Fin (T k).size, sm a (f i) := fun a f ↦ by
    letI := rmod; exact Finset.smul_sum
  intro m z hz hdz
  let p := m + 1
  let z0 : Fin (T k).size → X.M := z
  have hz_gr : ∀ a, z0 a ∈ X.grading ((T k).deg a + p) := fun a ↦ (hz a).1
  have hz_e : ∀ a, sm (@vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v a)) (z0 a) = z0 a :=
    fun a ↦ by rw [← drinInclAlg_vertexIdempotent]; exact (hz a).2
  let u : Fin (T k).size → X.M := fun b ↦ (p.negOnePow : ℤ) • ∑ a, sm (drinGen T k a b) (z0 a)
  have hu : u ∈ twistHomGr (restrictScalars (drinHom T) X) (T k) m := fun b ↦ by
    refine ⟨Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun a _ ↦
      X.mem_grading_congr (by omega)
        (X.smul_mem ((T k).deg a + p) ((T k).deg b - (T k).deg a - 1) (z0 a)
          (drinGen T k a b) (hz_gr a) (drinGen_mem T k a b))), ?_⟩
    have hite : sm (drinInclAlg T (e ((T k).v b))) (u b) =
        (p.negOnePow : ℤ) • ∑ a, sm (drinInclAlg T (e ((T k).v b))) (sm (drinGen T k a b) (z0 a)) := by
      rw [sm_zsmul_r, sm_sum_r]
    change sm (drinInclAlg T (e ((T k).v b))) (u b) = u b
    rw [hite, drinInclAlg_vertexIdempotent]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← sm_mul, drinGen_r]
  refine ⟨u, hu, ?_⟩
  funext b
  have hdz_a : ∀ a, X.d (z0 a) = (p.negOnePow : ℤ) • ∑ j, sm (drinDelta T k j a) (z0 j) := fun a ↦ by
    have := congrArg (fun f : Fin (T k).size → X.M ↦ f a) hdz
    change twistHomD (restrictScalars (drinHom T) X) (T k) z a = 0 at this
    rw [twistHomD_apply_of_mem _ _ hz a, sub_eq_zero] at this
    exact this
  change twistHomD (restrictScalars (drinHom T) X) (T k) u b = z0 b
  rw [twistHomD_apply_of_mem _ _ hu b]
  change X.d (u b) - (m.negOnePow : ℤ) • ∑ c, sm (drinDelta T k c b) (u c) = z0 b
  have hmp : (m.negOnePow : ℤ) = -(p.negOnePow : ℤ) := by
    simp only [p, Int.negOnePow_succ, Units.val_neg, neg_neg]
  have hterm : ∀ a, X.d (sm (drinGen T k a b) (z0 a)) =
      (p.negOnePow : ℤ) • (
        (∑ j, sm (drinGen T k a b) (sm (drinDelta T k j a) (z0 j))) +
        (if a = b then z0 a else 0) -
        (∑ c, sm (drinGen T k c b) (sm (drinDelta T k a c) (z0 a))) -
        (∑ c, sm (drinDelta T k c b) (sm (drinGen T k a c) (z0 a)))) := fun a ↦ by
    have hlb : X.d (sm (drinGen T k a b) (z0 a)) =
        sm (drinGen T k a b) (X.d (z0 a)) +
          (((T k).deg a + p).negOnePow : ℤ) • sm ((drinAlg T).d (drinGen T k a b)) (z0 a) :=
      X.leibniz _ _ _ _ (hz_gr a) (drinGen_mem T k a b)
    rw [hlb, hdz_a a, show (drinAlg T).d (drinGen T k a b) = drinGenBoundary T k a b from
        drin_d_gen T k a b,
      drinGenBoundary, sm_zsmul_r, sm_sum_r,
      negOnePow_add_val ((T k).deg a) p, mul_comm (((T k).deg a).negOnePow : ℤ), mul_smul, ← smul_add]
    congr 1
    rw [sub_sm, sub_sm, smul_sub, smul_sub, sm_zsmul, sm_zsmul, smul_smul, smul_smul,
      dSign, negOnePow_sq, one_smul, sm_sum, sm_sum]
    simp only [sm_mul]
    have hite : (((T k).deg a).negOnePow : ℤ) • sm (if a = b then dSign D (T k) a •
        @vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v a) else 0) (z0 a) =
        if a = b then z0 a else 0 := by
      split_ifs
      · rw [sm_zsmul, dSign, smul_smul, negOnePow_sq, one_smul, hz_e a]
      · rw [zero_sm, smul_zero]
    rw [hite]
    abel
  have hite_b : ∑ a : Fin (T k).size, (if a = b then z0 a else 0) = z0 b := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hab; exact if_neg hab
    · simp
  dsimp only [u]
  simp only [map_zsmul, map_sum, hterm, ← Finset.smul_sum, smul_smul, negOnePow_sq, one_smul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, hite_b,
    sm_zsmul_r, hmp, neg_mul, neg_one_zsmul, sub_neg_eq_add]
  have h1 : ∑ a, ∑ j, sm (drinGen T k a b) (sm (drinDelta T k j a) (z0 j)) =
      ∑ a, ∑ c, sm (drinGen T k c b) (sm (drinDelta T k a c) (z0 a)) := Finset.sum_comm
  have h2 : ∑ a, ∑ c, sm (drinDelta T k c b) (sm (drinGen T k a c) (z0 a)) =
      ∑ c, sm (drinDelta T k c b) (∑ a, sm (drinGen T k a c) (z0 a)) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ ↦ (sm_sum_r _ _).symm
  rw [h1, h2]
  abel

/-! ### Part 2b: Local `VertexProjective` modules lift strictly to `drinAlg T` -/

/-- Rescale the differential of a `GradedComplex` by a unit sign `s : ℤ` (`s * s = 1`). -/
@[reducible] def GradedComplex.scaleD (Z : GradedComplex R) (s : ℤ) : GradedComplex R where
  M := Z.M
  grading := Z.grading
  indep := Z.indep
  d := s • Z.d
  d_d z := by simp only [LinearMap.smul_apply, map_zsmul, Z.d_d, smul_zero]
  d_mem n z hz := Submodule.smul_of_tower_mem _ s (Z.d_mem n z hz)

theorem GradedComplex.scaleD_acyclic {Z : GradedComplex R} (hZ : Z.Acyclic) {s : ℤ}
    (hs : s * s = 1) : (Z.scaleD s).Acyclic := fun m z hz hdz ↦ by
  have hdz' : Z.d z = 0 := by
    have := congrArg (s • ·) hdz
    change s • s • Z.d z = s • 0 at this
    rwa [smul_smul, hs, one_smul, smul_zero] at this
  obtain ⟨w, hw, hdw⟩ := hZ m z hz hdz'
  refine ⟨s • w, Submodule.smul_of_tower_mem (Z.grading m) s hw, ?_⟩
  change s • Z.d (s • w) = z
  rw [map_zsmul, smul_smul, hs, one_smul, hdw]

/-- Right-action properties of the Drinfeld generators for a single test `t` on a `D`-module `Y`. -/
structure IsDrinTestAction (Y : DifferentialGradedModule.{0, 0, 0} D.algebra) (t : DrinfeldTest D)
    (F : Fin t.size → Fin t.size → Y.M →ₗ[R] Y.M) (a : Fin t.size) : Prop where
  tgt : ∀ b y, F a b (op (e (t.v a)) • y) = F a b y
  src : ∀ b y, op (e (t.v b)) • F a b y = F a b y
  mem : ∀ b q y, y ∈ Y.grading q → F a b y ∈ Y.grading (q + (t.deg b - t.deg a - 1))
  d_eq : ∀ b q y, y ∈ Y.grading q →
    Y.d (F a b y) = F a b (Y.d y) + (q.negOnePow : ℤ) • (
      (if a = b then dSign D t a • (op (e (t.v a)) • y) else 0) -
      dSign D t a • ∑ c, F c b (op (t.δ a c) • y) -
      dSign D t a • ∑ c, op (t.δ c b) • F a c y)

/-- Construct the Drinfeld generator actions for one test `t` on a `VertexProjective` module `Y`
with acyclic `twistHomCx Y t`, by downward induction on `a : Fin t.size`. -/
theorem exists_isDrinTestAction (Y : DifferentialGradedModule.{0, 0, 0} D.algebra)
    (t : DrinfeldTest D) (hp : VertexProjective Y) (hac : (twistHomCx Y t).Acyclic) :
    ∃ F : Fin t.size → Fin t.size → Y.M →ₗ[R] Y.M, ∀ a, IsDrinTestAction Y t F a := by
  suffices ∀ r : ℕ, ∃ F : Fin t.size → Fin t.size → Y.M →ₗ[R] Y.M,
      ∀ a : Fin t.size, t.size ≤ a.1 + r → IsDrinTestAction Y t F a by
    obtain ⟨F, hF⟩ := this t.size
    exact ⟨F, fun a ↦ hF a (Nat.le_add_left _ _)⟩
  intro r
  induction r with
  | zero => exact ⟨fun _ _ ↦ 0, fun a ha ↦ absurd ha (by omega)⟩
  | succ r ih =>
    by_cases hsz : r < t.size
    · obtain ⟨F, hF⟩ := ih
      let a0 : Fin t.size := ⟨t.size - 1 - r, by omega⟩
      have hgt : ∀ c : Fin t.size, a0.1 < c.1 → IsDrinTestAction Y t F c :=
        fun c hc ↦ hF c (by dsimp [a0] at hc; omega)
      let sa : ℤ := dSign D t a0
      have hsa_sq : sa * sa = 1 := negOnePow_sq _
      let W := (twistHomCx Y t).scaleD (-sa)
      have hWac : W.Acyclic := (twistHomCx Y t).scaleD_acyclic hac (by rw [neg_mul_neg, hsa_sq])
      let u : Y.M →ₗ[R] (Fin t.size → Y.M) :=
        { toFun := fun y b ↦
            -(if a0 = b then op (e (t.v a0)) • parity Y y else 0) +
              ∑ c, F c b (op (t.δ a0 c) • parity Y y)
          map_add' := fun x y ↦ funext fun b ↦ by
            simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
            split_ifs <;> abel
          map_smul' := fun rc x ↦ funext fun b ↦ by
            simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_comm (op _) rc,
              smul_add, smul_neg, Finset.smul_sum]
            split_ifs <;> simp }
      have hu_e : ∀ y, u (op (e (t.v a0)) • y) = u y := fun y ↦ funext fun b ↦ by
        change -(if a0 = b then op (e (t.v a0)) • parity Y (op (e (t.v a0)) • y) else 0) +
            ∑ c, F c b (op (t.δ a0 c) • parity Y (op (e (t.v a0)) • y)) = _
        rw [parity_smul Y (e_deg _)]
        congr 1
        · split_ifs
          · rw [← mul_smul, ← op_mul, vertexIdempotent_mul_self]
          · rfl
        · refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← mul_smul, ← op_mul, t.δ_left a0 c]
      have hu_mem : ∀ q y, y ∈ Y.grading q → u y ∈ twistHomGr Y t (q + (-t.deg a0)) := fun q y hy b ↦ by
        change _ ∈ Y.grading (t.deg b + (q + -t.deg a0)) ∧ op (e (t.v b)) • _ = _
        constructor
        · refine Submodule.add_mem _ (Submodule.neg_mem _ ?_) (Submodule.sum_mem _ fun c _ ↦ ?_)
          · split_ifs with h
            · subst h
              exact Y.mem_grading_congr (by ring) (smul_mem_of_deg_zero Y (e_deg _) (parity_mem Y hy))
            · exact Submodule.zero_mem _
          · by_cases hc : a0.1 < c.1
            · exact Y.mem_grading_congr (by ring) ((hgt c hc).mem b _ _
                (Y.smul_mem _ _ _ _ (parity_mem Y hy) (t.δ_mem a0 c)))
            · rw [t.δ_tri a0 c (by omega), op_zero, zero_smul, map_zero]
              exact Submodule.zero_mem _
        · change op (e (t.v b)) • (-(if a0 = b then op (e (t.v a0)) • parity Y y else 0) +
              ∑ c, F c b (op (t.δ a0 c) • parity Y y)) = _
          rw [smul_add, smul_neg, Finset.smul_sum]
          congr 1
          · congr 1
            split_ifs with h
            · subst h; rw [e_smul_e_smul]
            · exact smul_zero _
          · refine Finset.sum_congr rfl fun c _ ↦ ?_
            by_cases hc : a0.1 < c.1
            · exact (hgt c hc).src b _
            · rw [t.δ_tri a0 c (by omega), op_zero, zero_smul, map_zero, smul_zero]
      have hu_cl : ∀ y, W.d (u y) = ((-t.deg a0).negOnePow : ℤ) • (u (Y.d y) : W.M) := fun y ↦ by
        rw [negOnePow_neg_val]
        induction y using DirectSum.Decomposition.inductionOn Y.grading with
        | zero => simp
        | add x1 x2 h1 h2 => simp only [map_add, smul_add, h1, h2]
        | @homogeneous q y =>
          obtain ⟨y, hy⟩ := y
          change (-sa) • twistHomD Y t (u y) = sa • u (Y.d y)
          suffices hsum : twistHomD Y t (u y) + u (Y.d y) = 0 by
            have := eq_neg_of_add_eq_zero_left hsum
            rw [this, smul_neg, neg_smul, neg_neg]
          funext b
          rw [Pi.add_apply, Pi.zero_apply, twistHomD_apply_of_mem Y t (hu_mem q y hy) b]
          have hp_sign : ((q + -t.deg a0).negOnePow : ℤ) = (q.negOnePow : ℤ) * sa := by
            rw [negOnePow_add_val, negOnePow_neg_val]
          have hu_y : ∀ x : Fin t.size, u y x = (q.negOnePow : ℤ) • (
              -(if a0 = x then op (e (t.v a0)) • y else 0) +
                ∑ c, F c x (op (t.δ a0 c) • y)) := fun x ↦ by
            change -(if a0 = x then op (e (t.v a0)) • parity Y y else 0) +
                ∑ c, F c x (op (t.δ a0 c) • parity Y y) = _
            rw [parity_of_mem Y hy]
            simp only [smul_add, smul_neg, Finset.smul_sum, smul_comm (op _) (q.negOnePow : ℤ),
              map_zsmul, apply_ite (q.negOnePow.1 • ·), smul_zero]
          have hu_dy : u (Y.d y) b = -(q.negOnePow : ℤ) • (
              -(if a0 = b then op (e (t.v a0)) • Y.d y else 0) +
                ∑ c, F c b (op (t.δ a0 c) • Y.d y)) := by
            change -(if a0 = b then op (e (t.v a0)) • parity Y (Y.d y) else 0) +
                ∑ c, F c b (op (t.δ a0 c) • parity Y (Y.d y)) = _
            rw [parity_of_mem Y (Y.d_mem q y hy), Int.negOnePow_succ, Units.val_neg]
            rw [neg_smul, neg_smul, smul_add, neg_add, Finset.smul_sum, ← Finset.sum_neg_distrib]
            congr 1
            · split_ifs
              · rw [smul_neg, smul_neg, smul_comm (op _) (q.negOnePow : ℤ)]
              · simp
            · refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [smul_neg, map_neg, smul_comm (op _) (q.negOnePow : ℤ), map_zsmul]
          rw [hu_y b, hu_dy, hp_sign]
          have hpull : ∑ c, op (t.δ c b) • u y c = (q.negOnePow : ℤ) • ∑ c, op (t.δ c b) •
              (-(if a0 = c then op (e (t.v a0)) • y else 0) + ∑ j, F j c (op (t.δ a0 j) • y)) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [hu_y c, smul_comm (op (t.δ c b)) (q.negOnePow : ℤ)]
          rw [hpull, smul_smul, mul_right_comm (q.negOnePow : ℤ) sa (q.negOnePow : ℤ),
            negOnePow_sq, one_mul]
          simp only [map_zsmul, map_add, map_neg, map_sum, smul_add, smul_neg, smul_sub,
            Finset.sum_add_distrib, Finset.smul_sum,
            show ∀ (s : ℤ) (x : Y.M), -(s • x) = (-s) • x from fun _ _ ↦ (neg_smul _ _).symm]
          have hd_ite : Y.d (if a0 = b then op (e (t.v a0)) • y else 0) =
              if a0 = b then op (e (t.v a0)) • Y.d y else 0 := by
            split_ifs
            · exact d_smul_of_closed Y (e_deg _) (e_closed _) y
            · exact map_zero _
          have hd_F : ∀ c, Y.d (F c b (op (t.δ a0 c) • y)) =
              F c b (op (t.δ a0 c) • Y.d y) +
              (q.negOnePow : ℤ) • F c b (op (D.algebra.d (t.δ a0 c)) • y) -
              ((q.negOnePow : ℤ) * sa) • (
                (if c = b then op (t.δ a0 c) • y else 0) -
                ∑ j, F j b (op (t.δ c j) • op (t.δ a0 c) • y) -
                ∑ j, op (t.δ j b) • F c j (op (t.δ a0 c) • y)) := fun c ↦ by
            by_cases hc : a0.1 < c.1
            · have hzc := Y.smul_mem _ _ _ _ hy (t.δ_mem a0 c)
              rw [(hgt c hc).d_eq b _ _ hzc, Y.leibniz _ _ _ _ hy (t.δ_mem a0 c),
                map_add, map_zsmul]
              have hsc : ((q + (t.deg c - t.deg a0 + 1)).negOnePow : ℤ) =
                  -((q.negOnePow : ℤ) * sa * dSign D t c) := by
                rw [negOnePow_add_val, negOnePow_add_val, negOnePow_sub_val, Int.negOnePow_one,
                  Units.val_neg, Units.val_one]
                simp only [sa, dSign]; ring
              rw [hsc, neg_smul, ← sub_eq_add_neg, mul_smul]
              congr 2
              rw [smul_sub, smul_sub, smul_smul, smul_smul, negOnePow_sq, one_smul]
              congr 1
              · congr 1
                split_ifs with hcb
                · subst hcb
                  rw [smul_smul, negOnePow_sq, one_smul, ← op_mul, t.δ_right a0 c]
                · exact smul_zero _
              · rw [smul_smul, negOnePow_sq, one_smul]
            · simp [t.δ_tri a0 c (by omega)]
          have hite_sum : ∑ c, (-sa) • op (t.δ c b) • (if a0 = c then op (e (t.v a0)) • y else 0) =
              -(sa • op (t.δ a0 b) • y) := by
            rw [Finset.sum_eq_single a0]
            · rw [if_pos rfl, ← mul_smul, ← op_mul, t.δ_left a0 b, neg_smul]
            · intro c _ hc; rw [if_neg hc.symm, smul_zero, smul_zero]
            · simp
          rw [hd_ite, hite_sum]
          simp only [hd_F, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub,
            smul_neg, Finset.smul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            smul_smul, ← mul_assoc, negOnePow_sq, one_mul, one_smul, neg_smul]
          have hmc_term : ∑ c, F c b (op (D.algebra.d (t.δ a0 c)) • y) +
              ∑ c, ∑ j, sa • F j b (op (t.δ c j) • op (t.δ a0 c) • y) = 0 := by
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have h1 : ∑ c, sa • F j b (op (t.δ c j) • op (t.δ a0 c) • y) =
                sa • F j b (op (∑ c, t.δ a0 c * t.δ c j) • y) := by
              rw [← Finset.smul_sum, ← map_sum, Finset.op_sum, Finset.sum_smul]
              exact congrArg (sa • F j b ·)
                (Finset.sum_congr rfl fun c _ ↦ by rw [op_mul, mul_smul])
            rw [h1, show F j b (op (D.algebra.d (t.δ a0 j)) • y) =
                sa • F j b (op (sa • D.algebra.d (t.δ a0 j)) • y) from by
              change F j b (op (D.algebra.d (t.δ a0 j)) • y) =
                sa • F j b ((sa • op (D.algebra.d (t.δ a0 j))) • y)
              rw [smul_assoc, map_zsmul, smul_smul, hsa_sq, one_smul],
              ← smul_add, ← map_add, ← add_smul, ← MulOpposite.op_add, add_comm]
            change sa • F j b (op (∑ c, t.δ a0 c * t.δ c j +
              ((t.deg a0).negOnePow : ℤ) • liftDerivation R D.degree D.boundary (t.δ a0 j)) • y) = 0
            rw [t.mc a0 j, op_zero, zero_smul, map_zero, smul_zero]
          have hswap : ∑ c, ∑ j, sa • op (t.δ j b) • F c j (op (t.δ a0 c) • y) =
              ∑ c, ∑ j, sa • op (t.δ c b) • F j c (op (t.δ a0 j) • y) := Finset.sum_comm
          have hite_b2 : ∑ x : Fin t.size, sa • (if x = b then op (t.δ a0 x) • y else 0) =
              sa • op (t.δ a0 b) • y := by
            rw [Finset.sum_eq_single b]
            · simp
            · intro x _ hx; rw [if_neg hx, smul_zero]
            · simp
          rw [hite_b2, hswap]
          simp only [mul_smul, Finset.sum_neg_distrib]
          have heq : ∀ x0 x1 x2 x3 x4 x5 : Y.M,
              -x0 + (x1 + x2 - (x3 - x4 - x5)) - (-x3 + x5) + (- -x0 + -x1) = x2 + x4 :=
            fun _ _ _ _ _ _ ↦ by abel
          rw [heq, hmc_term]
      obtain ⟨H, hH_e, hH_mem, hH_eq⟩ := hp hWac hu_e hu_mem hu_cl
      let F' : Fin t.size → Fin t.size → Y.M →ₗ[R] Y.M := fun a b ↦
        if a = a0 then (LinearMap.proj b).comp H else F a b
      refine ⟨F', fun a ha ↦ ?_⟩
      by_cases haa : a = a0
      · subst haa
        have hF'_eq : ∀ c, a0.1 < c.1 → ∀ b, F' c b = F c b := fun c hc b ↦
          if_neg (fun h ↦ by subst h; omega)
        have hF'_a0 : ∀ b, F' a0 b = (LinearMap.proj b).comp H := fun b ↦ if_pos rfl
        have hH_mem_gr : ∀ q y, y ∈ Y.grading q →
            H y ∈ twistHomGr Y t (q + (-t.deg a0 - 1)) := fun q y hy ↦ hH_mem q y hy
        refine ⟨fun b y ↦ by simp [hF'_a0, hH_e],
          fun b y ↦ by
            simp only [hF'_a0, LinearMap.comp_apply, LinearMap.proj_apply]
            induction y using DirectSum.Decomposition.inductionOn Y.grading with
            | zero => simp
            | add x1 x2 h1 h2 => simp only [map_add, Pi.add_apply, smul_add, h1, h2]
            | @homogeneous q y => exact (hH_mem_gr q y.1 y.2 b).2,
          fun b q y hy ↦ by
            simp only [hF'_a0, LinearMap.comp_apply, LinearMap.proj_apply]
            exact Y.mem_grading_congr (by ring) (hH_mem_gr q y hy b).1,
          fun b q y hy ↦ ?_⟩
        simp only [hF'_a0, LinearMap.comp_apply, LinearMap.proj_apply]
        have hsumF : ∑ c, F' c b (op (t.δ a0 c) • y) = ∑ c, F c b (op (t.δ a0 c) • y) :=
          Finset.sum_congr rfl fun c _ ↦ by
            by_cases hc : a0.1 < c.1
            · rw [hF'_eq c hc b]
            · simp [t.δ_tri a0 c (by omega)]
        rw [hsumF]
        have heq0 := congrArg (fun z : W.M ↦ (-sa) • z b) (hH_eq y)
        change (-sa) • u y b = (-sa) • ((-sa) • twistHomD Y t (H y) b +
            ((-t.deg a0).negOnePow : ℤ) • H (Y.d y) b) at heq0
        rw [negOnePow_neg_val, smul_add, smul_smul, neg_mul_neg, hsa_sq, one_smul,
          smul_smul, neg_mul, hsa_sq, neg_one_zsmul,
          twistHomD_apply_of_mem Y t (hH_mem_gr q y hy) b] at heq0
        have hr_sign : ((q + (-t.deg a0 - 1)).negOnePow : ℤ) = -((q.negOnePow : ℤ) * sa) := by
          rw [negOnePow_add_val, negOnePow_sub_val, negOnePow_neg_val, Int.negOnePow_one,
            Units.val_neg, Units.val_one]
          simp only [sa]; ring
        rw [hr_sign] at heq0
        have huy : (-sa) • u y b = (q.negOnePow : ℤ) • (
            (if a0 = b then sa • (op (e (t.v a0)) • y) else 0) -
              sa • ∑ c, F c b (op (t.δ a0 c) • y)) := by
          change (-sa) • (-(if a0 = b then op (e (t.v a0)) • parity Y y else 0) +
              ∑ c, F c b (op (t.δ a0 c) • parity Y y)) = _
          rw [parity_of_mem Y hy]
          rw [neg_smul, smul_add, neg_add, smul_neg, neg_neg, smul_sub, Finset.smul_sum,
            Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · split_ifs
            · rw [smul_comm (op _) (q.negOnePow : ℤ), smul_comm sa (q.negOnePow : ℤ)]
            · simp
          · rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [smul_comm (op _) (q.negOnePow : ℤ), map_zsmul, smul_comm sa (q.negOnePow : ℤ)]
        rw [huy, neg_smul, sub_neg_eq_add] at heq0
        rw [smul_sub, mul_smul] at heq0
        rw [smul_sub, smul_sub]
        have heq1 : (q.negOnePow : ℤ) • (if a0 = b then sa • op (e (t.v a0)) • y else 0) -
            (q.negOnePow : ℤ) • sa • ∑ c, F c b (op (t.δ a0 c) • y) -
            (Y.d (H y b) + (q.negOnePow : ℤ) • sa • ∑ c, op (t.δ c b) • H y c + -H (Y.d y) b) = 0 :=
          sub_eq_zero.mpr heq0
        rw [← sub_eq_zero]
        change Y.d (H y b) - (H (Y.d y) b +
            ((q.negOnePow : ℤ) • (if a0 = b then sa • op (e (t.v a0)) • y else 0) -
              (q.negOnePow : ℤ) • sa • ∑ c, F c b (op (t.δ a0 c) • y) -
              (q.negOnePow : ℤ) • sa • ∑ c, op (t.δ c b) • H y c)) = 0
        rw [show ∀ x1 x2 x3 x4 x5 : Y.M,
            x1 - (x2 + (x3 - x4 - x5)) = -((x3 - x4) - (x1 + x5 + -x2)) from fun _ _ _ _ _ ↦ by abel,
          heq1, neg_zero]
      · have hagt : a0.1 < a.1 := by
          have : a.1 ≠ a0.1 := fun h ↦ haa (Fin.ext h)
          dsimp [a0] at this ⊢; omega
        have hFa := hgt a hagt
        have hF'_eq : ∀ c, a0.1 < c.1 → ∀ b, F' c b = F c b := fun c hc b ↦
          if_neg (fun h ↦ by subst h; omega)
        refine ⟨fun b y ↦ by rw [hF'_eq a hagt b]; exact hFa.tgt b y,
          fun b y ↦ by rw [hF'_eq a hagt b]; exact hFa.src b y,
          fun b q y hy ↦ by rw [hF'_eq a hagt b]; exact hFa.mem b q y hy,
          fun b q y hy ↦ ?_⟩
        rw [hF'_eq a hagt b]
        have hs1 : ∑ c, F' c b (op (t.δ a c) • y) = ∑ c, F c b (op (t.δ a c) • y) :=
          Finset.sum_congr rfl fun c _ ↦ by
            by_cases hc : a.1 < c.1
            · rw [hF'_eq c (hagt.trans hc) b]
            · simp [t.δ_tri a c (by omega)]
        have hs2 : ∑ c, op (t.δ c b) • F' a c y = ∑ c, op (t.δ c b) • F a c y :=
          Finset.sum_congr rfl fun c _ ↦ by rw [hF'_eq a hagt c]
        rw [hs1, hs2]
        exact hFa.d_eq b q y hy
    · obtain ⟨F, hF⟩ := ih
      exact ⟨F, fun a ha ↦ hF a (by omega)⟩

/-- Extend a `VertexProjective` module `Y` with acyclic `twistHomCx Y (T k)` strictly to a right
DG module over `drinAlg T`. -/
theorem exists_restrict_drin_iso {ι : Type} (T : ι → DrinfeldTest D)
    (Y : DifferentialGradedModule.{0, 0, 0} D.algebra) (hp : VertexProjective Y)
    (hac : ∀ k, (twistHomCx Y (T k)).Acyclic) :
    ∃ Z : DifferentialGradedModule.{0, 0, 0} (drinAlg T),
      Nonempty (restrictScalars (drinHom T) Z ≅ Y) := by
  choose F hF using fun k ↦ exists_isDrinTestAction Y (T k) hp (hac k)
  let ev : @QuiverEvaluation R _ n (drinQuiver T) (Module.End R Y.M)ᵐᵒᵖ _ _ :=
    @QuiverEvaluation.mk R _ n (drinQuiver T) (Module.End R Y.M)ᵐᵒᵖ _ _
      (fun v ↦ oldAct Y (e v))
      (CompleteOrthogonalIdempotents.map (f := (oldAct Y).toRingHom)
        (completeOrthogonalIdempotents_vertexIdempotent R (Fin n)))
      (fun {_ _} g ↦ match g with
        | Sum.inl α => oldAct Y (@ofArrow R (Fin n) _ Q _ _ α)
        | Sum.inr β => op (F β.k β.a β.b))
      (fun {u v} g ↦ by
        rcases g with α | ⟨k, a, b, rfl, rfl⟩
        · exact ((map_mul (oldAct Y) _ _).symm).trans
            (congrArg _ (@vertexIdempotent_mul_ofArrow_self R (Fin n) _ Q _ _ α))
        · exact unop_injective (LinearMap.ext fun y ↦ (hF k a).tgt b y))
      (fun {u v} g ↦ by
        rcases g with α | ⟨k, a, b, rfl, rfl⟩
        · exact ((map_mul (oldAct Y) _ _).symm).trans
            (congrArg _ (@ofArrow_mul_vertexIdempotent_self R (Fin n) _ Q _ _ α))
        · exact unop_injective (LinearMap.ext fun y ↦ (hF k a).src b y))
  let ρ : (drinAlg T).A →ₐ[R] (Module.End R Y.M)ᵐᵒᵖ :=
    @QuiverEvaluation.algHom R _ n (drinQuiver T) _ _ _ ev
  have hρ_incl : ∀ x : P, ρ (drinInclAlg T x) = oldAct Y x := fun x ↦ by
    have h : ρ.comp (drinInclAlg T) = oldAct Y := by
      refine algHom_ext_vertexIdempotent_ofArrow R (fun v ↦ ?_) (fun {i j} α ↦ ?_)
      · rw [AlgHom.comp_apply, drinInclAlg_vertexIdempotent]
        exact @QuiverEvaluation.algHom_idem R _ n (drinQuiver T) _ _ _ ev v
      · rw [AlgHom.comp_apply, drinInclAlg_ofArrow]
        exact @QuiverEvaluation.algHom_arrow R _ n (drinQuiver T) _ _ _ ev i j (Sum.inl α)
    exact DFunLike.congr_fun h x
  have hact_incl : ∀ (x : P) (y : Y.M), act ρ (drinInclAlg T x) y = op x • y := fun x y ↦ by
    change (ρ (drinInclAlg T x)).unop y = _; rw [hρ_incl x]; rfl
  have hact_gen : ∀ k a b (y : Y.M), act ρ (drinGen T k a b) y = F k a b y := fun k a b y ↦ by
    unfold drinGen act
    rw [@QuiverEvaluation.algHom_arrow R _ n (drinQuiver T) _ _ _ ev _ _ (drinArrow T k a b)]
    rfl
  have hact_vtx : ∀ v (y : Y.M),
      act ρ (@vertexIdempotent R (Fin n) _ (drinQuiver T) v) y = op (e v) • y := fun v y ↦ by
    rw [← drinInclAlg_vertexIdempotent T v, hact_incl]
  have hact_old : ∀ {i j : Fin n} (α : i ⟶ j) (y : Y.M),
      act ρ (@ofArrow R (Fin n) _ (drinQuiver T) i j (Sum.inl α)) y = op (ofArrow α : P) • y := fun α y ↦ by
    rw [← drinInclAlg_ofArrow T α, hact_incl]
  have hact : @IsArrowAction R _ n (drinQuiver T) _ Y (drinData T) ρ := by
    refine @IsArrowAction.mk R _ n (drinQuiver T) _ Y (drinData T) ρ ?_ ?_ ?_ ?_
    · intro v m y hy; rw [hact_vtx]; exact smul_mem_of_deg_zero Y (e_deg v) hy
    · intro v y; rw [hact_vtx, hact_vtx]; exact d_smul_of_closed Y (e_deg v) (e_closed v) y
    · intro i j g m y hy
      rcases g with α | ⟨k, a, b, rfl, rfl⟩
      · rw [hact_old]; exact Y.smul_mem m _ y _ hy (ofArrow_mem_gradeBy _ α)
      · change act ρ (drinGen T k a b) y ∈ _; rw [hact_gen]; exact (hF k a).mem b m y hy
    · intro i j g m y hy
      rcases g with α | ⟨k, a, b, rfl, rfl⟩
      · change _ = _ + (m.negOnePow : ℤ) • act ρ (drinInclAlg T (D.boundary α)) y
        rw [hact_old, hact_old, hact_incl]
        have := Y.leibniz m _ y (ofArrow α) hy (ofArrow_mem_gradeBy _ α)
        rwa [show D.algebra.d (ofArrow α) = D.boundary α from
          liftDerivation_ofArrow _ _ _ D.boundary_right α] at this
      · change Y.d (act ρ (drinGen T k a b) y) =
            act ρ (drinGen T k a b) (Y.d y) + (m.negOnePow : ℤ) • act ρ (drinGenBoundary T k a b) y
        have hite_act : act ρ (if a = b then dSign D (T k) a •
            @vertexIdempotent R (Fin n) _ (drinQuiver T) ((T k).v a) else 0) y =
            if a = b then dSign D (T k) a • (op (e ((T k).v a)) • y) else 0 := by
          split_ifs
          · rw [act_zsmul, hact_vtx]
          · exact act_zero ρ y
        have hs1 : ∑ c, act ρ (drinDelta T k a c * drinGen T k c b) y =
            ∑ c, F k c b (op ((T k).δ a c) • y) :=
          Finset.sum_congr rfl fun c _ ↦ by rw [act_mul, drinDelta, hact_incl, hact_gen]
        have hs2 : ∑ c, act ρ (drinGen T k a c * drinDelta T k c b) y =
            ∑ c, op ((T k).δ c b) • F k a c y :=
          Finset.sum_congr rfl fun c _ ↦ by rw [act_mul, drinDelta, hact_gen, hact_incl]
        rw [hact_gen, hact_gen, (hF k a).d_eq b m y hy, drinGenBoundary, act_sub, act_sub,
          hite_act, act_zsmul, act_zsmul, act_sum, act_sum, hs1, hs2]
  exact ⟨@extendModule R _ n (drinQuiver T) _ Y (drinData T) ρ hact,
    ⟨@restrictExtendIso R _ n (drinQuiver T) _ Y (drinData T) ρ hact (drinHom T) hact_incl⟩⟩

end HomComplex

/-! ## Section 3: `CompactLocalization (drinHom T)` over an ordered quiver presentation -/

section CompactLoc

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)] [∀ i j : Fin n, Finite (i ⟶ j)]

/-- **Drinfeld DG quotients are compact localizations.** -/
theorem drinHom_compactLocalization (D : OrderedQuiverDGData R (n := n)) {ι : Type}
    (T : ι → DrinfeldTest D.toQuiverDGData) : CompactLocalization (drinHom T) := by
  obtain ⟨wt, hwt⟩ := ordered_weights D
  have hepi : IsHomologicalEpi (drinHom T) := isHomologicalEpi_drinHom T wt hwt
  let K : ι → derivedCategory' D.toQuiverDGData.algebra :=
    fun k ↦ (toDerivedCategory' D.toQuiverDGData.algebra).obj (TwistCol.module (T k).toTwistCol)
  have hcell : ∀ k, D.finiteDirectedDGA.HasFiniteVertexCell (TwistCol.module (T k).toTwistCol) :=
    fun k ↦ drinTestMod_hasFiniteVertexCell D (T k)
  refine ⟨hepi, ι, K, fun k ↦ (hcell k).isCompactObject, fun Y ↦ ⟨fun hY ↦ ?_, ?_⟩⟩
  · obtain ⟨X, ⟨eX⟩⟩ := exists_toDerivedCategory_iso Y
    obtain ⟨P, f, hf, hP⟩ := exists_quasiIso_leftOrthogonal_acyclic D.toQuiverDGData.algebra X
    have : IsIso ((toDerivedCategory' D.toQuiverDGData.algebra).map f) :=
      (isIso_q_map_toHomotopyCategory_map_iff _ f).mpr hf
    let eP := asIso ((toDerivedCategory' D.toQuiverDGData.algebra).map f) ≪≫ eX
    have hPl : ∀ k, ShiftOrthogonal (K k) ((toDerivedCategory' D.toQuiverDGData.algebra).obj P) :=
      fun k ↦ (hY k).iso (Iso.refl _) eP.symm
    obtain ⟨top, htop⟩ := exists_pathWt_le D
    obtain ⟨Z, ⟨g⟩⟩ := exists_restrict_drin_iso T P
      (vertexProjective_of_bound P hP fun _ ↦ ⟨top, fun x _ ↦ htop x⟩)
      fun k ↦ twistHomCx_acyclic_of_local P (T k) fun m F ↦
        toHomotopyCategory_map_eq_zero_of_local (hcell k).leftOrthogonal_acyclic (hPl k) m F
    exact ⟨(toDerivedCategory' _).obj Z,
      ⟨derivedRestrictionObjIso _ Z ≪≫ (toDerivedCategory' _).mapIso g ≪≫ eP⟩⟩
  · rintro ⟨Z, ⟨eZ⟩⟩ k
    obtain ⟨X, ⟨eX⟩⟩ := exists_toDerivedCategory_iso Z
    refine ShiftOrthogonal.iso ?_ (Iso.refl _)
      ((derivedRestrictionObjIso _ X).symm ≪≫ (derivedRestriction _).mapIso eX ≪≫ eZ)
    intro m f
    exact local_of_toHomotopyCategory_map_eq_zero (hcell k).leftOrthogonal_acyclic
      (toHomotopyCategory_eq_zero_of_twistHomCx_acyclic _ (T k)
        (twistHomCx_restrict_acyclic T X k)) m f

end CompactLoc

/-! ## Section 4: Opposite symmetry `CompactLocalization (oppHom (drinHom T))` -/

section Opposite

variable {R : Type} [CommRing R] {n : ℕ}

/-- Sign factor for reversing a twisted complex differential. -/
def oppTwistSign (flip : Bool) (a b : ℤ) : ℤ :=
  -(((if flip then b else a).negOnePow : ℤ) * ((a * b).negOnePow : ℤ))
/-- Sign factor for reversing a Drinfeld contracting-homotopy generator. -/
def oppGenSign (flip : Bool) (a b : ℤ) : ℤ :=
  ((if flip then b else a).negOnePow : ℤ) * ((a * b).negOnePow : ℤ)

private lemma oppTwistSign_sq (flip : Bool) (a b : ℤ) :
    oppTwistSign flip a b * oppTwistSign flip a b = 1 := by
  unfold oppTwistSign
  calc _ = (((if flip then b else a).negOnePow : ℤ) * ((if flip then b else a).negOnePow : ℤ)) *
        (((a * b).negOnePow : ℤ) * ((a * b).negOnePow : ℤ)) := by ring
    _ = 1 := by rw [negOnePow_sq, negOnePow_sq, mul_one]

private lemma oppGenSign_sq (flip : Bool) (a b : ℤ) :
    oppGenSign flip a b * oppGenSign flip a b = 1 := by
  unfold oppGenSign
  calc _ = (((if flip then b else a).negOnePow : ℤ) * ((if flip then b else a).negOnePow : ℤ)) *
        (((a * b).negOnePow : ℤ) * ((a * b).negOnePow : ℤ)) := by ring
    _ = 1 := by rw [negOnePow_sq, negOnePow_sq, mul_one]

private lemma oppGenSign_diag (flip : Bool) (a : ℤ) : oppGenSign flip a a = 1 := by
  unfold oppGenSign; cases flip <;> simp [negOnePow_mul_sq, negOnePow_sq]

private lemma oppTwistSign_true_neg_swap (a b : ℤ) :
    oppTwistSign true (-a) (-b) = oppTwistSign false b a := by
  simp [oppTwistSign, negOnePow_neg_val, neg_mul_neg, mul_comm]

private lemma oppGenSign_true_neg_swap (a b : ℤ) :
    oppGenSign true (-a) (-b) = oppGenSign false b a := by
  simp [oppGenSign, negOnePow_neg_val, neg_mul_neg, mul_comm]

private lemma opp_sign_triple (flip : Bool) (l i j : ℤ) :
    oppTwistSign flip i j * oppTwistSign flip l i * (((j - i + 1) * (i - l + 1)).negOnePow : ℤ) =
      (j.negOnePow : ℤ) * (l.negOnePow : ℤ) * oppTwistSign flip l j := by
  have he : (j - i + 1) * (i - l + 1) =
      (j * i + i * l + l * j) + (j + i + l + 1) - 2 * (i * (i + 1) / 2 + l * j + l) := by
    have hi : 2 * (i * (i + 1) / 2) = i * (i + 1) :=
      Int.mul_ediv_cancel' (Int.even_mul_succ_self i).two_dvd
    linarith
  have hpow : (((j - i + 1) * (i - l + 1)).negOnePow : ℤ) =
      -((i * j).negOnePow : ℤ) * ((l * i).negOnePow : ℤ) * ((l * j).negOnePow : ℤ) *
        (j.negOnePow : ℤ) * (i.negOnePow : ℤ) * (l.negOnePow : ℤ) := by
    rw [he, negOnePow_sub_val, Int.negOnePow_two_mul, Units.val_one, mul_one,
      negOnePow_add_val, negOnePow_add_val, negOnePow_add_val, negOnePow_add_val,
      negOnePow_add_val, negOnePow_add_val, Int.negOnePow_one, Units.val_neg, Units.val_one,
      mul_comm j i, mul_comm i l]
    ring
  rw [hpow]
  have s1 := negOnePow_sq i
  have s2 := negOnePow_sq (i * j)
  have s3 := negOnePow_sq (l * i)
  have s4 := negOnePow_sq j
  cases flip
  · simp only [oppTwistSign, Bool.false_eq_true, ↓reduceIte]
    have h1 := calc -(i.negOnePow.1 * (i * j).negOnePow.1) * -(l.negOnePow.1 * (l * i).negOnePow.1) *
          (-(i * j).negOnePow.1 * (l * i).negOnePow.1 * (l * j).negOnePow.1 *
            j.negOnePow.1 * i.negOnePow.1 * l.negOnePow.1)
        = -(i.negOnePow.1 * i.negOnePow.1) * ((i * j).negOnePow.1 * (i * j).negOnePow.1) *
          ((l * i).negOnePow.1 * (l * i).negOnePow.1) *
          (j.negOnePow.1 * l.negOnePow.1 * (l.negOnePow.1 * (l * j).negOnePow.1)) := by ring
      _ = j.negOnePow.1 * l.negOnePow.1 * -(l.negOnePow.1 * (l * j).negOnePow.1) := by
          rw [s1, s2, s3]; ring
    exact h1
  · simp only [oppTwistSign, ↓reduceIte]
    have h2 := calc -(j.negOnePow.1 * (i * j).negOnePow.1) * -(i.negOnePow.1 * (l * i).negOnePow.1) *
          (-(i * j).negOnePow.1 * (l * i).negOnePow.1 * (l * j).negOnePow.1 *
            j.negOnePow.1 * i.negOnePow.1 * l.negOnePow.1)
        = -(i.negOnePow.1 * i.negOnePow.1) * ((i * j).negOnePow.1 * (i * j).negOnePow.1) *
          ((l * i).negOnePow.1 * (l * i).negOnePow.1) *
          (j.negOnePow.1 * l.negOnePow.1 * (j.negOnePow.1 * (l * j).negOnePow.1)) := by ring
      _ = j.negOnePow.1 * l.negOnePow.1 * -(j.negOnePow.1 * (l * j).negOnePow.1) := by
          rw [s1, s2, s3]; ring
    exact h2

private lemma antiHom_mul_graded {A B : DifferentialGradedAlgebra.{0, 0} R} (a : AntiHom A B)
    {p q : ℤ} {x y : A.A} (hx : x ∈ A.grading p) (hy : y ∈ A.grading q) :
    a.val (x * y) = ((p * q).negOnePow : ℤ) • (a.val y * a.val x) := by
  apply (rev B).injective
  rw [← a.apply, map_mul, a.apply, a.apply, rev_mul B (a.gr hy) (a.gr hx), mul_comm,
    Units.smul_def, map_zsmul]

private def canonicalAnti [Q : Quiver.{0} (Fin n)] (D : QuiverDGData R (n := n)) :
    AntiHom D.algebra (@QuiverDGData.algebra R _ n revQuiverFin (QuiverDGData.opp D)) :=
  AntiHom.ofRead (@oppHomInv R _ n Q D)

private def canonicalAntiInv [Q : Quiver.{0} (Fin n)] (D : QuiverDGData R (n := n)) :
    AntiHom (@QuiverDGData.algebra R _ n revQuiverFin (QuiverDGData.opp D)) D.algebra :=
  ⟨@oppHom R _ n Q D⟩

private lemma canonicalAnti_inv [Q : Quiver.{0} (Fin n)] (D : QuiverDGData R (n := n)) :
    (canonicalAnti D).Inverse (canonicalAntiInv D) := by
  have hf (x) : (canonicalAnti D).val x = (@oppEquiv R _ n Q D).symm (rev _ x) :=
    AntiHom.ofRead_val _ _
  have hg (y) : (canonicalAntiInv D).val y = (rev D.algebra).symm (@oppEquiv R _ n Q D y) := rfl
  constructor
  · intro x; rw [hg, hf]; rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  · intro y; rw [hf]; erw [hg]; rw [LinearEquiv.apply_symm_apply]; exact (@oppEquiv R _ n Q D).symm_apply_apply y

private lemma canonicalAnti_vtx [Q : Quiver.{0} (Fin n)] (D : QuiverDGData R (n := n)) (v : Fin n) :
    (canonicalAnti D).val (vertexIdempotent R v) = @vertexIdempotent R (Fin n) _ revQuiverFin v.rev := by
  have hv : (canonicalAntiInv D).val (@vertexIdempotent R (Fin n) _ revQuiverFin v.rev) =
      vertexIdempotent R v := by
    have h1 : @oppEquiv R _ n Q D (@vertexIdempotent R (Fin n) _ revQuiverFin v.rev) =
        rev D.algebra (vertexIdempotent R (rv (v.rev : RevFin n))) :=
      @oppEquiv_vertexIdempotent R _ n Q D v.rev
    change (rev D.algebra).symm (@oppEquiv R _ n Q D _) = _
    rw [h1, LinearEquiv.symm_apply_apply]
    simp [rv, Fin.rev_rev]
  rw [← hv, (canonicalAnti_inv D).2]

/-- Size accessor taking the quiver explicitly (avoids instance clashes across two quivers). -/
abbrev dtSz {Q : Quiver.{0} (Fin n)} {D : @QuiverDGData R _ n Q} (t : @DrinfeldTest R _ n Q D) : ℕ :=
  @DrinfeldTest.size R _ n Q D t
/-- Vertex accessor taking the quiver explicitly. -/
abbrev dtV {Q : Quiver.{0} (Fin n)} {D : @QuiverDGData R _ n Q} (t : @DrinfeldTest R _ n Q D) :
    Fin (dtSz t) → Fin n := @DrinfeldTest.v R _ n Q D t
/-- Degree accessor taking the quiver explicitly. -/
abbrev dtDeg {Q : Quiver.{0} (Fin n)} {D : @QuiverDGData R _ n Q} (t : @DrinfeldTest R _ n Q D) :
    Fin (dtSz t) → ℤ := @DrinfeldTest.deg R _ n Q D t
/-- Differential accessor taking the quiver explicitly. -/
abbrev dtDel {Q : Quiver.{0} (Fin n)} {D : @QuiverDGData R _ n Q} (t : @DrinfeldTest R _ n Q D) :
    Fin (dtSz t) → Fin (dtSz t) → (@QuiverDGData.algebra R _ n Q D).A := @DrinfeldTest.δ R _ n Q D t

/-- Reverse a `DrinfeldTest` across an `AntiHom` flipping vertices by `Fin.rev`. -/
def DrinfeldTest.reverse {Q Q' : Quiver.{0} (Fin n)}
    {D : @QuiverDGData R _ n Q} {E : @QuiverDGData R _ n Q'}
    (flip : Bool)
    (φ : AntiHom (@QuiverDGData.algebra R _ n Q D) (@QuiverDGData.algebra R _ n Q' E))
    (hvtx : ∀ v, φ.val (@vertexIdempotent R (Fin n) _ Q v) = @vertexIdempotent R (Fin n) _ Q' v.rev)
    (t : @DrinfeldTest R _ n Q D) : @DrinfeldTest R _ n Q' E :=
  @DrinfeldTest.mk R _ n Q' E
    (dtSz t)
    (fun a ↦ (dtV t a.rev).rev)
    (fun a ↦ -dtDeg t a.rev)
    (fun j i ↦ oppTwistSign flip (dtDeg t i.rev) (dtDeg t j.rev) • φ.val (dtDel t i.rev j.rev))
    (fun j i ↦ Submodule.smul_of_tower_mem _ _ (by
      have h := φ.gr (@DrinfeldTest.δ_mem R _ n Q D t i.rev j.rev)
      rwa [show dtDeg t j.rev - dtDeg t i.rev + 1 = -dtDeg t i.rev - -dtDeg t j.rev + 1 by ring] at h))
    (fun j i ↦ by
      rw [mul_smul_comm, ← hvtx, ← φ.mul_right (@he_mem R _ n Q D (dtV t j.rev)),
        @DrinfeldTest.δ_right R _ n Q D t])
    (fun j i ↦ by
      rw [smul_mul_assoc, ← hvtx, ← φ.mul_left (@he_mem R _ n Q D (dtV t i.rev)),
        @DrinfeldTest.δ_left R _ n Q D t])
    (fun j i h ↦ by
      dsimp only [dtDel]
      rw [@DrinfeldTest.δ_tri R _ n Q D t i.rev j.rev (by simp [Fin.val_rev]; omega), map_zero, smul_zero])
    (fun j l ↦ by
      let A := @QuiverDGData.algebra R _ n Q D
      let B := @QuiverDGData.algebra R _ n Q' E
      let c_ji (i : Fin (dtSz t)) : ℤ := oppTwistSign flip (dtDeg t i.rev) (dtDeg t j.rev)
      let c_li (i : Fin (dtSz t)) : ℤ := oppTwistSign flip (dtDeg t l.rev) (dtDeg t i.rev)
      let c_lj : ℤ := oppTwistSign flip (dtDeg t l.rev) (dtDeg t j.rev)
      change ∑ i : Fin (dtSz t), (c_ji i • φ.val (dtDel t i.rev j.rev)) *
          (c_li i • φ.val (dtDel t l.rev i.rev)) +
        ((-dtDeg t j.rev).negOnePow : ℤ) • B.d (c_lj • φ.val (dtDel t l.rev j.rev)) = 0
      have hd_eq : B.d (c_lj • φ.val (dtDel t l.rev j.rev)) = c_lj • φ.val (A.d (dtDel t l.rev j.rev)) := by
        rw [map_zsmul, φ.d]
      have hterm : ∀ i : Fin (dtSz t), (c_ji i • φ.val (dtDel t i.rev j.rev)) *
          (c_li i • φ.val (dtDel t l.rev i.rev)) =
          (((dtDeg t j.rev).negOnePow : ℤ) * ((dtDeg t l.rev).negOnePow : ℤ) * c_lj) •
            φ.val (dtDel t l.rev i.rev * dtDel t i.rev j.rev) := fun i ↦ by
        have hmul := antiHom_mul_graded φ (@DrinfeldTest.δ_mem R _ n Q D t l.rev i.rev)
          (@DrinfeldTest.δ_mem R _ n Q D t i.rev j.rev)
        dsimp only [dtDel]
        rw [smul_mul_smul_comm, hmul, smul_smul]
        congr 1
        have ht := opp_sign_triple flip (dtDeg t l.rev) (dtDeg t i.rev) (dtDeg t j.rev)
        have hsq := negOnePow_sq ((dtDeg t i.rev - dtDeg t l.rev + 1) * (dtDeg t j.rev - dtDeg t i.rev + 1))
        dsimp only [c_ji, c_li, c_lj]
        rw [mul_comm (dtDeg t i.rev - dtDeg t l.rev + 1)] at hsq ⊢
        calc oppTwistSign flip (dtDeg t i.rev) (dtDeg t j.rev) * oppTwistSign flip (dtDeg t l.rev) (dtDeg t i.rev)
            = oppTwistSign flip (dtDeg t i.rev) (dtDeg t j.rev) * oppTwistSign flip (dtDeg t l.rev) (dtDeg t i.rev) *
                (((dtDeg t j.rev - dtDeg t i.rev + 1) * (dtDeg t i.rev - dtDeg t l.rev + 1)).negOnePow.1 *
                 ((dtDeg t j.rev - dtDeg t i.rev + 1) * (dtDeg t i.rev - dtDeg t l.rev + 1)).negOnePow.1) := by
              rw [hsq, mul_one]
          _ = (oppTwistSign flip (dtDeg t i.rev) (dtDeg t j.rev) * oppTwistSign flip (dtDeg t l.rev) (dtDeg t i.rev) *
                ((dtDeg t j.rev - dtDeg t i.rev + 1) * (dtDeg t i.rev - dtDeg t l.rev + 1)).negOnePow.1) *
                ((dtDeg t j.rev - dtDeg t i.rev + 1) * (dtDeg t i.rev - dtDeg t l.rev + 1)).negOnePow.1 := by ring
          _ = _ := by rw [ht]
      rw [negOnePow_neg_val, hd_eq, smul_smul]
      simp_rw [hterm]
      have hbij : ∑ i : Fin (dtSz t), dtDel t l.rev i.rev * dtDel t i.rev j.rev =
          ∑ x : Fin (dtSz t), dtDel t l.rev x * dtDel t x j.rev :=
        Fintype.sum_bijective Fin.rev Fin.rev_bijective _ _ fun _ ↦ rfl
      rw [← Finset.smul_sum, ← map_sum, hbij,
        show ((dtDeg t j.rev).negOnePow : ℤ) * ((dtDeg t l.rev).negOnePow : ℤ) * c_lj =
          (((dtDeg t j.rev).negOnePow : ℤ) * c_lj) * ((dtDeg t l.rev).negOnePow : ℤ) by ring,
        mul_smul, ← map_zsmul, ← smul_add, ← map_add]
      have hmc' : ((dtDeg t l.rev).negOnePow : ℤ) • ∑ x, dtDel t l.rev x * dtDel t x j.rev +
          A.d (dtDel t l.rev j.rev) = 0 := by
        have := congrArg (((dtDeg t l.rev).negOnePow : ℤ) • ·) (@DrinfeldTest.mc R _ n Q D t l.rev j.rev)
        rwa [smul_add, smul_smul, negOnePow_sq, one_smul, smul_zero] at this
      rw [hmc', map_zero, smul_zero])

private def extendReverseAnti {Q Q' : Quiver.{0} (Fin n)}
    {D : @QuiverDGData R _ n Q} {E : @QuiverDGData R _ n Q'}
    (flip : Bool)
    (φ : AntiHom (@QuiverDGData.algebra R _ n Q D) (@QuiverDGData.algebra R _ n Q' E))
    (hvtx : ∀ v, φ.val (@vertexIdempotent R (Fin n) _ Q v) = @vertexIdempotent R (Fin n) _ Q' v.rev)
    {ι : Type} (T : ι → @DrinfeldTest R _ n Q D) (T' : ι → @DrinfeldTest R _ n Q' E)
    (hsz : ∀ k, dtSz (T' k) = dtSz (T k))
    (hv : ∀ k a, dtV (T' k) a = (dtV (T k) (a.rev.cast (hsz k))).rev)
    (hd : ∀ k a, dtDeg (T' k) a = -dtDeg (T k) (a.rev.cast (hsz k)))
    (hδ : ∀ k j i, dtDel (T' k) j i =
      oppTwistSign flip (dtDeg (T k) (i.rev.cast (hsz k))) (dtDeg (T k) (j.rev.cast (hsz k))) •
        φ.val (dtDel (T k) (i.rev.cast (hsz k)) (j.rev.cast (hsz k)))) :
    AntiHom (@drinAlg R _ n Q D ι T) (@drinAlg R _ n Q' E ι T') := by
  let incl' := @drinHom R _ n Q' E ι T'
  dsimp only [dtV] at hv
  dsimp only [dtDeg] at hd
  dsimp only [dtDel] at hδ
  let fBase : (@QuiverDGData.algebra R _ n Q D).Hom
      (DifferentialGraded.Bimodule.oppAlgebra (@drinAlg R _ n Q' E ι T')) :=
    (DifferentialGradedAlgebra.oppHom incl').comp φ.hom
  let castIdx : ∀ k, Fin (dtSz (T k)) → Fin (dtSz (T' k)) := fun k a ↦ (a.cast (hsz k).symm).rev
  have hcast_back : ∀ k a, (castIdx k a).rev.cast (hsz k) = a := fun k a ↦ by
    ext; simp [castIdx, Fin.val_rev]
  let sol : @DrinSolution R _ n Q D ι T
      (DifferentialGraded.Bimodule.oppAlgebra (@drinAlg R _ n Q' E ι T')) fBase :=
    @DrinSolution.mk R _ n Q D ι T
      (DifferentialGraded.Bimodule.oppAlgebra (@drinAlg R _ n Q' E ι T')) fBase
      (fun k a b ↦ oppGenSign flip (dtDeg (T k) a) (dtDeg (T k) b) •
        rev _ (@drinGen R _ n Q' E ι T' k (castIdx k b) (castIdx k a)))
      (fun k a b ↦ Submodule.smul_of_tower_mem _ _ ((rev_mem _ _ _).mpr (by
        have h := @drinGen_mem R _ n Q' E ι T' k (castIdx k b) (castIdx k a)
        rwa [hd, hd, hcast_back, hcast_back,
          show -dtDeg (T k) a - -dtDeg (T k) b - 1 = dtDeg (T k) b - dtDeg (T k) a - 1 by ring] at h)))
      (fun k a b ↦ by
        rw [mul_smul_comm]
        congr 1
        change rev _ (incl'.toAlgebraHom (φ.val (@vertexIdempotent R (Fin n) _ Q (dtV (T k) a)))) * _ = _
        rw [hvtx, show incl'.toAlgebraHom (@vertexIdempotent R (Fin n) _ Q' (dtV (T k) a).rev) =
            @vertexIdempotent R (Fin n) _ (@drinQuiver R _ n Q' E ι T') (dtV (T k) a).rev from
          @drinInclAlg_vertexIdempotent R _ n Q' E ι T' _,
          rev_mul_right _ (@he_mem R _ n (@drinQuiver R _ n Q' E ι T') (@drinData R _ n Q' E ι T') _)]
        congr 1
        have h := @drinGen_r R _ n Q' E ι T' k (castIdx k b) (castIdx k a)
        rwa [hv, hcast_back] at h)
      (fun k a b ↦ by
        rw [smul_mul_assoc]
        congr 1
        change _ * rev _ (incl'.toAlgebraHom (φ.val (@vertexIdempotent R (Fin n) _ Q (dtV (T k) b)))) = _
        rw [hvtx, show incl'.toAlgebraHom (@vertexIdempotent R (Fin n) _ Q' (dtV (T k) b).rev) =
            @vertexIdempotent R (Fin n) _ (@drinQuiver R _ n Q' E ι T') (dtV (T k) b).rev from
          @drinInclAlg_vertexIdempotent R _ n Q' E ι T' _,
          rev_mul_left _ (@he_mem R _ n (@drinQuiver R _ n Q' E ι T') (@drinData R _ n Q' E ι T') _)]
        congr 1
        have h := @drinGen_l R _ n Q' E ι T' k (castIdx k b) (castIdx k a)
        rwa [hv, hcast_back] at h)
      (fun k a b ↦ by
        let A' := @drinAlg R _ n Q' E ι T'
        let ga := @drinGen R _ n Q' E ι T' k (castIdx k b) (castIdx k a)
        have hga_d : (DifferentialGraded.Bimodule.oppAlgebra A').d (rev A' ga) = rev A' (A'.d ga) := (rev_d A' ga).symm
        rw [map_zsmul, hga_d, show A'.d ga = @drinGenBoundary R _ n Q' E ι T' k _ _ from
          @drin_d_gen R _ n Q' E ι T' k _ _, drinGenBoundary, map_sub, map_sub, map_zsmul,
          map_zsmul, map_sum, map_sum, smul_sub, smul_sub, smul_smul, smul_smul]
        have hmul_rev : ∀ {p q : ℤ} {u w : A'.A}, u ∈ A'.grading p → w ∈ A'.grading q →
            rev A' u * rev A' w = ((p * q).negOnePow : ℤ) • rev A' (w * u) := fun hu hw ↦ by
          rw [rev_mul A' hw hu, mul_comm, Units.smul_def]
        have hrev_inj_bij : Function.Bijective (castIdx k) := by
          refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨y.rev.cast (hsz k), ?_⟩⟩
          · have := congrArg (fun z ↦ (z.rev.cast (hsz k))) h; simpa [hcast_back] using this
          · ext; simp [castIdx, Fin.val_rev]
        have hsg_b : @dSign R _ n Q' E (T' k) (castIdx k b) = (dtDeg (T k) b).negOnePow := by
          simp [dSign, hd, hcast_back]
        have hsign_prod : ∀ x y z : ℤ,
            oppGenSign flip y z * oppTwistSign flip x y * (((z - y - 1) * (y - x + 1)).negOnePow : ℤ) =
              ((x.negOnePow : ℤ) * (z.negOnePow : ℤ)) * oppGenSign flip x z := fun x y z ↦ by
          have heq : (((z - y - 1) * (y - x + 1)).negOnePow : ℤ) =
              (((z - y + 1) * (y - x + 1)).negOnePow : ℤ) := by
            rw [show (z - y - 1) * (y - x + 1) = (z - y + 1) * (y - x + 1) - 2 * (y - x + 1) by ring,
              negOnePow_sub_val, Int.negOnePow_two_mul, Units.val_one, mul_one]
          rw [heq]
          have ht := opp_sign_triple flip x y z
          have hg1 : oppGenSign flip y z = -oppTwistSign flip y z := by
            unfold oppGenSign oppTwistSign; ring
          have hg2 : oppGenSign flip x z = -oppTwistSign flip x z := by
            unfold oppGenSign oppTwistSign; ring
          rw [hg1, hg2]; linarith
        have hite : oppGenSign flip (dtDeg (T k) a) (dtDeg (T k) b) • rev A' (if castIdx k b = castIdx k a then
            @dSign R _ n Q' E (T' k) (castIdx k b) •
              @vertexIdempotent R (Fin n) _ (@drinQuiver R _ n Q' E ι T') (dtV (T' k) (castIdx k b))
            else 0) = if a = b then @dSign R _ n Q D (T k) a •
              fBase.toAlgebraHom (@vertexIdempotent R (Fin n) _ Q (dtV (T k) a)) else 0 := by
          by_cases hab : a = b
          · subst hab
            rw [if_pos rfl, if_pos rfl, oppGenSign_diag, one_smul, map_zsmul, hsg_b]
            dsimp only [dtV]
            rw [hv, hcast_back]
            congr 1
            change rev A' (@vertexIdempotent R (Fin n) _ (@drinQuiver R _ n Q' E ι T') (dtV (T k) a).rev) =
              rev A' (incl'.toAlgebraHom (φ.val (@vertexIdempotent R (Fin n) _ Q (dtV (T k) a))))
            rw [hvtx]
            exact congrArg (rev A') (@drinInclAlg_vertexIdempotent R _ n Q' E ι T' _).symm
          · rw [if_neg (fun h ↦ hab (hrev_inj_bij.1 h).symm), if_neg hab, map_zero, smul_zero]
        have hs1 : ∑ c, fBase.toAlgebraHom (dtDel (T k) a c) *
              (oppGenSign flip (dtDeg (T k) c) (dtDeg (T k) b) •
                rev A' (@drinGen R _ n Q' E ι T' k (castIdx k b) (castIdx k c))) =
            (dtDeg (T k) a).negOnePow.1 • (oppGenSign flip (dtDeg (T k) a) (dtDeg (T k) b) *
              @dSign R _ n Q' E (T' k) (castIdx k b)) •
              ∑ c', rev A' (@drinGen R _ n Q' E ι T' k (castIdx k b) c' *
                @drinDelta R _ n Q' E ι T' k c' (castIdx k a)) := by
          rw [← Fintype.sum_bijective (castIdx k) hrev_inj_bij
              (fun c ↦ rev A' (@drinGen R _ n Q' E ι T' k (castIdx k b) (castIdx k c) *
                @drinDelta R _ n Q' E ι T' k (castIdx k c) (castIdx k a)))
              (fun c' ↦ rev A' (@drinGen R _ n Q' E ι T' k (castIdx k b) c' *
                @drinDelta R _ n Q' E ι T' k c' (castIdx k a)))
              (fun _ ↦ rfl),
            Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [mul_smul_comm]
          change oppGenSign flip (dtDeg (T k) c) (dtDeg (T k) b) •
              (rev A' (incl'.toAlgebraHom (φ.val (dtDel (T k) a c))) *
                rev A' (@drinGen R _ n Q' E ι T' k (castIdx k b) (castIdx k c))) = _
          have hdm : incl'.toAlgebraHom (φ.val (dtDel (T k) a c)) ∈
              A'.grading (dtDeg (T k) c - dtDeg (T k) a + 1) :=
            incl'.map_grading _ _ (φ.gr ((@DrinfeldTest.δ_mem R _ n Q D (T k)) a c))
          have hgm : @drinGen R _ n Q' E ι T' k (castIdx k b) (castIdx k c) ∈
              A'.grading (dtDeg (T k) b - dtDeg (T k) c - 1) := by
            have := @drinGen_mem R _ n Q' E ι T' k (castIdx k b) (castIdx k c)
            rwa [hd, hd, hcast_back, hcast_back,
              show -dtDeg (T k) c - -dtDeg (T k) b - 1 = dtDeg (T k) b - dtDeg (T k) c - 1 by ring] at this
          rw [hmul_rev hdm hgm, smul_smul, hsg_b, smul_smul, drinDelta, hδ, hcast_back, hcast_back,
            map_zsmul, mul_smul_comm, map_zsmul, smul_smul]
          congr 1
          have hp := hsign_prod (dtDeg (T k) a) (dtDeg (T k) c) (dtDeg (T k) b)
          have hsq := oppTwistSign_sq flip (dtDeg (T k) a) (dtDeg (T k) c)
          have hmc : (dtDeg (T k) c - dtDeg (T k) a + 1) * (dtDeg (T k) b - dtDeg (T k) c - 1) =
              (dtDeg (T k) b - dtDeg (T k) c - 1) * (dtDeg (T k) c - dtDeg (T k) a + 1) := mul_comm _ _
          rw [hmc]
          calc oppGenSign flip (dtDeg (T k) c) (dtDeg (T k) b) *
                ((dtDeg (T k) b - dtDeg (T k) c - 1) * (dtDeg (T k) c - dtDeg (T k) a + 1)).negOnePow.1
              = (oppGenSign flip (dtDeg (T k) c) (dtDeg (T k) b) *
                  oppTwistSign flip (dtDeg (T k) a) (dtDeg (T k) c) *
                  ((dtDeg (T k) b - dtDeg (T k) c - 1) * (dtDeg (T k) c - dtDeg (T k) a + 1)).negOnePow.1) *
                  oppTwistSign flip (dtDeg (T k) a) (dtDeg (T k) c) := by
                have := congrArg ((oppGenSign flip (dtDeg (T k) c) (dtDeg (T k) b) *
                  ((dtDeg (T k) b - dtDeg (T k) c - 1) * (dtDeg (T k) c - dtDeg (T k) a + 1)).negOnePow.1) * ·) hsq
                linarith
            _ = _ := by rw [hp]; ring
        have hs2 : ∑ c, (oppGenSign flip (dtDeg (T k) a) (dtDeg (T k) c) •
                rev A' (@drinGen R _ n Q' E ι T' k (castIdx k c) (castIdx k a))) *
              fBase.toAlgebraHom (dtDel (T k) c b) =
            (dtDeg (T k) a).negOnePow.1 • (oppGenSign flip (dtDeg (T k) a) (dtDeg (T k) b) *
              @dSign R _ n Q' E (T' k) (castIdx k b)) •
              ∑ c', rev A' (@drinDelta R _ n Q' E ι T' k (castIdx k b) c' *
                @drinGen R _ n Q' E ι T' k c' (castIdx k a)) := by
          rw [← Fintype.sum_bijective (castIdx k) hrev_inj_bij
              (fun c ↦ rev A' (@drinDelta R _ n Q' E ι T' k (castIdx k b) (castIdx k c) *
                @drinGen R _ n Q' E ι T' k (castIdx k c) (castIdx k a)))
              (fun c' ↦ rev A' (@drinDelta R _ n Q' E ι T' k (castIdx k b) c' *
                @drinGen R _ n Q' E ι T' k c' (castIdx k a)))
              (fun _ ↦ rfl),
            Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [smul_mul_assoc]
          change oppGenSign flip (dtDeg (T k) a) (dtDeg (T k) c) •
              (rev A' (@drinGen R _ n Q' E ι T' k (castIdx k c) (castIdx k a)) *
                rev A' (incl'.toAlgebraHom (φ.val (dtDel (T k) c b)))) = _
          have hdm : incl'.toAlgebraHom (φ.val (dtDel (T k) c b)) ∈
              A'.grading (dtDeg (T k) b - dtDeg (T k) c + 1) :=
            incl'.map_grading _ _ (φ.gr ((@DrinfeldTest.δ_mem R _ n Q D (T k)) c b))
          have hgm : @drinGen R _ n Q' E ι T' k (castIdx k c) (castIdx k a) ∈
              A'.grading (dtDeg (T k) c - dtDeg (T k) a - 1) := by
            have := @drinGen_mem R _ n Q' E ι T' k (castIdx k c) (castIdx k a)
            rwa [hd, hd, hcast_back, hcast_back,
              show -dtDeg (T k) a - -dtDeg (T k) c - 1 = dtDeg (T k) c - dtDeg (T k) a - 1 by ring] at this
          rw [hmul_rev hgm hdm, smul_smul, hsg_b, smul_smul, drinDelta, hδ, hcast_back, hcast_back,
            map_zsmul, smul_mul_assoc, map_zsmul, smul_smul]
          congr 1
          have ht := opp_sign_triple flip (dtDeg (T k) a) (dtDeg (T k) c) (dtDeg (T k) b)
          have heq : ((dtDeg (T k) c - dtDeg (T k) a - 1) * (dtDeg (T k) b - dtDeg (T k) c + 1)).negOnePow.1 =
              ((dtDeg (T k) b - dtDeg (T k) c + 1) * (dtDeg (T k) c - dtDeg (T k) a + 1)).negOnePow.1 := by
            rw [mul_comm, show (dtDeg (T k) b - dtDeg (T k) c + 1) * (dtDeg (T k) c - dtDeg (T k) a - 1) =
              (dtDeg (T k) b - dtDeg (T k) c + 1) * (dtDeg (T k) c - dtDeg (T k) a + 1) -
                2 * (dtDeg (T k) b - dtDeg (T k) c + 1) by ring,
              negOnePow_sub_val, Int.negOnePow_two_mul, Units.val_one, mul_one]
          have hg1 : oppGenSign flip (dtDeg (T k) a) (dtDeg (T k) c) = -oppTwistSign flip (dtDeg (T k) a) (dtDeg (T k) c) := by
            unfold oppGenSign oppTwistSign; ring
          have hg2 : oppGenSign flip (dtDeg (T k) a) (dtDeg (T k) b) = -oppTwistSign flip (dtDeg (T k) a) (dtDeg (T k) b) := by
            unfold oppGenSign oppTwistSign; ring
          have hsq := oppTwistSign_sq flip (dtDeg (T k) c) (dtDeg (T k) b)
          rw [heq, hg1, hg2]
          calc -oppTwistSign flip (dtDeg (T k) a) (dtDeg (T k) c) *
                ((dtDeg (T k) b - dtDeg (T k) c + 1) * (dtDeg (T k) c - dtDeg (T k) a + 1)).negOnePow.1
              = -(oppTwistSign flip (dtDeg (T k) c) (dtDeg (T k) b) *
                  oppTwistSign flip (dtDeg (T k) a) (dtDeg (T k) c) *
                  ((dtDeg (T k) b - dtDeg (T k) c + 1) * (dtDeg (T k) c - dtDeg (T k) a + 1)).negOnePow.1) *
                  oppTwistSign flip (dtDeg (T k) c) (dtDeg (T k) b) := by
                have := congrArg ((oppTwistSign flip (dtDeg (T k) a) (dtDeg (T k) c) *
                  ((dtDeg (T k) b - dtDeg (T k) c + 1) * (dtDeg (T k) c - dtDeg (T k) a + 1)).negOnePow.1) * ·) hsq
                linarith
            _ = _ := by rw [ht]; ring
        rw [hite, hs1, hs2]
        dsimp only [dSign, dtDeg, dtV]
        rw [smul_smul, negOnePow_sq, one_smul, smul_smul, negOnePow_sq, one_smul]
        abel)
  exact ⟨@DrinSolution.dgHom R _ n Q D ι T
    (DifferentialGraded.Bimodule.oppAlgebra (@drinAlg R _ n Q' E ι T')) fBase sol⟩

/-- **The opposite of a Drinfeld DG quotient is also a compact localization.** -/
theorem drinHom_compactLocalization_opp [Q : Quiver.{0} (Fin n)] [∀ i j : Fin n, Finite (i ⟶ j)]
    (D : OrderedQuiverDGData R (n := n)) {ι : Type} (T : ι → DrinfeldTest D.toQuiverDGData) :
    CompactLocalization (DifferentialGradedAlgebra.oppHom (drinHom T)) := by
  letI : ∀ i j : Fin n, Finite (@Quiver.Hom (Fin n) revQuiverFin i j) :=
    fun i j ↦ inferInstanceAs (Finite (j.rev ⟶ i.rev))
  let D' := OrderedQuiverDGData.opp D
  let D'0 : @QuiverDGData R _ n revQuiverFin := @QuiverDGData.opp R _ n Q D.toQuiverDGData
  let a := canonicalAnti D.toQuiverDGData
  let b := canonicalAntiInv D.toQuiverDGData
  let hab := canonicalAnti_inv D.toQuiverDGData
  have ha_vtx := canonicalAnti_vtx D.toQuiverDGData
  have hb_vtx : ∀ v, b.val (@vertexIdempotent R (Fin n) _ revQuiverFin v) =
      vertexIdempotent R v.rev := fun v ↦ by
    have := ha_vtx v.rev; rw [Fin.rev_rev] at this; rw [← this, hab.1]
  let T' : ι → @DrinfeldTest R _ n revQuiverFin D'0 :=
    fun k ↦ @DrinfeldTest.reverse R _ n Q revQuiverFin D.toQuiverDGData D'0
      false a ha_vtx (T k)
  let c : AntiHom (drinAlg T) (@drinAlg R _ n revQuiverFin D'0 ι T') :=
    @extendReverseAnti R _ n Q revQuiverFin D.toQuiverDGData D'0 false a ha_vtx ι T T'
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  let d : AntiHom (@drinAlg R _ n revQuiverFin D'0 ι T') (drinAlg T) :=
    @extendReverseAnti R _ n revQuiverFin Q D'0 D.toQuiverDGData true b hb_vtx ι T' T
      (fun _ ↦ rfl)
      (fun k x ↦ by dsimp only [T', DrinfeldTest.reverse, dtV]; simp [Fin.rev_rev])
      (fun k x ↦ by dsimp only [T', DrinfeldTest.reverse, dtDeg]; simp [Fin.rev_rev])
      (fun k j i ↦ by
        dsimp only [T', DrinfeldTest.reverse, dtDeg, dtDel, dtSz, Fin.cast_refl, id_eq]
        have hj : Fin.rev (Fin.rev j) = j := Fin.rev_rev j
        have hi : Fin.rev (Fin.rev i) = i := Fin.rev_rev i
        change (T k).δ j i =
          oppTwistSign true (-(T k).deg (Fin.rev (Fin.rev i))) (-(T k).deg (Fin.rev (Fin.rev j))) •
            b.val (oppTwistSign false ((T k).deg (Fin.rev (Fin.rev j))) ((T k).deg (Fin.rev (Fin.rev i))) •
              a.val ((T k).δ (Fin.rev (Fin.rev j)) (Fin.rev (Fin.rev i))))
        rw [hi, hj, map_zsmul, hab.1, smul_smul, oppTwistSign_true_neg_swap, oppTwistSign_sq,
          one_smul])
  have hc_incl : ∀ x, c.val (drinInclAlg T x) = @drinInclAlg R _ n revQuiverFin D'0 ι T' (a.val x) := by
    intro x
    apply (rev _).injective
    rw [← c.apply]
    exact (DrinSolution.incl _ x).trans (by
      change rev _ ((@drinHom R _ n revQuiverFin D'0 ι T').toAlgebraHom
        ((rev _).symm (a.hom.toAlgebraHom x))) = _
      rw [a.apply, LinearEquiv.symm_apply_apply]; rfl)
  have hd_incl : ∀ y, d.val (@drinInclAlg R _ n revQuiverFin D'0 ι T' y) = drinInclAlg T (b.val y) := by
    intro y
    apply (rev _).injective
    rw [← d.apply]
    exact (@DrinSolution.incl R _ n revQuiverFin D'0 ι T' _ _ _ y).trans (by
      change rev _ ((drinHom T).toAlgebraHom ((rev _).symm (b.hom.toAlgebraHom y))) = _
      rw [b.apply, LinearEquiv.symm_apply_apply]; rfl)
  have hc_gen : ∀ k i j, c.val (drinGen T k i j) = oppGenSign false ((T k).deg i) ((T k).deg j) •
      @drinGen R _ n revQuiverFin D'0 ι T' k j.rev i.rev := fun k i j ↦ by
    apply (rev _).injective
    rw [← c.apply, map_zsmul]
    exact DrinSolution.gen _ k i j
  have hd_gen : ∀ k i j, d.val (@drinGen R _ n revQuiverFin D'0 ι T' k i j) =
      oppGenSign true (dtDeg (T' k) i) (dtDeg (T' k) j) • drinGen T k j.rev i.rev := fun k i j ↦ by
    apply (rev _).injective
    rw [← d.apply, map_zsmul]
    exact @DrinSolution.gen R _ n revQuiverFin D'0 ι T' _ _ _ k i j
  have hcd : c.Inverse d := by
    constructor
    · intro x
      have hhom : (d.read.comp c.hom).toAlgebraHom = (drinAlg T).idHom.toAlgebraHom := by
        refine drinAlg_ext (fun u ↦ ?_) (fun k i j ↦ ?_)
        · change d.read.toAlgebraHom (c.hom.toAlgebraHom (drinInclAlg T u)) = drinInclAlg T u
          rw [c.apply, AntiHom.read_rev, hc_incl, hd_incl, hab.1]
        · change d.read.toAlgebraHom (c.hom.toAlgebraHom (drinGen T k i j)) = drinGen T k i j
          rw [c.apply, AntiHom.read_rev, hc_gen, map_zsmul]
          exact (congrArg _ (hd_gen k j.rev i.rev)).trans (by
            rw [smul_smul]
            have hi : Fin.rev (Fin.rev i) = i := Fin.rev_rev i
            have hj : Fin.rev (Fin.rev j) = j := Fin.rev_rev j
            change (oppGenSign false ((T k).deg i) ((T k).deg j) *
                oppGenSign true (-(T k).deg (Fin.rev (Fin.rev j))) (-(T k).deg (Fin.rev (Fin.rev i)))) •
                drinGen T k (Fin.rev (Fin.rev i)) (Fin.rev (Fin.rev j)) = drinGen T k i j
            rw [hi, hj, oppGenSign_true_neg_swap, oppGenSign_sq, one_smul])
      have hx := DFunLike.congr_fun hhom x
      change d.read.toAlgebraHom (c.hom.toAlgebraHom x) = x at hx
      rwa [c.apply, AntiHom.read_rev] at hx
    · intro y
      have hhom : (c.read.comp d.hom).toAlgebraHom =
          (@drinAlg R _ n revQuiverFin D'0 ι T').idHom.toAlgebraHom := by
        refine @drinAlg_ext R _ n revQuiverFin D'0 ι T' _ _ _ _ _ (fun u ↦ ?_) (fun k i j ↦ ?_)
        · change c.read.toAlgebraHom (d.hom.toAlgebraHom _) = @drinInclAlg R _ n revQuiverFin D'0 ι T' u
          rw [d.apply, AntiHom.read_rev, hd_incl, hc_incl, hab.2]
        · change c.read.toAlgebraHom (d.hom.toAlgebraHom _) =
              @drinGen R _ n revQuiverFin D'0 ι T' k i j
          rw [d.apply, AntiHom.read_rev, hd_gen, map_zsmul]
          exact (congrArg _ (hc_gen k j.rev i.rev)).trans (by
            rw [smul_smul]
            have hi : Fin.rev (Fin.rev i) = i := Fin.rev_rev i
            have hj : Fin.rev (Fin.rev j) = j := Fin.rev_rev j
            dsimp only [T', DrinfeldTest.reverse, dtDeg]
            change (oppGenSign true (-(T k).deg i.rev) (-(T k).deg j.rev) *
                oppGenSign false ((T k).deg j.rev) ((T k).deg i.rev)) •
                @drinGen R _ n revQuiverFin D'0 ι T' k (Fin.rev (Fin.rev i)) (Fin.rev (Fin.rev j)) =
              @drinGen R _ n revQuiverFin D'0 ι T' k i j
            rw [hi, hj, oppGenSign_true_neg_swap, oppGenSign_sq, one_smul])
      have hy := DFunLike.congr_fun hhom y
      change c.read.toAlgebraHom (d.hom.toAlgebraHom y) = y at hy
      rwa [d.apply, AntiHom.read_rev] at hy
  exact hab.localization hcd (drinHom T)
    (@drinHom R _ n revQuiverFin D'0 ι T')
    (fun x ↦ (hc_incl x).symm)
    (@drinHom_compactLocalization R _ n revQuiverFin _ D' ι T')

end Opposite

end IntegralARC.Kernel
