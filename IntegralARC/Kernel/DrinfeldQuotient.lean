/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.TwistCol
public import IntegralARC.Kernel.MatrixBlocks
public import IntegralARC.Kernel.WeightedProjective
public import IntegralARC.Kernel.HomologicalEpiRestriction

/-! # Drinfeld DG quotient on a quiver DG presentation

Given a quiver DG presentation `D : QuiverDGData R (n := n)` and a finite family of strictly upper
triangular twisted complexes `(v_k, deg_k, δ_k)` (`DrinfeldTest D`), we form the Drinfeld DG
quotient `D⁺ = D⟨h_{k, a, b}⟩` by adjoining free arrows `h_{k, a, b} : v_k b ⟶ v_k a` of degree
`deg_k b - deg_k a - 1` with boundary

    d(h_{k, a, b}) = (if a = b then s(a) • e_{v_k a} else 0)
                     - s(a) • ∑ c, δ_k a c * h_{k, c, b}
                     - s(a) • ∑ c, h_{k, a, c} * δ_k c b,

where `s(a) = (deg_k a).negOnePow`. This matches the Maurer–Cartan convention of `TwistCol.Data`
(`∑ c, δ j c * δ c l + (-1)^{deg j} d(δ j l) = 0`) and generalizes `MatrixBlocks` (which is the
2-element case `|J| = 2`, `deg = (0, -1)`).
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift
open scoped BigOperators

section Defs

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)] (D : QuiverDGData R (n := n))

/-- A finite strictly upper triangular twisted complex over a quiver DG presentation `D`. -/
structure DrinfeldTest (D : QuiverDGData R (n := n)) where
  size : ℕ
  v : Fin size → Fin n
  deg : Fin size → ℤ
  δ : Fin size → Fin size → pathAlgebra R (Fin n)
  δ_mem : ∀ j i, δ j i ∈ gradeBy R D.degree (deg i - deg j + 1)
  δ_left : ∀ j i, vertexIdempotent R (v j) * δ j i = δ j i
  δ_right : ∀ j i, δ j i * vertexIdempotent R (v i) = δ j i
  δ_tri : ∀ j i, i.1 ≤ j.1 → δ j i = 0
  mc : ∀ j l, ∑ i, δ j i * δ i l +
    ((deg j).negOnePow : ℤ) • liftDerivation R D.degree D.boundary (δ j l) = 0

/-- Convert a `DrinfeldTest` to a `TwistCol.Data` over `D.algebra`. -/
def DrinfeldTest.toTwistCol (T : DrinfeldTest D) : TwistCol.Data D.algebra (Fin T.size) where
  deg := T.deg
  f a := vertexIdempotent R (T.v a)
  f_mem _ := vertexIdempotent_mem_gradeBy_zero D.degree _
  f_idem _ := vertexIdempotent_mul_self _
  f_d _ := liftDerivation_vertexIdempotent R D.degree D.boundary _
  δ := T.δ
  δ_mem := T.δ_mem
  δ_left := T.δ_left
  δ_right := T.δ_right
  mc := T.mc

/-- Sign `(-1)^(deg a) : ℤ` for a generator of a `DrinfeldTest`. -/
abbrev dSign (T : DrinfeldTest D) (a : Fin T.size) : ℤ := ((T.deg a).negOnePow : ℤ)

theorem dSign_sq (m : ℤ) : (m.negOnePow : ℤ) * (m.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

private lemma negOnePow_sub_add_one (a b : ℤ) :
    ((b - a + 1).negOnePow : ℤ) = -((a.negOnePow : ℤ) * (b.negOnePow : ℤ)) := by
  rw [Int.negOnePow_add, Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_mul,
    Units.val_neg, Units.val_one]
  ring

private lemma negOnePow_sub_sub_one (a b : ℤ) :
    ((b - a - 1).negOnePow : ℤ) = -((a.negOnePow : ℤ) * (b.negOnePow : ℤ)) := by
  rw [Int.negOnePow_sub, Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_mul,
    Units.val_neg, Units.val_one]
  ring

variable {D} {ι : Type} (T : ι → DrinfeldTest D)

/-- A Drinfeld contracting-homotopy arrow `h_{k, a, b} : v_k b ⟶ v_k a`. -/
structure DrinArrow (T : ι → DrinfeldTest D) (i j : Fin n) where
  k : ι
  a : Fin (T k).size
  b : Fin (T k).size
  hs : (T k).v b = i
  ht : (T k).v a = j

/-- The quiver obtained from `Q` by adjoining Drinfeld arrows for `T`. -/
@[instance_reducible] def drinQuiver : Quiver.{0} (Fin n) where
  Hom i j := Q.Hom i j ⊕ DrinArrow T i j

local notation "Q⁺" => drinQuiver T
local notation "P" => pathAlgebra R (Fin n)
local notation "P⁺" => @pathAlgebra R (Fin n) _ (drinQuiver T)
local notation "e⁺" => @vertexIdempotent R (Fin n) _ (drinQuiver T)

/-- Inclusion prefunctor `Q ↪ Q⁺`. -/
def drinIncl : @Prefunctor (Fin n) Q (Fin n) Q⁺ :=
  @Prefunctor.mk (Fin n) Q (Fin n) Q⁺ id fun {_ _} α ↦ Sum.inl α

theorem drinIncl_bijective :
    Function.Bijective (@Prefunctor.obj (Fin n) Q (Fin n) Q⁺ (drinIncl T)) :=
  Function.bijective_id

/-- Inclusion of path algebras `P →ₐ[R] P⁺`. -/
def drinInclAlg : P →ₐ[R] P⁺ :=
  @mapAlgHom (Fin n) (Fin n) Q Q⁺ R _ _ _ (drinIncl T) (drinIncl_bijective T)

theorem drinInclAlg_vertexIdempotent (u : Fin n) :
    drinInclAlg T (vertexIdempotent R u) = e⁺ u :=
  @mapAlgHom_vertexIdempotent (Fin n) (Fin n) Q Q⁺ R _ _ _ (drinIncl T) (drinIncl_bijective T) u

theorem drinInclAlg_ofArrow {i j : Fin n} (α : i ⟶ j) :
    drinInclAlg T (ofArrow α) = @ofArrow R (Fin n) _ Q⁺ i j (Sum.inl α) :=
  @mapAlgHom_ofArrow (Fin n) (Fin n) Q Q⁺ R _ _ _ (drinIncl T) (drinIncl_bijective T) i j α

/-- The Drinfeld arrow `h_{k, a, b}` in `Q⁺`. -/
def drinArrow (k : ι) (a b : Fin (T k).size) :
    @Quiver.Hom (Fin n) Q⁺ ((T k).v b) ((T k).v a) :=
  Sum.inr ⟨k, a, b, rfl, rfl⟩

/-- The Drinfeld generator `h_{k, a, b}` in `P⁺`. -/
abbrev drinGen (k : ι) (a b : Fin (T k).size) : P⁺ :=
  @ofArrow R (Fin n) _ Q⁺ _ _ (drinArrow T k a b)

/-- The embedded twisted-complex entry `δ_k a b` in `P⁺`. -/
abbrev drinDelta (k : ι) (a b : Fin (T k).size) : P⁺ :=
  drinInclAlg T ((T k).δ a b)

/-- Degree of an arrow of `Q⁺`. -/
def drinDegree : ∀ {i j : Fin n}, @Quiver.Hom (Fin n) Q⁺ i j → ℤ
  | _, _, Sum.inl α => D.degree α
  | _, _, Sum.inr β => (T β.k).deg β.b - (T β.k).deg β.a - 1

/-- Boundary of a Drinfeld generator `h_{k, a, b}`. -/
def drinGenBoundary (k : ι) (a b : Fin (T k).size) : P⁺ :=
  (if a = b then dSign D (T k) a • e⁺ ((T k).v a) else 0)
  - dSign D (T k) a • ∑ c, drinDelta T k a c * drinGen T k c b
  - dSign D (T k) a • ∑ c, drinGen T k a c * drinDelta T k c b

/-- Boundary of an arrow of `Q⁺`. -/
def drinBoundary : ∀ {i j : Fin n}, @Quiver.Hom (Fin n) Q⁺ i j → P⁺
  | _, _, Sum.inl α => drinInclAlg T (D.boundary α)
  | _, _, Sum.inr β => drinGenBoundary T β.k β.a β.b

theorem drinGen_l (k : ι) (a b : Fin (T k).size) :
    e⁺ ((T k).v a) * drinGen T k a b = drinGen T k a b :=
  @vertexIdempotent_mul_ofArrow_self R (Fin n) _ Q⁺ _ _ _

theorem drinGen_r (k : ι) (a b : Fin (T k).size) :
    drinGen T k a b * e⁺ ((T k).v b) = drinGen T k a b :=
  @ofArrow_mul_vertexIdempotent_self R (Fin n) _ Q⁺ _ _ _

theorem drinDelta_l (k : ι) (a b : Fin (T k).size) :
    e⁺ ((T k).v a) * drinDelta T k a b = drinDelta T k a b := by
  rw [drinDelta, ← drinInclAlg_vertexIdempotent, ← map_mul, (T k).δ_left]

theorem drinDelta_r (k : ι) (a b : Fin (T k).size) :
    drinDelta T k a b * e⁺ ((T k).v b) = drinDelta T k a b := by
  rw [drinDelta, ← drinInclAlg_vertexIdempotent, ← map_mul, (T k).δ_right]

theorem drinBoundary_left {i j : Fin n} (α : @Quiver.Hom (Fin n) Q⁺ i j) :
    e⁺ j * drinBoundary T α = drinBoundary T α := by
  rcases α with α | ⟨k, a, b, rfl, rfl⟩
  · change e⁺ j * drinInclAlg T (D.boundary α) = drinInclAlg T (D.boundary α)
    rw [← drinInclAlg_vertexIdempotent, ← map_mul, D.boundary_left]
  · simp only [drinBoundary, drinGenBoundary, mul_sub, mul_smul_comm, Finset.mul_sum, ← mul_assoc]
    congr 1
    · congr 1
      · split_ifs
        · rw [mul_smul_comm, @vertexIdempotent_mul_self R (Fin n) _ Q⁺]
        · rw [mul_zero]
      · refine congrArg _ (Finset.sum_congr rfl fun c _ ↦ ?_)
        rw [drinDelta_l]
    · refine congrArg _ (Finset.sum_congr rfl fun c _ ↦ ?_)
      rw [drinGen_l]

theorem drinBoundary_right {i j : Fin n} (α : @Quiver.Hom (Fin n) Q⁺ i j) :
    drinBoundary T α * e⁺ i = drinBoundary T α := by
  rcases α with α | ⟨k, a, b, rfl, rfl⟩
  · change drinInclAlg T (D.boundary α) * e⁺ i = drinInclAlg T (D.boundary α)
    rw [← drinInclAlg_vertexIdempotent, ← map_mul, D.boundary_right]
  · simp only [drinBoundary, drinGenBoundary, sub_mul, smul_mul_assoc, Finset.sum_mul, mul_assoc]
    have hite : (if a = b then dSign D (T k) a • e⁺ ((T k).v a) else 0) * e⁺ ((T k).v b) =
        if a = b then dSign D (T k) a • e⁺ ((T k).v a) else 0 := by
      split_ifs with h
      · rw [h, smul_mul_assoc, @vertexIdempotent_mul_self R (Fin n) _ Q⁺]
      · rw [zero_mul]
    rw [hite]
    have hs1 : ∑ c, drinDelta T k a c * (drinGen T k c b * e⁺ ((T k).v b)) =
        ∑ c, drinDelta T k a c * drinGen T k c b :=
      Finset.sum_congr rfl fun c _ ↦ by rw [drinGen_r]
    have hs2 : ∑ c, drinGen T k a c * (drinDelta T k c b * e⁺ ((T k).v b)) =
        ∑ c, drinGen T k a c * drinDelta T k c b :=
      Finset.sum_congr rfl fun c _ ↦ by rw [drinDelta_r]
    rw [hs1, hs2]

local notation "G⁺" => @gradeBy R _ (Fin n) (drinQuiver T) ℤ _ (drinDegree T)
local notation "d⁺" => @liftDerivation R _ (Fin n) (drinQuiver T) (drinDegree T) (drinBoundary T)

theorem drinDelta_mem (k : ι) (a b : Fin (T k).size) :
    drinDelta T k a b ∈ G⁺ ((T k).deg b - (T k).deg a + 1) :=
  map_mem_gradeBy R Q Q⁺ D.degree (drinDegree T) (fun α ↦ Sum.inl α) (fun _ ↦ rfl)
    (drinInclAlg T) (drinInclAlg_vertexIdempotent T) (drinInclAlg_ofArrow T) ((T k).δ_mem a b)

theorem drinGen_mem (k : ι) (a b : Fin (T k).size) :
    drinGen T k a b ∈ G⁺ ((T k).deg b - (T k).deg a - 1) :=
  @ofArrow_mem_gradeBy R _ (Fin n) Q⁺ ℤ _ (drinDegree T) _ _ (drinArrow T k a b)

theorem drinMul_mem {x y : P⁺} {a b c : ℤ} (hx : x ∈ G⁺ a) (hy : y ∈ G⁺ b) (h : a + b = c) :
    x * y ∈ G⁺ c := by
  subst h
  apply @gradeBy_mul_gradeBy_le R (Fin n) _ Q⁺ ℤ _ (drinDegree T) _ a b
  exact Submodule.mul_mem_mul hx hy

theorem drinBoundary_degree {i j : Fin n} (α : @Quiver.Hom (Fin n) Q⁺ i j) :
    drinBoundary T α ∈ G⁺ (drinDegree T α + 1) := by
  rcases α with α | ⟨k, a, b, rfl, rfl⟩
  · exact map_mem_gradeBy R Q Q⁺ D.degree (drinDegree T) (fun α ↦ Sum.inl α) (fun _ ↦ rfl)
      (drinInclAlg T) (drinInclAlg_vertexIdempotent T) (drinInclAlg_ofArrow T) (D.boundary_degree α)
  · simp only [drinBoundary, drinGenBoundary, drinDegree]
    refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
    · split_ifs with h
      · rw [h]
        have hmem : dSign D (T k) b • e⁺ ((T k).v b) ∈ G⁺ 0 :=
          Submodule.smul_of_tower_mem _ _
            (@vertexIdempotent_mem_gradeBy_zero R _ (Fin n) Q⁺ ℤ _ (drinDegree T) _)
        exact (show (0 : ℤ) = (T k).deg b - (T k).deg b - 1 + 1 by ring) ▸ hmem
      · exact Submodule.zero_mem _
    · exact Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun c _ ↦
        drinMul_mem T (drinDelta_mem T k a c) (drinGen_mem T k c b) (by ring))
    · exact Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun c _ ↦
        drinMul_mem T (drinGen_mem T k a c) (drinDelta_mem T k c b) (by ring))

theorem drin_d_incl (x : P) :
    d⁺ (drinInclAlg T x) = drinInclAlg T (liftDerivation R D.degree D.boundary x) :=
  liftDerivation_map R Q Q⁺ D.degree (drinDegree T) D.boundary (drinBoundary T)
    D.boundary_left D.boundary_right (drinBoundary_left T) (drinBoundary_right T)
    (fun α ↦ Sum.inl α) (fun _ ↦ rfl) (drinInclAlg T)
    (drinInclAlg_vertexIdempotent T) (drinInclAlg_ofArrow T) (fun _ ↦ rfl) x

theorem drin_d_delta (k : ι) (a b : Fin (T k).size) :
    d⁺ (drinDelta T k a b) = -(dSign D (T k) a • ∑ c, drinDelta T k a c * drinDelta T k c b) := by
  rw [drinDelta, drin_d_incl]
  have hmc := congrArg (drinInclAlg T) ((T k).mc a b)
  simp only [map_add, map_sum, map_mul, map_zsmul, map_zero] at hmc
  have h2 := congrArg (fun z : P⁺ ↦ dSign D (T k) a • z) hmc
  rw [smul_zero] at h2
  change dSign D (T k) a • ((∑ c, drinDelta T k a c * drinDelta T k c b) +
      dSign D (T k) a • drinInclAlg T (liftDerivation R D.degree D.boundary ((T k).δ a b))) = 0 at h2
  rw [smul_add, smul_smul, dSign_sq, one_zsmul] at h2
  exact eq_neg_of_add_eq_zero_right h2

theorem drin_d_gen (k : ι) (a b : Fin (T k).size) :
    d⁺ (drinGen T k a b) = drinGenBoundary T k a b :=
  @liftDerivation_ofArrow R _ (Fin n) Q⁺ _ (drinDegree T) (drinBoundary T)
    (drinBoundary_right T) _ _ (drinArrow T k a b)

theorem drin_d_mul {m : ℤ} {x : P⁺} (hx : x ∈ G⁺ m) (y : P⁺) :
    d⁺ (x * y) = d⁺ x * y + (m.negOnePow : ℤ) • (x * d⁺ y) :=
  @liftDerivation_mul R _ (Fin n) Q⁺ _ (drinDegree T) (drinBoundary T)
    (drinBoundary_left T) (drinBoundary_right T) m x hx y

theorem drinBoundary_sq_zero {i j : Fin n} (α : @Quiver.Hom (Fin n) Q⁺ i j) :
    d⁺ (drinBoundary T α) = 0 := by
  rcases α with α | ⟨k, a, b, rfl, rfl⟩
  · change d⁺ (drinInclAlg T (D.boundary α)) = 0
    rw [drin_d_incl, D.boundary_closed, map_zero]
  · simp only [drinBoundary, drinGenBoundary, map_sub, map_zsmul, map_sum]
    have h0 : d⁺ (if a = b then dSign D (T k) a • e⁺ ((T k).v a) else 0) = 0 := by
      split_ifs
      · rw [map_zsmul, @liftDerivation_vertexIdempotent R _ (Fin n) Q⁺ _ (drinDegree T) (drinBoundary T),
          smul_zero]
      · exact map_zero _
    have hsq : ∀ (m : ℤ) (x : P⁺), (m.negOnePow : ℤ) • ((m.negOnePow : ℤ) • x) = x := fun m x ↦ by
      rw [smul_smul, dSign_sq, one_zsmul]
    have h1 : ∀ c : Fin (T k).size,
        dSign D (T k) a • d⁺ (drinDelta T k a c * drinGen T k c b) =
          -(∑ r, drinDelta T k a r * drinDelta T k r c * drinGen T k c b)
          - (if c = b then drinDelta T k a c else 0)
          + (∑ r, drinDelta T k a c * drinDelta T k c r * drinGen T k r b)
          + (∑ r, drinDelta T k a c * drinGen T k c r * drinDelta T k r b) := by
      intro c
      rw [drin_d_mul T (drinDelta_mem T k a c) _, drin_d_delta, drin_d_gen, drinGenBoundary,
        negOnePow_sub_add_one]
      have hsc_e : drinDelta T k a c * (if c = b then dSign D (T k) c • e⁺ ((T k).v c) else 0) =
          if c = b then dSign D (T k) c • drinDelta T k a c else 0 := by
        split_ifs with hcb
        · rw [mul_smul_comm, drinDelta_r]
        · rw [mul_zero]
      rw [neg_mul, smul_add, smul_neg, smul_mul_assoc, hsq, Finset.sum_mul,
        mul_sub, mul_sub, hsc_e, neg_smul, smul_neg, ← smul_smul, hsq,
        smul_sub, smul_sub, mul_smul_comm, mul_smul_comm, hsq, hsq,
        Finset.mul_sum, Finset.mul_sum]
      simp_rw [← mul_assoc]
      split_ifs <;> simp only [hsq, smul_zero] <;> abel
    have h2 : ∀ c : Fin (T k).size,
        dSign D (T k) a • d⁺ (drinGen T k a c * drinDelta T k c b) =
          (if a = c then drinDelta T k a b else 0)
          - (∑ r, drinDelta T k a r * drinGen T k r c * drinDelta T k c b)
          - (∑ r, drinGen T k a r * drinDelta T k r c * drinDelta T k c b)
          + (∑ r, drinGen T k a c * drinDelta T k c r * drinDelta T k r b) := by
      intro c
      rw [drin_d_mul T (drinGen_mem T k a c) _, drin_d_gen, drinGenBoundary, drin_d_delta,
        negOnePow_sub_sub_one]
      have hsa_e : (if a = c then dSign D (T k) a • e⁺ ((T k).v a) else 0) * drinDelta T k c b =
          if a = c then dSign D (T k) a • drinDelta T k a b else 0 := by
        split_ifs with hac
        · subst hac; rw [smul_mul_assoc, drinDelta_l]
        · rw [zero_mul]
      rw [sub_mul, sub_mul, hsa_e, smul_add, smul_sub, smul_sub,
        smul_mul_assoc, smul_mul_assoc, hsq, hsq,
        Finset.sum_mul, Finset.sum_mul,
        mul_neg, mul_smul_comm, smul_neg, neg_smul, neg_neg, ← smul_smul, hsq, hsq,
        Finset.mul_sum]
      simp_rw [← mul_assoc]
      split_ifs <;> simp only [hsq, smul_zero] <;> abel
    rw [h0, zero_sub, Finset.smul_sum, Finset.smul_sum]
    simp_rw [h1, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun c r ↦ drinDelta T k a r * drinDelta T k r c * drinGen T k c b)]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun c r ↦ drinDelta T k a c * drinGen T k c r * drinDelta T k r b)]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun c r ↦ drinGen T k a r * drinDelta T k r c * drinDelta T k c b)]
    abel

/-- The Drinfeld DG quotient presentation `D⁺ = D⟨h_{k, a, b}⟩`. -/
def drinData : @QuiverDGData R _ n Q⁺ :=
  @QuiverDGData.mk R _ n Q⁺ (drinDegree T) (drinBoundary T)
    (drinBoundary_left T) (drinBoundary_right T) (drinBoundary_degree T) (drinBoundary_sq_zero T)

/-- The Drinfeld DG quotient algebra `D⁺`. -/
abbrev drinAlg : DifferentialGradedAlgebra R :=
  @QuiverDGData.algebra R _ n Q⁺ (drinData T)

/-- The canonical DG algebra inclusion `D → D⁺`. -/
def drinHom : D.algebra.Hom (drinAlg T) where
  toAlgebraHom := drinInclAlg T
  map_grading _ _ hx := map_mem_gradeBy R Q Q⁺ D.degree (drinDegree T) (fun α ↦ Sum.inl α)
    (fun _ ↦ rfl) (drinInclAlg T) (drinInclAlg_vertexIdempotent T) (drinInclAlg_ofArrow T) hx
  map_d x := (drin_d_incl T x).symm

/-- Weight function making `drinData T` strictly weighted whenever `D` is weighted. -/
def drinWt (wt : ∀ {i j : Fin n}, Q.Hom i j → ℕ) (M : ι → ℕ) :
    ∀ {i j : Fin n}, @Quiver.Hom (Fin n) Q⁺ i j → ℕ
  | _, _, Sum.inl α => wt α
  | _, _, Sum.inr β => (M β.k + 1) * (β.b.1 + (T β.k).size - β.a.1) + 1

end Defs

end IntegralARC.Kernel
