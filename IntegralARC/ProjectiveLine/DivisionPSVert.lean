/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.DivisionCore
public import IntegralARC.ProjectiveLine.DivisionPSDiv
public import IntegralARC.ProjectiveLine.SuccTri

/-! # Vertex maps, acyclic cones, and basic arrow compatibility for `Pred ∘ Succ`

Over an arbitrary commutative ring `R : Type`, parameterized by `(D : PredData R)` and
`(C : PredSuccDivCompare R D)` (with zero dependence on `PredNu` or `PredHom`):

1. **Generic `TwistCol` helpers over `uAlg R := p1LocU R true`** (`idemUData`, `mkSecMapU`,
   `isAcyclic_of_retract_u`, `isAcyclic_splitSum_u`, `isAcyclic_pair1_u`,
   `exists_d_eq_of_acyclic_cone_u`, `exists_section_of_acyclic_cone_u`, `chain_of_pair_zero`).
2. **`Pred ∘ Succ` composite setup** (`PSIdx`, `psData`, `psVertSub`, `ps_δ_eq_b`, `ps_δ_ne`).
3. **Vertex `3` (`R₁`) augmentation** (`PS3Idx`, `psPi3`, `psPi3_acyclic`): 15 generators; splits
   off the two `Q`-tail pairs via `isAcyclic_splitSum_u` + `isAcyclic_pairMatch`, removes
   `C.kq0, C.kq1, C.kv` via a bipartite gauge isomorphism (`isAcyclic_of_retract_u`), and matches
   `shift (p1TestTri2_0) (-1)` directly.
4. **Vertex `2` (`R₀`) augmentation** (`PS2Idx`, `psPi2`, `psPi2_acyclic`): 16 generators; splits
   off two `Q`-tail pairs, eliminates one Gaussian pair `(.r0q 1, .q0) ↔ (.r0qr 0, .q1x)`,
   removes `C.kq0, C.lq0, C.kq1, C.lq1, C.kv, C.lv` via a bipartite gauge isomorphism, and maps
   `shift (cone psPi2Pure) 1` into `p1TestTri2_1` whose 28-generator cone splits into two
   identity pairs and two shifted/sign-changed copies of `p1TestTri2_0`.
5. **All 8 vertex cocycles and acyclic cones** (`ηVertPS`, `ηVertPS_mem`, `ηVertPS_left`,
   `ηVertPS_right`, `ηVertPS_d`, `psVertexMapData`, `psVertexCone`, `psVertexCone_acyclic`,
   `psVertexCone_acyclic_of_eq`):
   - `v = 0, 4, 5, 7`: `+eU R v`
   - `v = 1`: `(.p1r, .p0r) ↦ -eU R 1`, `(.p1x, .p1) ↦ p1U R (xP R)`, `(.p1y, .p1) ↦ p1U R (yP R)`
   - `v = 6`: `(.q0r, .q1r) ↦ -eU R 6`
   - `v = 2, 3`: sections of `psPi2`, `psPi3` via `exists_section_of_acyclic_cone_u`.
6. **Basic arrow compatibility** locking in all 8 vertex normalizations:
   - strict zero-homotopy on `t, g, η, xP, yP`;
   - explicit homotopies on `xQ, yQ, m, n, rel2`;
   - existence of homotopies on `a, b, c, xR, yR, q0, q1, v` via `psExistsLift3` / `psExistsLift2`
     (and explicit homotopies for `q0, q1, v` matching `C`).
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open MulOpposite TauCeti TauCeti.PathAlgebra
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule DifferentialGradedModule.General
open IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA IntegralARC.Kernel IntegralARC.Kernel.TwistCol IntegralARC.PuncturedSquare
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

/-! ## Section 1: Generic `TwistCol` acyclicity and section helpers over `uAlg R` -/

section GenericU

variable {R : Type} [CommRing R]

private lemma isAcyclic_of_reindex_u {ι ι' : Type} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {T : Data (uAlg R) ι}
    (e : ι' ≃ ι) (h : IsAcyclic (reindex T e)) : IsAcyclic T :=
  isAcyclic_of_congr (fun i ↦ by simp [reindex]) (fun i ↦ by simp [reindex])
    (fun j i ↦ by simp [reindex]) (isAcyclic_reindex e.symm h)

private lemma isAcyclic_of_changeSign_u {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Data (uAlg R) ι} (ε : ι → ℤˣ) (h : IsAcyclic (changeSign T ε)) : IsAcyclic T :=
  isAcyclic_of_congr (T₁ := changeSign (changeSign T ε) ε) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun j i ↦ by
      change ((ε j * ε i : ℤˣ) : ℤ) • ((ε j * ε i : ℤˣ) : ℤ) • T.δ j i = T.δ j i
      rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul])
    (isAcyclic_changeSign ε h)

private lemma isAcyclic_of_retract_u {ι ι' : Type} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {T : Data (uAlg R) ι} {T' : Data (uAlg R) ι'}
    (hT : IsAcyclic T) (inc : MapData T' T) (proj : MapData T T')
    (hpi : ∀ j l, ∑ m, proj.φ j m * inc.φ m l = if j = l then T'.f j else 0) :
    IsAcyclic T' := by
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  let ix : (module T).M := (map inc).toFun x
  have hix : ix ∈ (module T).grading (m + 1) := (map inc).map_grading (m + 1) x hx
  have hdix : (module T).d ix = 0 := by
    change ((module T).d ∘ₗ (map inc).toFun) x = 0
    rw [← (map inc).map_d, LinearMap.comp_apply, hdx, map_zero]
  obtain ⟨y, hy, hdy⟩ := exists_d_eq_of_acyclic hT m ix hix hdix
  refine ⟨(map proj).toFun y, (map proj).map_grading m y hy, ?_⟩
  have h1 : (module T').d ((map proj).toFun y) = (map proj).toFun ix := by
    change ((module T').d ∘ₗ (map proj).toFun) y = _
    rw [← (map proj).map_d, LinearMap.comp_apply, hdy]
  rw [h1]; refine ent_ext T' (funext fun j ↦ ?_)
  dsimp only [ix]; rw [ent_map]
  simp_rw [ent_map, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hpi]
  rw [Finset.sum_eq_single j (fun l _ hl ↦ by rw [ite_eq_right hl.symm, zero_mul]) (by simp),
    ite_eq_left rfl, f_ent]

lemma isAcyclic_splitSum_u {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (T : Data (uAlg R) (α ⊕ β))
    (hp : ∀ j i : α ⊕ β, i.isLeft → ¬ j.isLeft → T.δ j i = 0)
    (hL : IsAcyclic ({ deg := fun a ↦ T.deg (.inl a)
                       f := fun a ↦ T.f (.inl a)
                       f_mem := fun a ↦ T.f_mem (.inl a)
                       f_idem := fun a ↦ T.f_idem (.inl a)
                       f_d := fun a ↦ T.f_d (.inl a)
                       δ := fun j i ↦ T.δ (.inl j) (.inl i)
                       δ_mem := fun j i ↦ T.δ_mem (.inl j) (.inl i)
                       δ_left := fun j i ↦ T.δ_left (.inl j) (.inl i)
                       δ_right := fun j i ↦ T.δ_right (.inl j) (.inl i)
                       mc := fun j l ↦ by
                         have h := T.mc (.inl j) (.inl l); rw [Fintype.sum_sum_type] at h
                         rw [show (∑ b : β, T.δ (.inl j) (.inr b) * T.δ (.inr b) (.inl l)) = 0 from
                           Finset.sum_eq_zero fun b _ ↦ by rw [hp (.inr b) (.inl l) (by simp) (by simp), mul_zero], add_zero] at h
                         exact h } : Data (uAlg R) α))
    (hR : IsAcyclic ({ deg := fun b ↦ T.deg (.inr b)
                       f := fun b ↦ T.f (.inr b)
                       f_mem := fun b ↦ T.f_mem (.inr b)
                       f_idem := fun b ↦ T.f_idem (.inr b)
                       f_d := fun b ↦ T.f_d (.inr b)
                       δ := fun j i ↦ T.δ (.inr j) (.inr i)
                       δ_mem := fun j i ↦ T.δ_mem (.inr j) (.inr i)
                       δ_left := fun j i ↦ T.δ_left (.inr j) (.inr i)
                       δ_right := fun j i ↦ T.δ_right (.inr j) (.inr i)
                       mc := fun j l ↦ by
                         have h := T.mc (.inr j) (.inr l); rw [Fintype.sum_sum_type] at h
                         rw [show (∑ a : α, T.δ (.inr j) (.inl a) * T.δ (.inl a) (.inr l)) = 0 from
                           Finset.sum_eq_zero fun a _ ↦ by rw [hp (.inr j) (.inl a) (by simp) (by simp), zero_mul], zero_add] at h
                         exact h } : Data (uAlg R) β)) :
    IsAcyclic T := by
  let eL : α ≃ { x : α ⊕ β // x.isLeft } :=
    { toFun := fun a ↦ ⟨.inl a, rfl⟩
      invFun := fun | ⟨.inl a, _⟩ => a | ⟨.inr _, h⟩ => absurd h (by simp)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by cases x; rfl; simp at hx }
  let eR : β ≃ { x : α ⊕ β // ¬ x.isLeft } :=
    { toFun := fun b ↦ ⟨.inr b, by simp⟩
      invFun := fun | ⟨.inr b, _⟩ => b | ⟨.inl _, h⟩ => absurd rfl h
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by cases x; simp at hx; rfl }
  exact isAcyclic_of_split T (fun x ↦ x.isLeft) hp
    (isAcyclic_of_reindex_u eL (isAcyclic_of_congr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) hL))
    (isAcyclic_of_reindex_u eR (isAcyclic_of_congr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) hR))

lemma isAcyclic_pair1_u (T : Data (uAlg R) (Unit ⊕ Unit)) (s : ℤˣ)
    (hdeg : T.deg (.inl ()) = T.deg (.inr ()) + 1)
    (hf : T.f (.inl ()) = T.f (.inr ()))
    (hz : T.δ (.inr ()) (.inl ()) = 0)
    (hd : T.δ (.inl ()) (.inr ()) = (s : ℤ) • T.f (.inl ())) :
    IsAcyclic T :=
  isAcyclic_pairMatch T (fun _ ↦ s) (fun _ ↦ hdeg) (fun _ ↦ hf) (fun _ _ ↦ hz)
    (fun _ _ ↦ by simpa using hd)

/-- The 1-generator twisted complex `eU R v · (uAlg R)` in degree `0`. -/
def idemUData (R : Type) [CommRing R] (v : Fin 8) : Data (uAlg R) Unit :=
  idemLeftData (eU R v)
    ((USpec.eU (R := R) v).mem)
    (USpec.eU (R := R) v).left
    (by rw [p1u_d, eP1_d, p1u_zero])

/-- Build a degree-`0` `MapData (idemUData R v) T` from a closed entry family `η`. -/
def mkSecMapU {ι : Type} [Fintype ι] [DecidableEq ι] {T : Data (uAlg R) ι} {v : Fin 8}
    (η : ι → (uAlg R).A)
    (hmem : ∀ g, η g ∈ (uAlg R).grading (0 - T.deg g))
    (hL : ∀ g, T.f g * η g = η g)
    (hR : ∀ g, η g * eU R v = η g)
    (hd : ∀ g, ∑ i, T.δ g i * η i + sgn T g • (uAlg R).d (η g) = 0) :
    MapData (idemUData R v) T where
  φ g _ := η g
  mem g _ := hmem g
  left g _ := hL g
  right g _ := hR g
  chain g _ := by
    rw [Finset.sum_eq_single (a := ()) (fun u _ hu ↦ absurd (Subsingleton.elim u ()) hu) (by simp)]
    exact (hd g).trans (mul_zero _).symm

/-- Automatic chain equation for a paired generator `l` when `π l' = 0` and `δ l l' = s • f l`. -/
private lemma chain_of_pair_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Data (uAlg R) ι) (π : ι → (uAlg R).A) (l l' : ι) (s : ℤˣ)
    (hmem : ∀ i, π i ∈ (uAlg R).grading (T.deg i))
    (hR : ∀ i, π i * T.f i = π i)
    (hδ_ll' : T.δ l l' = (s : ℤ) • T.f l)
    (hchain_l' : ∑ i, π i * T.δ i l' = 0)
    (hchain_other : ∀ i, i ≠ l → T.δ i l' ≠ 0 → (uAlg R).d (π i) = ∑ k, π k * T.δ k i) :
    (uAlg R).d (π l) = ∑ k, π k * T.δ k l := by
  have hd0 := congrArg (uAlg R).d hchain_l'
  rw [map_sum, map_zero] at hd0
  have hterm : ∀ i, (uAlg R).d (π i * T.δ i l') =
      (uAlg R).d (π i) * T.δ i l' - ∑ k, π i * T.δ i k * T.δ k l' := fun i ↦ by
    rw [DGA.leibniz_left (uAlg R) (hmem i)]
    have hmc : ((T.deg i).negOnePow : ℤ) • (uAlg R).d (T.δ i l') = -∑ k, T.δ i k * T.δ k l' :=
      eq_neg_of_add_eq_zero_right (T.mc i l')
    rw [← mul_smul_comm, hmc, mul_neg, Finset.mul_sum, sub_eq_add_neg]
    congr 1; congr 1; refine Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
  simp_rw [hterm, Finset.sum_sub_distrib] at hd0
  rw [Finset.sum_comm] at hd0
  rw [← Finset.sum_sub_distrib] at hd0
  simp_rw [← Finset.sum_mul, ← sub_mul] at hd0
  rw [Finset.sum_eq_single l (fun i _ hi ↦ by
    by_cases hδ : T.δ i l' = 0
    · rw [hδ, mul_zero]
    · rw [hchain_other i hi hδ, sub_self, zero_mul]) (by simp),
    hδ_ll', mul_smul_comm, sub_mul, Finset.sum_mul] at hd0
  have hsumR : ∑ k, π k * T.δ k l * T.f l = ∑ k, π k * T.δ k l :=
    Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc, T.δ_right]
  have hdR : (uAlg R).d (π l) * T.f l = (uAlg R).d (π l) := by
    have h := congrArg (uAlg R).d (hR l)
    rw [ud_mul_rcl (hmem l) (T.f_d l)] at h; exact h
  rw [hsumR, hdR] at hd0
  have hsq : (s : ℤ) * (s : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have h0 := congrArg ((s : ℤ) • ·) hd0
  rw [smul_smul, hsq, one_zsmul, smul_zero] at h0
  exact sub_eq_zero.mp h0

/-- Given `π : T ⟶ idemUData R v` with acyclic cone, lift a cocycle `z` in `T^{m+1}` (right-cut by
`eU R r`) whose image under `π` equals `d w` to a primitive `u` in `T^m`. -/
theorem exists_d_eq_of_acyclic_cone_u {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Data (uAlg R) ι} {v : Fin 8} (π : MapData T (idemUData R v))
    (hπ : IsAcyclic (cone π)) {r : Fin 8} {m : ℤ}
    (z : ι → (uAlg R).A) (hz_mem : ∀ g, z g ∈ (uAlg R).grading (m + 1 - T.deg g))
    (hz_L : ∀ g, T.f g * z g = z g) (hz_R : ∀ g, z g * eU R r = z g)
    (hz_d : ∀ g, ∑ i, T.δ g i * z i + sgn T g • (uAlg R).d (z g) = 0)
    (w : (uAlg R).A) (hw_mem : w ∈ (uAlg R).grading m)
    (hw_L : eU R v * w = w) (hw_R : w * eU R r = w)
    (hπz : ∑ i, π.φ () i * z i = (uAlg R).d w) :
    ∃ u : ι → (uAlg R).A,
      (∀ g, u g ∈ (uAlg R).grading (m - T.deg g)) ∧
      (∀ g, T.f g * u g = u g) ∧
      (∀ g, u g * eU R r = u g) ∧
      (∀ g, ∑ i, T.δ g i * u i + sgn T g • (uAlg R).d (u g) = z g) := by
  let x : (module (cone π)).M :=
    (⟨fun | .inl () => -w | .inr g => z g,
      fun | .inl () => by change eU R v * -w = -w; rw [mul_neg, hw_L]
          | .inr g => hz_L g⟩ : sub (cone π))
  have hx_mem : x ∈ (module (cone π)).grading (m - 1 + 1) := by
    rintro (_ | g)
    · change -w ∈ (uAlg R).grading (m - 1 + 1 - 0)
      rw [sub_add_cancel, sub_zero]; exact neg_mem hw_mem
    · change z g ∈ (uAlg R).grading (m - 1 + 1 - (T.deg g - 1))
      rw [show m - 1 + 1 - (T.deg g - 1) = m + 1 - T.deg g by ring]; exact hz_mem g
  have hx_d : (module (cone π)).d x = 0 := ent_ext (cone π) (funext fun
    | .inl () => by
      rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique]
      change (0 : (uAlg R).A) * -w + ∑ i, π.φ () i * z i + ((0 : ℤ).negOnePow : ℤ) • (uAlg R).d (-w) = 0
      rw [zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul, map_neg, hπz, add_neg_cancel]
    | .inr g => by
      rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique]
      change (0 : (uAlg R).A) * -w + ∑ i, (-T.δ g i) * z i +
        ((T.deg g - 1).negOnePow : ℤ) • (uAlg R).d (z g) = 0
      have hs : ((T.deg g - 1).negOnePow : ℤ) = -sgn T g := by
        rw [sgn, show T.deg g - 1 = T.deg g + (-1) by ring, Int.negOnePow_add, Int.negOnePow_neg,
          Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]
      rw [zero_mul, zero_add, hs, neg_zsmul]
      simp_rw [neg_mul, Finset.sum_neg_distrib, ← neg_add, hz_d g, neg_zero])
  have hx_R : ∀ s, ent (cone π) x s * eU R r = ent (cone π) x s
    | .inl () => by change (-w) * eU R r = -w; rw [neg_mul, hw_R]
    | .inr g => hz_R g
  obtain ⟨y, hy_mem, hy_d, hy_R⟩ := exists_d_eq_right hπ (USpec.eU r).mem (USpec.eU r).left
    (by rw [p1u_d, eP1_d, p1u_zero]) hx_mem hx_d hx_R
  refine ⟨fun g ↦ -ent (cone π) y (.inr g),
    fun g ↦ neg_mem (by
      have h := hy_mem (.inr g)
      change ent (cone π) y (.inr g) ∈ (uAlg R).grading (m - 1 - (T.deg g - 1)) at h
      rwa [show m - 1 - (T.deg g - 1) = m - T.deg g by ring] at h),
    fun g ↦ by rw [mul_neg]; exact congrArg (-·) (f_ent (cone π) y (.inr g)),
    fun g ↦ by rw [neg_mul]; exact congrArg (-·) (hy_R (.inr g)),
    fun g ↦ ?_⟩
  have hg := congrArg (fun a ↦ ent (cone π) a (.inr g)) hy_d
  rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique] at hg
  change (0 : (uAlg R).A) * _ + ∑ i, (-T.δ g i) * ent (cone π) y (.inr i) +
    ((T.deg g - 1).negOnePow : ℤ) • (uAlg R).d (ent (cone π) y (.inr g)) = z g at hg
  have hs : ((T.deg g - 1).negOnePow : ℤ) = -sgn T g := by
    rw [sgn, show T.deg g - 1 = T.deg g + (-1) by ring, Int.negOnePow_add, Int.negOnePow_neg,
      Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]
  rw [zero_mul, zero_add, hs, neg_zsmul] at hg
  simp_rw [mul_neg, map_neg, smul_neg]
  simpa only [neg_mul] using hg

/-- Given `π : T ⟶ idemUData R v` with acyclic cone, construct a closed degree-`0` section `η`
with `∑ g, π.φ () g * η g + d s = eU R v` whose own mapping cone is acyclic. -/
theorem exists_section_of_acyclic_cone_u {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Data (uAlg R) ι} {v : Fin 8} (π : MapData T (idemUData R v))
    (hπ : IsAcyclic (cone π)) :
    ∃ (η : ι → (uAlg R).A) (s : (uAlg R).A)
      (hmem : ∀ g, η g ∈ (uAlg R).grading (0 - T.deg g))
      (hL : ∀ g, T.f g * η g = η g)
      (hR : ∀ g, η g * eU R v = η g)
      (hd : ∀ g, ∑ i, T.δ g i * η i + sgn T g • (uAlg R).d (η g) = 0),
      s ∈ (uAlg R).grading (-1) ∧ eU R v * s = s ∧ s * eU R v = s ∧
      (∑ g, π.φ () g * η g + (uAlg R).d s = eU R v) ∧
      IsAcyclic (cone (mkSecMapU η hmem hL hR hd)) := by
  let x0 : (module (cone π)).M := gen (cone π) (.inl ())
  have hx0_mem : x0 ∈ (module (cone π)).grading (-1 + 1) := by
    rw [neg_add_cancel]; exact (TwistCol.basis (cone π)).gen_mem (.inl ())
  have hx0_d : (module (cone π)).d x0 = 0 := ent_ext (cone π) (funext fun
    | .inl () => by
      rw [ent_d, show ent (TwistCol.cone π) 0 (.inl ()) = 0 from rfl,
        Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
      simp only [x0, TwistCol.ent_gen, Pi.single_eq_same, TwistCol.cone, idemUData, idemLeftData,
        Sum.elim_inl, sgn, Int.negOnePow_zero, Units.val_one, one_zsmul, zero_mul, zero_add,
        p1u_d, eP1_d, p1u_zero, add_zero]
      exact Finset.sum_eq_zero fun g _ ↦ by
        rw [Pi.single_eq_of_ne (by simp : (Sum.inr g : Unit ⊕ ι) ≠ .inl ()), mul_zero]
    | .inr g => by
      rw [ent_d, show ent (TwistCol.cone π) 0 (.inr g) = 0 from rfl,
        Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
      simp only [x0, TwistCol.ent_gen, TwistCol.cone, idemUData, idemLeftData, Sum.elim_inl, zero_mul, zero_add]
      rw [Pi.single_eq_of_ne (by simp : (Sum.inr g : Unit ⊕ ι) ≠ .inl ()), map_zero, smul_zero, add_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [Pi.single_eq_of_ne (by simp : (Sum.inr i : Unit ⊕ ι) ≠ .inl ()), mul_zero])
  have hx0_R : ∀ t, ent (TwistCol.cone π) x0 t * eU R v = ent (TwistCol.cone π) x0 t
    | .inl () => by simp [x0, TwistCol.ent_gen, TwistCol.cone, idemUData, idemLeftData, (USpec.eU v).left]
    | .inr _ => by simp [x0, TwistCol.ent_gen]
  obtain ⟨y0, hy0_mem, hy0_d, hy0_R⟩ := exists_d_eq_right hπ (USpec.eU v).mem (USpec.eU v).left
    (by rw [p1u_d, eP1_d, p1u_zero]) hx0_mem hx0_d hx0_R
  let s : (uAlg R).A := ent (cone π) y0 (.inl ())
  let η : ι → (uAlg R).A := fun g ↦ ent (cone π) y0 (.inr g)
  have hs_mem : s ∈ (uAlg R).grading (-1) := by
    have h := hy0_mem (.inl ()); change s ∈ (uAlg R).grading (-1 - 0) at h; rwa [sub_zero] at h
  have hs_L : eU R v * s = s := f_ent (cone π) y0 (.inl ())
  have hs_R : s * eU R v = s := hy0_R (.inl ())
  have hη_mem : ∀ g, η g ∈ (uAlg R).grading (0 - T.deg g) := fun g ↦ by
    have h := hy0_mem (.inr g); change η g ∈ (uAlg R).grading (-1 - (T.deg g - 1)) at h
    rwa [show (-1 : ℤ) - (T.deg g - 1) = 0 - T.deg g by ring] at h
  have hη_L : ∀ g, T.f g * η g = η g := fun g ↦ f_ent (cone π) y0 (.inr g)
  have hη_R : ∀ g, η g * eU R v = η g := fun g ↦ hy0_R (.inr g)
  have hsec : ∑ g, π.φ () g * η g + (uAlg R).d s = eU R v := by
    have h := congrArg (fun a ↦ ent (cone π) a (.inl ())) hy0_d
    rw [ent_d, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton] at h
    rw [show ent (TwistCol.cone π) x0 (.inl ()) = eU R v from by simp [x0, TwistCol.ent_gen, TwistCol.cone, idemUData, idemLeftData]] at h
    change (0 : (uAlg R).A) * s + ∑ g, π.φ () g * η g + ((0 : ℤ).negOnePow : ℤ) • (uAlg R).d s = eU R v at h
    rwa [zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
  have hη_d : ∀ g, ∑ i, T.δ g i * η i + sgn T g • (uAlg R).d (η g) = 0 := fun g ↦ by
    have h := congrArg (fun a ↦ ent (cone π) a (.inr g)) hy0_d
    rw [ent_d, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      show ent (cone π) x0 (.inr g) = 0 from by simp [x0, TwistCol.ent_gen]] at h
    change (0 : (uAlg R).A) * s + ∑ i, (-T.δ g i) * η i +
      ((T.deg g - 1).negOnePow : ℤ) • (uAlg R).d (η g) = 0 at h
    have hs : ((T.deg g - 1).negOnePow : ℤ) = -sgn T g := by
      rw [sgn, show T.deg g - 1 = T.deg g + (-1) by ring, Int.negOnePow_add, Int.negOnePow_neg,
        Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]
    rw [zero_mul, zero_add, hs, neg_zsmul] at h
    simp_rw [neg_mul, Finset.sum_neg_distrib, ← neg_add, neg_eq_zero] at h; exact h
  refine ⟨η, s, hη_mem, hη_L, hη_R, hη_d, hs_mem, hs_L, hs_R, hsec, ?_⟩
  let F := mkSecMapU η hη_mem hη_L hη_R hη_d
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  let c : (uAlg R).A := ent (cone F) x (.inr ())
  have hc_mem : c ∈ (uAlg R).grading (m + 2) := by
    have h := hx (.inr ()); change c ∈ (uAlg R).grading (m + 1 - (0 - 1)) at h
    rwa [show m + 1 - (0 - 1) = m + 2 by ring] at h
  have hc_L : eU R v * c = c := f_ent (cone F) x (.inr ())
  have hc_d : (uAlg R).d c = 0 := by
    have h := congrArg (fun a ↦ ent (cone F) a (.inr ())) hdx
    rw [ent_d, Fintype.sum_sum_type,
      Finset.sum_eq_single (a := ()) (fun u _ hu ↦ absurd (Subsingleton.elim u ()) hu) (by simp)] at h
    change (∑ _ : ι, (0 : (uAlg R).A) * _) + (-(0 : (uAlg R).A)) * c +
      (((0 : ℤ) - 1).negOnePow : ℤ) • (uAlg R).d c = 0 at h
    simp at h; exact h
  let a : ι → (uAlg R).A := fun g ↦ ent (cone F) x (.inl g)
  have ha_mem : ∀ g, a g ∈ (uAlg R).grading (m + 1 - T.deg g) := fun g ↦ hx (.inl g)
  have ha_L : ∀ g, T.f g * a g = a g := fun g ↦ f_ent (cone F) x (.inl g)
  have ha_d : ∀ g, ∑ i, T.δ g i * a i + η g * c + sgn T g • (uAlg R).d (a g) = 0 := fun g ↦ by
    have h := congrArg (fun t ↦ ent (cone F) t (.inl g)) hdx
    rw [ent_d, Fintype.sum_sum_type,
      Finset.sum_eq_single (a := ()) (fun u _ hu ↦ absurd (Subsingleton.elim u ()) hu) (by simp)] at h; exact h
  -- Note `π(a) + c - d(s * c) = 0` and `π(a - η * (s * c))`!
  -- Actually `d(π(a)) = -π(η * c) = -(eU v - d s) * c = -c + d(s * c)`,
  -- so `b := -π(a) + s * c` has `d b = c`!
  -- Then `z g := a g - η g * b` is a cocycle in `T` with `π(z) = π(a) - (eU v - d s) * b = d(s * b)`!
  let πa : (uAlg R).A := ∑ g, π.φ () g * a g
  have hπa_d : (uAlg R).d πa = -(∑ g, π.φ () g * η g) * c := by
    have hm := congrArg (fun t ↦ ent (idemUData R v) t ())
      (show (module (idemUData R v)).d ((map π).toFun (⟨a, ha_L⟩ : sub T)) =
          (map π).toFun ((module T).d (⟨a, ha_L⟩ : sub T)) from by
        have h := (map π).map_d
        exact (LinearMap.congr_fun h _).symm)
    rw [ent_d, Fintype.sum_unique] at hm
    change (0 : (uAlg R).A) * _ + ((0 : ℤ).negOnePow : ℤ) • (uAlg R).d πa =
      ∑ g, π.φ () g * (∑ i, T.δ g i * a i + sgn T g • (uAlg R).d (a g)) at hm
    rw [zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul] at hm
    rw [hm, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [show ∑ i, T.δ g i * a i + sgn T g • (uAlg R).d (a g) = -(η g * c) from
      eq_neg_of_add_eq_zero_left (by rw [← ha_d g]; abel), mul_neg, mul_assoc]
  let b : (uAlg R).A := -πa + s * c
  have hb_mem : b ∈ (uAlg R).grading (m + 1) := by
    refine add_mem (neg_mem (Submodule.sum_mem _ fun g _ ↦ ?_)) ?_
    · have := SetLike.mul_mem_graded (π.mem () g) (ha_mem g)
      rwa [show T.deg g - (idemUData R v).deg () + (m + 1 - T.deg g) = m + 1 by change T.deg g - 0 + _ = _; ring] at this
    · have := SetLike.mul_mem_graded hs_mem hc_mem
      rwa [show (-1 : ℤ) + (m + 2) = m + 1 by ring] at this
  have hb_L : eU R v * b = b := by
    dsimp only [b, πa]; rw [mul_add, mul_neg, Finset.mul_sum, ← mul_assoc, hs_L]
    exact congrArg (· + _) (congrArg (-·) (Finset.sum_congr rfl fun g _ ↦ by
      rw [← mul_assoc]; exact congrArg (· * a g) (π.left () g)))
  have hb_d : (uAlg R).d b = c := by
    dsimp only [b]; rw [ud_add, ud_neg, hπa_d, ud_mul_rcl hs_mem hc_d]
    have hsc := congrArg (· * c) hsec
    rw [add_mul, hc_L] at hsc; conv_rhs => rw [← hsc]
    rw [neg_mul, neg_neg]
  let z : ι → (uAlg R).A := fun g ↦ a g + η g * b
  have hz_mem : ∀ g, z g ∈ (uAlg R).grading (m + 1 - T.deg g) := fun g ↦
    add_mem (ha_mem g) (by
      have := SetLike.mul_mem_graded (hη_mem g) hb_mem
      rwa [show 0 - T.deg g + (m + 1) = m + 1 - T.deg g by ring] at this)
  have hz_L : ∀ g, T.f g * z g = z g := fun g ↦ by dsimp only [z]; rw [mul_add, ha_L, ← mul_assoc, hη_L]
  have hz_d : ∀ g, ∑ i, T.δ g i * z i + sgn T g • (uAlg R).d (z g) = 0 := fun g ↦ by
    dsimp only [z]; simp_rw [mul_add, Finset.sum_add_distrib, ud_add, smul_add]
    rw [DGA.leibniz_left (uAlg R) (hη_mem g) b, hb_d, smul_add]
    have hs1 : sgn T g • ((0 - T.deg g).negOnePow : ℤ) • (η g * c) = η g * c := by
      rw [smul_smul, sgn, ← Units.val_mul, ← Int.negOnePow_add, add_sub_cancel, Int.negOnePow_zero, Units.val_one, one_zsmul]
    rw [hs1]
    have h1 : (∑ i, T.δ g i * (η i * b)) + sgn T g • ((uAlg R).d (η g) * b) = 0 := by
      simp_rw [← mul_assoc, ← smul_mul_assoc, ← Finset.sum_mul, ← add_mul, hη_d g, zero_mul]
    rw [← ha_d g, show sgn T g • ((uAlg R).d (η g) * b) = -(∑ i, T.δ g i * (η i * b)) from
      eq_neg_of_add_eq_zero_right h1]; abel
  have hπz : ∑ g, π.φ () g * z g = -(uAlg R).d (s * b) := by
    dsimp only [z]; simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
    rw [show ∑ g, π.φ () g * η g = eU R v - (uAlg R).d s from eq_sub_of_add_eq hsec,
      sub_mul, hb_L, ud_mul_m1 hs_mem, hb_d]
    dsimp only [b, πa]; abel
  let xc : (module (cone π)).M :=
    (⟨fun | .inl () => s * b | .inr g => z g,
      fun | .inl () => by change eU R v * (s * b) = _; rw [← mul_assoc, hs_L]
          | .inr g => hz_L g⟩ : sub (cone π))
  have hxc_mem : xc ∈ (module (cone π)).grading (m - 1 + 1) := by
    rintro (_ | g)
    · change s * b ∈ (uAlg R).grading (m - 1 + 1 - 0)
      rw [sub_add_cancel, sub_zero]
      have := SetLike.mul_mem_graded hs_mem hb_mem; rwa [show (-1 : ℤ) + (m + 1) = m by ring] at this
    · change z g ∈ (uAlg R).grading (m - 1 + 1 - (T.deg g - 1))
      rw [show m - 1 + 1 - (T.deg g - 1) = m + 1 - T.deg g by ring]; exact hz_mem g
  have hxc_d : (module (cone π)).d xc = 0 := ent_ext (cone π) (funext fun
    | .inl () => by
      rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique]
      change (0 : (uAlg R).A) * _ + ∑ i, π.φ () i * z i + ((0 : ℤ).negOnePow : ℤ) • (uAlg R).d (s * b) = 0
      rw [zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul, hπz, neg_add_cancel]
    | .inr g => by
      rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique]
      change (0 : (uAlg R).A) * _ + ∑ i, (-T.δ g i) * z i + ((T.deg g - 1).negOnePow : ℤ) • (uAlg R).d (z g) = 0
      have hs : ((T.deg g - 1).negOnePow : ℤ) = -sgn T g := by
        rw [sgn, show T.deg g - 1 = T.deg g + (-1) by ring, Int.negOnePow_add, Int.negOnePow_neg,
          Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]
      rw [zero_mul, zero_add, hs, neg_zsmul]
      simp_rw [neg_mul, Finset.sum_neg_distrib, ← neg_add, hz_d g, neg_zero])
  obtain ⟨yc, hyc_mem, hyc_d⟩ := exists_d_eq_of_acyclic hπ (m - 1) xc hxc_mem hxc_d
  refine ⟨(⟨fun | .inl g => -ent (cone π) yc (.inr g) | .inr () => -b,
    fun | .inl g => by rw [mul_neg]; exact congrArg (-·) (f_ent (cone π) yc (.inr g))
        | .inr () => by rw [mul_neg]; exact congrArg (-·) hb_L⟩ : sub (cone F)),
    fun | .inl g => neg_mem (by
            have h := hyc_mem (.inr g); change ent (cone π) yc (.inr g) ∈ (uAlg R).grading (m - 1 - (T.deg g - 1)) at h
            rwa [show m - 1 - (T.deg g - 1) = m - T.deg g by ring] at h)
        | .inr () => neg_mem (by
            change b ∈ (uAlg R).grading (m - (0 - 1))
            rwa [show m - (0 - 1) = m + 1 by ring]),
    ent_ext (cone F) (funext fun
      | .inl g => by
        rw [ent_d, Fintype.sum_sum_type,
          Finset.sum_eq_single (a := ()) (fun u _ hu ↦ absurd (Subsingleton.elim u ()) hu) (by simp)]
        have hg := congrArg (fun t ↦ ent (cone π) t (.inr g)) hyc_d
        rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique] at hg
        change (0 : (uAlg R).A) * _ + ∑ i, (-T.δ g i) * ent (cone π) yc (.inr i) +
          ((T.deg g - 1).negOnePow : ℤ) • (uAlg R).d (ent (cone π) yc (.inr g)) = z g at hg
        have hs : ((T.deg g - 1).negOnePow : ℤ) = -sgn T g := by
          rw [sgn, show T.deg g - 1 = T.deg g + (-1) by ring, Int.negOnePow_add, Int.negOnePow_neg,
            Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]
        rw [zero_mul, zero_add, hs, neg_zsmul] at hg
        change (∑ i, T.δ g i * (-ent (cone π) yc (.inr i))) + η g * (-b) +
          sgn T g • (uAlg R).d (-ent (cone π) yc (.inr g)) = a g
        simp_rw [mul_neg, map_neg, smul_neg]
        simp_rw [neg_mul] at hg
        rw [add_right_comm, hg]
        dsimp only [z]; abel
      | .inr () => by
        rw [ent_d, Fintype.sum_sum_type,
          Finset.sum_eq_single (a := ()) (fun u _ hu ↦ absurd (Subsingleton.elim u ()) hu) (by simp)]
        change (∑ _ : ι, (0 : (uAlg R).A) * _) + (-(0 : (uAlg R).A)) * (-b) +
          (((0 : ℤ) - 1).negOnePow : ℤ) • (uAlg R).d (-b) = c
        simp [hb_d])⟩

/-- Bipartite gauge invariance: if `inc = I + g` and `proj = I - g` with `g * g = 0` intertwine
`T1` and `T2`, and `T1` is acyclic, then `T2` is acyclic. -/
private lemma isAcyclic_bipartiteGauge_u {ι : Type} [Fintype ι] [DecidableEq ι]
    {T1 T2 : Data (uAlg R) ι} (hT1 : IsAcyclic T1)
    (hdeg : ∀ i, T2.deg i = T1.deg i) (hf : ∀ i, T2.f i = T1.f i)
    (g : ι → ι → (uAlg R).A)
    (hg_mem : ∀ j i, g j i ∈ (uAlg R).grading (T1.deg i - T1.deg j))
    (hg_L : ∀ j i, T1.f j * g j i = g j i)
    (hg_R : ∀ j i, g j i * T1.f i = g j i)
    (hg_sq : ∀ j l, ∑ i, g j i * g i l = 0)
    (h1 : ∀ j l, ∑ i, (T2.δ j i - T1.δ j i) * g i l = 0)
    (h2 : ∀ j l, ∑ i, g j i * (T2.δ i l - T1.δ i l) = 0)
    (hchain : ∀ j l, T2.δ j l - T1.δ j l =
      -(∑ i, T1.δ j i * g i l) + (∑ i, g j i * T1.δ i l) - sgn T1 j • (uAlg R).d (g j l)) :
    IsAcyclic T2 := by
  have hsgn : ∀ j, sgn T2 j = sgn T1 j := fun j ↦ by simp [sgn, hdeg]
  let inc : MapData T2 T1 :=
    { φ := fun j i ↦ (if j = i then T1.f j else 0) - g j i
      mem := fun j i ↦ sub_mem (by split_ifs with h; subst h; rw [hdeg, sub_self]; exact T1.f_mem j; exact Submodule.zero_mem _)
        (by rw [hdeg]; exact hg_mem j i)
      left := fun j i ↦ by
        rw [mul_sub]
        exact congrArg₂ (· - ·) (by split_ifs; exact T1.f_idem j; exact mul_zero _) (hg_L j i)
      right := fun j i ↦ by
        rw [hf, sub_mul]
        exact congrArg₂ (· - ·) (by split_ifs with h; subst h; exact T1.f_idem j; exact zero_mul _) (hg_R j i)
      chain := fun j l ↦ by
        simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, ud_sub, smul_sub]
        have hs1 : ∑ i, T1.δ j i * (if i = l then T1.f i else 0) = T1.δ j l := by
          rw [Finset.sum_eq_single l (fun i _ hi ↦ by rw [ite_eq_right hi, mul_zero]) (by simp), ite_eq_left rfl, T1.δ_right]
        have hs2 : ∑ i, (if j = i then T1.f j else 0) * T2.δ i l = T2.δ j l := by
          rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [ite_eq_right hi.symm, zero_mul]) (by simp), ite_eq_left rfl, ← hf, T2.δ_left]
        rw [hs1, hs2]
        have hdf : (uAlg R).d (if j = l then T1.f j else 0) = 0 := by
          split_ifs with hjl; exact T1.f_d j; exact ud_zero
        have hg2 : ∑ i, g j i * T2.δ i l = ∑ i, g j i * T1.δ i l := by
          have := h2 j l; simp_rw [mul_sub, Finset.sum_sub_distrib] at this; exact sub_eq_zero.mp this
        have hc := hchain j l
        rw [hdf, smul_zero, zero_sub, hg2,
          show T2.δ j l = (T2.δ j l - T1.δ j l) + T1.δ j l from (sub_add_cancel _ _).symm, hc]; abel }
  let proj : MapData T1 T2 :=
    { φ := fun j i ↦ (if j = i then T1.f j else 0) + g j i
      mem := fun j i ↦ add_mem (by split_ifs with h; subst h; rw [hdeg, sub_self]; exact T1.f_mem j; exact Submodule.zero_mem _)
        (by rw [hdeg]; exact hg_mem j i)
      left := fun j i ↦ by
        rw [hf, mul_add]
        exact congrArg₂ (· + ·) (by split_ifs; exact T1.f_idem j; exact mul_zero _) (hg_L j i)
      right := fun j i ↦ by
        rw [add_mul]
        exact congrArg₂ (· + ·) (by split_ifs with h; subst h; exact T1.f_idem j; exact zero_mul _) (hg_R j i)
      chain := fun j l ↦ by
        simp_rw [mul_add, add_mul, Finset.sum_add_distrib, ud_add, smul_add, hsgn]
        have hs1 : ∑ i, T2.δ j i * (if i = l then T1.f i else 0) = T2.δ j l := by
          rw [Finset.sum_eq_single l (fun i _ hi ↦ by rw [ite_eq_right hi, mul_zero]) (by simp), ite_eq_left rfl, ← hf, T2.δ_right]
        have hs2 : ∑ i, (if j = i then T1.f j else 0) * T1.δ i l = T1.δ j l := by
          rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [ite_eq_right hi.symm, zero_mul]) (by simp), ite_eq_left rfl, T1.δ_left]
        rw [hs1, hs2]
        have hdf : (uAlg R).d (if j = l then T1.f j else 0) = 0 := by
          split_ifs with hjl; exact T1.f_d j; exact ud_zero
        have hg1 : ∑ i, T2.δ j i * g i l = ∑ i, T1.δ j i * g i l := by
          have := h1 j l; simp_rw [sub_mul, Finset.sum_sub_distrib] at this; exact sub_eq_zero.mp this
        have hc := hchain j l
        rw [hdf, smul_zero, zero_add, hg1,
          show T2.δ j l = (T2.δ j l - T1.δ j l) + T1.δ j l from (sub_add_cancel _ _).symm, hc]; abel }
  refine isAcyclic_of_retract_u hT1 inc proj fun j l ↦ ?_
  dsimp only [inc, proj]
  simp_rw [add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [ite_eq_right hi.symm, zero_mul]) (by simp), ite_eq_left rfl,
      Finset.sum_eq_single j (fun i _ hi ↦ by rw [ite_eq_right hi.symm, zero_mul]) (by simp), ite_eq_left rfl,
      Finset.sum_eq_single l (fun i _ hi ↦ by rw [ite_eq_right hi, mul_zero]) (by simp), ite_eq_left rfl,
      hg_L, hg_R, hg_sq, hf]
  split_ifs with hjl
  · subst hjl; rw [T1.f_idem]; abel
  · rw [mul_zero]; abel

end GenericU

/-! ## Section 2: `Pred ∘ Succ` composite twisted complex setup -/

section PSSetup

variable (R : Type) [CommRing R]

/-- Index type for `Pred ∘ Succ`: pairs `(b, a) : PredIdx × SuccIdx` with `a.vert = b.base`. -/
abbrev PSIdx : Type := CompIdx fun (b : PredIdx) (a : SuccIdx) ↦ a.vert = b.base

/-- Helper constructor for `PSIdx`. -/
@[reducible] def mkPS (b : PredIdx) (a : SuccIdx) (h : a.vert = b.base := by rfl) : PSIdx :=
  ⟨(b, a), h⟩

/-- Target vertex `v ∈ Fin 8` of a `PSIdx` generator. -/
@[reducible] def PSIdx.vert (p : PSIdx) : Fin 8 := p.1.1.vert

/-- The `Pred ∘ Succ` composite twisted complex over `uAlg R := p1LocU R true`. -/
abbrev psData (D : PredData R) : Data (uAlg R) PSIdx :=
  p1CompPSData R (p1PredData R D) PredIdx.base (fun _ ↦ rfl)

/-- Helper: `(psData R D).δ j i` when `j.1.1.vert ≠ i.1.1.vert` is `0`. -/
lemma ps_δ_eq_zero_of_ne_vert (D : PredData R) {j i : PSIdx} (hne : j.vert ≠ i.vert) :
    (psData R D).δ j i = 0 := by
  change succVal R (p1PredDelta R D j.1.1 i.1.1) j.1.2 i.1.2 +
    (if j.1.1 = i.1.1 then TwistCol.sgn (p1PredData R D) i.1.1 • p1U R (p1SuccDelta R true j.1.2 i.1.2) else 0) = 0
  rw [p1PredDelta_vert R D j.1.1 i.1.1 hne, succVal_zero, ite_eq_right (fun h ↦ hne (congrArg PredIdx.vert h)),
    add_zero]

/-- Vertex-`v` summand of `psData R D` (independent of `σ`!). -/
def psVertSub (D : PredData R) (v : Fin 8) : Data (uAlg R) { g : PSIdx // g.vert = v } :=
  subData (psData R D) (fun g ↦ g.vert = v)
    (fun j i hj hi ↦ ps_δ_eq_zero_of_ne_vert R D (fun h ↦ hi (h ▸ hj)))

/-- `psData.δ` when `j.1.1 = i.1.1`. -/
lemma ps_δ_eq_b (D : PredData R) (b : PredIdx) (a' a : SuccIdx)
    (h' : a'.vert = b.base) (h : a.vert = b.base) :
    (psData R D).δ (mkPS b a' h') (mkPS b a h) =
      ((b.deg).negOnePow : ℤ) • p1U R (p1SuccDelta R true a' a) := by
  have hd0 : p1PredDelta R D b b = 0 := by
    cases b with | r0q j | r0qr j => fin_cases j <;> rfl | _ => first | rfl | exact p1V_zero R
  change succVal R (p1PredDelta R D b b) a' a +
    (if b = b then ((b.deg).negOnePow : ℤ) • p1U R (p1SuccDelta R true a' a) else 0) = _
  rw [hd0, succVal_zero, ite_eq_left rfl, zero_add]

/-- `psData.δ` when `j.1.1 ≠ i.1.1`. -/
lemma ps_δ_ne_b (D : PredData R) {b' b : PredIdx} (hne : b' ≠ b) (a' a : SuccIdx)
    (h' : a'.vert = b'.base) (h : a.vert = b.base) :
    (psData R D).δ (mkPS b' a' h') (mkPS b a h) =
      succVal R (p1PredDelta R D b' b) a' a := by
  change succVal R (p1PredDelta R D b' b) a' a +
    (if b' = b then _ else 0) = _
  rw [ite_eq_right hne, add_zero]

/-- Clean evaluation of `succVal (p1V (at_ R) * y) .e i`. -/
lemma succVal_t_mul_e {R : Type} [CommRing R] (y : (vAlg R).A) (i : SuccIdx) :
    succVal R (p1V R (at_ R) * y) .e i = p1U R (at_ R) * succVal R y .h i := by
  rw [succVal_t_mul, ite_eq_left rfl]

/-- Clean evaluation of `succVal (predQ0/1/V k .q0r)` at `.h .q1r`, `.h .q1x`, `.h .q1y`. -/
lemma succVal_predQ0_q0r (D : PredData R) (C : PredSuccDivCompare R D) (k : Fin 3) :
    succVal R (predQ0 R D.zero k .q0r) .h .q1r =
      p1U R (aq0 R k) + (if k = 0 then (uAlg R).d C.kq0 else 0) ∧
    succVal R (predQ0 R D.zero k .q0r) .h .q1x =
      (if k = 0 then (uAlg R).d C.lq0 - C.kq0 * p1U R (yQ R) else 0) ∧
    (k = 1 → succVal R (predQ0 R D.zero k .q0r) .h .q1y = -p1U R (aq0R R 0)) ∧
    (k = 2 → succVal R (predQ0 R D.zero k .q0r) .h .q1y = -p1U R (aq0R R 1)) := by
  fin_cases k
  · change succVal R D.zero.q0.h₇ .h .q1r = p1U R (aq0 R 0) + (if (0 : Fin 3) = 0 then _ else _) ∧
      succVal R D.zero.q0.h₇ .h .q1x = (if (0 : Fin 3) = 0 then _ else _) ∧ ((0 : Fin 3) = 1 → _) ∧ ((0 : Fin 3) = 2 → _)
    refine ⟨by rw [if_pos rfl, C.d_kq0]; abel, by rw [if_pos rfl, C.d_lq0]; abel, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
  · have h : ∀ i, succVal R (predQ0 R D.zero 1 .q0r) .h i =
        -p1U R (sVal R (succQ0R (withPin := true) R 0) .h i) := fun i ↦ by
      change succVal R (-p1V R (aq0R R 0)) .h i = _
      rw [succVal_neg, succVal_pA (.qR 0 0) rfl]; rfl
    change succVal R (predQ0 R D.zero 1 .q0r) .h .q1r = p1U R (aq0 R 1) + (if (1 : Fin 3) = 0 then _ else _) ∧
      succVal R (predQ0 R D.zero 1 .q0r) .h .q1x = (if (1 : Fin 3) = 0 then _ else _) ∧
      ((1 : Fin 3) = 1 → succVal R (predQ0 R D.zero 1 .q0r) .h .q1y = _) ∧ ((1 : Fin 3) = 2 → _)
    refine ⟨by rw [h, succQ0R, sVal_add, val_sSingle, val_sSingle]; simp [p1u_neg, eP1_mul_left R (c0_aq0 R 1).spec 5, mul_eP1_right R (c0_aq0 R 1).spec 6],
      by rw [h, succQ0R, sVal_add, val_sSingle, val_sSingle]; simp [p1u_zero],
      fun _ ↦ by rw [h, succQ0R, sVal_add, val_sSingle, val_sSingle]; simp [eP1_mul_left R (HasSpec.ofLabel R (.qR 0 0) rfl) 5, mul_eP1_right R (HasSpec.ofLabel R (.qR 0 0) rfl) 7], fun h ↦ absurd h (by decide)⟩
  · have h : ∀ i, succVal R (predQ0 R D.zero 2 .q0r) .h i =
        -p1U R (sVal R (succQ0R (withPin := true) R 1) .h i) := fun i ↦ by
      change succVal R (-p1V R (aq0R R 1)) .h i = _
      rw [succVal_neg, succVal_pA (.qR 0 1) rfl]; rfl
    change succVal R (predQ0 R D.zero 2 .q0r) .h .q1r = p1U R (aq0 R 2) + (if (2 : Fin 3) = 0 then _ else _) ∧
      succVal R (predQ0 R D.zero 2 .q0r) .h .q1x = (if (2 : Fin 3) = 0 then _ else _) ∧
      ((2 : Fin 3) = 1 → _) ∧ ((2 : Fin 3) = 2 → succVal R (predQ0 R D.zero 2 .q0r) .h .q1y = _)
    refine ⟨by rw [h, succQ0R, sVal_add, val_sSingle, val_sSingle]; simp [p1u_neg, eP1_mul_left R (c0_aq0 R 2).spec 5, mul_eP1_right R (c0_aq0 R 2).spec 6],
      by rw [h, succQ0R, sVal_add, val_sSingle, val_sSingle]; simp [p1u_zero],
      fun h ↦ absurd h (by decide), fun _ ↦ by rw [h, succQ0R, sVal_add, val_sSingle, val_sSingle]; simp [eP1_mul_left R (HasSpec.ofLabel R (.qR 0 1) rfl) 5, mul_eP1_right R (HasSpec.ofLabel R (.qR 0 1) rfl) 7]⟩

lemma succVal_predQ1_q0r (D : PredData R) (C : PredSuccDivCompare R D) (k : Fin 3) :
    succVal R (predQ1 R D.inf k .q0r) .h .q1r =
      p1U R (aq1 R k) + (if k = 2 then (uAlg R).d C.kq1 else 0) ∧
    succVal R (predQ1 R D.inf k .q0r) .h .q1y =
      (if k = 2 then (uAlg R).d C.lq1 + C.kq1 * p1U R (xQ R) else 0) ∧
    (k = 0 → succVal R (predQ1 R D.inf k .q0r) .h .q1x = -p1U R (aq1R R 0)) ∧
    (k = 1 → succVal R (predQ1 R D.inf k .q0r) .h .q1x = -p1U R (aq1R R 1)) := by
  fin_cases k
  · have h : ∀ i, succVal R (predQ1 R D.inf 0 .q0r) .h i =
        -p1U R (sVal R (succQ1R (withPin := true) R 0) .h i) := fun i ↦ by
      change succVal R (-p1V R (aq1R R 0)) .h i = _
      rw [succVal_neg, succVal_pA (.qR 1 0) rfl]; rfl
    change succVal R (predQ1 R D.inf 0 .q0r) .h .q1r = p1U R (aq1 R 0) + (if (0 : Fin 3) = 2 then _ else _) ∧
      succVal R (predQ1 R D.inf 0 .q0r) .h .q1y = (if (0 : Fin 3) = 2 then _ else _) ∧
      ((0 : Fin 3) = 0 → succVal R (predQ1 R D.inf 0 .q0r) .h .q1x = _) ∧ ((0 : Fin 3) = 1 → _)
    refine ⟨by rw [h, succQ1R, sVal_add, val_sSingle, val_sSingle]; simp [p1u_neg, eP1_mul_left R (c0_aq1 R 0).spec 5, mul_eP1_right R (c0_aq1 R 0).spec 6],
      by rw [h, succQ1R, sVal_add, val_sSingle, val_sSingle]; simp [p1u_zero],
      fun _ ↦ by rw [h, succQ1R, sVal_add, val_sSingle, val_sSingle]; simp [eP1_mul_left R (HasSpec.ofLabel R (.qR 1 0) rfl) 5, mul_eP1_right R (HasSpec.ofLabel R (.qR 1 0) rfl) 7], fun h ↦ absurd h (by decide)⟩
  · have h : ∀ i, succVal R (predQ1 R D.inf 1 .q0r) .h i =
        -p1U R (sVal R (succQ1R (withPin := true) R 1) .h i) := fun i ↦ by
      change succVal R (-p1V R (aq1R R 1)) .h i = _
      rw [succVal_neg, succVal_pA (.qR 1 1) rfl]; rfl
    change succVal R (predQ1 R D.inf 1 .q0r) .h .q1r = p1U R (aq1 R 1) + (if (1 : Fin 3) = 2 then _ else _) ∧
      succVal R (predQ1 R D.inf 1 .q0r) .h .q1y = (if (1 : Fin 3) = 2 then _ else _) ∧
      ((1 : Fin 3) = 0 → _) ∧ ((1 : Fin 3) = 1 → succVal R (predQ1 R D.inf 1 .q0r) .h .q1x = _)
    refine ⟨by rw [h, succQ1R, sVal_add, val_sSingle, val_sSingle]; simp [p1u_neg, eP1_mul_left R (c0_aq1 R 1).spec 5, mul_eP1_right R (c0_aq1 R 1).spec 6],
      by rw [h, succQ1R, sVal_add, val_sSingle, val_sSingle]; simp [p1u_zero],
      fun h ↦ absurd h (by decide), fun _ ↦ by rw [h, succQ1R, sVal_add, val_sSingle, val_sSingle]; simp [eP1_mul_left R (HasSpec.ofLabel R (.qR 1 1) rfl) 5, mul_eP1_right R (HasSpec.ofLabel R (.qR 1 1) rfl) 7]⟩
  · change succVal R (-D.inf.q1.h₇) .h .q1r = p1U R (aq1 R 2) + (if (2 : Fin 3) = 2 then _ else _) ∧
      succVal R (-D.inf.q1.h₇) .h .q1y = (if (2 : Fin 3) = 2 then _ else _) ∧ ((2 : Fin 3) = 0 → _) ∧ ((2 : Fin 3) = 1 → _)
    refine ⟨by rw [if_pos rfl, C.d_kq1, succVal_neg]; abel, by rw [if_pos rfl, C.d_lq1, succVal_neg]; abel, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩

lemma succVal_predV_q0r (D : PredData R) (C : PredSuccDivCompare R D) (k : Fin 4) :
    succVal R (predV R D.zero k .q0r) .h .q1r =
      p1U R (aV R k) + (if k = 0 then (uAlg R).d C.kv else 0) ∧
    succVal R (predV R D.zero k .q0r) .h .q1x =
      (if k = 0 then (uAlg R).d C.lv - C.kv * p1U R (yQ R) else 0) ∧
    (k = 1 → succVal R (predV R D.zero k .q0r) .h .q1y = -p1U R (aVR R 0)) ∧
    (k = 2 → succVal R (predV R D.zero k .q0r) .h .q1y = -p1U R (aVR R 1)) ∧
    (k = 3 → succVal R (predV R D.zero k .q0r) .h .q1y = -p1U R (aVR R 2)) := by
  fin_cases k
  · change succVal R D.zero.v.h₇ .h .q1r = p1U R (aV R 0) + (if (0 : Fin 4) = 0 then _ else _) ∧
      succVal R D.zero.v.h₇ .h .q1x = (if (0 : Fin 4) = 0 then _ else _) ∧
      ((0 : Fin 4) = 1 → _) ∧ ((0 : Fin 4) = 2 → _) ∧ ((0 : Fin 4) = 3 → _)
    refine ⟨by rw [if_pos rfl, C.d_kv]; abel, by rw [if_pos rfl, C.d_lv]; abel, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
  · have h : ∀ i, succVal R (predV R D.zero 1 .q0r) .h i =
        -p1U R (sVal R (succVR (withPin := true) R 0) .h i) := fun i ↦ by
      change succVal R (-p1V R (aVR R 0)) .h i = _; rw [succVal_neg, succVal_pA (.vzR 0 0) rfl]; rfl
    change succVal R (predV R D.zero 1 .q0r) .h .q1r = p1U R (aV R 1) + (if (1 : Fin 4) = 0 then _ else _) ∧
      succVal R (predV R D.zero 1 .q0r) .h .q1x = (if (1 : Fin 4) = 0 then _ else _) ∧
      ((1 : Fin 4) = 1 → succVal R (predV R D.zero 1 .q0r) .h .q1y = _) ∧ ((1 : Fin 4) = 2 → _) ∧ ((1 : Fin 4) = 3 → _)
    refine ⟨by rw [h, succVR, sVal_add, val_sSingle, val_sSingle]; simp [p1u_neg, eP1_mul_left R (c0_aV R 1).spec 5, mul_eP1_right R (c0_aV R 1).spec 6],
      by rw [h, succVR, sVal_add, val_sSingle, val_sSingle]; simp [p1u_zero],
      fun _ ↦ by rw [h, succVR, sVal_add, val_sSingle, val_sSingle]; simp [eP1_mul_left R (HasSpec.ofLabel R (.vzR 0 0) rfl) 5, mul_eP1_right R (HasSpec.ofLabel R (.vzR 0 0) rfl) 7], fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
  · have h : ∀ i, succVal R (predV R D.zero 2 .q0r) .h i =
        -p1U R (sVal R (succVR (withPin := true) R 1) .h i) := fun i ↦ by
      change succVal R (-p1V R (aVR R 1)) .h i = _; rw [succVal_neg, succVal_pA (.vzR 0 1) rfl]; rfl
    change succVal R (predV R D.zero 2 .q0r) .h .q1r = p1U R (aV R 2) + (if (2 : Fin 4) = 0 then _ else _) ∧
      succVal R (predV R D.zero 2 .q0r) .h .q1x = (if (2 : Fin 4) = 0 then _ else _) ∧
      ((2 : Fin 4) = 1 → _) ∧ ((2 : Fin 4) = 2 → succVal R (predV R D.zero 2 .q0r) .h .q1y = _) ∧ ((2 : Fin 4) = 3 → _)
    refine ⟨by rw [h, succVR, sVal_add, val_sSingle, val_sSingle]; simp [p1u_neg, eP1_mul_left R (c0_aV R 2).spec 5, mul_eP1_right R (c0_aV R 2).spec 6],
      by rw [h, succVR, sVal_add, val_sSingle, val_sSingle]; simp [p1u_zero],
      fun h ↦ absurd h (by decide), fun _ ↦ by rw [h, succVR, sVal_add, val_sSingle, val_sSingle]; simp [eP1_mul_left R (HasSpec.ofLabel R (.vzR 0 1) rfl) 5, mul_eP1_right R (HasSpec.ofLabel R (.vzR 0 1) rfl) 7], fun h ↦ absurd h (by decide)⟩
  · have h : ∀ i, succVal R (predV R D.zero 3 .q0r) .h i =
        -p1U R (sVal R (succVR (withPin := true) R 2) .h i) := fun i ↦ by
      change succVal R (-p1V R (aVR R 2)) .h i = _; rw [succVal_neg, succVal_pA (.vzR 0 2) rfl]; rfl
    change succVal R (predV R D.zero 3 .q0r) .h .q1r = p1U R (aV R 3) + (if (3 : Fin 4) = 0 then _ else _) ∧
      succVal R (predV R D.zero 3 .q0r) .h .q1x = (if (3 : Fin 4) = 0 then _ else _) ∧
      ((3 : Fin 4) = 1 → _) ∧ ((3 : Fin 4) = 2 → _) ∧ ((3 : Fin 4) = 3 → succVal R (predV R D.zero 3 .q0r) .h .q1y = _)
    refine ⟨by rw [h, succVR, sVal_add, val_sSingle, val_sSingle]; simp [p1u_neg, eP1_mul_left R (c0_aV R 3).spec 5, mul_eP1_right R (c0_aV R 3).spec 6],
      by rw [h, succVR, sVal_add, val_sSingle, val_sSingle]; simp [p1u_zero],
      fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ by rw [h, succVR, sVal_add, val_sSingle, val_sSingle]; simp [eP1_mul_left R (HasSpec.ofLabel R (.vzR 0 2) rfl) 5, mul_eP1_right R (HasSpec.ofLabel R (.vzR 0 2) rfl) 7]⟩

end PSSetup

/-! ## Section 3: Vertex 3 (`R₁`) augmentation `psPi3` and acyclicity -/

section Vertex3

variable (R : Type) [CommRing R] (D : PredData R) (C : PredSuccDivCompare R D)

/-- Clean 15-element enum for vertex `3` of `PSIdx`. -/
inductive PS3Idx : Type
  | a (k : Fin 3) | b (k : Fin 3) | c (k : Fin 4) | qr | qx | qy | qrx | qry
  deriving DecidableEq

def ps3All : List PS3Idx :=
  [.a 0, .a 1, .a 2, .b 0, .b 1, .b 2, .c 0, .c 1, .c 2, .c 3, .qr, .qx, .qy, .qrx, .qry]

instance : Fintype PS3Idx :=
  Fintype.ofList ps3All fun i ↦ by cases i with | a k | b k => fin_cases k <;> decide | c k => fin_cases k <;> decide | _ => decide

def ps3ToSub : PS3Idx → { g : PSIdx // g.vert = 3 }
  | .a k => ⟨mkPS (.r1a k) .e, rfl⟩
  | .b k => ⟨mkPS (.r1b k) .e, rfl⟩
  | .c k => ⟨mkPS (.r1c k) .e, rfl⟩
  | .qr => ⟨mkPS .r1qr .q1r, rfl⟩
  | .qx => ⟨mkPS .r1qx .q0, rfl⟩
  | .qy => ⟨mkPS .r1qy .q0, rfl⟩
  | .qrx => ⟨mkPS .r1qr .q1x, rfl⟩
  | .qry => ⟨mkPS .r1qr .q1y, rfl⟩

def ps3Equiv : PS3Idx ≃ { g : PSIdx // g.vert = 3 } where
  toFun := ps3ToSub
  invFun p := match p with
    | ⟨⟨(.r1a k, .e), _⟩, _⟩ => .a k
    | ⟨⟨(.r1b k, .e), _⟩, _⟩ => .b k
    | ⟨⟨(.r1c k, .e), _⟩, _⟩ => .c k
    | ⟨⟨(.r1qr, .q1r), _⟩, _⟩ => .qr
    | ⟨⟨(.r1qx, .q0), _⟩, _⟩ => .qx
    | ⟨⟨(.r1qy, .q0), _⟩, _⟩ => .qy
    | ⟨⟨(.r1qr, .q1x), _⟩, _⟩ => .qrx
    | ⟨⟨(.r1qr, .q1y), _⟩, _⟩ => .qry
    | _ => .qr
  left_inv i := by cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨⟨b, a⟩, hab⟩, hbv⟩
    cases b <;> cases a <;> simp [PSIdx.vert, PredIdx.vert, PredIdx.base, SuccIdx.vert] at hab hbv ⊢
    all_goals rfl

abbrev ps3T : Data (uAlg R) PS3Idx := reindex (psVertSub R D 3) ps3Equiv

/-- Core 11-element enum for `PS3Idx` after splitting off the 2 `Q`-tail pairs. -/
inductive PS3Core : Type
  | a (k : Fin 3) | b (k : Fin 3) | c (k : Fin 4) | qr
  deriving DecidableEq

def ps3CoreAll : List PS3Core :=
  [.a 0, .a 1, .a 2, .b 0, .b 1, .b 2, .c 0, .c 1, .c 2, .c 3, .qr]

instance : Fintype PS3Core :=
  Fintype.ofList ps3CoreAll fun i ↦ by cases i with | a k | b k => fin_cases k <;> decide | c k => fin_cases k <;> decide | _ => decide

def ps3CoreToIdx : PS3Core → PS3Idx
  | .a k => .a k | .b k => .b k | .c k => .c k | .qr => .qr

/-- Core entries of `psPi3` (on the 11 non-tail indices). -/
def psPi3Core : PS3Idx → (uAlg R).A
  | .a k => p1U R (aa R k)
  | .b k => p1U R (ab R k)
  | .c k => p1U R (ac R k)
  | .qr => -p1U R (ar2 R) - p1U R (aa R 0 * at_ R) * C.kq0 -
      p1U R (ab R 2 * at_ R) * C.kq1 + p1U R (ac R 0 * at_ R) * C.kv
  | _ => 0

/-- Full 15-element augmentation `psPi3Val : PS3Idx → (uAlg R).A` (defining `.qx` and `.qy`
automatically to cancel `.qry` and `.qrx`). -/
def psPi3Val : PS3Idx → (uAlg R).A
  | .qx => ∑ i : PS3Core, psPi3Core R D C (ps3CoreToIdx i) * (ps3T R D).δ (ps3CoreToIdx i) .qry
  | .qy => -(∑ i : PS3Core, psPi3Core R D C (ps3CoreToIdx i) * (ps3T R D).δ (ps3CoreToIdx i) .qrx)
  | i => psPi3Core R D C i

private lemma ps3_δ_core_qr (j : PS3Idx) :
    (ps3T R D).δ j .qr =
      match j with
      | .a k => -(p1U R (at_ R * aq0 R k) + if k = 0 then p1U R (at_ R) * (uAlg R).d C.kq0 else 0)
      | .b k => -(p1U R (at_ R * aq1 R k) + if k = 2 then p1U R (at_ R) * (uAlg R).d C.kq1 else 0)
      | .c k => p1U R (at_ R * aV R k) + if k = 0 then p1U R (at_ R) * (uAlg R).d C.kv else 0
      | _ => 0 := by
  cases j with
  | a k =>
    change (psData R D).δ (mkPS (.r1a k) .e) (mkPS .r1qr .q1r) = _
    rw [ps_δ_ne_b R D (by intro h; cases h)]; simp only [p1PredDelta, succVal_neg, succVal_t_mul_e,
      (succVal_predQ0_q0r R D C k).1, mul_add, p1u_mul, mul_ite, mul_zero]
  | b k =>
    change (psData R D).δ (mkPS (.r1b k) .e) (mkPS .r1qr .q1r) = _
    rw [ps_δ_ne_b R D (by intro h; cases h)]; simp only [p1PredDelta, succVal_neg, succVal_t_mul_e,
      (succVal_predQ1_q0r R D C k).1, mul_add, p1u_mul, mul_ite, mul_zero]
  | c k =>
    change (psData R D).δ (mkPS (.r1c k) .e) (mkPS .r1qr .q1r) = _
    rw [ps_δ_ne_b R D (by intro h; cases h)]; simp only [p1PredDelta, succVal_t_mul_e,
      (succVal_predV_q0r R D C k).1, mul_add, p1u_mul, mul_ite, mul_zero]
  | qr =>
    change (psData R D).δ (mkPS .r1qr .q1r) (mkPS .r1qr .q1r) = 0
    rw [ps_δ_eq_b]; simp [p1SuccDelta, p1u_zero]
  | qx =>
    change (psData R D).δ (mkPS .r1qx .q0) (mkPS .r1qr .q1r) = 0
    rw [ps_δ_ne_b R D (by decide)]; simp only [p1PredDelta, succVal_neg, succVal_of_sMat succHom_yQ,
      val_sSingle, reduceCtorEq, and_false, ↓reduceIte, p1u_zero, neg_zero]
  | qy =>
    change (psData R D).δ (mkPS .r1qy .q0) (mkPS .r1qr .q1r) = 0
    rw [ps_δ_ne_b R D (by decide)]; simp only [p1PredDelta, succVal_of_sMat succHom_xQ,
      val_sSingle, reduceCtorEq, and_false, ↓reduceIte, p1u_zero]
  | qrx =>
    change (psData R D).δ (mkPS .r1qr .q1x) (mkPS .r1qr .q1r) = 0
    rw [ps_δ_eq_b]; simp [p1SuccDelta, p1u_zero]
  | qry =>
    change (psData R D).δ (mkPS .r1qr .q1y) (mkPS .r1qr .q1r) = 0
    rw [ps_δ_eq_b]; simp [p1SuccDelta, p1u_zero]

private lemma ps3_δ_zero_b {D : PredData R} (b : PredIdx) (a' a : SuccIdx)
    (h' : a'.vert = b.base) (h : a.vert = b.base)
    (h0 : p1SuccDelta R true a' a = 0) :
    (psData R D).δ (mkPS b a' h') (mkPS b a h) = 0 := by
  rw [ps_δ_eq_b, h0, p1u_zero, smul_zero]

private lemma ps3_δ_zero_ne {D : PredData R} {b' b : PredIdx} (hne : b' ≠ b)
    (a' a : SuccIdx) (h' : a'.vert = b'.base) (h : a.vert = b.base)
    (h0 : p1PredDelta R D b' b = 0) :
    (psData R D).δ (mkPS b' a' h') (mkPS b a h) = 0 := by
  rw [ps_δ_ne_b R D hne, h0, succVal_zero]

private lemma ps3_δ_to_tail (j : PS3Idx) (i : PS3Idx) :
    (i = .qx ∨ i = .qy ∨ i = .qrx ∨ i = .qry) →
    (j = .qx ∨ j = .qy ∨ j = .qrx ∨ j = .qry) →
    (ps3T R D).δ j i =
      if j = .qx ∧ i = .qry then -eU R 7
      else if j = .qy ∧ i = .qrx then eU R 7
      else 0 := by
  have hyq : ∀ a, succVal R (-p1V R (yQ R)) .q0 a = if a = .q1y then -eU R 7 else 0 := fun a ↦ by
    rw [succVal_neg, succVal_of_sMat succHom_yQ, val_sSingle]
    cases a <;> simp [SuccIdx.base, eP1_idem, p1u_zero]
  have hxq : ∀ a, succVal R (p1V R (xQ R)) .q0 a = if a = .q1x then eU R 7 else 0 := fun a ↦ by
    rw [succVal_of_sMat succHom_xQ, val_sSingle]
    cases a <;> simp [SuccIdx.base, eP1_idem, p1u_zero]
  rintro (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl)
  all_goals dsimp only [ps3T, psVertSub, reindex, subData, ps3Equiv, Equiv.coe_fn_mk, ps3ToSub]
  all_goals first
    | (rw [ps_δ_eq_b]; simp [p1SuccDelta, p1u_zero])
    | (rw [ps_δ_ne_b R D (by intro h; cases h)]; simp [p1PredDelta, succVal_zero, hyq, hxq])

private lemma ps3_δ_col_E (j : PS3Idx) (i : PS3Idx) (hi : i = .a 0 ∨ i = .a 1 ∨ i = .a 2 ∨
    i = .b 0 ∨ i = .b 1 ∨ i = .b 2 ∨ i = .c 0 ∨ i = .c 1 ∨ i = .c 2 ∨ i = .c 3) :
    (ps3T R D).δ j i = 0 := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases j with
  | a k | b k | c k =>
    fin_cases k
    all_goals dsimp only [ps3T, psVertSub, reindex, subData, ps3Equiv, Equiv.coe_fn_mk, ps3ToSub]
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | (rw [ps_δ_eq_b]; simp [p1SuccDelta, p1u_zero])
      | (rw [ps_δ_ne_b R D (by decide)]; simp [p1PredDelta, succVal_zero])
  | qr | qx | qy | qrx | qry =>
    dsimp only [ps3T, psVertSub, reindex, subData, ps3Equiv, Equiv.coe_fn_mk, ps3ToSub]
    rw [ps_δ_ne_b R D (by intro h; cases h)]; simp [p1PredDelta, succVal_zero]

private lemma ps3_sum_univ (f : PS3Idx → (uAlg R).A) :
    ∑ i : PS3Idx, f i = (∑ i : PS3Core, f (ps3CoreToIdx i)) + f .qx + f .qy + f .qrx + f .qry := by
  change (ps3All.map f).sum = (ps3CoreAll.map (fun i ↦ f (ps3CoreToIdx i))).sum + _ + _ + _ + _
  simp [ps3All, ps3CoreAll, ps3CoreToIdx]; abel

private lemma ps3_core_sum (f : PS3Core → (uAlg R).A) :
    ∑ i : PS3Core, f i =
      f (.a 0) + f (.a 1) + f (.a 2) + f (.b 0) + f (.b 1) + f (.b 2) +
      f (.c 0) + f (.c 1) + f (.c 2) + f (.c 3) + f .qr := by
  change (ps3CoreAll.map f).sum = _; simp [ps3CoreAll]; abel

lemma psPi3_spec (i : PS3Idx) :
    USpec R 3 ((ps3T R D).f i |> fun _ ↦ (ps3Equiv i).1.1.2.base) ((ps3T R D).deg i) (psPi3Val R D C i) := by
  have hcore : ∀ c : PS3Core, USpec R 3 (ps3Equiv (ps3CoreToIdx c)).1.1.2.base
      ((ps3T R D).deg (ps3CoreToIdx c)) (psPi3Core R D C (ps3CoreToIdx c)) := by
    intro c; cases c with
    | a k => exact USpec.ofC0 (c0_aa R k)
    | b k => exact USpec.ofC0 (c0_ab R k)
    | c k => exact USpec.ofC0 (c0_ac R k)
    | qr =>
      exact (((USpec.ofHS (HasSpec.ofLabel R .rel2 rfl)).neg.sub
        (((USpec.ofC0 ((c0_aa R 0).mul (c0_t R))).mul C.kq0_spec).cast_deg (by decide))).sub
        (((USpec.ofC0 ((c0_ab R 2).mul (c0_t R))).mul C.kq1_spec).cast_deg (by decide))).add
        (((USpec.ofC0 ((c0_ac R 0).mul (c0_t R))).mul C.kv_spec).cast_deg (by decide))
  cases i with
  | a k => exact hcore (.a k)
  | b k => exact hcore (.b k)
  | c k => exact hcore (.c k)
  | qr => exact hcore .qr
  | qrx | qry => exact USpec.zero
  | qx =>
    refine ⟨by simp only [psPi3Val, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by rw [← mul_assoc, (hcore c).left],
      by simp only [psPi3Val, Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ ↦ by rw [mul_assoc]; exact congrArg _ ((ps3T R D).δ_right _ .qry),
      Submodule.sum_mem _ fun c _ ↦ ?_⟩
    have hm := SetLike.mul_mem_graded (hcore c).mem ((ps3T R D).δ_mem (ps3CoreToIdx c) .qry)
    exact (by rwa [show (ps3T R D).deg (ps3CoreToIdx c) + ((ps3T R D).deg .qry - (ps3T R D).deg (ps3CoreToIdx c) + 1) = -1 by
      change _ + (-2 - _ + 1) = -1; ring] at hm)
  | qy =>
    refine USpec.neg ⟨by simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by rw [← mul_assoc, (hcore c).left],
      by simp only [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ ↦ by rw [mul_assoc]; exact congrArg _ ((ps3T R D).δ_right _ .qrx),
      Submodule.sum_mem _ fun c _ ↦ ?_⟩
    have hm := SetLike.mul_mem_graded (hcore c).mem ((ps3T R D).δ_mem (ps3CoreToIdx c) .qrx)
    exact (by rwa [show (ps3T R D).deg (ps3CoreToIdx c) + ((ps3T R D).deg .qrx - (ps3T R D).deg (ps3CoreToIdx c) + 1) = -1 by
      change _ + (-2 - _ + 1) = -1; ring] at hm)

set_option maxHeartbeats 800000 in
/-- The augmentation `psPi3 : psVertSub R D 3 ⟶ idemUData R 3`. -/
def psPi3 : MapData (psVertSub R D 3) (idemUData R 3) where
  φ _ g := psPi3Val R D C (ps3Equiv.symm g)
  mem _ g := by
    have h := (psPi3_spec R D C (ps3Equiv.symm g)).mem
    rw [show (ps3T R D).deg (ps3Equiv.symm g) = (psVertSub R D 3).deg g from by
      simp [ps3T, reindex]] at h
    change psPi3Val R D C (ps3Equiv.symm g) ∈ (uAlg R).grading ((psVertSub R D 3).deg g - 0)
    rwa [sub_zero]
  left _ g := (psPi3_spec R D C (ps3Equiv.symm g)).left
  right _ g := by
    have h := (psPi3_spec R D C (ps3Equiv.symm g)).right
    rwa [show eU R (ps3Equiv (ps3Equiv.symm g)).1.1.2.base = (psVertSub R D 3).f g from by
      rw [Equiv.apply_symm_apply]; rfl] at h
  chain _ g := by
    rw [Fintype.sum_unique, ← Equiv.sum_comp ps3Equiv]
    have h1 : ∀ j : PS3Idx, (uAlg R).d (psPi3Val R D C j) = ∑ i : PS3Idx, psPi3Val R D C i * (ps3T R D).δ i j := by
      have hcore_d : ∀ j : PS3Idx, (j = .a 0 ∨ j = .a 1 ∨ j = .a 2 ∨ j = .b 0 ∨ j = .b 1 ∨ j = .b 2 ∨
          j = .c 0 ∨ j = .c 1 ∨ j = .c 2 ∨ j = .c 3 ∨ j = .qr ∨ j = .qrx ∨ j = .qry) →
          (uAlg R).d (psPi3Val R D C j) = ∑ i : PS3Idx, psPi3Val R D C i * (ps3T R D).δ i j := by
        intro j hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (UClosed0.ofC0 (c0_aa R 0)).closed.trans (Finset.sum_eq_zero fun i _ ↦ by rw [ps3_δ_col_E R D i _ (by simp), mul_zero]).symm
        · exact (UClosed0.ofC0 (c0_aa R 1)).closed.trans (Finset.sum_eq_zero fun i _ ↦ by rw [ps3_δ_col_E R D i _ (by simp), mul_zero]).symm
        · exact (UClosed0.ofC0 (c0_aa R 2)).closed.trans (Finset.sum_eq_zero fun i _ ↦ by rw [ps3_δ_col_E R D i _ (by simp), mul_zero]).symm
        · exact (UClosed0.ofC0 (c0_ab R 0)).closed.trans (Finset.sum_eq_zero fun i _ ↦ by rw [ps3_δ_col_E R D i _ (by simp), mul_zero]).symm
        · exact (UClosed0.ofC0 (c0_ab R 1)).closed.trans (Finset.sum_eq_zero fun i _ ↦ by rw [ps3_δ_col_E R D i _ (by simp), mul_zero]).symm
        · exact (UClosed0.ofC0 (c0_ab R 2)).closed.trans (Finset.sum_eq_zero fun i _ ↦ by rw [ps3_δ_col_E R D i _ (by simp), mul_zero]).symm
        · exact (UClosed0.ofC0 (c0_ac R 0)).closed.trans (Finset.sum_eq_zero fun i _ ↦ by rw [ps3_δ_col_E R D i _ (by simp), mul_zero]).symm
        · exact (UClosed0.ofC0 (c0_ac R 1)).closed.trans (Finset.sum_eq_zero fun i _ ↦ by rw [ps3_δ_col_E R D i _ (by simp), mul_zero]).symm
        · exact (UClosed0.ofC0 (c0_ac R 2)).closed.trans (Finset.sum_eq_zero fun i _ ↦ by rw [ps3_δ_col_E R D i _ (by simp), mul_zero]).symm
        · exact (UClosed0.ofC0 (c0_ac R 3)).closed.trans (Finset.sum_eq_zero fun i _ ↦ by rw [ps3_δ_col_E R D i _ (by simp), mul_zero]).symm
        · rw [ps3_sum_univ]; simp only [ps3_δ_core_qr R D C, mul_zero, add_zero, ps3_core_sum, psPi3Val, psPi3Core,
            ps3CoreToIdx, ud_add, ud_sub, ud_neg, p1u_d, dP1_ar2, dot3, dot4,
            ud_mul0_cl (UClosed0.ofC0 ((c0_aa R 0).mul (c0_t R))).spec.mem (UClosed0.ofC0 ((c0_aa R 0).mul (c0_t R))).closed,
            ud_mul0_cl (UClosed0.ofC0 ((c0_ab R 2).mul (c0_t R))).spec.mem (UClosed0.ofC0 ((c0_ab R 2).mul (c0_t R))).closed,
            ud_mul0_cl (UClosed0.ofC0 ((c0_ac R 0).mul (c0_t R))).spec.mem (UClosed0.ofC0 ((c0_ac R 0).mul (c0_t R))).closed,
            Fin.isValue, Fin.reduceEq, ↓reduceIte]
          simp only [p1u_add, p1u_sub, p1u_mul, mul_add, mul_neg, mul_assoc]
          abel
        · rw [ps3_sum_univ]
          have ht := ps3_δ_to_tail R D
          rw [ht .qx .qrx (by simp) (by simp), ht .qy .qrx (by simp) (by simp),
              ht .qrx .qrx (by simp) (by simp), ht .qry .qrx (by simp) (by simp)]
          simp only [reduceCtorEq, false_and, and_false, and_self, ↓reduceIte, mul_zero, add_zero]
          have hcore_eq : ∀ c : PS3Core, psPi3Val R D C (ps3CoreToIdx c) = psPi3Core R D C (ps3CoreToIdx c) := fun c ↦ by
            cases c <;> rfl
          simp_rw [hcore_eq]
          have hr : psPi3Val R D C .qy * eU R 7 = psPi3Val R D C .qy := (psPi3_spec R D C .qy).right
          dsimp only [psPi3Val] at hr ⊢
          rw [show psPi3Core R D C .qrx = 0 from rfl, ud_zero, hr]; abel
        · rw [ps3_sum_univ]
          have ht := ps3_δ_to_tail R D
          rw [ht .qx .qry (by simp) (by simp), ht .qy .qry (by simp) (by simp),
              ht .qrx .qry (by simp) (by simp), ht .qry .qry (by simp) (by simp)]
          simp only [reduceCtorEq, false_and, and_false, and_self, ↓reduceIte, mul_zero, add_zero]
          have hcore_eq : ∀ c : PS3Core, psPi3Val R D C (ps3CoreToIdx c) = psPi3Core R D C (ps3CoreToIdx c) := fun c ↦ by
            cases c <;> rfl
          simp_rw [hcore_eq]
          have hr : psPi3Val R D C .qx * eU R 7 = psPi3Val R D C .qx := (psPi3_spec R D C .qx).right
          dsimp only [psPi3Val] at hr ⊢
          rw [show psPi3Core R D C .qry = 0 from rfl, ud_zero, mul_neg, hr]; abel
      have hqx_d : (uAlg R).d (psPi3Val R D C .qx) = ∑ i : PS3Idx, psPi3Val R D C i * (ps3T R D).δ i .qx :=
        chain_of_pair_zero (ps3T R D) (psPi3Val R D C) .qx .qry (-1)
          (fun i ↦ (psPi3_spec R D C i).mem) (fun i ↦ (psPi3_spec R D C i).right)
          (by rw [ps3_δ_to_tail R D .qx .qry (by simp) (by simp)]; change -eU R 7 = (-1 : ℤ) • eU R 7; simp)
          (by rw [← hcore_d .qry (by simp)]; exact ud_zero)
          (fun i hi hδ ↦ by
            cases i with
            | a k | b k | c k => fin_cases k <;> exact hcore_d _ (by simp)
            | qx => exact (hi rfl).elim
            | qy => exact (hδ (by rw [ps3_δ_to_tail R D .qy .qry (by simp) (by simp)]; simp)).elim
            | qr | qrx | qry => exact hcore_d _ (by simp))
      have hqy_d : (uAlg R).d (psPi3Val R D C .qy) = ∑ i : PS3Idx, psPi3Val R D C i * (ps3T R D).δ i .qy :=
        chain_of_pair_zero (ps3T R D) (psPi3Val R D C) .qy .qrx 1
          (fun i ↦ (psPi3_spec R D C i).mem) (fun i ↦ (psPi3_spec R D C i).right)
          (by rw [ps3_δ_to_tail R D .qy .qrx (by simp) (by simp)]; change eU R 7 = (1 : ℤ) • eU R 7; simp)
          (by rw [← hcore_d .qrx (by simp)]; exact ud_zero)
          (fun i hi hδ ↦ by
            cases i with
            | a k | b k | c k => fin_cases k <;> exact hcore_d _ (by simp)
            | qx => exact hqx_d
            | qy => exact (hi rfl).elim
            | qr | qrx | qry => exact hcore_d _ (by simp))
      intro j; cases j with
      | a k | b k | c k => fin_cases k <;> exact hcore_d _ (by simp)
      | qx => exact hqx_d
      | qy => exact hqy_d
      | qr | qrx | qry => exact hcore_d _ (by simp)
    have hg := h1 (ps3Equiv.symm g)
    simp only [ps3T, reindex, Equiv.apply_symm_apply] at hg
    change (0 : (uAlg R).A) * _ + ((0 : ℤ).negOnePow : ℤ) • (uAlg R).d (psPi3Val R D C (ps3Equiv.symm g)) = _
    simpa [Int.negOnePow_zero] using hg

/-- Reindexing helper for `cone (psPi3)` into `(Unit ⊕ PS3Core) ⊕ (Fin 2 ⊕ Fin 2)`. -/
private def ps3ConeEquiv : (Unit ⊕ PS3Core) ⊕ (Fin 2 ⊕ Fin 2) ≃ Unit ⊕ { g : PSIdx // g.vert = 3 } where
  toFun
    | .inl (.inl ()) => .inl ()
    | .inl (.inr c) => .inr (ps3Equiv (ps3CoreToIdx c))
    | .inr (.inl 0) => .inr (ps3Equiv .qx)
    | .inr (.inl 1) => .inr (ps3Equiv .qy)
    | .inr (.inr 0) => .inr (ps3Equiv .qry)
    | .inr (.inr 1) => .inr (ps3Equiv .qrx)
  invFun
    | .inl () => .inl (.inl ())
    | .inr g => match ps3Equiv.symm g with
      | .a k => .inl (.inr (.a k))
      | .b k => .inl (.inr (.b k))
      | .c k => .inl (.inr (.c k))
      | .qr => .inl (.inr .qr)
      | .qx => .inr (.inl 0)
      | .qy => .inr (.inl 1)
      | .qry => .inr (.inr 0)
      | .qrx => .inr (.inr 1)
  left_inv x := by
    rcases x with (⟨⟩ | c) | (i | i)
    · rfl
    · cases c <;> simp [ps3CoreToIdx]
    · fin_cases i <;> simp
    · fin_cases i <;> simp
  right_inv x := by
    rcases x with ⟨⟩ | g
    · rfl
    · obtain ⟨i, rfl⟩ := ps3Equiv.surjective g
      cases i <;> simp [ps3CoreToIdx]

private def fin12ToPS3Core : Fin 12 → Unit ⊕ PS3Core
  | ⟨0, _⟩ => .inl ()
  | ⟨1, _⟩ => .inr (.a 0) | ⟨2, _⟩ => .inr (.a 1) | ⟨3, _⟩ => .inr (.a 2)
  | ⟨4, _⟩ => .inr (.b 0) | ⟨5, _⟩ => .inr (.b 1) | ⟨6, _⟩ => .inr (.b 2)
  | ⟨7, _⟩ => .inr (.c 0) | ⟨8, _⟩ => .inr (.c 1) | ⟨9, _⟩ => .inr (.c 2) | ⟨10, _⟩ => .inr (.c 3)
  | ⟨11, _⟩ => .inr .qr

private def fin12EquivPS3Core : Fin 12 ≃ Unit ⊕ PS3Core where
  toFun := fin12ToPS3Core
  invFun
    | .inl () => 0
    | .inr (.a 0) => 1 | .inr (.a 1) => 2 | .inr (.a 2) => 3
    | .inr (.b 0) => 4 | .inr (.b 1) => 5 | .inr (.b 2) => 6
    | .inr (.c 0) => 7 | .inr (.c 1) => 8 | .inr (.c 2) => 9 | .inr (.c 3) => 10
    | .inr .qr => 11
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | c
    · rfl
    · cases c with | a k | b k | c k => fin_cases k <;> rfl | qr => rfl

set_option maxHeartbeats 1200000 in
/-- `cone (psPi3)` is acyclic over `uAlg R`. -/
theorem psPi3_acyclic : IsAcyclic (cone (psPi3 R D C)) := by
  refine isAcyclic_of_reindex_u ps3ConeEquiv ?_
  refine isAcyclic_splitSum_u _ (fun j i hi hj ↦ ?_) ?_ ?_
  · rcases j with _ | j <;> rcases i with i | _
    · simp at hj
    · simp at hi
    · rcases i with ⟨⟩ | c
      · rcases j with j | j <;> fin_cases j <;> rfl
      · rcases j with j | j <;> cases c with
        | a k | b k | c k =>
          fin_cases j <;> fin_cases k <;>
            (change -(ps3T R D).δ _ _ = 0; rw [ps3_δ_col_E R D _ _ (by decide), neg_zero])
        | qr =>
          fin_cases j <;> (change -(ps3T R D).δ _ .qr = 0; rw [ps3_δ_core_qr R D C]; exact neg_zero)
    · simp at hi
  · -- Core 12-gen complex: bipartite gauge isomorphism from `shift (p1TestTri2_0) (-1)`
    refine isAcyclic_of_reindex_u fin12EquivPS3Core ?_
    let P : Data (uAlg R) (Fin 12) :=
      changeSign (shift (push (p1LocUHom R true)
        (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestTri2_0 R true))) (-1))
        (fun i ↦ if i.1 = 0 ∨ i.1 = 11 then -1 else 1)
    have hP : IsAcyclic P := isAcyclic_changeSign _ (isAcyclic_shift (-1) (p1TestU_acyclic R true 7))
    let g : Fin 12 → (uAlg R).A := fun j ↦
      if j.1 = 1 then p1U R (at_ R) * C.kq0
      else if j.1 = 6 then p1U R (at_ R) * C.kq1
      else if j.1 = 7 then -(p1U R (at_ R) * C.kv)
      else 0
    have hg_spec : ∀ j : Fin 12, USpec R (if j.1 = 0 then 3 else if j.1 = 11 then 6 else 4) 6 (-1) (g j) := fun j ↦ by
      fin_cases j <;> dsimp only [g]
      all_goals first
        | exact USpec.zero
        | exact ((USpec.ofC0 (c0_t (withPin := true) R)).mul C.kq0_spec).cast_deg (by decide)
        | exact ((USpec.ofC0 (c0_t (withPin := true) R)).mul C.kq1_spec).cast_deg (by decide)
        | exact ((USpec.ofC0 (c0_t (withPin := true) R)).mul C.kv_spec).neg.cast_deg (by decide)
    have hP_f : ∀ i : Fin 12, P.f i = eU R (if i.1 = 0 then 3 else if i.1 = 11 then 6 else 4) := fun i ↦ by
      fin_cases i <;> rfl
    have hP_δ : ∀ j i : Fin 12, P.δ j i =
        if j.1 = 0 ∧ i.1 = 11 then -p1U R (ar2 R)
        else if j.1 = 0 then p1U R (tri2_0In R i.1)
        else if i.1 = 11 then p1U R (tri2_0Out R j.1)
        else 0 := fun j i ↦ by
      fin_cases j <;> fin_cases i <;>
        simp [P, changeSign, TwistCol.shift, push, p1TestTri2_0, mkP1Test, DrinfeldTest.toTwistCol,
          tri2_0In, tri2_0Out, p1u_zero]
    let T2 : Data (uAlg R) (Fin 12) := reindex
      ({ deg := fun a ↦ (reindex (cone (psPi3 R D C)) ps3ConeEquiv).deg (.inl a)
         f := fun a ↦ (reindex (cone (psPi3 R D C)) ps3ConeEquiv).f (.inl a)
         f_mem := fun a ↦ (reindex (cone (psPi3 R D C)) ps3ConeEquiv).f_mem (.inl a)
         f_idem := fun a ↦ (reindex (cone (psPi3 R D C)) ps3ConeEquiv).f_idem (.inl a)
         f_d := fun a ↦ (reindex (cone (psPi3 R D C)) ps3ConeEquiv).f_d (.inl a)
         δ := fun j i ↦ (reindex (cone (psPi3 R D C)) ps3ConeEquiv).δ (.inl j) (.inl i)
         δ_mem := fun j i ↦ (reindex (cone (psPi3 R D C)) ps3ConeEquiv).δ_mem (.inl j) (.inl i)
         δ_left := fun j i ↦ (reindex (cone (psPi3 R D C)) ps3ConeEquiv).δ_left (.inl j) (.inl i)
         δ_right := fun j i ↦ (reindex (cone (psPi3 R D C)) ps3ConeEquiv).δ_right (.inl j) (.inl i)
         mc := fun j l ↦ by
           have h := (reindex (cone (psPi3 R D C)) ps3ConeEquiv).mc (.inl j) (.inl l)
           rw [Fintype.sum_sum_type] at h
           rw [show (∑ b : Fin 2 ⊕ Fin 2,
               (reindex (cone (psPi3 R D C)) ps3ConeEquiv).δ (.inl j) (.inr b) *
                 (reindex (cone (psPi3 R D C)) ps3ConeEquiv).δ (.inr b) (.inl l)) = 0 from
             Finset.sum_eq_zero fun b _ ↦ by
               rcases l with ⟨⟩ | c
               · rcases b with b | b <;> fin_cases b <;> exact mul_zero _
               · rcases b with b | b <;> cases c with
                 | a k | b k | c k =>
                   fin_cases b <;> fin_cases k <;>
                     (change _ * -(ps3T R D).δ _ _ = 0; rw [ps3_δ_col_E R D _ _ (by decide), neg_zero, mul_zero])
                 | qr =>
                   fin_cases b <;> (change _ * -(ps3T R D).δ _ .qr = 0; rw [ps3_δ_core_qr R D C, neg_zero, mul_zero]),
             add_zero] at h
           exact h } : Data (uAlg R) (Unit ⊕ PS3Core)) fin12EquivPS3Core
    have hT_δ : ∀ j i : Fin 12, T2.δ j i =
        if j.1 = 0 ∧ i.1 = 11 then psPi3Core R D C .qr
        else if j.1 = 0 then p1U R (tri2_0In R i.1)
        else if i.1 = 11 then -(ps3T R D).δ (ps3CoreToIdx (match fin12ToPS3Core j with | .inr c => c | .inl () => .qr)) .qr
        else 0 := fun j i ↦ by
      by_cases hj : j.1 = 0
      · have hj' : j = 0 := Fin.ext hj; subst hj'
        fin_cases i
        · change (0 : (uAlg R).A) = p1U R (tri2_0In R 0); exact p1u_zero.symm
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
      · by_cases hi : i.1 = 11
        · have hi' : i = 11 := Fin.ext hi; subst hi'
          fin_cases j <;> first | exact absurd rfl hj | (change -(ps3T R D).δ _ .qr = _; rfl)
        · simp only [hj, hi, false_and, ↓reduceIte]
          rcases hjc : fin12ToPS3Core j with ⟨⟩ | cj
          · fin_cases j <;> first | exact absurd rfl hj | cases hjc
          · rcases hic : fin12ToPS3Core i with ⟨⟩ | ci
            · change (reindex (cone (psPi3 R D C)) ps3ConeEquiv).δ (.inl (fin12ToPS3Core j)) (.inl (fin12ToPS3Core i)) = 0
              rw [hjc, hic]; rfl
            · change (reindex (cone (psPi3 R D C)) ps3ConeEquiv).δ (.inl (fin12ToPS3Core j)) (.inl (fin12ToPS3Core i)) = 0
              rw [hjc, hic]
              cases ci with
              | a k | b k | c k =>
                fin_cases k <;> (change -(ps3T R D).δ _ _ = 0; rw [ps3_δ_col_E R D _ _ (by decide), neg_zero])
              | qr => fin_cases i <;> first | exact absurd rfl hi | cases hic
    refine isAcyclic_bipartiteGauge_u (T2 := T2) hP (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
      (fun j i ↦ if i.1 = 11 then g j else 0)
      (fun j i ↦ by
        split_ifs with hi
        · have : i = 11 := Fin.ext hi; subst this
          fin_cases j <;> first
            | exact (hg_spec _).mem
            | (dsimp [g]; exact Submodule.zero_mem _)
        · exact Submodule.zero_mem _)
      (fun j i ↦ by split_ifs; rw [hP_f]; exact (hg_spec j).left; exact mul_zero _)
      (fun j i ↦ by
        split_ifs with hi
        · have : i = 11 := Fin.ext hi; subst this; rw [hP_f]; exact (hg_spec j).right
        · exact zero_mul _)
      (fun j l ↦ Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with hi _
        · have : i = 11 := Fin.ext hi; subst this; simp [g]
        · exact mul_zero _
        · exact zero_mul _
        · exact zero_mul _)
      (fun j l ↦ Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with hi
        · fin_cases j <;> fin_cases i <;> simp [g, hT_δ, hP_δ]
        · exact mul_zero _)
      (fun j l ↦ Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with hi
        · have : i = 11 := Fin.ext hi; subst this
          rw [hT_δ, hP_δ]; fin_cases l <;>
            simp [fin12ToPS3Core, ps3CoreToIdx, tri2_0Out, ps3_δ_core_qr R D C, p1u_zero]
        · exact zero_mul _)
      (fun j l ↦ by
        rw [show (∑ i : Fin 12, (if i.1 = 11 then g j else 0) * P.δ i l) = 0 from
          Finset.sum_eq_zero fun i _ ↦ by
            split_ifs with hi
            · have : i = 11 := Fin.ext hi; subst this
              rw [hP_δ]; fin_cases l <;> simp [tri2_0Out, p1u_zero]
            · exact zero_mul _]
        by_cases hl : l.1 = 11
        · have : l = 11 := Fin.ext hl; subst this
          have hsum_g : ∀ j : Fin 12, ∑ i : Fin 12, P.δ j i * g i =
              if j.1 = 0 then
                p1U R (aa R 0) * (p1U R (at_ R) * C.kq0) +
                p1U R (ab R 2) * (p1U R (at_ R) * C.kq1) +
                p1U R (ac R 0) * -(p1U R (at_ R) * C.kv)
              else 0 := fun j ↦ by
            by_cases hj : j.1 = 0
            · have hj' : j = 0 := Fin.ext hj; subst hj'
              simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
              simp only [Fin.val_zero, ↓reduceIte, hP_δ, g, Fin.val_castSucc, Fin.val_last,
                Fin.isValue, Fin.reduceFinMk, Nat.reduceEqDiff, and_false, mul_zero, add_zero,
                tri2_0In, Nat.reduceAdd, zero_add]
            · rw [if_neg hj]
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              by_cases hi : i.1 = 11
              · have hi' : i = 11 := Fin.ext hi; subst hi'; simp [g]
              · rw [hP_δ, if_neg (by simp [hj]), if_neg hj, if_neg hi, zero_mul]
          have hT_11 : ∀ j : Fin 12, T2.δ j 11 - P.δ j 11 =
              if j.1 = 0 then
                -(p1U R (aa R 0 * at_ R) * C.kq0) - p1U R (ab R 2 * at_ R) * C.kq1 + p1U R (ac R 0 * at_ R) * C.kv
              else if j.1 = 1 then p1U R (at_ R) * (uAlg R).d C.kq0
              else if j.1 = 6 then p1U R (at_ R) * (uAlg R).d C.kq1
              else if j.1 = 7 then -(p1U R (at_ R) * (uAlg R).d C.kv)
              else 0 := fun j ↦ by
            rw [hT_δ, hP_δ]; fin_cases j <;>
              (simp [psPi3Core, fin12ToPS3Core, ps3CoreToIdx, ps3_δ_core_qr R D C, tri2_0Out,
                p1u_zero, p1u_neg, p1u_mul, mul_add]; try abel)
          simp only [show (11 : Fin 12).1 = 11 from rfl, ↓reduceIte, add_zero]
          rw [hsum_g, hT_11]
          have hdt := ud_mul0_cl (UClosed0.ofC0 (c0_t (withPin := true) R)).spec.mem
            (UClosed0.ofC0 (c0_t (withPin := true) R)).closed
          have hsgn_P : ∀ j : Fin 12, sgn P j = if j.1 = 0 then 1 else if j.1 = 11 then 1 else -1 := fun j ↦ by
            fin_cases j <;> rfl
          rw [hsgn_P]
          fin_cases j <;>
            (simp [g, ud_zero, ud_neg, hdt, p1u_mul, mul_assoc]; try abel)
        · simp only [hl, ↓reduceIte, mul_zero, Finset.sum_const_zero, ud_zero, smul_zero,
            neg_zero, add_zero, sub_zero]
          rw [hT_δ, hP_δ]; simp [hl])
  · -- Tail 4-gen complex: `isAcyclic_pairMatch (Fin 2)`
    refine isAcyclic_pairMatch _ (fun i ↦ if i = 0 then 1 else -1)
      (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> (change -(ps3T R D).δ _ _ = 0; rw [ps3_δ_to_tail R D _ _ (by simp) (by simp)]; simp))
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> (change -(ps3T R D).δ _ _ = _; rw [ps3_δ_to_tail R D _ _ (by simp) (by simp)]; simp; try rfl))

end Vertex3

/-! ## Section 4: Vertex 2 (`R₀`) augmentation `psPi2` and acyclicity -/

section Vertex2

variable (R : Type) [CommRing R] (D : PredData R) (C : PredSuccDivCompare R D)

/-- Clean 16-element enum for vertex `2` of `PSIdx`. -/
inductive PS2Idx : Type
  | a (k : Fin 2) | b (k : Fin 2) | c (k : Fin 3)
  | qr (j : Fin 2) | q (j : Fin 3) | qrx (j : Fin 2) | qry (j : Fin 2)
  deriving DecidableEq

def ps2All : List PS2Idx :=
  [.a 0, .a 1, .b 0, .b 1, .c 0, .c 1, .c 2,
   .qr 0, .qr 1, .q 0, .q 1, .q 2, .qrx 0, .qrx 1, .qry 0, .qry 1]

instance : Fintype PS2Idx :=
  Fintype.ofList ps2All fun i ↦ by
    cases i with | a k | b k | qr k | qrx k | qry k => fin_cases k <;> decide | c k | q k => fin_cases k <;> decide

def ps2ToSub : PS2Idx → { g : PSIdx // g.vert = 2 }
  | .a k => ⟨mkPS (.r0a k) .e, rfl⟩
  | .b k => ⟨mkPS (.r0b k) .e, rfl⟩
  | .c k => ⟨mkPS (.r0c k) .e, rfl⟩
  | .qr j => ⟨mkPS (.r0qr j) .q1r, rfl⟩
  | .q j => ⟨mkPS (.r0q j) .q0, rfl⟩
  | .qrx j => ⟨mkPS (.r0qr j) .q1x, rfl⟩
  | .qry j => ⟨mkPS (.r0qr j) .q1y, rfl⟩

def ps2Equiv : PS2Idx ≃ { g : PSIdx // g.vert = 2 } where
  toFun := ps2ToSub
  invFun p := match p with
    | ⟨⟨(.r0a k, .e), _⟩, _⟩ => .a k
    | ⟨⟨(.r0b k, .e), _⟩, _⟩ => .b k
    | ⟨⟨(.r0c k, .e), _⟩, _⟩ => .c k
    | ⟨⟨(.r0qr j, .q1r), _⟩, _⟩ => .qr j
    | ⟨⟨(.r0q j, .q0), _⟩, _⟩ => .q j
    | ⟨⟨(.r0qr j, .q1x), _⟩, _⟩ => .qrx j
    | ⟨⟨(.r0qr j, .q1y), _⟩, _⟩ => .qry j
    | _ => .a 0
  left_inv i := by cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨⟨b, a⟩, hab⟩, hbv⟩
    cases b <;> cases a <;> simp [PSIdx.vert, PredIdx.vert, PredIdx.base, SuccIdx.vert] at hab hbv ⊢
    all_goals rfl

abbrev ps2T : Data (uAlg R) PS2Idx := reindex (psVertSub R D 2) ps2Equiv

/-- The 10-element reduced `R₀` enum (`7` `E`-gens, `2` `Q₀`-gens, `1` `Q₁`-gen). -/
inductive PS2Red : Type
  | a (k : Fin 2) | b (k : Fin 2) | c (k : Fin 3) | qx | qy | qr
  deriving DecidableEq

def ps2RedAll : List PS2Red :=
  [.a 0, .a 1, .b 0, .b 1, .c 0, .c 1, .c 2, .qx, .qy, .qr]

instance : Fintype PS2Red :=
  Fintype.ofList ps2RedAll fun i ↦ by cases i with | a k | b k => fin_cases k <;> decide | c k => fin_cases k <;> decide | _ => decide

def ps2RedToIdx : PS2Red → PS2Idx
  | .a k => .a k | .b k => .b k | .c k => .c k
  | .qx => .qr 0 | .qy => .qr 1 | .qr => .qry 1

/-- Pure `p1Alg R true` differential of the 10-element reduced `R₀` complex. -/
private def ps2DeltaRaw : PS2Red → PS2Red → pathAlgebra R (P1V true)
  | .a k, .qx => at_ R * aq0 R k.castSucc
  | .a k, .qy => at_ R * aq0 R k.succ
  | .a k, .qr => at_ R * aq0R R k
  | .b k, .qx => at_ R * aq1 R k.castSucc
  | .b k, .qy => at_ R * aq1 R k.succ
  | .b k, .qr => at_ R * aq1R R k
  | .c k, .qx => -(at_ R * aV R k.castSucc)
  | .c k, .qy => -(at_ R * aV R k.succ)
  | .c k, .qr => -(at_ R * aVR R k)
  | .qx, .qr => -yQ R
  | .qy, .qr => xQ R
  | _, _ => 0

/-- Pure `p1Alg R true` augmentation of the 10-element reduced `R₀` complex. -/
def psPi2Raw : PS2Red → pathAlgebra R (P1V true)
  | .a k => xR R * aa R k.castSucc
  | .b k => xR R * ab R k.castSucc
  | .c k => xR R * ac R k.castSucc
  | .qx => xR R * ar2 R - aaR R 3 * at_ R * aq0 R 2 - abR R 3 * at_ R * aq1 R 2 + acR R 4 * at_ R * aV R 3
  | .qy => yR R * ar2 R -
      aaR R 0 * at_ R * aq0 R 0 + aaR R 1 * at_ R * aq0 R 1 + aaR R 2 * at_ R * aq0 R 2 -
      abR R 0 * at_ R * aq1 R 0 + abR R 1 * at_ R * aq1 R 1 + abR R 2 * at_ R * aq1 R 2 +
      acR R 0 * at_ R * aV R 0 - acR R 1 * at_ R * aV R 1 - acR R 2 * at_ R * aV R 2 - acR R 3 * at_ R * aV R 3
  | .qr => pA R .rel2S rfl

/-- Core (9 non-tail) entries of `psPi2` on `PS2Idx`. -/
def psPi2Core : PS2Idx → (uAlg R).A
  | .a k => p1U R (xR R * aa R k.castSucc)
  | .b k => p1U R (xR R * ab R k.castSucc)
  | .c k => p1U R (xR R * ac R k.castSucc)
  | .qr 0 => -p1U R (psPi2Raw R .qx) - p1U R (xR R * aa R 0 * at_ R) * C.kq0 +
      p1U R (xR R * ac R 0 * at_ R) * C.kv
  | .qr 1 => -p1U R (psPi2Raw R .qy) - p1U R (xR R * ab R 1 * at_ R) * C.kq1
  | _ => 0

/-- Full 16-element augmentation `psPi2Val : PS2Idx → (uAlg R).A`. -/
def psPi2Val : PS2Idx → (uAlg R).A
  | .q 0 => ∑ i : PS2Red, psPi2Core R D C (ps2RedToIdx i) * (ps2T R D).δ (ps2RedToIdx i) (.qry 0)
  | .q 1 => -(∑ i : PS2Red, psPi2Core R D C (ps2RedToIdx i) * (ps2T R D).δ (ps2RedToIdx i) (.qrx 0))
  | .q 2 => -(∑ i : PS2Red, psPi2Core R D C (ps2RedToIdx i) * (ps2T R D).δ (ps2RedToIdx i) (.qrx 1))
  | .qry 1 => p1U R (pA R .rel2S rfl) - p1U R (xR R * aa R 0 * at_ R) * C.lq0 -
      p1U R (xR R * ab R 1 * at_ R) * C.lq1 + p1U R (xR R * ac R 0 * at_ R) * C.lv
  | i => psPi2Core R D C i

private lemma ps2_sum_red (f : PS2Red → (uAlg R).A) :
    ∑ i : PS2Red, f i =
      f (.a 0) + f (.a 1) + f (.b 0) + f (.b 1) + f (.c 0) + f (.c 1) + f (.c 2) +
      f .qx + f .qy + f .qr := by
  change (ps2RedAll.map f).sum = _; simp [ps2RedAll]; abel

private lemma ps2_sum_univ (f : PS2Idx → (uAlg R).A) :
    ∑ i : PS2Idx, f i = (∑ i : PS2Red, f (ps2RedToIdx i)) +
      f (.q 0) + f (.q 1) + f (.q 2) + f (.qrx 0) + f (.qrx 1) + f (.qry 0) := by
  change (ps2All.map f).sum = (ps2RedAll.map (fun i ↦ f (ps2RedToIdx i))).sum + _ + _ + _ + _ + _ + _
  simp [ps2All, ps2RedAll, ps2RedToIdx]; abel

private lemma ps2_δ_col_E (j i : PS2Idx) (hi : i = .a 0 ∨ i = .a 1 ∨ i = .b 0 ∨ i = .b 1 ∨
    i = .c 0 ∨ i = .c 1 ∨ i = .c 2) : (ps2T R D).δ j i = 0 := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases j with
  | a k | b k | c k | qr k | q k | qrx k | qry k =>
    fin_cases k
    all_goals dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | (rw [ps_δ_eq_b]; simp [p1SuccDelta, p1u_zero])
      | (rw [ps_δ_ne_b R D (by decide)]; simp [p1PredDelta, succVal_zero])

private lemma ps2_δ_qr0 (j : PS2Idx) :
    (ps2T R D).δ j (.qr 0) =
      match j with
      | .a k => -(p1U R (at_ R * aq0 R k.castSucc) + if k = 0 then p1U R (at_ R) * (uAlg R).d C.kq0 else 0)
      | .b k => -p1U R (at_ R * aq1 R k.castSucc)
      | .c k => p1U R (at_ R * aV R k.castSucc) + if k = 0 then p1U R (at_ R) * (uAlg R).d C.kv else 0
      | _ => 0 := by
  cases j with
  | a k =>
    fin_cases k <;> (
      dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
      rw [ps_δ_ne_b R D (by decide)]
      simp [p1PredDelta, qR0R, succVal_neg, succVal_t_mul_e, (succVal_predQ0_q0r R D C _).1, mul_add, p1u_mul])
  | b k =>
    fin_cases k <;> (
      dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
      rw [ps_δ_ne_b R D (by decide)]
      simp [p1PredDelta, qR0R, succVal_neg, succVal_t_mul_e, (succVal_predQ1_q0r R D C _).1, p1u_mul])
  | c k =>
    fin_cases k <;> (
      dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
      rw [ps_δ_ne_b R D (by decide)]
      simp [p1PredDelta, qR0R, succVal_t_mul_e, (succVal_predV_q0r R D C _).1, mul_add, p1u_mul])
  | qr k | q k | qrx k | qry k =>
    fin_cases k
    all_goals dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | (rw [ps_δ_eq_b]; simp [p1SuccDelta, p1u_zero])
      | (rw [ps_δ_ne_b R D (by decide)]
         simp [p1PredDelta, succVal_zero, succVal_neg, succVal_of_sMat succHom_xQ,
           succVal_of_sMat succHom_yQ, val_sSingle, p1u_zero])

private lemma ps2_δ_qr1 (j : PS2Idx) :
    (ps2T R D).δ j (.qr 1) =
      match j with
      | .a k => -p1U R (at_ R * aq0 R k.succ)
      | .b k => -(p1U R (at_ R * aq1 R k.succ) + if k = 1 then p1U R (at_ R) * (uAlg R).d C.kq1 else 0)
      | .c k => p1U R (at_ R * aV R k.succ)
      | _ => 0 := by
  cases j with
  | a k =>
    fin_cases k <;> (
      dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
      rw [ps_δ_ne_b R D (by decide)]
      simp [p1PredDelta, qR0R, succVal_neg, succVal_t_mul_e, (succVal_predQ0_q0r R D C _).1, p1u_mul])
  | b k =>
    fin_cases k <;> (
      dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
      rw [ps_δ_ne_b R D (by decide)]
      simp [p1PredDelta, qR0R, succVal_neg, succVal_t_mul_e, (succVal_predQ1_q0r R D C _).1, mul_add, p1u_mul])
  | c k =>
    fin_cases k <;> (
      dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
      rw [ps_δ_ne_b R D (by decide)]
      simp [p1PredDelta, qR0R, succVal_t_mul_e, (succVal_predV_q0r R D C _).1, p1u_mul])
  | qr k | q k | qrx k | qry k =>
    fin_cases k
    all_goals dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | (rw [ps_δ_eq_b]; simp [p1SuccDelta, p1u_zero])
      | (rw [ps_δ_ne_b R D (by decide)]
         simp [p1PredDelta, succVal_zero, succVal_neg, succVal_of_sMat succHom_xQ,
           succVal_of_sMat succHom_yQ, val_sSingle, p1u_zero])

private lemma ps2_δ_qrx0 (j : PS2Idx) :
    (ps2T R D).δ j (.qrx 0) =
      match j with
      | .a 0 => -(p1U R (at_ R) * ((uAlg R).d C.lq0 - C.kq0 * p1U R (yQ R)))
      | .b k => p1U R (at_ R * aq1R R k)
      | .c 0 => p1U R (at_ R) * ((uAlg R).d C.lv - C.kv * p1U R (yQ R))
      | .qr 0 => p1U R (yQ R)
      | .q 1 => eU R 7
      | _ => 0 := by
  cases j with
  | a k =>
    fin_cases k <;> (
      dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
      rw [ps_δ_ne_b R D (by decide)]
      simp [p1PredDelta, qR0R, succVal_neg, succVal_t_mul_e, (succVal_predQ0_q0r R D C _).2.1])
  | b k =>
    fin_cases k
    · dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
      rw [ps_δ_ne_b R D (by decide)]
      simp [p1PredDelta, qR0R, succVal_neg, succVal_t_mul_e, (succVal_predQ1_q0r R D C 0).2.2.1 rfl, p1u_mul]
    · dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
      rw [ps_δ_ne_b R D (by decide)]
      simp [p1PredDelta, qR0R, succVal_neg, succVal_t_mul_e, (succVal_predQ1_q0r R D C 1).2.2.2 rfl, p1u_mul]
  | c k =>
    fin_cases k <;> (
      dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
      rw [ps_δ_ne_b R D (by decide)]
      simp [p1PredDelta, qR0R, succVal_t_mul_e, (succVal_predV_q0r R D C _).2.1])
  | qr k | q k | qrx k | qry k =>
    have hyq : ∀ a, succVal R (-p1V R (yQ R)) .q0 a = if a = .q1y then -eU R 7 else 0 := fun a ↦ by
      rw [succVal_neg, succVal_of_sMat succHom_yQ, val_sSingle]
      cases a <;> simp [SuccIdx.base, eP1_idem, p1u_zero]
    have hxq : ∀ a, succVal R (p1V R (xQ R)) .q0 a = if a = .q1x then eU R 7 else 0 := fun a ↦ by
      rw [succVal_of_sMat succHom_xQ, val_sSingle]
      cases a <;> simp [SuccIdx.base, eP1_idem, p1u_zero]
    fin_cases k
    all_goals dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | (rw [ps_δ_eq_b]; simp [p1SuccDelta, p1u_zero, p1u_neg, PredIdx.deg])
      | (rw [ps_δ_ne_b R D (by decide)]; simp [p1PredDelta, succVal_zero, hyq, hxq])

private lemma ps2_δ_qry1 (j : PS2Idx) :
    (ps2T R D).δ j (.qry 1) =
      match j with
      | .a k => p1U R (at_ R * aq0R R k)
      | .b 1 => -(p1U R (at_ R) * ((uAlg R).d C.lq1 + C.kq1 * p1U R (xQ R)))
      | .c k => -p1U R (at_ R * aVR R k)
      | .qr 1 => -p1U R (xQ R)
      | .q 1 => -eU R 7
      | _ => 0 := by
  cases j with
  | a k =>
    fin_cases k
    · dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
      rw [ps_δ_ne_b R D (by decide)]
      simp [p1PredDelta, qR0R, succVal_neg, succVal_t_mul_e, (succVal_predQ0_q0r R D C 1).2.2.1 rfl, p1u_mul]
    · dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
      rw [ps_δ_ne_b R D (by decide)]
      simp [p1PredDelta, qR0R, succVal_neg, succVal_t_mul_e, (succVal_predQ0_q0r R D C 2).2.2.2 rfl, p1u_mul]
  | b k =>
    fin_cases k <;> (
      dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
      rw [ps_δ_ne_b R D (by decide)]
      simp [p1PredDelta, qR0R, succVal_neg, succVal_t_mul_e, (succVal_predQ1_q0r R D C _).2.1])
  | c k =>
    fin_cases k
    · dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
      rw [ps_δ_ne_b R D (by decide)]
      simp [p1PredDelta, qR0R, succVal_t_mul_e, (succVal_predV_q0r R D C 1).2.2.1 rfl, p1u_mul]
    · dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
      rw [ps_δ_ne_b R D (by decide)]
      simp [p1PredDelta, qR0R, succVal_t_mul_e, (succVal_predV_q0r R D C 2).2.2.2.1 rfl, p1u_mul]
    · dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
      rw [ps_δ_ne_b R D (by decide)]
      simp [p1PredDelta, qR0R, succVal_t_mul_e, (succVal_predV_q0r R D C 3).2.2.2.2 rfl, p1u_mul]
  | qr k | q k | qrx k | qry k =>
    have hyq : ∀ a, succVal R (-p1V R (yQ R)) .q0 a = if a = .q1y then -eU R 7 else 0 := fun a ↦ by
      rw [succVal_neg, succVal_of_sMat succHom_yQ, val_sSingle]
      cases a <;> simp [SuccIdx.base, eP1_idem, p1u_zero]
    have hxq : ∀ a, succVal R (p1V R (xQ R)) .q0 a = if a = .q1x then eU R 7 else 0 := fun a ↦ by
      rw [succVal_of_sMat succHom_xQ, val_sSingle]
      cases a <;> simp [SuccIdx.base, eP1_idem, p1u_zero]
    fin_cases k
    all_goals dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | (rw [ps_δ_eq_b]; simp [p1SuccDelta, p1u_zero, p1u_neg, PredIdx.deg])
      | (rw [ps_δ_ne_b R D (by decide)]; simp [p1PredDelta, succVal_zero, hyq, hxq])

private lemma ps2_δ_tail_to_tail (j i : PS2Idx)
    (hj : j = .q 0 ∨ j = .q 1 ∨ j = .q 2 ∨ j = .qrx 0 ∨ j = .qrx 1 ∨ j = .qry 0)
    (hi : i = .q 0 ∨ i = .q 1 ∨ i = .q 2 ∨ i = .qrx 0 ∨ i = .qrx 1 ∨ i = .qry 0) :
    (ps2T R D).δ j i =
      if j = .q 0 ∧ i = .qry 0 then -eU R 7
      else if j = .q 1 ∧ i = .qrx 0 then eU R 7
      else if j = .q 2 ∧ i = .qrx 1 then eU R 7
      else 0 := by
  have hyq : ∀ a, succVal R (-p1V R (yQ R)) .q0 a = if a = .q1y then -eU R 7 else 0 := fun a ↦ by
    rw [succVal_neg, succVal_of_sMat succHom_yQ, val_sSingle]
    cases a <;> simp [SuccIdx.base, eP1_idem, p1u_zero]
  have hxq : ∀ a, succVal R (p1V R (xQ R)) .q0 a = if a = .q1x then eU R 7 else 0 := fun a ↦ by
    rw [succVal_of_sMat succHom_xQ, val_sSingle]
    cases a <;> simp [SuccIdx.base, eP1_idem, p1u_zero]
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
  all_goals first
    | (rw [ps_δ_eq_b]; simp [p1SuccDelta, p1u_zero, p1u_neg, PredIdx.deg])
    | (rw [ps_δ_ne_b R D (by decide)]; simp [p1PredDelta, succVal_zero, hyq, hxq])

private lemma ps2Raw_spec (i : PS2Red) :
    HasSpec (withPin := true) R (P1V.of true 2)
      (P1V.of true (match i with | .a _ | .b _ | .c _ => 4 | .qx | .qy => 6 | .qr => 7))
      (match i with | .a _ | .b _ | .c _ => 0 | .qx | .qy => -1 | .qr => -2) (psPi2Raw R i) := by
  have hx := (c0_xR (withPin := true) R).spec; have hy := (c0_yR (withPin := true) R).spec
  have ht := (c0_t (withPin := true) R).spec; have hr2 := HasSpec.ofLabel (withPin := true) R .rel2 rfl
  have haR := fun k ↦ HasSpec.ofLabel (withPin := true) R (.abvR 0 k) rfl
  have hbR := fun k ↦ HasSpec.ofLabel (withPin := true) R (.abvR 1 k) rfl
  have hcR := fun k ↦ HasSpec.ofLabel (withPin := true) R (.cR k) rfl
  cases i with
  | a _ => exact hx.mul (c0_aa R _).spec
  | b _ => exact hx.mul (c0_ab R _).spec
  | c _ => exact hx.mul (c0_ac R _).spec
  | qx =>
    exact (((hx.mul hr2).sub (((haR 3).mul ht).mul (c0_aq0 R 2).spec)).sub
      (((hbR 3).mul ht).mul (c0_aq1 R 2).spec)).add (((hcR 4).mul ht).mul (c0_aV R 3).spec)
  | qy =>
    exact ((((((((((hy.mul hr2).sub (((haR 0).mul ht).mul (c0_aq0 R 0).spec)).add
      (((haR 1).mul ht).mul (c0_aq0 R 1).spec)).add (((haR 2).mul ht).mul (c0_aq0 R 2).spec)).sub
      (((hbR 0).mul ht).mul (c0_aq1 R 0).spec)).add (((hbR 1).mul ht).mul (c0_aq1 R 1).spec)).add
      (((hbR 2).mul ht).mul (c0_aq1 R 2).spec)).add (((hcR 0).mul ht).mul (c0_aV R 0).spec)).sub
      (((hcR 1).mul ht).mul (c0_aV R 1).spec)).sub (((hcR 2).mul ht).mul (c0_aV R 2).spec)).sub
      (((hcR 3).mul ht).mul (c0_aV R 3).spec)
  | qr => exact HasSpec.ofLabel R .rel2S rfl

private lemma dP1_abvR_t_u (l : P1Label) (hl : l.isPin = false) {u : pathAlgebra R (P1V true)}
    {v2 : Fin 8} (hdeg : l.deg = -1) (hu : Closed0 (withPin := true) R 5 v2 u) (hsrc : l.src = 4) :
    dP1 (withPin := true) R (pA R l hl * at_ R * u) = p1LabelBoundary R l * at_ R * u := by
  have hs : HasSpec (withPin := true) R (P1V.of true l.tgt) (P1V.of true l.src) (-1) (pA R l hl) :=
    hdeg ▸ HasSpec.ofLabel R l hl
  rw [mul_assoc, dP1_mul_right_closed R hs ((c0_t R).mul hu).closed, dP1_pA, mul_assoc]

set_option maxHeartbeats 800000 in
private lemma psPi2Raw_d (l : PS2Red) :
    dP1 R (psPi2Raw R l) = ∑ i : PS2Red, psPi2Raw R i * ps2DeltaRaw R i l := by
  have hsum : ∀ f : PS2Red → pathAlgebra R (P1V true), ∑ i : PS2Red, f i =
      f (.a 0) + f (.a 1) + f (.b 0) + f (.b 1) + f (.c 0) + f (.c 1) + f (.c 2) + f .qx + f .qy + f .qr :=
    fun f ↦ by change (ps2RedAll.map f).sum = _; simp [ps2RedAll]; abel
  rw [hsum]
  cases l with
  | a _ => simp only [ps2DeltaRaw, psPi2Raw, mul_zero, add_zero]; exact ((c0_xR R).mul (c0_aa R _)).closed
  | b _ => simp only [ps2DeltaRaw, psPi2Raw, mul_zero, add_zero]; exact ((c0_xR R).mul (c0_ab R _)).closed
  | c _ => simp only [ps2DeltaRaw, psPi2Raw, mul_zero, add_zero]; exact ((c0_xR R).mul (c0_ac R _)).closed
  | qx =>
    simp only [ps2DeltaRaw, psPi2Raw, mul_zero, add_zero, map_add, map_sub,
      dP1_mul_deg0 R (c0_xR R).spec (c0_xR R).closed, dP1_ar2, dot3, dot4,
      show aaR (withPin := true) R 3 = pA R (.abvR 0 3) rfl from rfl,
      show abR (withPin := true) R 3 = pA R (.abvR 1 3) rfl from rfl,
      show acR (withPin := true) R 4 = pA R (.cR 4) rfl from rfl,
      dP1_abvR_t_u R (.abvR 0 3) rfl rfl (c0_aq0 R 2) rfl,
      dP1_abvR_t_u R (.abvR 1 3) rfl rfl (c0_aq1 R 2) rfl,
      dP1_abvR_t_u R (.cR 4) rfl rfl (c0_aV R 3) rfl,
      p1LabelBoundary, aa, ab, ac, Fin.castSucc_zero, Fin.castSucc_one,
      show (2 : Fin 3).castSucc = 2 from rfl]
    simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, mul_assoc]; abel
  | qy =>
    have ha : yR (withPin := true) R * (aa R 0 * at_ R * aq0 R 0 + aa R 1 * at_ R * aq0 R 1 + aa R 2 * at_ R * aq0 R 2) -
        dP1 R (aaR R 0 * at_ R * aq0 R 0) + dP1 R (aaR R 1 * at_ R * aq0 R 1) + dP1 R (aaR R 2 * at_ R * aq0 R 2) =
        xR R * aa R 0 * (at_ R * aq0 R 1) + xR R * aa R 1 * (at_ R * aq0 R 2) := by
      simp only [show aaR (withPin := true) R 0 = pA R (.abvR 0 0) rfl from rfl,
        show aaR (withPin := true) R 1 = pA R (.abvR 0 1) rfl from rfl,
        show aaR (withPin := true) R 2 = pA R (.abvR 0 2) rfl from rfl,
        dP1_abvR_t_u R (.abvR 0 0) rfl rfl (c0_aq0 R 0) rfl,
        dP1_abvR_t_u R (.abvR 0 1) rfl rfl (c0_aq0 R 1) rfl,
        dP1_abvR_t_u R (.abvR 0 2) rfl rfl (c0_aq0 R 2) rfl,
        p1LabelBoundary, aa]
      simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel
    have hb : yR (withPin := true) R * (ab R 0 * at_ R * aq1 R 0 + ab R 1 * at_ R * aq1 R 1 + ab R 2 * at_ R * aq1 R 2) -
        dP1 R (abR R 0 * at_ R * aq1 R 0) + dP1 R (abR R 1 * at_ R * aq1 R 1) + dP1 R (abR R 2 * at_ R * aq1 R 2) =
        xR R * ab R 0 * (at_ R * aq1 R 1) + xR R * ab R 1 * (at_ R * aq1 R 2) := by
      simp only [show abR (withPin := true) R 0 = pA R (.abvR 1 0) rfl from rfl,
        show abR (withPin := true) R 1 = pA R (.abvR 1 1) rfl from rfl,
        show abR (withPin := true) R 2 = pA R (.abvR 1 2) rfl from rfl,
        dP1_abvR_t_u R (.abvR 1 0) rfl rfl (c0_aq1 R 0) rfl,
        dP1_abvR_t_u R (.abvR 1 1) rfl rfl (c0_aq1 R 1) rfl,
        dP1_abvR_t_u R (.abvR 1 2) rfl rfl (c0_aq1 R 2) rfl,
        p1LabelBoundary, ab]
      simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel
    have hc : -(yR (withPin := true) R * (ac R 0 * at_ R * aV R 0 + ac R 1 * at_ R * aV R 1 + ac R 2 * at_ R * aV R 2 + ac R 3 * at_ R * aV R 3)) +
        dP1 R (acR R 0 * at_ R * aV R 0) - dP1 R (acR R 1 * at_ R * aV R 1) -
        dP1 R (acR R 2 * at_ R * aV R 2) - dP1 R (acR R 3 * at_ R * aV R 3) =
        xR R * ac R 0 * -(at_ R * aV R 1) + xR R * ac R 1 * -(at_ R * aV R 2) + xR R * ac R 2 * -(at_ R * aV R 3) := by
      simp only [show acR (withPin := true) R 0 = pA R (.cR 0) rfl from rfl,
        show acR (withPin := true) R 1 = pA R (.cR 1) rfl from rfl,
        show acR (withPin := true) R 2 = pA R (.cR 2) rfl from rfl,
        show acR (withPin := true) R 3 = pA R (.cR 3) rfl from rfl,
        dP1_abvR_t_u R (.cR 0) rfl rfl (c0_aV R 0) rfl,
        dP1_abvR_t_u R (.cR 1) rfl rfl (c0_aV R 1) rfl,
        dP1_abvR_t_u R (.cR 2) rfl rfl (c0_aV R 2) rfl,
        dP1_abvR_t_u R (.cR 3) rfl rfl (c0_aV R 3) rfl,
        p1LabelBoundary, ac]
      simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, mul_assoc]; abel
    simp only [ps2DeltaRaw, psPi2Raw, mul_zero, add_zero, map_add, map_sub,
      dP1_mul_deg0 R (c0_yR R).spec (c0_yR R).closed, dP1_ar2, dot3, dot4, mul_add, mul_sub,
      Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = 2 from rfl,
      Fin.succ_zero_eq_one, show (1 : Fin 2).succ = 2 from rfl, show (1 : Fin 3).succ = 2 from rfl,
      show (2 : Fin 3).succ = 3 from rfl]
    calc _ = (yR R * (aa R 0 * at_ R * aq0 R 0 + aa R 1 * at_ R * aq0 R 1 + aa R 2 * at_ R * aq0 R 2) -
                dP1 R (aaR R 0 * at_ R * aq0 R 0) + dP1 R (aaR R 1 * at_ R * aq0 R 1) + dP1 R (aaR R 2 * at_ R * aq0 R 2)) +
              (yR R * (ab R 0 * at_ R * aq1 R 0 + ab R 1 * at_ R * aq1 R 1 + ab R 2 * at_ R * aq1 R 2) -
                dP1 R (abR R 0 * at_ R * aq1 R 0) + dP1 R (abR R 1 * at_ R * aq1 R 1) + dP1 R (abR R 2 * at_ R * aq1 R 2)) +
              (-(yR R * (ac R 0 * at_ R * aV R 0 + ac R 1 * at_ R * aV R 1 + ac R 2 * at_ R * aV R 2 + ac R 3 * at_ R * aV R 3)) +
                dP1 R (acR R 0 * at_ R * aV R 0) - dP1 R (acR R 1 * at_ R * aV R 1) -
                dP1 R (acR R 2 * at_ R * aV R 2) - dP1 R (acR R 3 * at_ R * aV R 3)) := by simp only [mul_add]; abel
      _ = _ := by rw [ha, hb, hc]; abel
  | qr =>
    simp only [ps2DeltaRaw, psPi2Raw, mul_zero, add_zero, Fin.castSucc_zero, Fin.castSucc_one,
      show (2 : Fin 3).castSucc = 2 from rfl, dP1_pA, p1LabelBoundary, tele3, tele4,
      mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_neg, mul_assoc]
    abel

lemma psPi2_spec (i : PS2Idx) :
    USpec R 2 (ps2Equiv i).1.1.2.base ((ps2T R D).deg i) (psPi2Val R D C i) := by
  have hxa0 := UClosed0.ofC0 (((c0_xR (withPin := true) R).mul (c0_aa R 0)).mul (c0_t R))
  have hxb1 := UClosed0.ofC0 (((c0_xR (withPin := true) R).mul (c0_ab R 1)).mul (c0_t R))
  have hxc0 := UClosed0.ofC0 (((c0_xR (withPin := true) R).mul (c0_ac R 0)).mul (c0_t R))
  have hcore : ∀ r : PS2Red, USpec R 2 (ps2Equiv (ps2RedToIdx r)).1.1.2.base
      ((ps2T R D).deg (ps2RedToIdx r)) (psPi2Core R D C (ps2RedToIdx r)) := fun r ↦ by
    cases r with
    | a k => exact USpec.ofC0 ((c0_xR R).mul (c0_aa R _))
    | b k => exact USpec.ofC0 ((c0_xR R).mul (c0_ab R _))
    | c k => exact USpec.ofC0 ((c0_xR R).mul (c0_ac R _))
    | qx =>
      exact ((USpec.ofHS (ps2Raw_spec R .qx)).neg.sub
        ((hxa0.spec.mul C.kq0_spec).cast_deg (by decide))).add
        ((hxc0.spec.mul C.kv_spec).cast_deg (by decide))
    | qy =>
      exact (USpec.ofHS (ps2Raw_spec R .qy)).neg.sub ((hxb1.spec.mul C.kq1_spec).cast_deg (by decide))
    | qr => exact USpec.zero
  have hpair : ∀ (t : PS2Idx) (ht : (ps2T R D).deg t = -2) (hv : (ps2Equiv t).1.1.2.base = 7),
      USpec R 2 7 (-1) (∑ r : PS2Red, psPi2Core R D C (ps2RedToIdx r) * (ps2T R D).δ (ps2RedToIdx r) t) :=
    fun t ht hv ↦ ⟨by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by rw [← mul_assoc, (hcore r).left],
      by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by
           rw [mul_assoc]; have hr := (ps2T R D).δ_right (ps2RedToIdx r) t
           change _ * ((ps2T R D).δ _ t * eU R 7) = _; rw [← hv]; exact congrArg _ hr,
      Submodule.sum_mem _ fun r _ ↦ by
        have hm := SetLike.mul_mem_graded (hcore r).mem ((ps2T R D).δ_mem (ps2RedToIdx r) t)
        rwa [ht, show (ps2T R D).deg (ps2RedToIdx r) + (-2 - (ps2T R D).deg (ps2RedToIdx r) + 1) = -1 by ring] at hm⟩
  cases i with
  | a k => exact hcore (.a k)
  | b k => exact hcore (.b k)
  | c k => exact hcore (.c k)
  | qr j => fin_cases j; exact hcore .qx; exact hcore .qy
  | q j => fin_cases j
           · exact hpair (.qry 0) rfl rfl
           · exact (hpair (.qrx 0) rfl rfl).neg
           · exact (hpair (.qrx 1) rfl rfl).neg
  | qrx _ => exact USpec.zero
  | qry j => fin_cases j
             · exact USpec.zero
             · exact (((USpec.ofHS (ps2Raw_spec R .qr)).sub
                 ((hxa0.spec.mul C.lq0_spec).cast_deg (by decide))).sub
                 ((hxb1.spec.mul C.lq1_spec).cast_deg (by decide))).add
                 ((hxc0.spec.mul C.lv_spec).cast_deg (by decide))

set_option maxHeartbeats 1200000 in
/-- The augmentation `psPi2 : psVertSub R D 2 ⟶ idemUData R 2`. -/
def psPi2 : MapData (psVertSub R D 2) (idemUData R 2) where
  φ _ g := psPi2Val R D C (ps2Equiv.symm g)
  mem _ g := by
    have h := (psPi2_spec R D C (ps2Equiv.symm g)).mem
    rw [show (ps2T R D).deg (ps2Equiv.symm g) = (psVertSub R D 2).deg g from by
      simp [ps2T, reindex]] at h
    change psPi2Val R D C (ps2Equiv.symm g) ∈ (uAlg R).grading ((psVertSub R D 2).deg g - 0)
    rwa [sub_zero]
  left _ g := (psPi2_spec R D C (ps2Equiv.symm g)).left
  right _ g := by
    have h := (psPi2_spec R D C (ps2Equiv.symm g)).right
    rwa [show eU R (ps2Equiv (ps2Equiv.symm g)).1.1.2.base = (psVertSub R D 2).f g from by
      rw [Equiv.apply_symm_apply]; rfl] at h
  chain _ g := by
    have hxa0 := UClosed0.ofC0 (((c0_xR (withPin := true) R).mul (c0_aa R 0)).mul (c0_t R))
    have hxb1 := UClosed0.ofC0 (((c0_xR (withPin := true) R).mul (c0_ab R 1)).mul (c0_t R))
    have hxc0 := UClosed0.ofC0 (((c0_xR (withPin := true) R).mul (c0_ac R 0)).mul (c0_t R))
    have h1 : ∀ j : PS2Idx, (uAlg R).d (psPi2Val R D C j) = ∑ i : PS2Idx, psPi2Val R D C i * (ps2T R D).δ i j := by
      have hcore_d : ∀ j : PS2Idx, (j ≠ .q 0 ∧ j ≠ .q 1 ∧ j ≠ .q 2) →
          (uAlg R).d (psPi2Val R D C j) = ∑ i : PS2Idx, psPi2Val R D C i * (ps2T R D).δ i j := by
        intro j hj
        have hE : ∀ (k : PS2Idx), (k = .a 0 ∨ k = .a 1 ∨ k = .b 0 ∨ k = .b 1 ∨ k = .c 0 ∨ k = .c 1 ∨ k = .c 2) →
            (uAlg R).d (psPi2Val R D C k) = 0 →
            (uAlg R).d (psPi2Val R D C k) = ∑ i : PS2Idx, psPi2Val R D C i * (ps2T R D).δ i k :=
          fun k hk hd ↦ hd.trans (Finset.sum_eq_zero fun i _ ↦ by rw [ps2_δ_col_E R D i k hk, mul_zero]).symm
        cases j with
        | a k => fin_cases k <;> exact hE _ (by decide) (UClosed0.ofC0 ((c0_xR R).mul (c0_aa R _))).closed
        | b k => fin_cases k <;> exact hE _ (by decide) (UClosed0.ofC0 ((c0_xR R).mul (c0_ab R _))).closed
        | c k => fin_cases k <;> exact hE _ (by decide) (UClosed0.ofC0 ((c0_xR R).mul (c0_ac R _))).closed
        | q k => fin_cases k <;> simp at hj
        | qr k =>
          fin_cases k
          · dsimp only; simp only [Fin.zero_eta]
            have hr := congrArg (fun x ↦ -p1U R x) (psPi2Raw_d R .qx)
            rw [← p1u_d, ← ud_neg] at hr
            rw [ps2_sum_univ]; simp only [ps2_δ_qr0 R D C, mul_zero, add_zero, ps2_sum_red, psPi2Val, psPi2Core,
              ps2RedToIdx, ud_add, ud_sub, ud_mul0_cl hxa0.spec.mem hxa0.closed,
              ud_mul0_cl hxc0.spec.mem hxc0.closed, hr]
            change -(p1U R (∑ i : PS2Red, psPi2Raw R i * ps2DeltaRaw R i .qx)) - _ + _ = _
            rw [show (∑ i : PS2Red, psPi2Raw R i * ps2DeltaRaw R i .qx) =
              (ps2RedAll.map (fun i ↦ psPi2Raw R i * ps2DeltaRaw R i .qx)).sum from rfl]
            simp only [ps2RedAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              ps2DeltaRaw, psPi2Raw, p1u_add, p1u_sub, p1u_neg, p1u_mul, p1u_zero,
              Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, mul_add, mul_neg, mul_assoc]
            abel
          · dsimp only; simp only [Fin.mk_one]
            have hr := congrArg (fun x ↦ -p1U R x) (psPi2Raw_d R .qy)
            rw [← p1u_d, ← ud_neg] at hr
            rw [ps2_sum_univ]; simp only [ps2_δ_qr1 R D C, mul_zero, add_zero, ps2_sum_red, psPi2Val, psPi2Core,
              ps2RedToIdx, ud_sub, ud_mul0_cl hxb1.spec.mem hxb1.closed, hr]
            change -(p1U R (∑ i : PS2Red, psPi2Raw R i * ps2DeltaRaw R i .qy)) - _ = _
            rw [show (∑ i : PS2Red, psPi2Raw R i * ps2DeltaRaw R i .qy) =
              (ps2RedAll.map (fun i ↦ psPi2Raw R i * ps2DeltaRaw R i .qy)).sum from rfl]
            simp only [ps2RedAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              ps2DeltaRaw, psPi2Raw, p1u_add, p1u_sub, p1u_neg, p1u_mul, p1u_zero,
              Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, mul_add, mul_neg, mul_assoc]
            abel
        | qrx k =>
          fin_cases k
          · dsimp only; simp only [Fin.zero_eta]
            rw [ps2_sum_univ]
            have ht := ps2_δ_tail_to_tail R D
            rw [ht (.q 0) (.qrx 0) (by decide) (by decide), ht (.q 1) (.qrx 0) (by decide) (by decide),
                ht (.q 2) (.qrx 0) (by decide) (by decide), ht (.qrx 0) (.qrx 0) (by decide) (by decide),
                ht (.qrx 1) (.qrx 0) (by decide) (by decide), ht (.qry 0) (.qrx 0) (by decide) (by decide)]
            have hq : psPi2Val R D C (.q 1) * eU R 7 = psPi2Val R D C (.q 1) := (psPi2_spec R D C (.q 1)).right
            simp only [reduceCtorEq, false_and, and_false, true_and, and_self, ↓reduceIte, mul_zero, add_zero, hq,
              PS2Idx.q.injEq, PS2Idx.qrx.injEq, PS2Idx.qry.injEq, Fin.isValue, Fin.reduceEq]
            have hsum_eq : ∑ i : PS2Red, psPi2Val R D C (ps2RedToIdx i) * (ps2T R D).δ (ps2RedToIdx i) (.qrx 0) =
                ∑ i : PS2Red, psPi2Core R D C (ps2RedToIdx i) * (ps2T R D).δ (ps2RedToIdx i) (.qrx 0) :=
              Finset.sum_congr rfl fun r _ ↦ by cases r <;> first | rfl | (dsimp only [ps2RedToIdx]; rw [ps2_δ_qrx0 R D C]; dsimp only; rw [mul_zero, mul_zero])
            rw [hsum_eq]; change (uAlg R).d 0 = _ + -(∑ _ : PS2Red, _); rw [ud_zero]; abel
          · dsimp only; simp only [Fin.mk_one]
            rw [ps2_sum_univ]
            have ht := ps2_δ_tail_to_tail R D
            rw [ht (.q 0) (.qrx 1) (by decide) (by decide), ht (.q 1) (.qrx 1) (by decide) (by decide),
                ht (.q 2) (.qrx 1) (by decide) (by decide), ht (.qrx 0) (.qrx 1) (by decide) (by decide),
                ht (.qrx 1) (.qrx 1) (by decide) (by decide), ht (.qry 0) (.qrx 1) (by decide) (by decide)]
            have hq : psPi2Val R D C (.q 2) * eU R 7 = psPi2Val R D C (.q 2) := (psPi2_spec R D C (.q 2)).right
            simp only [reduceCtorEq, false_and, and_false, true_and, and_self, ↓reduceIte, mul_zero, add_zero, hq,
              PS2Idx.q.injEq, PS2Idx.qrx.injEq, PS2Idx.qry.injEq, Fin.isValue, Fin.reduceEq]
            have h0 : (ps2T R D).δ (.qry 1) (.qrx 1) = 0 := by
              dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
              rw [ps_δ_eq_b]; simp [p1SuccDelta, p1u_zero]
            have hsum_eq : ∑ i : PS2Red, psPi2Val R D C (ps2RedToIdx i) * (ps2T R D).δ (ps2RedToIdx i) (.qrx 1) =
                ∑ i : PS2Red, psPi2Core R D C (ps2RedToIdx i) * (ps2T R D).δ (ps2RedToIdx i) (.qrx 1) :=
              Finset.sum_congr rfl fun r _ ↦ by cases r <;> first | rfl | (dsimp only [ps2RedToIdx]; rw [h0, mul_zero, mul_zero])
            rw [hsum_eq]; change (uAlg R).d 0 = _ + -(∑ _ : PS2Red, _); rw [ud_zero]; abel
        | qry k =>
          fin_cases k
          · dsimp only; simp only [Fin.zero_eta]
            rw [ps2_sum_univ]
            have ht := ps2_δ_tail_to_tail R D
            rw [ht (.q 0) (.qry 0) (by decide) (by decide), ht (.q 1) (.qry 0) (by decide) (by decide),
                ht (.q 2) (.qry 0) (by decide) (by decide), ht (.qrx 0) (.qry 0) (by decide) (by decide),
                ht (.qrx 1) (.qry 0) (by decide) (by decide), ht (.qry 0) (.qry 0) (by decide) (by decide)]
            have hq : psPi2Val R D C (.q 0) * eU R 7 = psPi2Val R D C (.q 0) := (psPi2_spec R D C (.q 0)).right
            simp only [reduceCtorEq, false_and, and_false, true_and, and_self, ↓reduceIte, mul_zero, add_zero, mul_neg, hq,
              PS2Idx.q.injEq, PS2Idx.qrx.injEq, PS2Idx.qry.injEq, Fin.isValue, Fin.reduceEq]
            have h0 : (ps2T R D).δ (.qry 1) (.qry 0) = 0 := by
              dsimp only [ps2T, psVertSub, reindex, subData, ps2Equiv, Equiv.coe_fn_mk, ps2ToSub]
              rw [ps_δ_ne_b R D (by decide)]; simp [p1PredDelta, succVal_zero]
            have hsum_eq : ∑ i : PS2Red, psPi2Val R D C (ps2RedToIdx i) * (ps2T R D).δ (ps2RedToIdx i) (.qry 0) =
                ∑ i : PS2Red, psPi2Core R D C (ps2RedToIdx i) * (ps2T R D).δ (ps2RedToIdx i) (.qry 0) :=
              Finset.sum_congr rfl fun r _ ↦ by cases r <;> first | rfl | (dsimp only [ps2RedToIdx]; rw [h0, mul_zero, mul_zero])
            rw [hsum_eq]; change (uAlg R).d 0 = _ + -(∑ _ : PS2Red, _); rw [ud_zero]; abel
          · dsimp only; simp only [Fin.mk_one]
            have hr : (uAlg R).d (p1U R (pA R .rel2S rfl)) = p1U R (∑ i : PS2Red, psPi2Raw R i * ps2DeltaRaw R i .qr) := by
              have h := congrArg (p1U R) (psPi2Raw_d R .qr); rwa [← p1u_d] at h
            rw [ps2_sum_univ]
            have hq1 : psPi2Val R D C (.q 1) * eU R 7 = psPi2Val R D C (.q 1) := (psPi2_spec R D C (.q 1)).right
            simp only [ps2_δ_qry1 R D C, mul_zero, add_zero, mul_neg, hq1]
            simp only [ps2_sum_red, psPi2Val, psPi2Core, ps2RedToIdx, ps2_δ_qrx0 R D C,
              ud_add, ud_sub, ud_mul0_cl hxa0.spec.mem hxa0.closed,
              ud_mul0_cl hxb1.spec.mem hxb1.closed, ud_mul0_cl hxc0.spec.mem hxc0.closed, hr]
            change p1U R (∑ i : PS2Red, psPi2Raw R i * ps2DeltaRaw R i .qr) - _ - _ + _ = _
            rw [show (∑ i : PS2Red, psPi2Raw R i * ps2DeltaRaw R i .qr) =
              (ps2RedAll.map (fun i ↦ psPi2Raw R i * ps2DeltaRaw R i .qr)).sum from rfl]
            simp only [ps2RedAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              ps2DeltaRaw,
              show ∀ k, psPi2Raw R (.a k) = xR R * aa R k.castSucc from fun _ ↦ rfl,
              show ∀ k, psPi2Raw R (.b k) = xR R * ab R k.castSucc from fun _ ↦ rfl,
              show ∀ k, psPi2Raw R (.c k) = xR R * ac R k.castSucc from fun _ ↦ rfl,
              Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = 2 from rfl,
              p1u_add, p1u_sub, p1u_neg, p1u_mul, p1u_zero,
              Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_mul, zero_add,
              mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_neg, mul_assoc]
            generalize p1U R (psPi2Raw R .qx) = Qx
            generalize p1U R (psPi2Raw R .qy) = Qy
            generalize (uAlg R).d C.lq0 = dlq0
            generalize (uAlg R).d C.lq1 = dlq1
            generalize (uAlg R).d C.lv = dlv
            generalize C.kq0 = kq0; generalize C.kq1 = kq1; generalize C.kv = kv
            generalize p1U R (xQ R) = xqu; generalize p1U R (yQ R) = yqu
            abel
      have hq0_d := chain_of_pair_zero (ps2T R D) (psPi2Val R D C) (.q 0) (.qry 0) (-1)
        (fun i ↦ (psPi2_spec R D C i).mem) (fun i ↦ (psPi2_spec R D C i).right)
        (by rw [ps2_δ_tail_to_tail R D _ _ (by decide) (by decide)]; change -eU R 7 = (-1 : ℤ) • eU R 7; simp)
        (by rw [← hcore_d (.qry 0) (by decide)]; exact ud_zero)
        (fun i hi hδ ↦ by
          by_cases hq : i = .q 0 ∨ i = .q 1 ∨ i = .q 2
          · rcases hq with rfl | rfl | rfl
            · exact (hi rfl).elim
            · exact (hδ (by rw [ps2_δ_tail_to_tail R D _ _ (by decide) (by decide)]; simp)).elim
            · exact (hδ (by rw [ps2_δ_tail_to_tail R D _ _ (by decide) (by decide)]; simp)).elim
          · push_neg at hq; exact hcore_d i hq)
      have hq1_d := chain_of_pair_zero (ps2T R D) (psPi2Val R D C) (.q 1) (.qrx 0) 1
        (fun i ↦ (psPi2_spec R D C i).mem) (fun i ↦ (psPi2_spec R D C i).right)
        (by rw [ps2_δ_tail_to_tail R D _ _ (by decide) (by decide)]; change eU R 7 = (1 : ℤ) • eU R 7; simp)
        (by rw [← hcore_d (.qrx 0) (by decide)]; exact ud_zero)
        (fun i hi hδ ↦ by
          by_cases hq : i = .q 0 ∨ i = .q 1 ∨ i = .q 2
          · rcases hq with rfl | rfl | rfl
            · exact hq0_d
            · exact (hi rfl).elim
            · exact (hδ (by rw [ps2_δ_qrx0 R D C]; rfl)).elim
          · push_neg at hq; exact hcore_d i hq)
      have hq2_d := chain_of_pair_zero (ps2T R D) (psPi2Val R D C) (.q 2) (.qrx 1) 1
        (fun i ↦ (psPi2_spec R D C i).mem) (fun i ↦ (psPi2_spec R D C i).right)
        (by rw [ps2_δ_tail_to_tail R D _ _ (by decide) (by decide)]; change eU R 7 = (1 : ℤ) • eU R 7; simp)
        (by rw [← hcore_d (.qrx 1) (by decide)]; exact ud_zero)
        (fun i hi _ ↦ by
          by_cases hq : i = .q 0 ∨ i = .q 1 ∨ i = .q 2
          · rcases hq with rfl | rfl | rfl
            · exact hq0_d
            · exact hq1_d
            · exact (hi rfl).elim
          · push_neg at hq; exact hcore_d i hq)
      intro j
      by_cases hq : j = .q 0 ∨ j = .q 1 ∨ j = .q 2
      · rcases hq with rfl | rfl | rfl
        · exact hq0_d
        · exact hq1_d
        · exact hq2_d
      · push_neg at hq; exact hcore_d j hq
    rw [Fintype.sum_unique, ← Equiv.sum_comp ps2Equiv]
    have hg := h1 (ps2Equiv.symm g)
    simp only [ps2T, reindex, Equiv.apply_symm_apply] at hg
    change (0 : (uAlg R).A) * _ + ((0 : ℤ).negOnePow : ℤ) • (uAlg R).d (psPi2Val R D C (ps2Equiv.symm g)) = _
    simpa [Int.negOnePow_zero] using hg

/-! ### Acyclicity of `cone (psPi2)` -/

private def ps2PureDeg : Unit ⊕ PS2Red → ℤ
  | .inl () => 0
  | .inr (.a _) | .inr (.b _) | .inr (.c _) => -1
  | .inr .qx | .inr .qy => -2
  | .inr .qr => -3

private def ps2PureVert : Unit ⊕ PS2Red → Fin 8
  | .inl () => 2
  | .inr (.a _) | .inr (.b _) | .inr (.c _) => 4
  | .inr .qx | .inr .qy => 6
  | .inr .qr => 7

private def ps2ConeDel : Unit ⊕ PS2Red → Unit ⊕ PS2Red → pathAlgebra R (P1V true)
  | .inl (), .inr i => -psPi2Raw R i
  | .inr j, .inr i => ps2DeltaRaw R j i
  | _, _ => 0

private lemma sum_ps2Cone {M : Type*} [AddCommMonoid M] (f : Unit ⊕ PS2Red → M) :
    ∑ i : Unit ⊕ PS2Red, f i =
      f (.inl ()) + f (.inr (.a 0)) + f (.inr (.a 1)) + f (.inr (.b 0)) + f (.inr (.b 1)) +
      f (.inr (.c 0)) + f (.inr (.c 1)) + f (.inr (.c 2)) + f (.inr .qx) + f (.inr .qy) + f (.inr .qr) := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique]
  change f (.inl ()) + (ps2RedAll.map (fun i ↦ f (.inr i))).sum = _
  simp only [ps2RedAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]

private lemma ps2DeltaRaw_spec (j i : PS2Red) :
    HasSpec (withPin := true) R (P1V.of true (ps2PureVert (.inr j))) (P1V.of true (ps2PureVert (.inr i)))
      (ps2PureDeg (.inr i) - ps2PureDeg (.inr j) + 1) (ps2DeltaRaw R j i) := by
  have ht := (c0_t (withPin := true) R).spec
  match j, i with
  | .a k, .qx => exact ht.mul (c0_aq0 R k.castSucc).spec
  | .a k, .qy => exact ht.mul (c0_aq0 R k.succ).spec
  | .b k, .qx => exact ht.mul (c0_aq1 R k.castSucc).spec
  | .b k, .qy => exact ht.mul (c0_aq1 R k.succ).spec
  | .c k, .qx => exact (ht.mul (c0_aV R k.castSucc).spec).neg
  | .c k, .qy => exact (ht.mul (c0_aV R k.succ).spec).neg
  | .a k, .qr => exact ht.mul (HasSpec.ofLabel R (.qR 0 k) rfl)
  | .b k, .qr => exact ht.mul (HasSpec.ofLabel R (.qR 1 k) rfl)
  | .c k, .qr => exact (ht.mul (HasSpec.ofLabel R (.vzR 0 k) rfl)).neg
  | .qx, .qr => exact (c0_yQ R).spec.neg
  | .qy, .qr => exact (c0_xQ R).spec
  | .a _, .a _ | .a _, .b _ | .a _, .c _
  | .b _, .a _ | .b _, .b _ | .b _, .c _
  | .c _, .a _ | .c _, .b _ | .c _, .c _
  | .qx, .a _ | .qx, .b _ | .qx, .c _ | .qx, .qx | .qx, .qy
  | .qy, .a _ | .qy, .b _ | .qy, .c _ | .qy, .qx | .qy, .qy
  | .qr, _ => exact HasSpec.zero R

/-- The pure 11-generator twisted complex `cone (psPi2Raw)` in `uAlg R`. -/
private def ps2ConePure : Data (uAlg R) (Unit ⊕ PS2Red) where
  deg := ps2PureDeg
  f i := eU R (ps2PureVert i)
  f_mem i := (USpec.eU (ps2PureVert i)).mem
  f_idem i := (USpec.eU (ps2PureVert i)).left
  f_d i := by rw [p1u_d, eP1_d, p1u_zero]
  δ j i := p1U R (-ps2ConeDel R j i)
  δ_mem j i := by
    rcases j with ⟨⟩ | j <;> rcases i with ⟨⟩ | i
    · simp [ps2ConeDel, p1u_zero]
    · simp only [ps2ConeDel, neg_neg]
      have h := (USpec.ofHS (ps2Raw_spec R i)).mem
      cases i <;> exact h
    · simp [ps2ConeDel, p1u_zero]
    · exact (USpec.ofHS (ps2DeltaRaw_spec R j i).neg).mem
  δ_left j i := by
    rcases j with ⟨⟩ | j <;> rcases i with ⟨⟩ | i
    · simp [ps2ConeDel, p1u_zero]
    · simp only [ps2ConeDel, neg_neg]; exact (USpec.ofHS (ps2Raw_spec R i)).left
    · simp [ps2ConeDel, p1u_zero]
    · exact (USpec.ofHS (ps2DeltaRaw_spec R j i).neg).left
  δ_right j i := by
    rcases j with ⟨⟩ | j <;> rcases i with ⟨⟩ | i
    · simp [ps2ConeDel, p1u_zero]
    · simp only [ps2ConeDel, neg_neg]
      have h := (USpec.ofHS (ps2Raw_spec R i)).right
      cases i <;> exact h
    · simp [ps2ConeDel, p1u_zero]
    · exact (USpec.ofHS (ps2DeltaRaw_spec R j i).neg).right
  mc j l := by
    rcases j with ⟨⟩ | j
    · rw [sum_ps2Cone]
      rcases l with ⟨⟩ | l
      · simp [ps2ConeDel, p1u_zero]
      · simp only [ps2ConeDel, ps2PureDeg, neg_neg, mul_zero, zero_mul, add_zero, zero_add,
          Int.negOnePow_zero, Units.val_one, one_zsmul, p1u_zero, p1u_neg, mul_neg]
        rw [p1u_d, psPi2Raw_d R l]
        rw [show (∑ i : PS2Red, psPi2Raw R i * ps2DeltaRaw R i l) =
          (ps2RedAll.map (fun i ↦ psPi2Raw R i * ps2DeltaRaw R i l)).sum from rfl]
        simp only [ps2RedAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          zero_mul, neg_zero, p1u_add, p1u_mul]; abel
    · rcases l with ⟨⟩ | l
      · simp [ps2ConeDel, p1u_zero]
      · rw [sum_ps2Cone]
        simp only [ps2ConeDel, zero_mul, zero_add, p1u_zero]
        cases j <;> cases l
        all_goals first
          | (simp only [ps2DeltaRaw, ps2PureDeg, p1u_neg, p1u_zero, mul_zero, zero_mul, add_zero, zero_add,
              neg_zero, ud_neg, p1u_d, neg_neg, show ((-1 : ℤ).negOnePow : ℤ) = -1 from by decide, neg_one_zsmul,
              ← p1u_mul, ((c0_t (withPin := true) R).mul (c0_aq0 R _)).closed,
              ((c0_t (withPin := true) R).mul (c0_aq1 R _)).closed,
              ((c0_t (withPin := true) R).mul (c0_aV R _)).closed,
              (c0_xQ (withPin := true) R).closed, (c0_yQ (withPin := true) R).closed, smul_zero, map_zero]; done)
          | (simp [ps2DeltaRaw, p1u_zero]; done)
          | (simp only [ps2DeltaRaw, ps2PureDeg, p1u_neg, p1u_zero, mul_zero, zero_mul, add_zero, zero_add,
              neg_zero, ud_neg, p1u_d, neg_neg, show ((-1 : ℤ).negOnePow : ℤ) = -1 from by decide, neg_one_zsmul]
             rw [dP1_mul_deg0 R (c0_t (withPin := true) R).spec (c0_t R).closed, dP1_pA]
             (try (rename_i k; fin_cases k)) <;>
               (simp [p1LabelBoundary, p1u_mul, p1u_sub, mul_sub, mul_assoc]; try abel))

/-- Explicit `p1Alg R true` map `shift ps2ConePure 1 ⟶ p1TestTri2_1`. -/
private def psPhi2Raw (j : Fin 17) (i : Unit ⊕ PS2Red) : pathAlgebra R (P1V true) :=
  match j.1, i with
  | 0, .inl () => eP1 R 2
  | 1, .inr .qy => -ar2 R
  | 2, .inr (.a k) => aa R k.castSucc
  | 2, .inr (.b k) => ab R k.castSucc
  | 2, .inr (.c k) => ac R k.castSucc
  | 2, .inr .qx => ar2 R
  | 3, .inr .qy => at_ R * aq0 R 0
  | 4, .inr .qy => at_ R * aq0 R 1
  | 5, .inr .qy => at_ R * aq0 R 2
  | 6, .inr .qx => -(at_ R * aq0 R 2)
  | 7, .inr .qy => at_ R * aq1 R 0
  | 8, .inr .qy => at_ R * aq1 R 1
  | 9, .inr .qy => at_ R * aq1 R 2
  | 10, .inr .qx => -(at_ R * aq1 R 2)
  | 11, .inr .qy => -(at_ R * aV R 0)
  | 12, .inr .qy => -(at_ R * aV R 1)
  | 13, .inr .qy => -(at_ R * aV R 2)
  | 14, .inr .qy => -(at_ R * aV R 3)
  | 15, .inr .qx => at_ R * aV R 3
  | 16, .inr .qr => eP1 R 7
  | _, _ => 0

private def psT21V (j : Fin 17) : Fin 8 :=
  if j.1 = 0 then 2 else if j.1 = 1 ∨ j.1 = 2 then 3 else if j.1 = 16 then 7 else 4

private def psT21D (j : Fin 17) : ℤ :=
  if j.1 = 0 then 1 else if j.1 = 1 ∨ j.1 = 2 then 0 else if j.1 = 16 then -2 else -1

private lemma psPhi2Raw_spec (j : Fin 17) (i : Unit ⊕ PS2Red) :
    HasSpec (withPin := true) R (P1V.of true (psT21V j)) (P1V.of true (ps2PureVert i))
      ((ps2PureDeg i + 1) - psT21D j) (psPhi2Raw R j i) := by
  have ht := (c0_t (withPin := true) R).spec
  rcases j with ⟨j, hj⟩; dsimp only [psPhi2Raw, psT21V, psT21D]
  match j, i with
  | 0, .inl () => exact ⟨eP1_idem R _, eP1_idem R _, eP1_mem R _⟩
  | 1, .inr .qy => exact (HasSpec.ofLabel R .rel2 rfl).neg
  | 2, .inr (.a k) => exact (c0_aa R k.castSucc).spec
  | 2, .inr (.b k) => exact (c0_ab R k.castSucc).spec
  | 2, .inr (.c k) => exact (c0_ac R k.castSucc).spec
  | 2, .inr .qx => exact HasSpec.ofLabel R .rel2 rfl
  | 3, .inr .qy => exact ht.mul (c0_aq0 R 0).spec
  | 4, .inr .qy => exact ht.mul (c0_aq0 R 1).spec
  | 5, .inr .qy => exact ht.mul (c0_aq0 R 2).spec
  | 6, .inr .qx => exact (ht.mul (c0_aq0 R 2).spec).neg
  | 7, .inr .qy => exact ht.mul (c0_aq1 R 0).spec
  | 8, .inr .qy => exact ht.mul (c0_aq1 R 1).spec
  | 9, .inr .qy => exact ht.mul (c0_aq1 R 2).spec
  | 10, .inr .qx => exact (ht.mul (c0_aq1 R 2).spec).neg
  | 11, .inr .qy => exact (ht.mul (c0_aV R 0).spec).neg
  | 12, .inr .qy => exact (ht.mul (c0_aV R 1).spec).neg
  | 13, .inr .qy => exact (ht.mul (c0_aV R 2).spec).neg
  | 14, .inr .qy => exact (ht.mul (c0_aV R 3).spec).neg
  | 15, .inr .qx => exact ht.mul (c0_aV R 3).spec
  | 16, .inr .qr => exact ⟨eP1_idem R _, eP1_idem R _, eP1_mem R _⟩
  | 0, .inr _ | 1, .inl _ | 1, .inr (.a _) | 1, .inr (.b _) | 1, .inr (.c _) | 1, .inr .qx | 1, .inr .qr
  | 2, .inl _ | 2, .inr .qy | 2, .inr .qr
  | 3, .inl _ | 3, .inr (.a _) | 3, .inr (.b _) | 3, .inr (.c _) | 3, .inr .qx | 3, .inr .qr
  | 4, .inl _ | 4, .inr (.a _) | 4, .inr (.b _) | 4, .inr (.c _) | 4, .inr .qx | 4, .inr .qr
  | 5, .inl _ | 5, .inr (.a _) | 5, .inr (.b _) | 5, .inr (.c _) | 5, .inr .qx | 5, .inr .qr
  | 6, .inl _ | 6, .inr (.a _) | 6, .inr (.b _) | 6, .inr (.c _) | 6, .inr .qy | 6, .inr .qr
  | 7, .inl _ | 7, .inr (.a _) | 7, .inr (.b _) | 7, .inr (.c _) | 7, .inr .qx | 7, .inr .qr
  | 8, .inl _ | 8, .inr (.a _) | 8, .inr (.b _) | 8, .inr (.c _) | 8, .inr .qx | 8, .inr .qr
  | 9, .inl _ | 9, .inr (.a _) | 9, .inr (.b _) | 9, .inr (.c _) | 9, .inr .qx | 9, .inr .qr
  | 10, .inl _ | 10, .inr (.a _) | 10, .inr (.b _) | 10, .inr (.c _) | 10, .inr .qy | 10, .inr .qr
  | 11, .inl _ | 11, .inr (.a _) | 11, .inr (.b _) | 11, .inr (.c _) | 11, .inr .qx | 11, .inr .qr
  | 12, .inl _ | 12, .inr (.a _) | 12, .inr (.b _) | 12, .inr (.c _) | 12, .inr .qx | 12, .inr .qr
  | 13, .inl _ | 13, .inr (.a _) | 13, .inr (.b _) | 13, .inr (.c _) | 13, .inr .qx | 13, .inr .qr
  | 14, .inl _ | 14, .inr (.a _) | 14, .inr (.b _) | 14, .inr (.c _) | 14, .inr .qx | 14, .inr .qr
  | 15, .inl _ | 15, .inr (.a _) | 15, .inr (.b _) | 15, .inr (.c _) | 15, .inr .qy | 15, .inr .qr
  | 16, .inl _ | 16, .inr (.a _) | 16, .inr (.b _) | 16, .inr (.c _) | 16, .inr .qx | 16, .inr .qy
  | _ + 17, _ => exact HasSpec.zero R

set_option maxHeartbeats 800000 in
private lemma psPhi2Raw_chain (j : Fin 17) (l : Unit ⊕ PS2Red) :
    (∑ i : Fin 17, tri2_1Del (withPin := true) R j i * psPhi2Raw R i l) +
      ((psT21D j).negOnePow : ℤ) • dP1 R (psPhi2Raw R j l) =
    ∑ i : Unit ⊕ PS2Red, psPhi2Raw R j i * ps2ConeDel R i l := by
  have hS : ∀ (f : Fin 17 → pathAlgebra R (P1V true)), ∑ i : Fin 17, f i =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
      f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ +
      f ⟨12, by decide⟩ + f ⟨13, by decide⟩ + f ⟨14, by decide⟩ + f ⟨15, by decide⟩ +
      f ⟨16, by decide⟩ := fun f ↦ by simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
  have hxRL := (c0_xR (withPin := true) R).spec.left
  have hr2SL := (HasSpec.ofLabel (withPin := true) R .rel2S rfl).left
  have hr2SR := (HasSpec.ofLabel (withPin := true) R .rel2S rfl).right
  have hxQR : xQ (withPin := true) R * eP1 R 7 = xQ R := (c0_xQ (withPin := true) R).spec.right
  have hyQR : yQ (withPin := true) R * eP1 R 7 = yQ R := (c0_yQ (withPin := true) R).spec.right
  have hq0R := fun k ↦ (HasSpec.ofLabel (withPin := true) R (.qR 0 k) rfl).right
  have hq1R := fun k ↦ (HasSpec.ofLabel (withPin := true) R (.qR 1 k) rfl).right
  have hvR := fun k ↦ (HasSpec.ofLabel (withPin := true) R (.vzR 0 k) rfl).right
  have hq0 := fun k ↦ ((c0_t (withPin := true) R).mul (c0_aq0 R k)).closed
  have hq1 := fun k ↦ ((c0_t (withPin := true) R).mul (c0_aq1 R k)).closed
  have hv0 := fun k ↦ ((c0_t (withPin := true) R).mul (c0_aV R k)).closed
  have hmid (j : Fin 17) (a : PS2Red) (u : pathAlgebra R (P1V true))
      (h1 : ∀ i : Fin 17, i ≠ 16 → tri2_1Del (withPin := true) R j i = 0)
      (h2 : ∀ i : Unit ⊕ PS2Red, i ≠ .inr a → psPhi2Raw R j i = 0)
      (h3 : psPhi2Raw R j (.inr a) = u) (hdu : dP1 R u = 0) (ha_ne : a ≠ .qr)
      (ha_del : ∀ s : Unit ⊕ PS2Red, s ≠ .inr .qr → ps2ConeDel R (.inr a) s = 0)
      (hqr : tri2_1Del (withPin := true) R j 16 * eP1 R 7 = u * ps2DeltaRaw R a .qr)
      (l : Unit ⊕ PS2Red) :
      (∑ i : Fin 17, tri2_1Del (withPin := true) R j i * psPhi2Raw R i l) +
        ((psT21D j).negOnePow : ℤ) • dP1 R (psPhi2Raw R j l) =
      ∑ i : Unit ⊕ PS2Red, psPhi2Raw R j i * ps2ConeDel R i l := by
    rw [Finset.sum_eq_single 16 (fun i _ hi ↦ by rw [h1 i hi, zero_mul]) (by simp),
      Finset.sum_eq_single (.inr a) (fun i _ hi ↦ by rw [h2 i hi, zero_mul]) (by simp), h3]
    by_cases hl : l = .inr .qr
    · subst hl; rw [h2 _ (by intro h; cases h; exact ha_ne rfl), map_zero, smul_zero, add_zero]; exact hqr
    · rw [ha_del l hl, mul_zero,
        show psPhi2Raw R 16 l = 0 from by rcases l with ⟨⟩ | s; rfl; cases s <;> first | rfl | exact absurd rfl hl,
        mul_zero, zero_add]
      by_cases hla : l = .inr a
      · subst hla; rw [h3, hdu, smul_zero]
      · rw [h2 l hla, map_zero, smul_zero]
  have h16_del : ∀ (j : Fin 17), 3 ≤ j.1 → j.1 ≤ 15 → ∀ i : Fin 17, i ≠ 16 → tri2_1Del (withPin := true) R j i = 0 := by
    intro j hj1 hj2 i hi; unfold tri2_1Del; have : i.1 ≠ 16 := fun h ↦ hi (Fin.ext h); split_ifs <;> first | rfl | omega
  have h16_eq : ∀ (j : Fin 17), 3 ≤ j.1 → j.1 ≤ 15 → tri2_1Del (withPin := true) R j 16 = tri2_1Out R j.1 := by
    intro j hj1 hj2; unfold tri2_1Del; split_ifs <;> first | rfl | omega
  have hqy_del : ∀ s : Unit ⊕ PS2Red, s ≠ .inr .qr → ps2ConeDel R (.inr .qy) s = 0 := by
    rintro (⟨⟩ | s) hs; rfl; cases s <;> first | rfl | exact absurd rfl hs
  have hqx_del : ∀ s : Unit ⊕ PS2Red, s ≠ .inr .qr → ps2ConeDel R (.inr .qx) s = 0 := by
    rintro (⟨⟩ | s) hs; rfl; cases s <;> first | rfl | exact absurd rfl hs
  fin_cases j
  · rw [hS, sum_ps2Cone]; rcases l with ⟨⟩ | (k | k | k | _ | _ | _)
    · simp [psPhi2Raw, ps2ConeDel, tri2_1Del]
    · simp only [psPhi2Raw, ps2ConeDel, psPi2Raw, psT21D, mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero]
      change -(xR R) * aa R k.castSucc = eP1 R 2 * -(xR R * aa R k.castSucc)
      rw [neg_mul, mul_neg, ← mul_assoc]; exact congrArg (fun u ↦ -(u * _)) hxRL.symm
    · simp only [psPhi2Raw, ps2ConeDel, psPi2Raw, psT21D, mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero]
      change -(xR R) * ab R k.castSucc = eP1 R 2 * -(xR R * ab R k.castSucc)
      rw [neg_mul, mul_neg, ← mul_assoc]; exact congrArg (fun u ↦ -(u * _)) hxRL.symm
    · simp only [psPhi2Raw, ps2ConeDel, psPi2Raw, psT21D, mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero]
      change -(xR R) * ac R k.castSucc = eP1 R 2 * -(xR R * ac R k.castSucc)
      rw [neg_mul, mul_neg, ← mul_assoc]; exact congrArg (fun u ↦ -(u * _)) hxRL.symm
    · simp only [psPhi2Raw, ps2ConeDel, psT21D, mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero,
        tri2_1Del, tri2_1In0, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, true_and,
        mul_neg, neg_mul, neg_neg, mul_assoc]
      have hL : eP1 R 2 * psPi2Raw R .qx = psPi2Raw R .qx := (ps2Raw_spec R .qx).left
      rw [hL]; simp only [psPi2Raw, mul_assoc]; abel
    · simp only [psPhi2Raw, ps2ConeDel, psT21D, mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero,
        tri2_1Del, tri2_1In0, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, true_and,
        mul_neg, neg_mul, neg_neg, mul_assoc]
      have hL : eP1 R 2 * psPi2Raw R .qy = psPi2Raw R .qy := (ps2Raw_spec R .qy).left
      rw [hL]; simp only [psPi2Raw, mul_assoc]; abel
    · simp only [psPhi2Raw, ps2ConeDel, psPi2Raw, psT21D, mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero, mul_neg, hr2SL]
      change -(pA R .rel2S rfl) * eP1 R 7 = -(pA R .rel2S rfl); rw [neg_mul, hr2SR]
  · rw [hS, sum_ps2Cone]; rcases l with ⟨⟩ | (k | k | k | _ | _ | _)
    all_goals first
      | (simp [psPhi2Raw, ps2ConeDel, ps2DeltaRaw, tri2_1Del]; done)
      | (simp only [psPhi2Raw, ps2ConeDel, ps2DeltaRaw, psT21D, mul_zero, zero_mul, add_zero, zero_add,
          map_zero, smul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, map_neg, tri2_1Del, tri2_1In1, ↓reduceIte,
          Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, true_and, or_false, true_or,
          dP1_ar2, dot3, dot4, mul_neg, mul_assoc]; abel; done)
      | (simp only [psPhi2Raw, ps2ConeDel, ps2DeltaRaw, psT21D, mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero]
         change -(ar2 R * xQ R) * eP1 R 7 = -ar2 R * xQ R; rw [neg_mul, neg_mul, mul_assoc]; exact congrArg (fun x ↦ -(ar2 R * x)) hxQR)
  · rw [hS, sum_ps2Cone]; rcases l with ⟨⟩ | (k | k | k | _ | _ | _)
    all_goals first
      | (simp [psPhi2Raw, ps2ConeDel, ps2DeltaRaw, tri2_1Del, (c0_aa R _).closed, (c0_ab R _).closed, (c0_ac R _).closed]; done)
      | (simp only [psPhi2Raw, ps2ConeDel, ps2DeltaRaw, psT21D, mul_zero, zero_mul, add_zero, zero_add,
          map_zero, smul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, tri2_1Del, tri2_1In2, ↓reduceIte,
          Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, true_and, false_or, or_true,
          dP1_ar2, dot3, dot4, mul_neg, mul_assoc, Fin.castSucc_zero, Fin.castSucc_one,
          show (2 : Fin 3).castSucc = 2 from rfl]; abel; done)
      | (simp only [psPhi2Raw, ps2ConeDel, ps2DeltaRaw, psT21D, mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero]
         change (-(ar2 R * yQ R) + tri2_1Corr2 R) * eP1 R 7 = _
         simp only [tri2_1Corr2, add_mul, sub_mul, neg_mul, mul_neg, mul_assoc, hyQR, hq0R, hq1R, hvR]; abel)
  · exact hmid 3 .qy _ (h16_del 3 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (hq0 0) (by decide) hqy_del (by rw [h16_eq 3 (by omega) (by omega)]; simp [psPhi2Raw, tri2_1Out, ps2DeltaRaw, mul_assoc, hxQR]) l
  · exact hmid 4 .qy _ (h16_del 4 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (hq0 1) (by decide) hqy_del (by rw [h16_eq 4 (by omega) (by omega)]; simp [psPhi2Raw, tri2_1Out, ps2DeltaRaw, mul_assoc, hxQR]) l
  · exact hmid 5 .qy _ (h16_del 5 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (hq0 2) (by decide) hqy_del (by rw [h16_eq 5 (by omega) (by omega)]; simp [psPhi2Raw, tri2_1Out, ps2DeltaRaw, mul_assoc, hxQR]) l
  · exact hmid 6 .qx _ (h16_del 6 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (by change dP1 R (-(at_ R * aq0 R 2)) = 0; rw [map_neg, hq0 2, neg_zero]) (by decide) hqx_del (by rw [h16_eq 6 (by omega) (by omega)]; simp [psPhi2Raw, tri2_1Out, ps2DeltaRaw, mul_assoc, hyQR]) l
  · exact hmid 7 .qy _ (h16_del 7 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (hq1 0) (by decide) hqy_del (by rw [h16_eq 7 (by omega) (by omega)]; simp [psPhi2Raw, tri2_1Out, ps2DeltaRaw, mul_assoc, hxQR]) l
  · exact hmid 8 .qy _ (h16_del 8 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (hq1 1) (by decide) hqy_del (by rw [h16_eq 8 (by omega) (by omega)]; simp [psPhi2Raw, tri2_1Out, ps2DeltaRaw, mul_assoc, hxQR]) l
  · exact hmid 9 .qy _ (h16_del 9 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (hq1 2) (by decide) hqy_del (by rw [h16_eq 9 (by omega) (by omega)]; simp [psPhi2Raw, tri2_1Out, ps2DeltaRaw, mul_assoc, hxQR]) l
  · exact hmid 10 .qx _ (h16_del 10 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (by change dP1 R (-(at_ R * aq1 R 2)) = 0; rw [map_neg, hq1 2, neg_zero]) (by decide) hqx_del (by rw [h16_eq 10 (by omega) (by omega)]; simp [psPhi2Raw, tri2_1Out, ps2DeltaRaw, mul_assoc, hyQR]) l
  · exact hmid 11 .qy _ (h16_del 11 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (by change dP1 R (-(at_ R * aV R 0)) = 0; rw [map_neg, hv0 0, neg_zero]) (by decide) hqy_del (by rw [h16_eq 11 (by omega) (by omega)]; simp [psPhi2Raw, tri2_1Out, ps2DeltaRaw, mul_assoc, hxQR]) l
  · exact hmid 12 .qy _ (h16_del 12 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (by change dP1 R (-(at_ R * aV R 1)) = 0; rw [map_neg, hv0 1, neg_zero]) (by decide) hqy_del (by rw [h16_eq 12 (by omega) (by omega)]; simp [psPhi2Raw, tri2_1Out, ps2DeltaRaw, mul_assoc, hxQR]) l
  · exact hmid 13 .qy _ (h16_del 13 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (by change dP1 R (-(at_ R * aV R 2)) = 0; rw [map_neg, hv0 2, neg_zero]) (by decide) hqy_del (by rw [h16_eq 13 (by omega) (by omega)]; simp [psPhi2Raw, tri2_1Out, ps2DeltaRaw, mul_assoc, hxQR]) l
  · exact hmid 14 .qy _ (h16_del 14 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (by change dP1 R (-(at_ R * aV R 3)) = 0; rw [map_neg, hv0 3, neg_zero]) (by decide) hqy_del (by rw [h16_eq 14 (by omega) (by omega)]; simp [psPhi2Raw, tri2_1Out, ps2DeltaRaw, mul_assoc, hxQR]) l
  · exact hmid 15 .qx _ (h16_del 15 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (hv0 3) (by decide) hqx_del (by rw [h16_eq 15 (by omega) (by omega)]; simp [psPhi2Raw, tri2_1Out, ps2DeltaRaw, mul_assoc, hyQR]) l
  · rw [Finset.sum_eq_zero fun i _ ↦ by
        rw [show tri2_1Del (withPin := true) R ⟨16, by decide⟩ i = 0 from by fin_cases i <;> rfl, zero_mul],
      zero_add, Finset.sum_eq_zero fun i _ ↦ by
        rcases i with ⟨⟩ | s
        · exact zero_mul _
        · cases s with
          | qr => rw [show ps2ConeDel R (.inr .qr) l = 0 from by rcases l with ⟨⟩ | t; rfl; cases t <;> rfl, mul_zero]
          | _ => exact zero_mul _]
    rcases l with ⟨⟩ | s
    · simp only [psPhi2Raw, map_zero, smul_zero]
    · cases s <;> simp only [psPhi2Raw, map_zero, eP1_d, smul_zero]

private def ps2Copy2 : Fin 12 → Fin 17 ⊕ (Unit ⊕ PS2Red)
  | ⟨0, _⟩ => .inl 2 | ⟨1, _⟩ => .inr (.inr (.a 0)) | ⟨2, _⟩ => .inr (.inr (.a 1))
  | ⟨3, _⟩ => .inl 6 | ⟨4, _⟩ => .inr (.inr (.b 0)) | ⟨5, _⟩ => .inr (.inr (.b 1))
  | ⟨6, _⟩ => .inl 10 | ⟨7, _⟩ => .inr (.inr (.c 0)) | ⟨8, _⟩ => .inr (.inr (.c 1))
  | ⟨9, _⟩ => .inr (.inr (.c 2)) | ⟨10, _⟩ => .inl 15 | ⟨11, _⟩ => .inr (.inr .qx)

private def ps2Copy1 : Fin 12 → Fin 17 ⊕ (Unit ⊕ PS2Red)
  | ⟨0, _⟩ => .inl 1 | ⟨1, _⟩ => .inl 3 | ⟨2, _⟩ => .inl 4 | ⟨3, _⟩ => .inl 5
  | ⟨4, _⟩ => .inl 7 | ⟨5, _⟩ => .inl 8 | ⟨6, _⟩ => .inl 9 | ⟨7, _⟩ => .inl 11
  | ⟨8, _⟩ => .inl 12 | ⟨9, _⟩ => .inl 13 | ⟨10, _⟩ => .inl 14 | ⟨11, _⟩ => .inr (.inr .qy)

private abbrev PS2SplitIdx := (Unit ⊕ Unit) ⊕ ((Fin 12 ⊕ Fin 12) ⊕ (Unit ⊕ Unit))

private def ps2SplitEquiv : PS2SplitIdx ≃ Fin 17 ⊕ (Unit ⊕ PS2Red) where
  toFun
    | .inl (.inl ()) => .inl 0 | .inl (.inr ()) => .inr (.inl ())
    | .inr (.inl (.inl k)) => ps2Copy2 k | .inr (.inl (.inr k)) => ps2Copy1 k
    | .inr (.inr (.inl ())) => .inl 16 | .inr (.inr (.inr ())) => .inr (.inr .qr)
  invFun
    | .inl ⟨0, _⟩ => .inl (.inl ()) | .inl ⟨1, _⟩ => .inr (.inl (.inr 0))
    | .inl ⟨2, _⟩ => .inr (.inl (.inl 0)) | .inl ⟨3, _⟩ => .inr (.inl (.inr 1))
    | .inl ⟨4, _⟩ => .inr (.inl (.inr 2)) | .inl ⟨5, _⟩ => .inr (.inl (.inr 3))
    | .inl ⟨6, _⟩ => .inr (.inl (.inl 3)) | .inl ⟨7, _⟩ => .inr (.inl (.inr 4))
    | .inl ⟨8, _⟩ => .inr (.inl (.inr 5)) | .inl ⟨9, _⟩ => .inr (.inl (.inr 6))
    | .inl ⟨10, _⟩ => .inr (.inl (.inl 6)) | .inl ⟨11, _⟩ => .inr (.inl (.inr 7))
    | .inl ⟨12, _⟩ => .inr (.inl (.inr 8)) | .inl ⟨13, _⟩ => .inr (.inl (.inr 9))
    | .inl ⟨14, _⟩ => .inr (.inl (.inr 10)) | .inl ⟨15, _⟩ => .inr (.inl (.inl 10))
    | .inl ⟨16, _⟩ => .inr (.inr (.inl ())) | .inl ⟨_ + 17, _⟩ => .inl (.inl ()) | .inr (.inl ()) => .inl (.inr ())
    | .inr (.inr (.a ⟨0, _⟩)) => .inr (.inl (.inl 1)) | .inr (.inr (.a ⟨1, _⟩)) => .inr (.inl (.inl 2))
    | .inr (.inr (.b ⟨0, _⟩)) => .inr (.inl (.inl 4)) | .inr (.inr (.b ⟨1, _⟩)) => .inr (.inl (.inl 5))
    | .inr (.inr (.c ⟨0, _⟩)) => .inr (.inl (.inl 7)) | .inr (.inr (.c ⟨1, _⟩)) => .inr (.inl (.inl 8))
    | .inr (.inr (.c ⟨2, _⟩)) => .inr (.inl (.inl 9)) | .inr (.inr .qx) => .inr (.inl (.inl 11))
    | .inr (.inr .qy) => .inr (.inl (.inr 11)) | .inr (.inr .qr) => .inr (.inr (.inr ()))
  left_inv x := by
    rcases x with (⟨⟩ | ⟨⟩) | ((k | k) | (⟨⟩ | ⟨⟩))
    all_goals first | rfl | (fin_cases k <;> rfl)
  right_inv x := by
    rcases x with j | (⟨⟩ | s)
    · fin_cases j <;> rfl
    · rfl
    · cases s with | a k | b k | c k => fin_cases k <;> rfl | _ => rfl

private lemma ps2Copy_disjoint (b a : Fin 12) :
    (match ps2Copy1 b, ps2Copy2 a with
      | .inl j, .inl l => tri2_1Del R j l | .inl j, .inr i => psPhi2Raw R j i
      | .inr _, .inl _ => 0 | .inr j, .inr i => -ps2ConeDel R j i) = 0 := by
  have htri : ∀ (j l : Fin 17), j.1 ∈ ({1, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14} : Finset ℕ) →
      l.1 ∈ ({2, 6, 10, 15} : Finset ℕ) → tri2_1Del (withPin := true) R j l = 0 := by
    intro j l hj hl
    rcases j with ⟨j, _⟩; rcases l with ⟨l, _⟩; simp at hj hl
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hl with rfl | rfl | rfl | rfl <;> rfl
  have hphi : ∀ (j : Fin 17) (i : PS2Red), j.1 ∈ ({1, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14} : Finset ℕ) →
      (match i with | .a _ | .b _ | .c _ | .qx => True | _ => False) →
      psPhi2Raw R j (.inr i) = 0 := by
    intro j i hj hi
    rcases i with k | k | k | _ | _ | _
    · rcases j with ⟨j, _⟩; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases j with ⟨j, _⟩; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases j with ⟨j, _⟩; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases j with ⟨j, _⟩; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · exact hi.elim
    · exact hi.elim
  by_cases hb : b.1 = 11
  · have hb' : b = 11 := Fin.ext hb; subst hb'
    fin_cases a <;> first | rfl | exact neg_zero
  · have hb' : ∃ j : Fin 17, ps2Copy1 b = .inl j ∧ j.1 ∈ ({1, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14} : Finset ℕ) := by
      rcases b with ⟨b, hblt⟩; interval_cases b
      · exact ⟨1, rfl, by simp⟩
      · exact ⟨3, rfl, by simp⟩
      · exact ⟨4, rfl, by simp⟩
      · exact ⟨5, rfl, by simp⟩
      · exact ⟨7, rfl, by simp⟩
      · exact ⟨8, rfl, by simp⟩
      · exact ⟨9, rfl, by simp⟩
      · exact ⟨11, rfl, by simp⟩
      · exact ⟨12, rfl, by simp⟩
      · exact ⟨13, rfl, by simp⟩
      · exact ⟨14, rfl, by simp⟩
      · exact absurd rfl hb
    obtain ⟨j, hbj, hj⟩ := hb'
    rw [hbj]
    rcases a with ⟨a, halt⟩; interval_cases a
    · exact htri j 2 hj (by simp)
    · exact hphi j (.a 0) hj trivial
    · exact hphi j (.a 1) hj trivial
    · exact htri j 6 hj (by simp)
    · exact hphi j (.b 0) hj trivial
    · exact hphi j (.b 1) hj trivial
    · exact htri j 10 hj (by simp)
    · exact hphi j (.c 0) hj trivial
    · exact hphi j (.c 1) hj trivial
    · exact hphi j (.c 2) hj trivial
    · exact htri j 15 hj (by simp)
    · exact hphi j .qx hj trivial

set_option maxHeartbeats 1200000 in
private lemma ps2ConePure_acyclic : IsAcyclic (ps2ConePure R) := by
  let P21 : Data (uAlg R) (Fin 17) := push (p1LocUHom R true) (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestTri2_1 R true))
  let P20 : Data (uAlg R) (Fin 12) := push (p1LocUHom R true) (@DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestTri2_0 R true))
  have hP21 : IsAcyclic P21 := p1TestU_acyclic R true 8
  have hP20 : IsAcyclic P20 := p1TestU_acyclic R true 7
  have hp1u_sum : ∀ {α : Type} (s : Finset α) (f : α → pathAlgebra R (P1V true)),
      p1U R (∑ i ∈ s, f i) = ∑ i ∈ s, p1U R (f i) :=
    fun s f ↦ map_sum (p1LocUHom R true).toAlgebraHom f s
  have hp1u_zsmul : ∀ (n : ℤ) (x : pathAlgebra R (P1V true)),
      p1U R (n • x) = n • p1U R x :=
    fun n x ↦ map_zsmul (p1LocUHom R true).toAlgebraHom n x
  let Φ : MapData (shift (ps2ConePure R) 1) P21 :=
    { φ := fun j i ↦ p1U R (psPhi2Raw R j i)
      mem := fun j i ↦ by
        have h := (USpec.ofHS (psPhi2Raw_spec R j i)).mem
        convert h using 2; fin_cases j <;> rfl
      left := fun j i ↦ by
        have h := (USpec.ofHS (psPhi2Raw_spec R j i)).left
        fin_cases j <;> exact h
      right := fun j i ↦ (USpec.ofHS (psPhi2Raw_spec R j i)).right
      chain := fun j l ↦ by
        have hmap := congrArg (p1U R) (psPhi2Raw_chain R j l)
        rw [p1u_add, hp1u_sum, hp1u_zsmul, hp1u_sum, ← p1u_d] at hmap
        convert hmap using 2
        · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [p1u_mul]; congr 1
        · exact rfl
        · rename_i i _; rw [p1u_mul]; congr 1
          change ((1 : ℤ).negOnePow : ℤ) • p1U R (-ps2ConeDel R i l) = p1U R (ps2ConeDel R i l)
          rw [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul, p1u_neg, neg_neg] }
  let K := cone Φ
  have hK_raw : ∀ x y : Fin 17 ⊕ (Unit ⊕ PS2Red), K.δ x y = p1U R (match x, y with
      | .inl j, .inl l => tri2_1Del R j l | .inl j, .inr i => psPhi2Raw R j i
      | .inr _, .inl _ => 0 | .inr j, .inr i => -ps2ConeDel R j i) := by
    rintro (j | (⟨⟩ | j)) (l | (⟨⟩ | i))
    · rfl
    · rfl
    · rfl
    · exact p1u_zero.symm
    · simp [K, TwistCol.cone, TwistCol.shift, ps2ConePure, ps2ConeDel, p1u_zero]
    · simp [K, TwistCol.cone, TwistCol.shift, ps2ConePure, ps2ConeDel, p1u_neg]
    · exact p1u_zero.symm
    · simp [K, TwistCol.cone, TwistCol.shift, ps2ConePure, ps2ConeDel, p1u_zero]
    · simp [K, TwistCol.cone, TwistCol.shift, ps2ConePure, ps2ConeDel, p1u_neg]
  have hK : IsAcyclic K := by
    refine isAcyclic_of_reindex_u ps2SplitEquiv ?_
    refine isAcyclic_splitSum_u _ (fun j i hi hj ↦ ?_) ?_ ?_
    · rcases j with _ | ((b | b) | (⟨⟩ | ⟨⟩)) <;> rcases i with (⟨⟩ | ⟨⟩) | _
      all_goals try simp at hi
      all_goals try simp at hj
      all_goals dsimp only [reindex]; rw [hK_raw]
      all_goals first
        | exact p1u_zero
        | (simp [ps2SplitEquiv, tri2_1Del, ps2ConeDel, p1u_zero]; done)
        | (fin_cases b <;> first | exact p1u_zero | (simp [ps2SplitEquiv, ps2Copy1, ps2Copy2, tri2_1Del, ps2ConeDel, p1u_zero]; done))
    · refine isAcyclic_pair1_u _ 1 rfl rfl ?_ ?_
      · change K.δ (.inr (.inl ())) (.inl 0) = 0; rw [hK_raw]; exact p1u_zero
      · change K.δ (.inl 0) (.inr (.inl ())) = (1 : ℤ) • eU R 2; rw [hK_raw, one_zsmul]; rfl
    · refine isAcyclic_splitSum_u _ (fun j i hi hj ↦ ?_) ?_ ?_
      · rcases j with _ | (⟨⟩ | ⟨⟩) <;> rcases i with (a | a) | _
        all_goals try simp at hi
        all_goals try simp at hj
        all_goals dsimp only [reindex]; rw [hK_raw]
        all_goals fin_cases a <;> first | exact p1u_zero | (simp [ps2SplitEquiv, ps2Copy1, ps2Copy2, ps2ConeDel, ps2DeltaRaw, tri2_1Del, p1u_zero]; done)
      · refine isAcyclic_splitSum_u _ (fun j i hi hj ↦ ?_) ?_ ?_
        · rcases j with _ | b <;> rcases i with a | _
          all_goals try simp at hi
          all_goals try simp at hj
          change K.δ (ps2Copy1 b) (ps2Copy2 a) = 0; rw [hK_raw, ps2Copy_disjoint R b a, p1u_zero]
        · let ε₂ : Fin 12 → ℤˣ := fun i ↦ if i.1 = 0 then 1 else -1
          refine isAcyclic_of_congr (T₁ := changeSign (shift P20 (-1)) ε₂)
            (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
            (fun j i ↦ ?_) (isAcyclic_changeSign ε₂ (isAcyclic_shift (-1) hP20))
          change ((ε₂ j * ε₂ i : ℤˣ) : ℤ) • ((-1 : ℤ).negOnePow : ℤ) •
            p1U R (if j.1 = 0 ∧ i.1 = 11 then ar2 R else if j.1 = 0 then tri2_0In R i.1
              else if i.1 = 11 then tri2_0Out R j.1 else 0) = K.δ (ps2Copy2 j) (ps2Copy2 i)
          rw [hK_raw, show ((-1 : ℤ).negOnePow : ℤ) = -1 by decide, smul_smul, ← map_zsmul]
          congr 1; rcases j with ⟨j, _⟩; rcases i with ⟨i, _⟩
          by_cases hj : j = 0
          · subst hj; interval_cases i <;> simp [ε₂, ps2Copy2, tri2_0In, tri2_0Out, tri2_1Del, tri2_1In2, psPhi2Raw, ps2ConeDel, ps2DeltaRaw]
          · by_cases hi : i = 11
            · subst hi; interval_cases j <;> first | omega | simp [ε₂, ps2Copy2, tri2_0In, tri2_0Out, tri2_1Del, tri2_1In2, psPhi2Raw, ps2ConeDel, ps2DeltaRaw]
            · simp only [hj, hi, false_and, ↓reduceIte, smul_zero]
              interval_cases j <;> interval_cases i <;> first | omega | rfl | exact neg_zero.symm
        · let ε₁ : Fin 12 → ℤˣ := fun i ↦ if i.1 = 0 ∨ i.1 = 11 then 1 else -1
          refine isAcyclic_of_congr (T₁ := changeSign (shift P20 (-1)) ε₁)
            (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
            (fun j i ↦ ?_) (isAcyclic_changeSign ε₁ (isAcyclic_shift (-1) hP20))
          change ((ε₁ j * ε₁ i : ℤˣ) : ℤ) • ((-1 : ℤ).negOnePow : ℤ) •
            p1U R (if j.1 = 0 ∧ i.1 = 11 then ar2 R else if j.1 = 0 then tri2_0In R i.1
              else if i.1 = 11 then tri2_0Out R j.1 else 0) = K.δ (ps2Copy1 j) (ps2Copy1 i)
          rw [hK_raw, show ((-1 : ℤ).negOnePow : ℤ) = -1 by decide, smul_smul, ← map_zsmul]
          congr 1; rcases j with ⟨j, _⟩; rcases i with ⟨i, _⟩
          by_cases hj : j = 0
          · subst hj; interval_cases i <;> simp [ε₁, ps2Copy1, tri2_0In, tri2_0Out, tri2_1Del, tri2_1In1, psPhi2Raw, ps2ConeDel, ps2DeltaRaw]
          · by_cases hi : i = 11
            · subst hi; interval_cases j <;> first | omega | simp [ε₁, ps2Copy1, tri2_0In, tri2_0Out, tri2_1Del, tri2_1In1, psPhi2Raw, ps2ConeDel, ps2DeltaRaw]
            · simp only [hj, hi, false_and, ↓reduceIte, smul_zero]
              interval_cases j <;> interval_cases i <;> first | omega | rfl | exact neg_zero.symm
      · refine isAcyclic_pair1_u _ 1 rfl rfl ?_ ?_
        · change K.δ (.inr (.inr .qr)) (.inl 16) = 0; rw [hK_raw]; exact p1u_zero
        · change K.δ (.inl 16) (.inr (.inr .qr)) = (1 : ℤ) • eU R 7; rw [hK_raw, one_zsmul]; rfl
  exact isAcyclic_of_congr (T₁ := shift (shift (ps2ConePure R) 1) (-1))
    (fun _ ↦ by dsimp [TwistCol.shift]; ring) (fun _ ↦ rfl)
    (fun _ _ ↦ by dsimp [TwistCol.shift]; rw [smul_smul]; simp) (isAcyclic_shift (-1) (isAcyclic_of_cone Φ hP21 hK))

private abbrev PS2ConeIdx := ((Unit ⊕ PS2Red) ⊕ Bool) ⊕ (Bool ⊕ Bool)

private def ps2ConeEquiv : PS2ConeIdx ≃ Unit ⊕ { g : PSIdx // g.vert = 2 } where
  toFun
    | .inl (.inl (.inl ())) => .inl ()
    | .inl (.inl (.inr r)) => .inr (ps2Equiv (ps2RedToIdx r))
    | .inl (.inr false) => .inr (ps2Equiv (.q 1))
    | .inl (.inr true) => .inr (ps2Equiv (.qrx 0))
    | .inr (.inl false) => .inr (ps2Equiv (.q 0))
    | .inr (.inl true) => .inr (ps2Equiv (.q 2))
    | .inr (.inr false) => .inr (ps2Equiv (.qry 0))
    | .inr (.inr true) => .inr (ps2Equiv (.qrx 1))
  invFun
    | .inl () => .inl (.inl (.inl ()))
    | .inr g => match ps2Equiv.symm g with
      | .a k => .inl (.inl (.inr (.a k))) | .b k => .inl (.inl (.inr (.b k)))
      | .c k => .inl (.inl (.inr (.c k))) | .qr 0 => .inl (.inl (.inr .qx))
      | .qr 1 => .inl (.inl (.inr .qy)) | .qry 1 => .inl (.inl (.inr .qr))
      | .q 1 => .inl (.inr false) | .qrx 0 => .inl (.inr true)
      | .q 0 => .inr (.inl false) | .q 2 => .inr (.inl true)
      | .qry 0 => .inr (.inr false) | .qrx 1 => .inr (.inr true)
  left_inv x := by
    rcases x with ((⟨⟩ | r) | b) | (b | b)
    · rfl
    · simp only [Equiv.symm_apply_apply]; cases r with | a k | b k | c k => fin_cases k <;> rfl | _ => rfl
    · cases b <;> simp
    · cases b <;> simp
    · cases b <;> simp
  right_inv x := by
    rcases x with ⟨⟩ | g
    · rfl
    · obtain ⟨i, rfl⟩ := ps2Equiv.surjective g
      simp only [Equiv.symm_apply_apply]
      cases i with | a k | b k | c k | qr k | q k | qrx k | qry k => fin_cases k <;> rfl

set_option maxHeartbeats 2400000 in
/-- `cone (psPi2)` is acyclic over `uAlg R`. -/
theorem psPi2_acyclic : IsAcyclic (cone (psPi2 R D C)) := by
  refine isAcyclic_of_reindex_u ps2ConeEquiv ?_
  let CR := reindex (cone (psPi2 R D C)) ps2ConeEquiv
  have hsplit : ∀ j i : PS2ConeIdx, i.isLeft → ¬ j.isLeft → CR.δ j i = 0 := by
    rintro (_ | (b | b)) (((⟨⟩ | r) | c) | _) hi hj
    all_goals try simp at hi
    all_goals try simp at hj
    all_goals cases b
    all_goals first
      | rfl
      | (cases r with
         | a k | b k | c k => fin_cases k <;> (change -(ps2T R D).δ _ _ = 0; rw [ps2_δ_col_E R D _ _ (by decide), neg_zero])
         | qx => change -(ps2T R D).δ _ (.qr 0) = 0; rw [ps2_δ_qr0 R D C]; exact neg_zero
         | qy => change -(ps2T R D).δ _ (.qr 1) = 0; rw [ps2_δ_qr1 R D C]; exact neg_zero
         | qr => change -(ps2T R D).δ _ (.qry 1) = 0; rw [ps2_δ_qry1 R D C]; exact neg_zero)
      | (cases c
         · change -(ps2T R D).δ _ (.q 1) = 0; rw [ps2_δ_tail_to_tail R D _ _ (by decide) (by decide)]; simp
         · change -(ps2T R D).δ _ (.qrx 0) = 0; rw [ps2_δ_tail_to_tail R D _ _ (by decide) (by decide)]; simp)
  refine isAcyclic_splitSum_u CR hsplit ?_ ?_
  · let T13 : Data (uAlg R) ((Unit ⊕ PS2Red) ⊕ Bool) :=
      { deg := fun a ↦ CR.deg (.inl a), f := fun a ↦ CR.f (.inl a)
        f_mem := fun a ↦ CR.f_mem (.inl a), f_idem := fun a ↦ CR.f_idem (.inl a)
        f_d := fun a ↦ CR.f_d (.inl a), δ := fun j i ↦ CR.δ (.inl j) (.inl i)
        δ_mem := fun j i ↦ CR.δ_mem (.inl j) (.inl i), δ_left := fun j i ↦ CR.δ_left (.inl j) (.inl i)
        δ_right := fun j i ↦ CR.δ_right (.inl j) (.inl i)
        mc := fun j l ↦ by
          have h := CR.mc (.inl j) (.inl l); rw [Fintype.sum_sum_type] at h
          rw [show (∑ b : Bool ⊕ Bool, CR.δ (.inl j) (.inr b) * CR.δ (.inr b) (.inl l)) = 0 from
            Finset.sum_eq_zero fun b _ ↦ by rw [hsplit (.inr b) (.inl l) rfl (by simp), mul_zero], add_zero] at h
          exact h }
    rw [isAcyclic_of_gaussian_unit T13 (.inr false) (.inr true) (by decide) rfl rfl
      (by change -(ps2T R D).δ (.q 1) (.q 1) = 0; rw [ps2_δ_tail_to_tail R D _ _ (by decide) (by decide)]; simp)
      (by change -(ps2T R D).δ (.qrx 0) (.qrx 0) = 0; rw [ps2_δ_tail_to_tail R D _ _ (by decide) (by decide)]; simp)
      (by change -(ps2T R D).δ (.qrx 0) (.q 1) = 0; rw [ps2_δ_tail_to_tail R D _ _ (by decide) (by decide)]; simp)
      (-1) (by change -(ps2T R D).δ (.q 1) (.qrx 0) = (-1 : ℤ) • eU R 7; rw [ps2_δ_tail_to_tail R D _ _ (by decide) (by decide)]; simp)]
    let eG : Unit ⊕ PS2Red ≃ { i : (Unit ⊕ PS2Red) ⊕ Bool // i ≠ .inr false ∧ i ≠ .inr true } :=
      { toFun := fun x ↦ ⟨.inl x, by simp⟩
        invFun := fun | ⟨.inl x, _⟩ => x | ⟨.inr false, h⟩ => absurd rfl h.1 | ⟨.inr true, h⟩ => absurd rfl h.2
        left_inv := fun _ ↦ rfl
        right_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr false, h⟩ => absurd rfl h.1 | ⟨.inr true, h⟩ => absurd rfl h.2 }
    refine isAcyclic_of_reindex_u eG ?_
    suffices ∀ (T11 : Data (uAlg R) (Unit ⊕ PS2Red)),
        (∀ x, T11.deg x = (ps2ConePure R).deg x) →
        (∀ x, T11.f x = (ps2ConePure R).f x) →
        (∀ j i : Unit ⊕ PS2Red, T11.δ j i =
          match j, i with
          | .inl (), .inr r => psPi2Val R D C (ps2RedToIdx r)
          | .inr r, .inr .qr => -((ps2T R D).δ (ps2RedToIdx r) (.qry 1) + (ps2T R D).δ (ps2RedToIdx r) (.qrx 0))
          | .inr r, .inr s => -(ps2T R D).δ (ps2RedToIdx r) (ps2RedToIdx s)
          | _, _ => 0) →
        IsAcyclic T11 from by
      refine this _ (fun x ↦ by rcases x with ⟨⟩ | r; rfl; cases r <;> rfl)
        (fun x ↦ by rcases x with ⟨⟩ | r; rfl; cases r <;> rfl) ?_
      rintro (⟨⟩ | r) (⟨⟩ | s)
      · change (0 : (uAlg R).A) - 0 * _ * 0 = 0; simp
      · have h1 : (psPi2 R D C).φ () (ps2Equiv (ps2RedToIdx s)) = psPi2Val R D C (ps2RedToIdx s) :=
          congrArg (psPi2Val R D C) (ps2Equiv.symm_apply_apply _)
        have h0 : (psPi2 R D C).φ () (ps2Equiv (.qrx 0)) = 0 :=
          congrArg (psPi2Val R D C) (ps2Equiv.symm_apply_apply (.qrx 0))
        change (psPi2 R D C).φ () (ps2Equiv (ps2RedToIdx s)) -
          (psPi2 R D C).φ () (ps2Equiv (.qrx 0)) * _ * _ = _
        rw [h1, h0, zero_mul, zero_mul, sub_zero]
      · change (0 : (uAlg R).A) - _ * _ * 0 = 0; simp
      · change -(ps2T R D).δ (ps2RedToIdx r) (ps2RedToIdx s) -
          (-(ps2T R D).δ (ps2RedToIdx r) (.qrx 0)) * ((-1 : ℤ) • eU R 7) * (-(ps2T R D).δ (.q 1) (ps2RedToIdx s)) = _
        cases s with
        | qr =>
          rw [show ps2RedToIdx .qr = .qry 1 from rfl,
            show (ps2T R D).δ (.q 1) (.qry 1) = -eU R 7 from by rw [ps2_δ_qry1 R D C]; rfl]
          have hr : (ps2T R D).δ (ps2RedToIdx r) (.qrx 0) * eU R 7 = (ps2T R D).δ (ps2RedToIdx r) (.qrx 0) :=
            (ps2T R D).δ_right _ (.qrx 0)
          simp only [neg_one_zsmul, mul_neg, neg_mul, neg_neg, hr]; abel
        | a k =>
          fin_cases k
          · rw [show ps2RedToIdx (.a ⟨0, by decide⟩) = .a 0 from rfl, ps2_δ_col_E R D (.q 1) _ (by decide)]; simp; rfl
          · rw [show ps2RedToIdx (.a ⟨1, by decide⟩) = .a 1 from rfl, ps2_δ_col_E R D (.q 1) _ (by decide)]; simp; rfl
        | b k =>
          fin_cases k
          · rw [show ps2RedToIdx (.b ⟨0, by decide⟩) = .b 0 from rfl, ps2_δ_col_E R D (.q 1) _ (by decide)]; simp; rfl
          · rw [show ps2RedToIdx (.b ⟨1, by decide⟩) = .b 1 from rfl, ps2_δ_col_E R D (.q 1) _ (by decide)]; simp; rfl
        | c k =>
          fin_cases k
          · rw [show ps2RedToIdx (.c ⟨0, by decide⟩) = .c 0 from rfl, ps2_δ_col_E R D (.q 1) _ (by decide)]; simp; rfl
          · rw [show ps2RedToIdx (.c ⟨1, by decide⟩) = .c 1 from rfl, ps2_δ_col_E R D (.q 1) _ (by decide)]; simp; rfl
          · rw [show ps2RedToIdx (.c ⟨2, by decide⟩) = .c 2 from rfl, ps2_δ_col_E R D (.q 1) _ (by decide)]; simp; rfl
        | qx => rw [show ps2RedToIdx .qx = .qr 0 from rfl, show (ps2T R D).δ (.q 1) (.qr 0) = 0 from by rw [ps2_δ_qr0 R D C]]; simp; rfl
        | qy => rw [show ps2RedToIdx .qy = .qr 1 from rfl, show (ps2T R D).δ (.q 1) (.qr 1) = 0 from by rw [ps2_δ_qr1 R D C]]; simp; rfl
    intro T11 hT11_deg hT11_f hδ11
    let ε : Unit ⊕ PS2Red → ℤˣ := fun | .inr .qx | .inr .qy => -1 | _ => 1
    refine isAcyclic_of_changeSign_u ε ?_
    have hE_a : ∀ x k, (ps2T R D).δ x (.a k) = 0 := fun x k ↦ by fin_cases k <;> exact ps2_δ_col_E R D x _ (by decide)
    have hE_b : ∀ x k, (ps2T R D).δ x (.b k) = 0 := fun x k ↦ by fin_cases k <;> exact ps2_δ_col_E R D x _ (by decide)
    have hE_c : ∀ x k, (ps2T R D).δ x (.c k) = 0 := fun x k ↦ by fin_cases k <;> exact ps2_δ_col_E R D x _ (by decide)
    have ht := UClosed0.ofC0 (c0_t (withPin := true) R)
    let g : Unit ⊕ PS2Red → Unit ⊕ PS2Red → (uAlg R).A
      | .inr (.a 0), .inr .qx => -(p1U R (at_ R) * C.kq0)
      | .inr (.a 0), .inr .qr => p1U R (at_ R) * C.lq0
      | .inr (.b 1), .inr .qy => -(p1U R (at_ R) * C.kq1)
      | .inr (.b 1), .inr .qr => p1U R (at_ R) * C.lq1
      | .inr (.c 0), .inr .qx => p1U R (at_ R) * C.kv
      | .inr (.c 0), .inr .qr => -(p1U R (at_ R) * C.lv)
      | _, _ => 0
    have hg_L_only : ∀ j i, g j i ≠ 0 → (j = .inr (.a 0) ∨ j = .inr (.b 1) ∨ j = .inr (.c 0)) ∧
        (i = .inr .qx ∨ i = .inr .qy ∨ i = .inr .qr) := by
      rintro (⟨⟩ | (k | k | k | _ | _ | _)) (⟨⟩ | (l | l | l | _ | _ | _)) h
      all_goals try fin_cases k
      all_goals try fin_cases l
      all_goals first | exact (h rfl).elim | simp [g]
    refine isAcyclic_bipartiteGauge_u (ps2ConePure_acyclic R)
      hT11_deg hT11_f
      g
      (fun j i ↦ by
        rcases j with ⟨⟩ | (k | k | k | _ | _ | _) <;> rcases i with ⟨⟩ | (l | l | l | _ | _ | _)
        all_goals try fin_cases k
        all_goals try fin_cases l
        all_goals first
          | exact Submodule.zero_mem _
          | exact ((ht.spec.mul C.kq0_spec).neg.cast_deg (by rfl)).mem
          | exact ((ht.spec.mul C.lq0_spec).cast_deg (by rfl)).mem
          | exact ((ht.spec.mul C.kq1_spec).neg.cast_deg (by rfl)).mem
          | exact ((ht.spec.mul C.lq1_spec).cast_deg (by rfl)).mem
          | exact ((ht.spec.mul C.kv_spec).cast_deg (by rfl)).mem
          | exact ((ht.spec.mul C.lv_spec).neg.cast_deg (by rfl)).mem)
      (fun j i ↦ by
        rcases j with ⟨⟩ | (k | k | k | _ | _ | _) <;> rcases i with ⟨⟩ | (l | l | l | _ | _ | _)
        all_goals try fin_cases k
        all_goals try fin_cases l
        all_goals first
          | exact mul_zero _
          | exact (ht.spec.mul C.kq0_spec).neg.left
          | exact (ht.spec.mul C.lq0_spec).left
          | exact (ht.spec.mul C.kq1_spec).neg.left
          | exact (ht.spec.mul C.lq1_spec).left
          | exact (ht.spec.mul C.kv_spec).left
          | exact (ht.spec.mul C.lv_spec).neg.left)
      (fun j i ↦ by
        rcases j with ⟨⟩ | (k | k | k | _ | _ | _) <;> rcases i with ⟨⟩ | (l | l | l | _ | _ | _)
        all_goals try fin_cases k
        all_goals try fin_cases l
        all_goals first
          | exact zero_mul _
          | exact (ht.spec.mul C.kq0_spec).neg.right
          | exact (ht.spec.mul C.lq0_spec).right
          | exact (ht.spec.mul C.kq1_spec).neg.right
          | exact (ht.spec.mul C.lq1_spec).right
          | exact (ht.spec.mul C.kv_spec).right
          | exact (ht.spec.mul C.lv_spec).neg.right)
      (fun j l ↦ Finset.sum_eq_zero fun i _ ↦ by
        by_cases h1 : g j i = 0
        · rw [h1, zero_mul]
        · by_cases h2 : g i l = 0
          · rw [h2, mul_zero]
          · have ha := (hg_L_only j i h1).2; have hb := (hg_L_only i l h2).1
            rcases ha with rfl | rfl | rfl <;> rcases hb with h | h | h <;> cases h)
      (fun j l ↦ Finset.sum_eq_zero fun i _ ↦ by
        by_cases h2 : g i l = 0
        · rw [h2, mul_zero]
        · have hcol : ∀ (s0 : PS2Red), (s0 = .a 0 ∨ s0 = .b 1 ∨ s0 = .c 0) →
              (changeSign T11 ε).δ j (.inr s0) - (ps2ConePure R).δ j (.inr s0) = 0 := fun s0 hs ↦ by
            simp only [changeSign, hδ11]
            rcases hs with rfl | rfl | rfl <;> rcases j with ⟨⟩ | r <;>
              simp [ε, ps2ConePure, ps2ConeDel, psPi2Val, psPi2Core, ps2RedToIdx, psPi2Raw,
                ps2DeltaRaw, hE_a, hE_b, hE_c, p1u_zero]
          rcases (hg_L_only i l h2).1 with rfl | rfl | rfl
          · rw [hcol (.a 0) (by simp), zero_mul]
          · rw [hcol (.b 1) (by simp), zero_mul]
          · rw [hcol (.c 0) (by simp), zero_mul])
      (fun j l ↦ Finset.sum_eq_zero fun i _ ↦ by
        by_cases h1 : g j i = 0
        · rw [h1, zero_mul]
        · have hrow : ∀ (r0 : PS2Red) (hr : r0 = .qx ∨ r0 = .qy ∨ r0 = .qr),
              (changeSign T11 ε).δ (.inr r0) l - (ps2ConePure R).δ (.inr r0) l = 0 := fun r0 hr ↦ by
            simp only [changeSign, hδ11]
            rcases hr with rfl | rfl | rfl <;> rcases l with ⟨⟩ | (k | k | k | _ | _ | _) <;>
              simp [ε, ps2ConePure, ps2ConeDel, ps2DeltaRaw, ps2RedToIdx,
                hE_a, hE_b, hE_c, ps2_δ_qr0 R D C, ps2_δ_qr1 R D C,
                ps2_δ_qry1 R D C, ps2_δ_qrx0 R D C, p1u_zero, p1u_neg]
          rcases (hg_L_only j i h1).2 with rfl | rfl | rfl
          · rw [hrow .qx (by simp), mul_zero]
          · rw [hrow .qy (by simp), mul_zero]
          · rw [hrow .qr (by simp), mul_zero])
      (fun j l ↦ by
        rw [sum_ps2Cone, sum_ps2Cone]
        simp only [changeSign, hδ11]
        have hdt := ud_mul0_cl ht.spec.mem ht.closed
        have ha0 := show ∀ k, psPi2Raw R (.a k) = xR R * aa R k.castSucc from fun _ ↦ rfl
        have hb0 := show ∀ k, psPi2Raw R (.b k) = xR R * ab R k.castSucc from fun _ ↦ rfl
        have hc0 := show ∀ k, psPi2Raw R (.c k) = xR R * ac R k.castSucc from fun _ ↦ rfl
        have hqr0 := show psPi2Raw R .qr = pA R .rel2S rfl from rfl
        rcases j with ⟨⟩ | (k | k | k | _ | _ | _) <;> rcases l with ⟨⟩ | (m | m | m | _ | _ | _)
        all_goals try fin_cases k
        all_goals try fin_cases m
        all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          ε, g, ps2ConePure, ps2ConeDel, ps2DeltaRaw, ps2RedToIdx, psPi2Val, psPi2Core,
          hE_a, hE_b, hE_c, ps2_δ_qr0 R D C, ps2_δ_qr1 R D C, ps2_δ_qrx0 R D C, ps2_δ_qry1 R D C,
          ha0, hb0, hc0, hqr0,
          sgn, ps2PureDeg, ud_zero, ud_neg, hdt,
          p1u_zero, p1u_neg, p1u_mul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub,
          sub_self, neg_zero, neg_add, neg_sub, neg_neg, mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul,
          mul_assoc, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.castSucc_zero, Fin.castSucc_one,
          Fin.succ_zero_eq_one, show (1 : Fin 2).succ = 2 from rfl, show (2 : Fin 3).castSucc = 2 from rfl,
          show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl,
          show ((-1 : ℤ).negOnePow : ℤ) = -1 from by decide, show ((-2 : ℤ).negOnePow : ℤ) = 1 from by decide,
          show ((-3 : ℤ).negOnePow : ℤ) = -1 from by decide, Int.negOnePow_zero, Units.val_one, Units.val_neg,
          Units.val_mul, mul_one, one_mul, mul_neg_one, one_zsmul, neg_one_zsmul, smul_zero,
          smul_neg, smul_add, smul_sub]
        all_goals try abel)
  · refine isAcyclic_pairMatch _ (fun | false => 1 | true => -1)
      (fun | false => rfl | true => rfl) (fun | false => rfl | true => rfl)
      (fun a b ↦ by cases a <;> cases b <;> (change -(ps2T R D).δ _ _ = 0; rw [ps2_δ_tail_to_tail R D _ _ (by decide) (by decide)]; simp))
      (fun a b ↦ by cases a <;> cases b <;> (change -(ps2T R D).δ _ _ = _; rw [ps2_δ_tail_to_tail R D _ _ (by decide) (by decide)]; simp; try rfl))

end Vertex2

/-! ## Section 5: The 8 vertex cocycles `ηVertPS` and 8 acyclic cones -/

section EightVertices

variable (R : Type) [CommRing R] (D : PredData R) (C : PredSuccDivCompare R D)

/-- Chosen section of `psPi2` (`v = 2`) and its homotopy `psHom2`. -/
def psSec2 (g : { g : PSIdx // g.vert = 2 }) : (uAlg R).A :=
  (exists_section_of_acyclic_cone_u (psPi2 R D C) (psPi2_acyclic R D C)).choose g

def psHom2 : (uAlg R).A :=
  (exists_section_of_acyclic_cone_u (psPi2 R D C) (psPi2_acyclic R D C)).choose_spec.choose

lemma psSec2_spec :
    (∀ g, psSec2 R D C g ∈ (uAlg R).grading (0 - (psVertSub R D 2).deg g)) ∧
    (∀ g, (psVertSub R D 2).f g * psSec2 R D C g = psSec2 R D C g) ∧
    (∀ g, psSec2 R D C g * eU R 2 = psSec2 R D C g) ∧
    (∀ g, ∑ i, (psVertSub R D 2).δ g i * psSec2 R D C i +
      sgn (psVertSub R D 2) g • (uAlg R).d (psSec2 R D C g) = 0) ∧
    psHom2 R D C ∈ (uAlg R).grading (-1) ∧
    eU R 2 * psHom2 R D C = psHom2 R D C ∧
    psHom2 R D C * eU R 2 = psHom2 R D C ∧
    (∑ g, (psPi2 R D C).φ () g * psSec2 R D C g + (uAlg R).d (psHom2 R D C) = eU R 2) := by
  obtain ⟨hmem, hL, hR, hd, hs1, hs2, hs3, hsec, _⟩ :=
    (exists_section_of_acyclic_cone_u (psPi2 R D C) (psPi2_acyclic R D C)).choose_spec.choose_spec
  exact ⟨hmem, hL, hR, hd, hs1, hs2, hs3, hsec⟩

/-- Chosen section of `psPi3` (`v = 3`) and its homotopy `psHom3`. -/
def psSec3 (g : { g : PSIdx // g.vert = 3 }) : (uAlg R).A :=
  (exists_section_of_acyclic_cone_u (psPi3 R D C) (psPi3_acyclic R D C)).choose g

def psHom3 : (uAlg R).A :=
  (exists_section_of_acyclic_cone_u (psPi3 R D C) (psPi3_acyclic R D C)).choose_spec.choose

lemma psSec3_spec :
    (∀ g, psSec3 R D C g ∈ (uAlg R).grading (0 - (psVertSub R D 3).deg g)) ∧
    (∀ g, (psVertSub R D 3).f g * psSec3 R D C g = psSec3 R D C g) ∧
    (∀ g, psSec3 R D C g * eU R 3 = psSec3 R D C g) ∧
    (∀ g, ∑ i, (psVertSub R D 3).δ g i * psSec3 R D C i +
      sgn (psVertSub R D 3) g • (uAlg R).d (psSec3 R D C g) = 0) ∧
    psHom3 R D C ∈ (uAlg R).grading (-1) ∧
    eU R 3 * psHom3 R D C = psHom3 R D C ∧
    psHom3 R D C * eU R 3 = psHom3 R D C ∧
    (∑ g, (psPi3 R D C).φ () g * psSec3 R D C g + (uAlg R).d (psHom3 R D C) = eU R 3) := by
  obtain ⟨hmem, hL, hR, hd, hs1, hs2, hs3, hsec, _⟩ :=
    (exists_section_of_acyclic_cone_u (psPi3 R D C) (psPi3_acyclic R D C)).choose_spec.choose_spec
  exact ⟨hmem, hL, hR, hd, hs1, hs2, hs3, hsec⟩

/-- Reusable lift lemma for vertex `2` (`R₀`) cocycles whose `psPi2`-image is `d w`. -/
theorem psExistsLift2 {r : Fin 8} {m : ℤ} {z : (module (psData R D)).M}
    (hz_mem : z ∈ (module (psData R D)).grading (m + 1))
    (hz_left : ∀ g : PSIdx, g.vert ≠ 2 → ent (psData R D) z g = 0)
    (hz_right : ∀ g : PSIdx, ent (psData R D) z g * eU R r = ent (psData R D) z g)
    (hz_d : (module (psData R D)).d z = 0)
    (w : (uAlg R).A) (hw_mem : w ∈ (uAlg R).grading m) (hw_L : eU R 2 * w = w) (hw_R : w * eU R r = w)
    (hπz : ∑ i : { g : PSIdx // g.vert = 2 }, (psPi2 R D C).φ () i * ent (psData R D) z i.1 =
      (uAlg R).d w) :
    ∃ u ∈ (module (psData R D)).grading m,
      (∀ g : PSIdx, g.vert ≠ 2 → ent (psData R D) u g = 0) ∧
      (∀ g : PSIdx, ent (psData R D) u g * eU R r = ent (psData R D) u g) ∧
      (module (psData R D)).d u = z := by
  obtain ⟨u, hu_mem, hu_L, hu_R, hu_d⟩ := exists_d_eq_of_acyclic_cone_u (psPi2 R D C)
    (psPi2_acyclic R D C) (fun g ↦ ent (psData R D) z g.1)
    (fun g ↦ hz_mem g.1) (fun g ↦ f_ent _ z g.1) (fun g ↦ hz_right g.1)
    (fun g ↦ by
      have h := congrArg (fun a ↦ ent (psData R D) a g.1) hz_d; rw [ent_d] at h
      rwa [sum_subtype_of_zero (fun i : PSIdx ↦ i.vert = 2) _ fun i hi ↦ by rw [hz_left i hi, mul_zero]] at h)
    w hw_mem hw_L hw_R hπz
  let uM : (module (psData R D)).M :=
    (⟨fun g ↦ if hg : g.vert = 2 then u ⟨g, hg⟩ else 0, fun g ↦ by
      dsimp only; split_ifs with hg; exact hu_L ⟨g, hg⟩; exact mul_zero _⟩ : sub (psData R D))
  refine ⟨uM, fun g ↦ by
      change (if hg : g.vert = 2 then u ⟨g, hg⟩ else 0) ∈ _; split_ifs with hg
      · exact hu_mem ⟨g, hg⟩
      · exact Submodule.zero_mem _,
    fun g hg ↦ dif_neg hg,
    fun g ↦ by
      change (if hg : g.vert = 2 then u ⟨g, hg⟩ else 0) * eU R r = (if hg : g.vert = 2 then u ⟨g, hg⟩ else 0); split_ifs with hg
      · exact hu_R ⟨g, hg⟩
      · exact zero_mul _,
    ent_ext _ (funext fun g ↦ ?_)⟩
  rw [ent_d]; by_cases hg : g.vert = 2
  · rw [sum_subtype_of_zero (fun i : PSIdx ↦ i.vert = 2) _ fun i hi ↦ by
      change _ * (if h : i.vert = 2 then u ⟨i, h⟩ else 0) = 0; rw [dif_neg hi, mul_zero]]
    exact (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ by change (psData R D).δ g i.1 * (if h : i.1.vert = 2 then _ else _) = _; rw [dif_pos i.2]; rfl)
      (by change sgn (psData R D) g • (uAlg R).d (if h : g.vert = 2 then _ else _) = _; rw [dif_pos hg]; rfl)).trans (hu_d ⟨g, hg⟩)
  · rw [hz_left g hg, Finset.sum_eq_zero fun i _ ↦ ?_, zero_add]
    · change _ • (uAlg R).d (if h : g.vert = 2 then _ else _) = 0; rw [dif_neg hg, map_zero, smul_zero]
    · by_cases hi : i.vert = 2
      · rw [ps_δ_eq_zero_of_ne_vert R D (by omega), zero_mul]
      · change _ * (if h : i.vert = 2 then _ else _) = 0; rw [dif_neg hi, mul_zero]

/-- Reusable lift lemma for vertex `3` (`R₁`) cocycles whose `psPi3`-image is `d w`. -/
theorem psExistsLift3 {r : Fin 8} {m : ℤ} {z : (module (psData R D)).M}
    (hz_mem : z ∈ (module (psData R D)).grading (m + 1))
    (hz_left : ∀ g : PSIdx, g.vert ≠ 3 → ent (psData R D) z g = 0)
    (hz_right : ∀ g : PSIdx, ent (psData R D) z g * eU R r = ent (psData R D) z g)
    (hz_d : (module (psData R D)).d z = 0)
    (w : (uAlg R).A) (hw_mem : w ∈ (uAlg R).grading m) (hw_L : eU R 3 * w = w) (hw_R : w * eU R r = w)
    (hπz : ∑ i : { g : PSIdx // g.vert = 3 }, (psPi3 R D C).φ () i * ent (psData R D) z i.1 =
      (uAlg R).d w) :
    ∃ u ∈ (module (psData R D)).grading m,
      (∀ g : PSIdx, g.vert ≠ 3 → ent (psData R D) u g = 0) ∧
      (∀ g : PSIdx, ent (psData R D) u g * eU R r = ent (psData R D) u g) ∧
      (module (psData R D)).d u = z := by
  obtain ⟨u, hu_mem, hu_L, hu_R, hu_d⟩ := exists_d_eq_of_acyclic_cone_u (psPi3 R D C)
    (psPi3_acyclic R D C) (fun g ↦ ent (psData R D) z g.1)
    (fun g ↦ hz_mem g.1) (fun g ↦ f_ent _ z g.1) (fun g ↦ hz_right g.1)
    (fun g ↦ by
      have h := congrArg (fun a ↦ ent (psData R D) a g.1) hz_d; rw [ent_d] at h
      rwa [sum_subtype_of_zero (fun i : PSIdx ↦ i.vert = 3) _ fun i hi ↦ by rw [hz_left i hi, mul_zero]] at h)
    w hw_mem hw_L hw_R hπz
  let uM : (module (psData R D)).M :=
    (⟨fun g ↦ if hg : g.vert = 3 then u ⟨g, hg⟩ else 0, fun g ↦ by
      dsimp only; split_ifs with hg; exact hu_L ⟨g, hg⟩; exact mul_zero _⟩ : sub (psData R D))
  refine ⟨uM, fun g ↦ by
      change (if hg : g.vert = 3 then u ⟨g, hg⟩ else 0) ∈ _; split_ifs with hg
      · exact hu_mem ⟨g, hg⟩
      · exact Submodule.zero_mem _,
    fun g hg ↦ dif_neg hg,
    fun g ↦ by
      change (if hg : g.vert = 3 then u ⟨g, hg⟩ else 0) * eU R r = (if hg : g.vert = 3 then u ⟨g, hg⟩ else 0); split_ifs with hg
      · exact hu_R ⟨g, hg⟩
      · exact zero_mul _,
    ent_ext _ (funext fun g ↦ ?_)⟩
  rw [ent_d]; by_cases hg : g.vert = 3
  · rw [sum_subtype_of_zero (fun i : PSIdx ↦ i.vert = 3) _ fun i hi ↦ by
      change _ * (if h : i.vert = 3 then u ⟨i, h⟩ else 0) = 0; rw [dif_neg hi, mul_zero]]
    exact (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ by change (psData R D).δ g i.1 * (if h : i.1.vert = 3 then _ else _) = _; rw [dif_pos i.2]; rfl)
      (by change sgn (psData R D) g • (uAlg R).d (if h : g.vert = 3 then _ else _) = _; rw [dif_pos hg]; rfl)).trans (hu_d ⟨g, hg⟩)
  · rw [hz_left g hg, Finset.sum_eq_zero fun i _ ↦ ?_, zero_add]
    · change _ • (uAlg R).d (if h : g.vert = 3 then _ else _) = 0; rw [dif_neg hg, map_zero, smul_zero]
    · by_cases hi : i.vert = 3
      · rw [ps_δ_eq_zero_of_ne_vert R D (by omega), zero_mul]
      · change _ * (if h : i.vert = 3 then _ else _) = 0; rw [dif_neg hi, mul_zero]

/-- Entry-wise formula for the 8 canonical degree-`0` vertex cocycles `ηVertPS`. -/
def ηVertPSEnt (v : Fin 8) (g : PSIdx) : (uAlg R).A :=
  match v.1 with
  | 0 => if g = mkPS .p0 .p1 rfl then eU R 0 else 0
  | 1 => if g = mkPS .p1r .p0r rfl then -eU R 1
         else if g = mkPS .p1x .p1 rfl then p1U R (xP R)
         else if g = mkPS .p1y .p1 rfl then p1U R (yP R)
         else 0
  | 2 => if h : g.vert = 2 then psSec2 R D C ⟨g, h⟩ else 0
  | 3 => if h : g.vert = 3 then psSec3 R D C ⟨g, h⟩ else 0
  | 4 => if g = mkPS .e .e rfl then eU R 4 else 0
  | 5 => if g = mkPS .h .h rfl then eU R 5 else 0
  | 6 => if g = mkPS .q0r .q1r rfl then -eU R 6 else 0
  | _ => if g = mkPS .q1 .q0 rfl then eU R 7 else 0

/-- The 8 canonical degree-`0` vertex cocycles `eU R v → psData R D` for `Pred ∘ Succ`. -/
def ηVertPS (v : Fin 8) : (module (psData R D)).M :=
  (⟨ηVertPSEnt R D C v, fun g ↦ by
    rcases v with ⟨v, hv⟩; interval_cases v
    · rw [show ηVertPSEnt R D C ⟨0, hv⟩ g = if g = mkPS .p0 .p1 rfl then eU R 0 else 0 from rfl]
      split_ifs with h
      · subst h; exact (USpec.eU 0).left
      · exact mul_zero _
    · rw [show ηVertPSEnt R D C ⟨1, hv⟩ g = if g = mkPS .p1r .p0r rfl then -eU R 1
        else if g = mkPS .p1x .p1 rfl then p1U R (xP R)
        else if g = mkPS .p1y .p1 rfl then p1U R (yP R) else 0 from rfl]
      split_ifs with h1 h2 h3
      · subst h1; change eU R 1 * -eU R 1 = -eU R 1; rw [mul_neg, (USpec.eU 1).left]
      · subst h2; exact (USpec.ofC0 (c0_xP R)).left
      · subst h3; exact (USpec.ofC0 (c0_yP R)).left
      · exact mul_zero _
    · rw [show ηVertPSEnt R D C ⟨2, hv⟩ g = if h : g.vert = 2 then psSec2 R D C ⟨g, h⟩ else 0 from rfl]
      split_ifs with h
      · exact (psSec2_spec R D C).2.1 ⟨g, h⟩
      · exact mul_zero _
    · rw [show ηVertPSEnt R D C ⟨3, hv⟩ g = if h : g.vert = 3 then psSec3 R D C ⟨g, h⟩ else 0 from rfl]
      split_ifs with h
      · exact (psSec3_spec R D C).2.1 ⟨g, h⟩
      · exact mul_zero _
    · rw [show ηVertPSEnt R D C ⟨4, hv⟩ g = if g = mkPS .e .e rfl then eU R 4 else 0 from rfl]
      split_ifs with h
      · subst h; exact (USpec.eU 4).left
      · exact mul_zero _
    · rw [show ηVertPSEnt R D C ⟨5, hv⟩ g = if g = mkPS .h .h rfl then eU R 5 else 0 from rfl]
      split_ifs with h
      · subst h; exact (USpec.eU 5).left
      · exact mul_zero _
    · rw [show ηVertPSEnt R D C ⟨6, hv⟩ g = if g = mkPS .q0r .q1r rfl then -eU R 6 else 0 from rfl]
      split_ifs with h
      · subst h; change eU R 6 * -eU R 6 = -eU R 6; rw [mul_neg, (USpec.eU 6).left]
      · exact mul_zero _
    · rw [show ηVertPSEnt R D C ⟨7, hv⟩ g = if g = mkPS .q1 .q0 rfl then eU R 7 else 0 from rfl]
      split_ifs with h
      · subst h; exact (USpec.eU 7).left
      · exact mul_zero _⟩ : sub (psData R D))

theorem ηVertPS_mem (v : Fin 8) : ηVertPS R D C v ∈ (module (psData R D)).grading 0 := by
  intro g; change ηVertPSEnt R D C v g ∈ (uAlg R).grading (0 - (psData R D).deg g)
  rcases v with ⟨v, hv⟩; interval_cases v
  · rw [show ηVertPSEnt R D C ⟨0, hv⟩ g = if g = mkPS .p0 .p1 rfl then eU R 0 else 0 from rfl]
    split_ifs with h
    · subst h; exact (USpec.eU 0).mem
    · exact Submodule.zero_mem _
  · rw [show ηVertPSEnt R D C ⟨1, hv⟩ g = if g = mkPS .p1r .p0r rfl then -eU R 1
      else if g = mkPS .p1x .p1 rfl then p1U R (xP R)
      else if g = mkPS .p1y .p1 rfl then p1U R (yP R) else 0 from rfl]
    split_ifs with h1 h2 h3
    · subst h1; exact neg_mem (USpec.eU 1).mem
    · subst h2; exact (USpec.ofC0 (c0_xP R)).mem
    · subst h3; exact (USpec.ofC0 (c0_yP R)).mem
    · exact Submodule.zero_mem _
  · rw [show ηVertPSEnt R D C ⟨2, hv⟩ g = if h : g.vert = 2 then psSec2 R D C ⟨g, h⟩ else 0 from rfl]
    split_ifs with h
    · exact (psSec2_spec R D C).1 ⟨g, h⟩
    · exact Submodule.zero_mem _
  · rw [show ηVertPSEnt R D C ⟨3, hv⟩ g = if h : g.vert = 3 then psSec3 R D C ⟨g, h⟩ else 0 from rfl]
    split_ifs with h
    · exact (psSec3_spec R D C).1 ⟨g, h⟩
    · exact Submodule.zero_mem _
  · rw [show ηVertPSEnt R D C ⟨4, hv⟩ g = if g = mkPS .e .e rfl then eU R 4 else 0 from rfl]
    split_ifs with h
    · subst h; exact (USpec.eU 4).mem
    · exact Submodule.zero_mem _
  · rw [show ηVertPSEnt R D C ⟨5, hv⟩ g = if g = mkPS .h .h rfl then eU R 5 else 0 from rfl]
    split_ifs with h
    · subst h; exact (USpec.eU 5).mem
    · exact Submodule.zero_mem _
  · rw [show ηVertPSEnt R D C ⟨6, hv⟩ g = if g = mkPS .q0r .q1r rfl then -eU R 6 else 0 from rfl]
    split_ifs with h
    · subst h; exact neg_mem (USpec.eU 6).mem
    · exact Submodule.zero_mem _
  · rw [show ηVertPSEnt R D C ⟨7, hv⟩ g = if g = mkPS .q1 .q0 rfl then eU R 7 else 0 from rfl]
    split_ifs with h
    · subst h; exact (USpec.eU 7).mem
    · exact Submodule.zero_mem _

theorem ηVertPS_left (v : Fin 8) (g : PSIdx) (hg : g.vert ≠ v) :
    ent (psData R D) (ηVertPS R D C v) g = 0 := by
  change ηVertPSEnt R D C v g = 0
  rcases v with ⟨v, hv⟩; interval_cases v
  · rw [show ηVertPSEnt R D C ⟨0, hv⟩ g = if g = mkPS .p0 .p1 rfl then eU R 0 else 0 from rfl]
    split_ifs with h
    · subst h; exact absurd rfl hg
    · rfl
  · rw [show ηVertPSEnt R D C ⟨1, hv⟩ g = if g = mkPS .p1r .p0r rfl then -eU R 1
      else if g = mkPS .p1x .p1 rfl then p1U R (xP R)
      else if g = mkPS .p1y .p1 rfl then p1U R (yP R) else 0 from rfl]
    split_ifs with h1 h2 h3
    · subst h1; exact absurd rfl hg
    · subst h2; exact absurd rfl hg
    · subst h3; exact absurd rfl hg
    · rfl
  · rw [show ηVertPSEnt R D C ⟨2, hv⟩ g = if h : g.vert = 2 then psSec2 R D C ⟨g, h⟩ else 0 from rfl]
    split_ifs with h
    · exact absurd h hg
    · rfl
  · rw [show ηVertPSEnt R D C ⟨3, hv⟩ g = if h : g.vert = 3 then psSec3 R D C ⟨g, h⟩ else 0 from rfl]
    split_ifs with h
    · exact absurd h hg
    · rfl
  · rw [show ηVertPSEnt R D C ⟨4, hv⟩ g = if g = mkPS .e .e rfl then eU R 4 else 0 from rfl]
    split_ifs with h
    · subst h; exact absurd rfl hg
    · rfl
  · rw [show ηVertPSEnt R D C ⟨5, hv⟩ g = if g = mkPS .h .h rfl then eU R 5 else 0 from rfl]
    split_ifs with h
    · subst h; exact absurd rfl hg
    · rfl
  · rw [show ηVertPSEnt R D C ⟨6, hv⟩ g = if g = mkPS .q0r .q1r rfl then -eU R 6 else 0 from rfl]
    split_ifs with h
    · subst h; exact absurd rfl hg
    · rfl
  · rw [show ηVertPSEnt R D C ⟨7, hv⟩ g = if g = mkPS .q1 .q0 rfl then eU R 7 else 0 from rfl]
    split_ifs with h
    · subst h; exact absurd rfl hg
    · rfl

theorem ηVertPS_right (v : Fin 8) :
    (module (psData R D)).rmodule.smul
      (op ((p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R v)))
      (ηVertPS R D C v) = ηVertPS R D C v := by
  refine ent_ext _ (funext fun g ↦ ?_)
  change ηVertPSEnt R D C v g * eU R v = ηVertPSEnt R D C v g
  rcases v with ⟨v, hv⟩; interval_cases v
  · rw [show ηVertPSEnt R D C ⟨0, hv⟩ g = if g = mkPS .p0 .p1 rfl then eU R 0 else 0 from rfl]
    split_ifs
    · exact (USpec.eU 0).left
    · exact zero_mul _
  · rw [show ηVertPSEnt R D C ⟨1, hv⟩ g = if g = mkPS .p1r .p0r rfl then -eU R 1
      else if g = mkPS .p1x .p1 rfl then p1U R (xP R)
      else if g = mkPS .p1y .p1 rfl then p1U R (yP R) else 0 from rfl]
    split_ifs
    · change -eU R 1 * eU R 1 = -eU R 1; rw [neg_mul, (USpec.eU 1).left]
    · exact (USpec.ofC0 (c0_xP R)).right
    · exact (USpec.ofC0 (c0_yP R)).right
    · exact zero_mul _
  · rw [show ηVertPSEnt R D C ⟨2, hv⟩ g = if h : g.vert = 2 then psSec2 R D C ⟨g, h⟩ else 0 from rfl]
    split_ifs with h
    · exact (psSec2_spec R D C).2.2.1 ⟨g, h⟩
    · exact zero_mul _
  · rw [show ηVertPSEnt R D C ⟨3, hv⟩ g = if h : g.vert = 3 then psSec3 R D C ⟨g, h⟩ else 0 from rfl]
    split_ifs with h
    · exact (psSec3_spec R D C).2.2.1 ⟨g, h⟩
    · exact zero_mul _
  · rw [show ηVertPSEnt R D C ⟨4, hv⟩ g = if g = mkPS .e .e rfl then eU R 4 else 0 from rfl]
    split_ifs
    · exact (USpec.eU 4).left
    · exact zero_mul _
  · rw [show ηVertPSEnt R D C ⟨5, hv⟩ g = if g = mkPS .h .h rfl then eU R 5 else 0 from rfl]
    split_ifs
    · exact (USpec.eU 5).left
    · exact zero_mul _
  · rw [show ηVertPSEnt R D C ⟨6, hv⟩ g = if g = mkPS .q0r .q1r rfl then -eU R 6 else 0 from rfl]
    split_ifs
    · change -eU R 6 * eU R 6 = -eU R 6; rw [neg_mul, (USpec.eU 6).left]
    · exact zero_mul _
  · rw [show ηVertPSEnt R D C ⟨7, hv⟩ g = if g = mkPS .q1 .q0 rfl then eU R 7 else 0 from rfl]
    split_ifs
    · exact (USpec.eU 7).left
    · exact zero_mul _

lemma ps1_delta (g h : PSIdx) (hg : g.vert = 1) (hh : h.vert = 1) :
    (psData R D).δ g h =
      if g = mkPS .p1r .p0x rfl ∧ h = mkPS .p1r .p0r rfl then -p1U R (yP R)
      else if g = mkPS .p1r .p0y rfl ∧ h = mkPS .p1r .p0r rfl then p1U R (xP R)
      else if g = mkPS .p1r .p0y rfl ∧ h = mkPS .p1x .p1 rfl then eU R 0
      else if g = mkPS .p1r .p0x rfl ∧ h = mkPS .p1y .p1 rfl then -eU R 0
      else 0 := by
  have hyP : ∀ a' a, succVal R (p1V R (yP R)) a' a = if a' = .p0y ∧ a = .p1 then eU R 0 else 0 := fun a' a ↦ by
    rw [succVal_of_sMat succHom_yP, val_sSingle]; split_ifs <;> simp [SuccIdx.base, eP1_idem, p1u_zero]
  have hxP : ∀ a' a, succVal R (-p1V R (xP R)) a' a = if a' = .p0x ∧ a = .p1 then -eU R 0 else 0 := fun a' a ↦ by
    rw [succVal_neg, succVal_of_sMat succHom_xP, val_sSingle]; split_ifs <;> simp [SuccIdx.base, eP1_idem, p1u_zero]
  rcases g with ⟨⟨b, a⟩, hab⟩; rcases h with ⟨⟨b', a'⟩, hab'⟩
  cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hg; done)
  all_goals cases a <;> try (simp [PredIdx.base, SuccIdx.vert] at hab; done)
  all_goals cases b' <;> try (simp [PSIdx.vert, PredIdx.vert] at hh; done)
  all_goals cases a' <;> try (simp [PredIdx.base, SuccIdx.vert] at hab'; done)
  all_goals first
    | (rw [show (psData R D).δ ⟨_, _⟩ ⟨_, _⟩ = _ from ps_δ_eq_b R D _ _ _ rfl rfl]; simp [p1SuccDelta, p1u_zero, p1u_neg, mkPS])
    | (rw [show (psData R D).δ ⟨_, _⟩ ⟨_, _⟩ = _ from ps_δ_ne_b R D (by decide) _ _ rfl rfl]; simp [p1PredDelta, succVal_zero, hyP, hxP, mkPS])

lemma ps6_delta (g h : PSIdx) (hg : g.vert = 6) (hh : h.vert = 6) :
    (psData R D).δ g h =
      if g = mkPS .q0r .q1r rfl ∧ h = mkPS .q0r .q1x rfl then -p1U R (yQ R)
      else if g = mkPS .q0r .q1r rfl ∧ h = mkPS .q0r .q1y rfl then p1U R (xQ R)
      else if g = mkPS .q0x .q0 rfl ∧ h = mkPS .q0r .q1y rfl then eU R 7
      else if g = mkPS .q0y .q0 rfl ∧ h = mkPS .q0r .q1x rfl then -eU R 7
      else 0 := by
  have hyQ : ∀ a' a, succVal R (p1V R (yQ R)) a' a = if a' = .q0 ∧ a = .q1y then eU R 7 else 0 := fun a' a ↦ by
    rw [succVal_of_sMat succHom_yQ, val_sSingle]; split_ifs <;> simp [SuccIdx.base, eP1_idem, p1u_zero]
  have hxQ : ∀ a' a, succVal R (-p1V R (xQ R)) a' a = if a' = .q0 ∧ a = .q1x then -eU R 7 else 0 := fun a' a ↦ by
    rw [succVal_neg, succVal_of_sMat succHom_xQ, val_sSingle]; split_ifs <;> simp [SuccIdx.base, eP1_idem, p1u_zero]
  rcases g with ⟨⟨b, a⟩, hab⟩; rcases h with ⟨⟨b', a'⟩, hab'⟩
  cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hg; done)
  all_goals cases a <;> try (simp [PredIdx.base, SuccIdx.vert] at hab; done)
  all_goals cases b' <;> try (simp [PSIdx.vert, PredIdx.vert] at hh; done)
  all_goals cases a' <;> try (simp [PredIdx.base, SuccIdx.vert] at hab'; done)
  all_goals first
    | (rw [show (psData R D).δ ⟨_, _⟩ ⟨_, _⟩ = _ from ps_δ_eq_b R D _ _ _ rfl rfl]; simp [p1SuccDelta, p1u_zero, p1u_neg, mkPS])
    | (rw [show (psData R D).δ ⟨_, _⟩ ⟨_, _⟩ = _ from ps_δ_ne_b R D (by decide) _ _ rfl rfl]; simp [p1PredDelta, succVal_zero, hyQ, hxQ, mkPS])

theorem ηVertPS_d (v : Fin 8) : (module (psData R D)).d (ηVertPS R D C v) = 0 := by
  refine ent_ext _ (funext fun g ↦ ?_); rw [ent_d]
  by_cases hg : g.vert = v
  · have hsingle : ∀ (g0 : PSIdx) (c : (uAlg R).A) (h0 : (psData R D).δ g g0 = 0)
        (hdc : (uAlg R).d c = 0) (he : ∀ i, ηVertPSEnt R D C v i = if i = g0 then c else 0),
        (∑ i, (psData R D).δ g i * ent (psData R D) (ηVertPS R D C v) i) +
          sgn (psData R D) g • (uAlg R).d (ent (psData R D) (ηVertPS R D C v) g) = 0 :=
      fun g0 c h0 hdc he ↦ by
        rw [Finset.sum_eq_single g0 (fun i _ hi ↦ by change _ * ηVertPSEnt R D C v i = 0; rw [he i, if_neg hi, mul_zero]) (by simp)]
        change (psData R D).δ g g0 * ηVertPSEnt R D C v g0 + sgn (psData R D) g • (uAlg R).d (ηVertPSEnt R D C v g) = 0
        rw [h0, zero_mul, zero_add, he g]; split_ifs <;> simp [hdc]
    rcases v with ⟨v, hv⟩; interval_cases v
    · refine hsingle (mkPS .p0 .p1 rfl) (eU R 0) ?_ (by rw [p1u_d, eP1_d, p1u_zero]) (fun _ ↦ rfl)
      rcases g with ⟨⟨b, a⟩, hab⟩; cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hg; done)
      cases a <;> try (simp [PredIdx.base, SuccIdx.vert] at hab; done)
      rw [show (psData R D).δ ⟨_, _⟩ _ = _ from ps_δ_eq_b R D _ _ _ rfl rfl]; simp [p1SuccDelta, p1u_zero]
    · have hd0 : (uAlg R).d (ent (psData R D) (ηVertPS R D C 1) g) = 0 := by
        change (uAlg R).d (if g = mkPS .p1r .p0r rfl then -eU R 1
          else if g = mkPS .p1x .p1 rfl then p1U R (xP R)
          else if g = mkPS .p1y .p1 rfl then p1U R (yP R) else 0) = 0
        split_ifs
        · rw [ud_neg, p1u_d, eP1_d, p1u_zero, neg_zero]
        · exact (UClosed0.ofC0 (c0_xP R)).closed
        · exact (UClosed0.ofC0 (c0_yP R)).closed
        · exact ud_zero
      rw [show (uAlg R).d (ent (psData R D) (ηVertPS R D C ⟨1, hv⟩) g) = 0 from hd0, smul_zero, add_zero]
      rw [sum_subtype_of_zero (fun i : PSIdx ↦ i.vert = 1) _ fun i hi ↦ by
        rw [show ent (psData R D) (ηVertPS R D C ⟨1, hv⟩) i = 0 from ηVertPS_left R D C 1 i hi, mul_zero]]
      have hfin : ∀ f : PSIdx → (uAlg R).A, ∑ i : { i : PSIdx // i.vert = 1 }, f i.1 =
          f (mkPS .p1r .p0r rfl) + f (mkPS .p1r .p0x rfl) + f (mkPS .p1r .p0y rfl) +
          f (mkPS .p1x .p1 rfl) + f (mkPS .p1y .p1 rfl) := fun f ↦ by
        let l : List { i : PSIdx // i.vert = 1 } :=
          [⟨mkPS .p1r .p0r rfl, rfl⟩, ⟨mkPS .p1r .p0x rfl, rfl⟩, ⟨mkPS .p1r .p0y rfl, rfl⟩,
           ⟨mkPS .p1x .p1 rfl, rfl⟩, ⟨mkPS .p1y .p1 rfl, rfl⟩]
        have hu : Finset.univ = l.toFinset := by
          ext ⟨⟨⟨b, a⟩, hab⟩, hb⟩; simp only [Finset.mem_univ, List.mem_toFinset, true_iff, l, List.mem_cons, List.not_mem_nil, or_false, mkPS, Subtype.mk.injEq, Prod.mk.injEq]
          cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hb; done)
          all_goals cases a <;> simp [PredIdx.base, SuccIdx.vert] at hab ⊢
        rw [hu, List.sum_toFinset _ (by decide)]; simp [l, add_assoc]
      rw [hfin (fun i ↦ (psData R D).δ g i * ent (psData R D) (ηVertPS R D C ⟨1, hv⟩) i)]
      rcases g with ⟨⟨b, a⟩, hab⟩
      cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hg; done)
      all_goals cases a <;> try (simp [PredIdx.base, SuccIdx.vert] at hab; done)
      all_goals
        rw [ps1_delta R D _ (mkPS .p1r .p0r rfl) rfl rfl,
            ps1_delta R D _ (mkPS .p1r .p0x rfl) rfl rfl,
            ps1_delta R D _ (mkPS .p1r .p0y rfl) rfl rfl,
            ps1_delta R D _ (mkPS .p1x .p1 rfl) rfl rfl,
            ps1_delta R D _ (mkPS .p1y .p1 rfl) rfl rfl]
        simp only [show ent (psData R D) (ηVertPS R D C ⟨1, hv⟩) (mkPS .p1r .p0r rfl) = -eU R 1 from rfl,
          show ent (psData R D) (ηVertPS R D C ⟨1, hv⟩) (mkPS .p1r .p0x rfl) = 0 from rfl,
          show ent (psData R D) (ηVertPS R D C ⟨1, hv⟩) (mkPS .p1r .p0y rfl) = 0 from rfl,
          show ent (psData R D) (ηVertPS R D C ⟨1, hv⟩) (mkPS .p1x .p1 rfl) = p1U R (xP R) from rfl,
          show ent (psData R D) (ηVertPS R D C ⟨1, hv⟩) (mkPS .p1y .p1 rfl) = p1U R (yP R) from rfl,
          mkPS, reduceCtorEq, Prod.mk.injEq, Subtype.mk.injEq, and_false, false_and, and_self, ↓reduceIte,
          mul_zero, zero_mul, add_zero, zero_add, mul_neg, neg_mul, neg_neg,
          (USpec.ofC0 (c0_xP R)).left, (USpec.ofC0 (c0_xP R)).right,
          (USpec.ofC0 (c0_yP R)).left, (USpec.ofC0 (c0_yP R)).right, add_neg_cancel, neg_add_cancel, neg_zero]
        rfl
    · rw [sum_subtype_of_zero (fun i : PSIdx ↦ i.vert = 2) _ fun i hi ↦ by
        rw [show ent (psData R D) (ηVertPS R D C ⟨2, hv⟩) i = 0 from ηVertPS_left R D C 2 i hi, mul_zero]]
      refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_).trans ((psSec2_spec R D C).2.2.2.1 ⟨g, hg⟩)
      · change (psData R D).δ g i.1 * (if h : i.1.vert = 2 then psSec2 R D C ⟨i.1, h⟩ else 0) = _
        rw [dif_pos i.2]; rfl
      · change sgn (psData R D) g • (uAlg R).d (if h : g.vert = 2 then psSec2 R D C ⟨g, h⟩ else 0) = _
        rw [dif_pos (show g.vert = 2 from hg)]; rfl
    · rw [sum_subtype_of_zero (fun i : PSIdx ↦ i.vert = 3) _ fun i hi ↦ by
        rw [show ent (psData R D) (ηVertPS R D C ⟨3, hv⟩) i = 0 from ηVertPS_left R D C 3 i hi, mul_zero]]
      refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_).trans ((psSec3_spec R D C).2.2.2.1 ⟨g, hg⟩)
      · change (psData R D).δ g i.1 * (if h : i.1.vert = 3 then psSec3 R D C ⟨i.1, h⟩ else 0) = _
        rw [dif_pos i.2]; rfl
      · change sgn (psData R D) g • (uAlg R).d (if h : g.vert = 3 then psSec3 R D C ⟨g, h⟩ else 0) = _
        rw [dif_pos (show g.vert = 3 from hg)]; rfl
    · refine hsingle (mkPS .e .e rfl) (eU R 4) ?_ (by rw [p1u_d, eP1_d, p1u_zero]) (fun _ ↦ rfl)
      rcases g with ⟨⟨b, a⟩, hab⟩; cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hg; done)
      cases a <;> try (simp [PredIdx.base, SuccIdx.vert] at hab; done)
      rw [show (psData R D).δ ⟨_, _⟩ _ = _ from ps_δ_eq_b R D _ _ _ rfl rfl]; simp [p1SuccDelta, p1u_zero]
    · refine hsingle (mkPS .h .h rfl) (eU R 5) ?_ (by rw [p1u_d, eP1_d, p1u_zero]) (fun _ ↦ rfl)
      rcases g with ⟨⟨b, a⟩, hab⟩; cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hg; done)
      cases a <;> try (simp [PredIdx.base, SuccIdx.vert] at hab; done)
      rw [show (psData R D).δ ⟨_, _⟩ _ = _ from ps_δ_eq_b R D _ _ _ rfl rfl]; simp [p1SuccDelta, p1u_zero]
    · refine hsingle (mkPS .q0r .q1r rfl) (-eU R 6) ?_ (by rw [ud_neg, p1u_d, eP1_d, p1u_zero, neg_zero]) (fun _ ↦ rfl)
      rw [ps6_delta R D g _ hg rfl]; simp [mkPS]
    · refine hsingle (mkPS .q1 .q0 rfl) (eU R 7) ?_ (by rw [p1u_d, eP1_d, p1u_zero]) (fun _ ↦ rfl)
      rcases g with ⟨⟨b, a⟩, hab⟩; cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hg; done)
      cases a <;> try (simp [PredIdx.base, SuccIdx.vert] at hab; done)
      rw [show (psData R D).δ ⟨_, _⟩ _ = _ from ps_δ_eq_b R D _ _ _ rfl rfl]; simp [p1SuccDelta, p1u_zero]
  · rw [show (∑ i : PSIdx, (psData R D).δ g i * ent (psData R D) (ηVertPS R D C v) i) = 0 from
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hi : i.vert = v
        · rw [ps_δ_eq_zero_of_ne_vert R D (hi ▸ hg), zero_mul]
        · rw [ηVertPS_left R D C v i hi, mul_zero],
      zero_add, ηVertPS_left R D C v g hg, ud_zero, smul_zero]; rfl

/-- Degree-`0` vertex map `idemUData R v ⟶ psVertSub R D v` sending `eU R v ↦ ηVertPS R D C v`. -/
def psVertexMapData (v : Fin 8) : MapData (idemUData R v) (psVertSub R D v) :=
  mkSecMapU (fun g ↦ ent (psData R D) (ηVertPS R D C v) g.1)
    (fun g ↦ ηVertPS_mem R D C v g.1)
    (fun g ↦ f_ent (psData R D) (ηVertPS R D C v) g.1)
    (fun g ↦ by
      have h := congrArg (fun z ↦ ent (psData R D) z g.1) (ηVertPS_right R D C v)
      exact (ent_smul _ _ _ _).symm.trans h)
    (fun g ↦ by
      have hd := congrArg (fun z ↦ ent (psData R D) z g.1) (ηVertPS_d R D C v); rw [ent_d] at hd
      rwa [sum_subtype_of_zero (fun i : PSIdx ↦ i.vert = v) _ fun i hi ↦ by rw [ηVertPS_left R D C v i hi, mul_zero]] at hd)

/-- Mapping cone of `psVertexMapData R D C v`. -/
abbrev psVertexCone (v : Fin 8) := cone (psVertexMapData R D C v)

set_option maxHeartbeats 800000 in
/-- All 8 vertex cones `psVertexCone R D C v` (`v : Fin 8`) are acyclic over `uAlg R`. -/
theorem psVertexCone_acyclic (v : Fin 8) : IsAcyclic (psVertexCone R D C v) := by
  have hunit : ∀ (g0 : PSIdx) (hg0 : g0.vert = v) (huniq : ∀ g : PSIdx, g.vert = v → g = g0)
      (hdeg : (psData R D).deg g0 = 0) (hf : (psData R D).f g0 = eU R v)
      (he : ηVertPSEnt R D C v g0 = eU R v),
      IsAcyclic (psVertexCone R D C v) := fun g0 hg0 huniq hdeg hf he ↦ by
    let e0 : Unit ≃ { g : PSIdx // g.vert = v } :=
      { toFun := fun _ ↦ ⟨g0, hg0⟩
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨g, hg⟩ ↦ Subtype.ext (huniq g hg).symm }
    refine isAcyclic_of_reindex_u (Equiv.sumCongr e0 (.refl _)) (isAcyclic_pair1_u _ 1 ?_ ?_ rfl ?_)
    · change (psData R D).deg g0 = (0 : ℤ) - 1 + 1; rw [hdeg]; ring
    · exact hf
    · change ηVertPSEnt R D C v g0 = (1 : ℤ) • (psData R D).f g0
      rw [he, hf, one_zsmul]
  rcases v with ⟨v, hv⟩; interval_cases v
  · exact hunit (mkPS .p0 .p1 rfl) rfl (fun ⟨⟨b, a⟩, hab⟩ hb ↦ by
      cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hb; done)
      cases a <;> simp [PredIdx.base, SuccIdx.vert] at hab ⊢) rfl rfl rfl
  · -- `v = 1`: split `(p1r.p0x, p1r.p0y) ↔ (p1y.p1, p1x.p1)` above `(p1r.p0r) ↔ ()`
    let e1 : (Bool ⊕ Bool) ⊕ (Unit ⊕ Unit) ≃ { g : PSIdx // g.vert = 1 } ⊕ Unit :=
      { toFun := fun
          | .inl (.inl false) => .inl ⟨mkPS .p1r .p0x rfl, rfl⟩
          | .inl (.inl true) => .inl ⟨mkPS .p1r .p0y rfl, rfl⟩
          | .inl (.inr false) => .inl ⟨mkPS .p1y .p1 rfl, rfl⟩
          | .inl (.inr true) => .inl ⟨mkPS .p1x .p1 rfl, rfl⟩
          | .inr (.inl ()) => .inl ⟨mkPS .p1r .p0r rfl, rfl⟩
          | .inr (.inr ()) => .inr ()
        invFun := fun
          | .inr () => .inr (.inr ())
          | .inl ⟨⟨⟨.p1r, .p0x⟩, _⟩, _⟩ => .inl (.inl false)
          | .inl ⟨⟨⟨.p1r, .p0y⟩, _⟩, _⟩ => .inl (.inl true)
          | .inl ⟨⟨⟨.p1y, .p1⟩, _⟩, _⟩ => .inl (.inr false)
          | .inl ⟨⟨⟨.p1x, .p1⟩, _⟩, _⟩ => .inl (.inr true)
          | .inl ⟨⟨⟨.p1r, .p0r⟩, _⟩, _⟩ => .inr (.inl ())
          | _ => .inr (.inr ())
        left_inv := fun
          | .inl (.inl b) => by cases b <;> rfl
          | .inl (.inr b) => by cases b <;> rfl
          | .inr (.inl ()) => rfl
          | .inr (.inr ()) => rfl
        right_inv := fun
          | .inr () => rfl
          | .inl ⟨⟨⟨b, a⟩, hab⟩, hb⟩ => by
            cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hb; done)
            all_goals cases a <;> simp [PredIdx.base, SuccIdx.vert] at hab ⊢ <;> rfl }
    refine isAcyclic_of_reindex_u e1 (isAcyclic_splitSum_u _ (fun j i hi hj ↦ ?_) ?_ ?_)
    · rcases j with _ | (⟨⟩ | ⟨⟩) <;> rcases i with (b | b) | _
      all_goals try simp at hi
      all_goals try simp at hj
      all_goals cases b
      all_goals first
        | (change (psData R D).δ _ _ = 0; rw [ps1_delta R D _ _ rfl rfl]; simp [mkPS])
        | rfl
    · refine isAcyclic_pairMatch _ (fun | false => -1 | true => 1)
        (fun | false => rfl | true => rfl) (fun | false => rfl | true => rfl)
        (fun a b ↦ by cases a <;> cases b <;> (change (psData R D).δ _ _ = 0; rw [ps1_delta R D _ _ rfl rfl]; simp [mkPS]))
        (fun a b ↦ by cases a <;> cases b <;> (change (psData R D).δ _ _ = _; rw [ps1_delta R D _ _ rfl rfl]; simp [mkPS]; try rfl))
    · refine isAcyclic_pair1_u _ (-1) rfl rfl rfl ?_
      change -eU R 1 = (-1 : ℤ) • eU R 1; simp
  · obtain ⟨h1, h2, h3, h4, _, _, _, _, hacyc⟩ :=
      (exists_section_of_acyclic_cone_u (psPi2 R D C) (psPi2_acyclic R D C)).choose_spec.choose_spec
    exact isAcyclic_of_congr (T₁ := cone (mkSecMapU _ h1 h2 h3 h4)) (T₂ := psVertexCone R D C ⟨2, hv⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun j i ↦ by
        rcases j with g | ⟨⟩ <;> rcases i with g' | ⟨⟩
        · exact rfl
        · change psSec2 R D C g = if h : g.1.vert = 2 then psSec2 R D C ⟨g.1, h⟩ else 0
          rw [dif_pos g.2]
        · exact rfl
        · exact rfl) hacyc
  · obtain ⟨h1, h2, h3, h4, _, _, _, _, hacyc⟩ :=
      (exists_section_of_acyclic_cone_u (psPi3 R D C) (psPi3_acyclic R D C)).choose_spec.choose_spec
    exact isAcyclic_of_congr (T₁ := cone (mkSecMapU _ h1 h2 h3 h4)) (T₂ := psVertexCone R D C ⟨3, hv⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun j i ↦ by
        rcases j with g | ⟨⟩ <;> rcases i with g' | ⟨⟩
        · exact rfl
        · change psSec3 R D C g = if h : g.1.vert = 3 then psSec3 R D C ⟨g.1, h⟩ else 0
          rw [dif_pos g.2]
        · exact rfl
        · exact rfl) hacyc
  · exact hunit (mkPS .e .e rfl) rfl (fun ⟨⟨b, a⟩, hab⟩ hb ↦ by
      cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hb; done)
      cases a <;> simp [PredIdx.base, SuccIdx.vert] at hab ⊢) rfl rfl rfl
  · exact hunit (mkPS .h .h rfl) rfl (fun ⟨⟨b, a⟩, hab⟩ hb ↦ by
      cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hb; done)
      cases a <;> simp [PredIdx.base, SuccIdx.vert] at hab ⊢) rfl rfl rfl
  · -- `v = 6`: split `(q0r.q1r) ↔ ()` above `(q0x.q0, q0y.q0) ↔ (q0r.q1y, q0r.q1x)`
    let e6 : (Unit ⊕ Unit) ⊕ (Bool ⊕ Bool) ≃ { g : PSIdx // g.vert = 6 } ⊕ Unit :=
      { toFun := fun
          | .inl (.inl ()) => .inl ⟨mkPS .q0r .q1r rfl, rfl⟩
          | .inl (.inr ()) => .inr ()
          | .inr (.inl false) => .inl ⟨mkPS .q0x .q0 rfl, rfl⟩
          | .inr (.inl true) => .inl ⟨mkPS .q0y .q0 rfl, rfl⟩
          | .inr (.inr false) => .inl ⟨mkPS .q0r .q1y rfl, rfl⟩
          | .inr (.inr true) => .inl ⟨mkPS .q0r .q1x rfl, rfl⟩
        invFun := fun
          | .inr () => .inl (.inr ())
          | .inl ⟨⟨⟨.q0r, .q1r⟩, _⟩, _⟩ => .inl (.inl ())
          | .inl ⟨⟨⟨.q0x, .q0⟩, _⟩, _⟩ => .inr (.inl false)
          | .inl ⟨⟨⟨.q0y, .q0⟩, _⟩, _⟩ => .inr (.inl true)
          | .inl ⟨⟨⟨.q0r, .q1y⟩, _⟩, _⟩ => .inr (.inr false)
          | .inl ⟨⟨⟨.q0r, .q1x⟩, _⟩, _⟩ => .inr (.inr true)
          | _ => .inl (.inr ())
        left_inv := fun
          | .inl (.inl ()) => rfl
          | .inl (.inr ()) => rfl
          | .inr (.inl b) => by cases b <;> rfl
          | .inr (.inr b) => by cases b <;> rfl
        right_inv := fun
          | .inr () => rfl
          | .inl ⟨⟨⟨b, a⟩, hab⟩, hb⟩ => by
            cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hb; done)
            all_goals cases a <;> simp [PredIdx.base, SuccIdx.vert] at hab ⊢ <;> rfl }
    refine isAcyclic_of_reindex_u e6 (isAcyclic_splitSum_u _ (fun j i hi hj ↦ ?_) ?_ ?_)
    · rcases j with _ | (b | b) <;> rcases i with (⟨⟩ | ⟨⟩) | _
      all_goals try simp at hi
      all_goals try simp at hj
      all_goals cases b
      all_goals first
        | (change (psData R D).δ _ _ = 0; rw [ps6_delta R D _ _ rfl rfl]; simp [mkPS])
        | rfl
    · refine isAcyclic_pair1_u _ (-1) rfl rfl rfl ?_
      change -eU R 6 = (-1 : ℤ) • eU R 6; simp
    · refine isAcyclic_pairMatch _ (fun | false => 1 | true => -1)
        (fun | false => rfl | true => rfl) (fun | false => rfl | true => rfl)
        (fun a b ↦ by cases a <;> cases b <;> (change (psData R D).δ _ _ = 0; rw [ps6_delta R D _ _ rfl rfl]; simp [mkPS]))
        (fun a b ↦ by cases a <;> cases b <;> (change (psData R D).δ _ _ = _; rw [ps6_delta R D _ _ rfl rfl]; simp [mkPS]; try rfl))
  · exact hunit (mkPS .q1 .q0 rfl) rfl (fun ⟨⟨b, a⟩, hab⟩ hb ↦ by
      cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hb; done)
      cases a <;> simp [PredIdx.base, SuccIdx.vert] at hab ⊢) rfl rfl rfl

set_option maxHeartbeats 800000 in
/-- Transfer `psVertexCone_acyclic` to any `P1IdBimMap` whose `ηVert` equals `ηVertPS R D C`. -/
theorem psVertexCone_acyclic_of_idBimMap
    {ρ : (p1Alg R true).Hom (TwistEnd.dga (psData R D))}
    (hρ : ∀ k j i, TwistEnd.val (psData R D) (ρ.toAlgebraHom (eP1 (withPin := true) R k)) j i =
      if j = i ∧ j.vert = k then (psData R D).f j else 0)
    (B : P1IdBimMap (p1LocUHom R true) (psData R D) ρ PSIdx.vert)
    (hB : B.ηVert = ηVertPS R D C) (v : Fin 8) :
    IsAcyclic (B.vertexCone hρ v) :=
  isAcyclic_of_congr (T₁ := psVertexCone R D C v) (T₂ := B.vertexCone hρ v) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun j i ↦ by
    rcases j with g | ⟨⟩ <;> rcases i with g' | ⟨⟩
    · rfl
    · change ent (psData R D) (ηVertPS R D C v) g.1 = ent (psData R D) (B.ηVert v) g.1; rw [hB]
    · rfl
    · rfl) (psVertexCone_acyclic R D C v)

end EightVertices

/-! ## Section 6: Basic arrow compatibility (locking in all 8 normalizations) -/

section ArrowCompat

variable (R : Type) [CommRing R] (D : PredData R) (C : PredSuccDivCompare R D)
  (σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D)))

/-- Left `p1Alg R true`-action on `psData R D` induced by `σ`. -/
abbrev psLeftHom : (p1Alg R true).Hom (TwistEnd.dga (psData R D)) :=
  (p1CompPSHom R (p1PredData R D) PredIdx.base (fun _ ↦ rfl) σ).comp (p1LocUHom R true)

/-- The obstruction `op (p1U x) • ηVertPS vT - mulVec (psLeftHom x) (ηVertPS vS)`. -/
def psArrDiff (vS vT : Fin 8) (x : (p1Alg R true).A) : (module (psData R D)).M :=
  (module (psData R D)).rmodule.smul (op (p1U R x)) (ηVertPS R D C vT) -
    TwistEnd.mulVec (psData R D) ((psLeftHom R D σ).toAlgebraHom x) (ηVertPS R D C vS)

lemma psLeftHom_val (x : (p1Alg R true).A) (g i : PSIdx) :
    TwistEnd.val (psData R D) ((psLeftHom R D σ).toAlgebraHom x) g i =
      succVal R (TwistEnd.val (p1PredData R D) ((σ.comp (p1LocUHom R true)).toAlgebraHom x) g.1.1 i.1.1)
        g.1.2 i.1.2 := rfl

private lemma psArrDiff_ent (vS vT : Fin 8) (x : (p1Alg R true).A) (g : PSIdx) :
    ent (psData R D) (psArrDiff R D C σ vS vT x) g =
      ηVertPSEnt R D C vT g * p1U R x -
        ∑ i : PSIdx, succVal R (pVal R
          ((σ.comp (p1LocUHom R true)).toAlgebraHom x) g.1.1 i.1.1) g.1.2 i.1.2 *
          ηVertPSEnt R D C vS i := rfl

private lemma psArrDiff_zero_single {vS vT : Fin 8} {x : (p1Alg R true).A}
    {gS gT : PSIdx} (cS cT val : (uAlg R).A)
    (hS : ∀ i, ηVertPSEnt R D C vS i = if i = gS then cS else 0)
    (hT : ∀ g, ηVertPSEnt R D C vT g = if g = gT then cT else 0)
    (hρ : ∀ g, succVal R (pVal R
        ((σ.comp (p1LocUHom R true)).toAlgebraHom x) g.1.1 gS.1.1) g.1.2 gS.1.2 =
      if g = gT then val else 0)
    (heq : cT * p1U R x = val * cS) :
    psArrDiff R D C σ vS vT x = 0 := by
  refine ent_ext _ (funext fun g ↦ ?_); rw [psArrDiff_ent]
  rw [Finset.sum_eq_single gS (fun i _ hi ↦ by rw [hS i, if_neg hi, mul_zero]) (by simp),
    hS gS, if_pos rfl, hT g, hρ g]
  split_ifs; exact sub_eq_zero.mpr heq; simp; rfl

/-- Strict compatibility on `t`, `g`, `η`. -/
theorem psArrDiff_t (ht : (σ.comp (p1LocUHom R true)).toAlgebraHom (at_ R) = predT R D) :
    psArrDiff R D C σ 5 4 (at_ R) = 0 :=
  psArrDiff_zero_single R D C σ (eU R 5) (eU R 4) (p1U R (at_ R)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun ⟨⟨b, a⟩, hab⟩ ↦ by
      rw [ht, predT, val_pSingle]; cases b <;> try simp [mkPS, succVal_zero]
      cases a <;> try (simp [PredIdx.base, SuccIdx.vert] at hab; done)
      rw [show eV R PredIdx.e.base * p1V R (at_ R) * eV R PredIdx.h.base = p1V R (at_ R) from by
        change eV R (P1V.toFin (withPin := true) 4) * p1V R (at_ R) * eV R (P1V.toFin (withPin := true) 5) = _
        rw [(VSpec.ofC0 (c0_t (withPin := true) R)).left, (VSpec.ofC0 (c0_t (withPin := true) R)).right]]
      simp [succVal_of_sMat succHom_t, succT, val_sSingle,
        (USpec.ofC0 (c0_t (withPin := true) R)).left, (USpec.ofC0 (c0_t (withPin := true) R)).right, p1u_mul])
    ((USpec.ofC0 (c0_t (withPin := true) R)).left.trans (USpec.ofC0 (c0_t R)).right.symm)

theorem psArrDiff_g (hg : (σ.comp (p1LocUHom R true)).toAlgebraHom (ag R) = predG R D) :
    psArrDiff R D C σ 5 4 (ag R) = 0 :=
  psArrDiff_zero_single R D C σ (eU R 5) (eU R 4) (p1U R (ag R)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun ⟨⟨b, a⟩, hab⟩ ↦ by
      rw [hg, predG, val_pSingle]; cases b <;> try simp [mkPS, succVal_zero]
      cases a <;> try (simp [PredIdx.base, SuccIdx.vert] at hab; done)
      rw [show eV R PredIdx.e.base * p1V R (ag R) * eV R PredIdx.h.base = p1V R (ag R) from by
        change eV R (P1V.toFin (withPin := true) 4) * p1V R (ag R) * eV R (P1V.toFin (withPin := true) 5) = _
        rw [(VSpec.ofC0 (c0_g (withPin := true) R)).left, (VSpec.ofC0 (c0_g (withPin := true) R)).right]]
      simp [succVal_of_sMat succHom_g, succG, val_sSingle,
        (USpec.ofC0 (c0_g (withPin := true) R)).left, (USpec.ofC0 (c0_g (withPin := true) R)).right, p1u_mul])
    ((USpec.ofC0 (c0_g (withPin := true) R)).left.trans (USpec.ofC0 (c0_g R)).right.symm)

theorem psArrDiff_eta (heta : (σ.comp (p1LocUHom R true)).toAlgebraHom (aEta R) = predEta R D) :
    psArrDiff R D C σ 5 4 (aEta R) = 0 :=
  psArrDiff_zero_single R D C σ (eU R 5) (eU R 4) (p1U R (aEta R)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun ⟨⟨b, a⟩, hab⟩ ↦ by
      rw [heta, predEta, val_pSingle]; cases b <;> try simp [mkPS, succVal_zero]
      cases a <;> try (simp [PredIdx.base, SuccIdx.vert] at hab; done)
      rw [show eV R PredIdx.e.base * p1V R (aEta R) * eV R PredIdx.h.base = p1V R (aEta R) from by
        change eV R (P1V.of true 4).toFin * p1V R (aEta R) * eV R (P1V.of true 5).toFin = _
        rw [(VSpec.ofHS (hs_aEta R)).left, (VSpec.ofHS (hs_aEta R)).right]]
      simp [succVal_of_sMat succHom_eta, succEta, val_sSingle,
        (USpec.ofHS (hs_aEta R)).left, (USpec.ofHS (hs_aEta R)).right, p1u_mul])
    ((USpec.ofHS (hs_aEta R)).left.trans (USpec.ofHS (hs_aEta R)).right.symm)

private lemma succVal_eV (k : Fin 8) (j i : SuccIdx) :
    succVal R (eV R k) j i = if j = i ∧ j.vert = k then eU R j.base else 0 :=
  p1SuccHom_idem_val R k j i

/-- Strict compatibility on `xP`, `yP`. -/
theorem psArrDiff_xP (hx : (σ.comp (p1LocUHom R true)).toAlgebraHom (xP R) = predXP R D) :
    psArrDiff R D C σ 1 0 (xP R) = 0 := by
  refine ent_ext _ (funext fun ⟨⟨b, a⟩, hab⟩ ↦ ?_); rw [psArrDiff_ent]
  rw [Finset.sum_eq_single (mkPS .p1x .p1 rfl) (fun ⟨⟨b', a'⟩, hab'⟩ _ hi ↦ by
      rw [hx, predXP, val_pSingle]
      by_cases hb : b = .p0 ∧ b' = .p1x
      · rcases hb with ⟨rfl, rfl⟩
        cases a' <;> try (simp [PredIdx.base, SuccIdx.vert] at hab'; done)
        exact (hi rfl).elim
      · rw [if_neg hb, succVal_zero, zero_mul]) (by simp)]
  rw [hx, predXP, val_pSingle]
  by_cases hb : b = .p0
  · subst hb; cases a <;> try (simp [PredIdx.base, SuccIdx.vert] at hab; done)
    simp [ηVertPSEnt, mkPS, PredIdx.base, SuccIdx.base, eV_idem, succVal_eV, (USpec.ofC0 (c0_xP R)).left]
    exact rfl
  · simp [hb, ηVertPSEnt, mkPS, succVal_zero]; rfl

theorem psArrDiff_yP (hy : (σ.comp (p1LocUHom R true)).toAlgebraHom (yP R) = predYP R D) :
    psArrDiff R D C σ 1 0 (yP R) = 0 := by
  refine ent_ext _ (funext fun ⟨⟨b, a⟩, hab⟩ ↦ ?_); rw [psArrDiff_ent]
  rw [Finset.sum_eq_single (mkPS .p1y .p1 rfl) (fun ⟨⟨b', a'⟩, hab'⟩ _ hi ↦ by
      rw [hy, predYP, val_pSingle]
      by_cases hb : b = .p0 ∧ b' = .p1y
      · rcases hb with ⟨rfl, rfl⟩
        cases a' <;> try (simp [PredIdx.base, SuccIdx.vert] at hab'; done)
        exact (hi rfl).elim
      · rw [if_neg hb, succVal_zero, zero_mul]) (by simp)]
  rw [hy, predYP, val_pSingle]
  by_cases hb : b = .p0
  · subst hb; cases a <;> try (simp [PredIdx.base, SuccIdx.vert] at hab; done)
    simp [ηVertPSEnt, mkPS, PredIdx.base, SuccIdx.base, eV_idem, succVal_eV, (USpec.ofC0 (c0_yP R)).left]
    exact rfl
  · simp [hb, ηVertPSEnt, mkPS, succVal_zero]; rfl

/-- Helper constructing a single-entry element of `module (psData R D)`. -/
def psSingle (g0 : PSIdx) (c : (uAlg R).A) (hc : (psData R D).f g0 * c = c) :
    (module (psData R D)).M :=
  (⟨fun g ↦ if g = g0 then c else 0, fun g ↦ by
    dsimp only; split_ifs with h; subst h; exact hc; exact mul_zero _⟩ : sub (psData R D))

private lemma ent_psSingle (g0 g : PSIdx) (c : (uAlg R).A) (hc : (psData R D).f g0 * c = c) :
    ent (psData R D) (psSingle R D g0 c hc) g = if g = g0 then c else 0 := rfl

/-- Explicit homotopies for `xQ` (`(.q0r, .q1y) ↦ -eU 7`) and `yQ` (`(.q0r, .q1x) ↦ eU 7`). -/
theorem psArrDiff_xQ (hx : (σ.comp (p1LocUHom R true)).toAlgebraHom (xQ R) = predXQ R D) :
    (module (psData R D)).d (psSingle R D (mkPS .q0r .q1y rfl) (-eU R 7)
      (by change eU R 7 * -eU R 7 = -eU R 7; rw [mul_neg, (USpec.eU 7).left])) =
    psArrDiff R D C σ 7 6 (xQ R) := by
  refine ent_ext _ (funext fun g ↦ ?_); rw [ent_d, psArrDiff_ent]
  rw [Finset.sum_eq_single (mkPS .q0r .q1y rfl) (fun i _ hi ↦ by change _ * (if i = _ then _ else _) = 0; rw [if_neg hi, mul_zero]) (by simp),
      Finset.sum_eq_single (mkPS .q1 .q0 rfl) (fun i _ hi ↦ by change _ * ηVertPSEnt R D C 7 i = 0; simp [ηVertPSEnt, hi]) (by simp)]
  have hd0 : (uAlg R).d (ent (psData R D) (psSingle R D (mkPS .q0r .q1y rfl) (-eU R 7)
      (by change eU R 7 * -eU R 7 = -eU R 7; rw [mul_neg, (USpec.eU 7).left])) g) = 0 := by
    change (uAlg R).d (if g = _ then -eU R 7 else 0) = 0; split_ifs <;> simp [ud_neg, p1u_d, eP1_d, p1u_zero]
  rw [hd0, smul_zero, add_zero, hx, predXQ, val_pSingle]
  by_cases hg : g.vert = 6
  · rw [ps6_delta R D g _ hg rfl]
    rcases g with ⟨⟨b, a⟩, hab⟩
    cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hg; done)
    all_goals cases a <;> try (simp [PredIdx.base, SuccIdx.vert] at hab; done)
    all_goals simp [ent_psSingle, ηVertPSEnt, mkPS, PredIdx.base, SuccIdx.base, succVal_zero, eV_idem,
      succVal_eV, (USpec.ofC0 (c0_xQ R)).left, (USpec.ofC0 (c0_xQ R)).right, (USpec.eU 7).left]
  · rw [ps_δ_eq_zero_of_ne_vert R D hg, zero_mul, show ηVertPSEnt R D C 6 g = 0 from ηVertPS_left R D C 6 g hg, zero_mul, zero_sub]
    rcases g with ⟨⟨b, a⟩, hab⟩
    have hb : b ≠ .q0x := fun h ↦ hg (by subst h; rfl)
    simp [hb, succVal_zero]

theorem psArrDiff_yQ (hy : (σ.comp (p1LocUHom R true)).toAlgebraHom (yQ R) = predYQ R D) :
    (module (psData R D)).d (psSingle R D (mkPS .q0r .q1x rfl) (eU R 7) (USpec.eU 7).left) =
    psArrDiff R D C σ 7 6 (yQ R) := by
  refine ent_ext _ (funext fun g ↦ ?_); rw [ent_d, psArrDiff_ent]
  rw [Finset.sum_eq_single (mkPS .q0r .q1x rfl) (fun i _ hi ↦ by change _ * (if i = _ then _ else _) = 0; rw [if_neg hi, mul_zero]) (by simp),
      Finset.sum_eq_single (mkPS .q1 .q0 rfl) (fun i _ hi ↦ by change _ * ηVertPSEnt R D C 7 i = 0; simp [ηVertPSEnt, hi]) (by simp)]
  have hd0 : (uAlg R).d (ent (psData R D) (psSingle R D (mkPS .q0r .q1x rfl) (eU R 7)
      (USpec.eU 7).left) g) = 0 := by
    change (uAlg R).d (if g = _ then eU R 7 else 0) = 0; split_ifs <;> simp [p1u_d, eP1_d, p1u_zero]
  rw [hd0, smul_zero, add_zero, hy, predYQ, val_pSingle]
  by_cases hg : g.vert = 6
  · rw [ps6_delta R D g _ hg rfl]
    rcases g with ⟨⟨b, a⟩, hab⟩
    cases b <;> try (simp [PSIdx.vert, PredIdx.vert] at hg; done)
    all_goals cases a <;> try (simp [PredIdx.base, SuccIdx.vert] at hab; done)
    all_goals simp [ent_psSingle, ηVertPSEnt, mkPS, PredIdx.base, SuccIdx.base, succVal_zero, eV_idem,
      succVal_eV, (USpec.ofC0 (c0_yQ R)).left, (USpec.ofC0 (c0_yQ R)).right, (USpec.eU 7).left]
  · rw [ps_δ_eq_zero_of_ne_vert R D hg, zero_mul, show ηVertPSEnt R D C 6 g = 0 from ηVertPS_left R D C 6 g hg, zero_mul, zero_sub]
    rcases g with ⟨⟨b, a⟩, hab⟩
    have hb : b ≠ .q0y := fun h ↦ hg (by subst h; rfl)
    simp [hb, succVal_zero]

/-- Explicit homotopies for `q0`, `q1`, `v` (zero except `-C.kq0`, `-C.kq1`, `-C.kv` at `(.h, .h)`). -/
theorem psArrDiff_q0 (k : Fin 3)
    (hq : (σ.comp (p1LocUHom R true)).toAlgebraHom (aq0 R k) = predQ0Mat R D k) :
    (module (psData R D)).d (psSingle R D (mkPS .h .h rfl) (if k = 0 then -C.kq0 else 0)
      (by split_ifs; change eU R 5 * -C.kq0 = -C.kq0; rw [mul_neg, C.kq0_spec.left]; exact mul_zero _)) =
    psArrDiff R D C σ 6 5 (aq0 R k) := by
  refine ent_ext _ (funext fun ⟨⟨b, a⟩, hab⟩ ↦ ?_); rw [ent_d, psArrDiff_ent]
  rw [Finset.sum_eq_single (mkPS .h .h rfl) (fun i _ hi ↦ by change _ * (if i = _ then _ else _) = 0; rw [if_neg hi, mul_zero]) (by simp),
      Finset.sum_eq_single (mkPS .q0r .q1r rfl) (fun i _ hi ↦ by change _ * ηVertPSEnt R D C 6 i = 0; simp [ηVertPSEnt, hi]) (by simp)]
  rw [hq, predQ0Mat, mkQMat]
  by_cases hb : b = .h
  · subst hb; cases a <;> try (simp [PredIdx.base, SuccIdx.vert] at hab; done)
    rw [show (psData R D).δ ⟨_, _⟩ _ = _ from ps_δ_eq_b R D .h .h .h rfl rfl]
    simp only [p1SuccDelta, p1u_zero, smul_zero, zero_mul, zero_add, ent_psSingle,
      show ηVertPSEnt R D C 5 ⟨(.h, .h), hab⟩ = eU R 5 from rfl,
      show ηVertPSEnt R D C 6 (mkPS .q0r .q1r rfl) = -eU R 6 from rfl,
      mkPS, ↓reduceIte, pVal_add, val_pSingle, reduceCtorEq, and_false, and_self, PredIdx.base,
      (USpec.ofC0 (c0_aq0 R k)).left, (USpec.ofC0 (c0_aq0 R k)).right]
    rw [show eV R 5 * (-predQ0 R D.zero k .q0r) * eV R 7 = -predQ0 R D.zero k .q0r from by
      rw [mul_neg, neg_mul, (predQ0_spec R D.zero k).2.2.left, (predQ0_spec R D.zero k).2.2.right],
      succVal_neg, (succVal_predQ0_q0r R D C k).1]
    change ((0 : ℤ).negOnePow : ℤ) • _ = _
    split_ifs <;>
      (simp [ud_neg, ud_zero, (USpec.ofC0 (c0_aq0 R k)).left, (USpec.ofC0 (c0_aq0 R k)).right, add_mul, neg_mul,
        show (uAlg R).d C.kq0 * eU R 6 = (uAlg R).d C.kq0 from by
          have := congrArg (uAlg R).d C.kq0_spec.right
          rwa [ud_mul_rcl C.kq0_spec.mem (by rw [p1u_d, eP1_d, p1u_zero])] at this]; try abel)
  · rw [show (psData R D).δ ⟨(b, a), hab⟩ (mkPS .h .h rfl) = 0 from by
      rw [ps_δ_ne_b R D hb, show p1PredDelta R D b .h = 0 from by
        cases b <;> first | exact absurd rfl hb | rfl | (rename_i j; fin_cases j <;> rfl), succVal_zero]]
    simp only [hb, false_and, ↓reduceIte, pVal_add, val_pSingle, ent_psSingle, mkPS,
      Subtype.mk.injEq, Prod.mk.injEq, zero_mul, zero_add, add_zero, sub_zero, succVal_zero, ud_zero, smul_zero,
      show ηVertPSEnt R D C 5 ⟨(b, a), hab⟩ = if (⟨(b, a), hab⟩ : PSIdx) = mkPS .h .h rfl then eU R 5 else 0 from rfl]

theorem psArrDiff_q1 (k : Fin 3)
    (hq : (σ.comp (p1LocUHom R true)).toAlgebraHom (aq1 R k) = predQ1Mat R D k) :
    (module (psData R D)).d (psSingle R D (mkPS .h .h rfl) (if k = 2 then -C.kq1 else 0)
      (by split_ifs; change eU R 5 * -C.kq1 = -C.kq1; rw [mul_neg, C.kq1_spec.left]; exact mul_zero _)) =
    psArrDiff R D C σ 6 5 (aq1 R k) := by
  refine ent_ext _ (funext fun ⟨⟨b, a⟩, hab⟩ ↦ ?_); rw [ent_d, psArrDiff_ent]
  rw [Finset.sum_eq_single (mkPS .h .h rfl) (fun i _ hi ↦ by change _ * (if i = _ then _ else _) = 0; rw [if_neg hi, mul_zero]) (by simp),
      Finset.sum_eq_single (mkPS .q0r .q1r rfl) (fun i _ hi ↦ by change _ * ηVertPSEnt R D C 6 i = 0; simp [ηVertPSEnt, hi]) (by simp)]
  rw [hq, predQ1Mat, mkQMat]
  by_cases hb : b = .h
  · subst hb; cases a <;> try (simp [PredIdx.base, SuccIdx.vert] at hab; done)
    rw [show (psData R D).δ ⟨_, _⟩ _ = _ from ps_δ_eq_b R D .h .h .h rfl rfl]
    simp only [p1SuccDelta, p1u_zero, smul_zero, zero_mul, zero_add, ent_psSingle,
      show ηVertPSEnt R D C 5 ⟨(.h, .h), hab⟩ = eU R 5 from rfl,
      show ηVertPSEnt R D C 6 (mkPS .q0r .q1r rfl) = -eU R 6 from rfl,
      mkPS, ↓reduceIte, pVal_add, val_pSingle, reduceCtorEq, and_false, and_self, PredIdx.base,
      (USpec.ofC0 (c0_aq1 R k)).left, (USpec.ofC0 (c0_aq1 R k)).right]
    rw [show eV R 5 * (-predQ1 R D.inf k .q0r) * eV R 7 = -predQ1 R D.inf k .q0r from by
      rw [mul_neg, neg_mul, (predQ1_spec R D.inf k).2.2.left, (predQ1_spec R D.inf k).2.2.right],
      succVal_neg, (succVal_predQ1_q0r R D C k).1]
    change ((0 : ℤ).negOnePow : ℤ) • _ = _
    split_ifs <;>
      (simp [ud_neg, ud_zero, (USpec.ofC0 (c0_aq1 R k)).left, (USpec.ofC0 (c0_aq1 R k)).right, add_mul, neg_mul,
        show (uAlg R).d C.kq1 * eU R 6 = (uAlg R).d C.kq1 from by
          have := congrArg (uAlg R).d C.kq1_spec.right
          rwa [ud_mul_rcl C.kq1_spec.mem (by rw [p1u_d, eP1_d, p1u_zero])] at this]; try abel)
  · rw [show (psData R D).δ ⟨(b, a), hab⟩ (mkPS .h .h rfl) = 0 from by
      rw [ps_δ_ne_b R D hb, show p1PredDelta R D b .h = 0 from by
        cases b <;> first | exact absurd rfl hb | rfl | (rename_i j; fin_cases j <;> rfl), succVal_zero]]
    simp only [hb, false_and, ↓reduceIte, pVal_add, val_pSingle, ent_psSingle, mkPS,
      Subtype.mk.injEq, Prod.mk.injEq, zero_mul, zero_add, add_zero, sub_zero, succVal_zero, ud_zero, smul_zero,
      show ηVertPSEnt R D C 5 ⟨(b, a), hab⟩ = if (⟨(b, a), hab⟩ : PSIdx) = mkPS .h .h rfl then eU R 5 else 0 from rfl]

theorem psArrDiff_v (k : Fin 4)
    (hv : (σ.comp (p1LocUHom R true)).toAlgebraHom (aV R k) = predVMat R D k) :
    (module (psData R D)).d (psSingle R D (mkPS .h .h rfl) (if k = 0 then -C.kv else 0)
      (by split_ifs; change eU R 5 * -C.kv = -C.kv; rw [mul_neg, C.kv_spec.left]; exact mul_zero _)) =
    psArrDiff R D C σ 6 5 (aV R k) := by
  refine ent_ext _ (funext fun ⟨⟨b, a⟩, hab⟩ ↦ ?_); rw [ent_d, psArrDiff_ent]
  rw [Finset.sum_eq_single (mkPS .h .h rfl) (fun i _ hi ↦ by change _ * (if i = _ then _ else _) = 0; rw [if_neg hi, mul_zero]) (by simp),
      Finset.sum_eq_single (mkPS .q0r .q1r rfl) (fun i _ hi ↦ by change _ * ηVertPSEnt R D C 6 i = 0; simp [ηVertPSEnt, hi]) (by simp)]
  rw [hv, predVMat, mkQMat]
  by_cases hb : b = .h
  · subst hb; cases a <;> try (simp [PredIdx.base, SuccIdx.vert] at hab; done)
    rw [show (psData R D).δ ⟨_, _⟩ _ = _ from ps_δ_eq_b R D .h .h .h rfl rfl]
    simp only [p1SuccDelta, p1u_zero, smul_zero, zero_mul, zero_add, ent_psSingle,
      show ηVertPSEnt R D C 5 ⟨(.h, .h), hab⟩ = eU R 5 from rfl,
      show ηVertPSEnt R D C 6 (mkPS .q0r .q1r rfl) = -eU R 6 from rfl,
      mkPS, ↓reduceIte, pVal_add, val_pSingle, reduceCtorEq, and_false, and_self, PredIdx.base,
      (USpec.ofC0 (c0_aV R k)).left, (USpec.ofC0 (c0_aV R k)).right]
    rw [show eV R 5 * (-predV R D.zero k .q0r) * eV R 7 = -predV R D.zero k .q0r from by
      rw [mul_neg, neg_mul, (predV_spec R D.zero k).2.2.left, (predV_spec R D.zero k).2.2.right],
      succVal_neg, (succVal_predV_q0r R D C k).1]
    change ((0 : ℤ).negOnePow : ℤ) • _ = _
    split_ifs <;>
      (simp [ud_neg, ud_zero, (USpec.ofC0 (c0_aV R k)).left, (USpec.ofC0 (c0_aV R k)).right, add_mul, neg_mul,
        show (uAlg R).d C.kv * eU R 6 = (uAlg R).d C.kv from by
          have := congrArg (uAlg R).d C.kv_spec.right
          rwa [ud_mul_rcl C.kv_spec.mem (by rw [p1u_d, eP1_d, p1u_zero])] at this]; try abel)
  · rw [show (psData R D).δ ⟨(b, a), hab⟩ (mkPS .h .h rfl) = 0 from by
      rw [ps_δ_ne_b R D hb, show p1PredDelta R D b .h = 0 from by
        cases b <;> first | exact absurd rfl hb | rfl | (rename_i j; fin_cases j <;> rfl), succVal_zero]]
    simp only [hb, false_and, ↓reduceIte, pVal_add, val_pSingle, ent_psSingle, mkPS,
      Subtype.mk.injEq, Prod.mk.injEq, zero_mul, zero_add, add_zero, sub_zero, succVal_zero, ud_zero, smul_zero,
      show ηVertPSEnt R D C 5 ⟨(b, a), hab⟩ = if (⟨(b, a), hab⟩ : PSIdx) = mkPS .h .h rfl then eU R 5 else 0 from rfl]

/-- Existence of degree-`-1` homotopies for `a`, `b`, `c` via `psExistsLift3`. -/
theorem psArrDiff_a_exists (k : Fin 3)
    (ha : (σ.comp (p1LocUHom R true)).toAlgebraHom (aa R k) = predA R D k)
    (hd : (module (psData R D)).d (psArrDiff R D C σ 4 3 (aa R k)) = 0) :
    ∃ u ∈ (module (psData R D)).grading (-1),
      (∀ g : PSIdx, g.vert ≠ 3 → ent (psData R D) u g = 0) ∧
      (∀ g : PSIdx, ent (psData R D) u g * eU R 4 = ent (psData R D) u g) ∧
      (module (psData R D)).d u = psArrDiff R D C σ 4 3 (aa R k) := by
  have hak := UClosed0.ofC0 (c0_aa (withPin := true) R k)
  have hent : ∀ g : PSIdx, ent (psData R D) (psArrDiff R D C σ 4 3 (aa R k)) g =
      ηVertPSEnt R D C 3 g * p1U R (aa R k) - (if g = mkPS (.r1a k) .e rfl then eU R 4 else 0) := fun g ↦ by
    rw [psArrDiff_ent, Finset.sum_eq_single (mkPS .e .e rfl) (fun i _ hi ↦ by simp [ηVertPSEnt, hi]) (by simp),
      ha, predA, val_pSingle]
    congr 1; rcases g with ⟨⟨b, a⟩, hab⟩
    by_cases hb : b = .r1a k
    · subst hb; cases a <;> try (simp [PredIdx.base, SuccIdx.vert] at hab; done)
      simp [ηVertPSEnt, mkPS, PredIdx.base, SuccIdx.base, eV_idem, succVal_eV, (USpec.eU 4).left]
    · simp [hb, mkPS, succVal_zero]
  refine psExistsLift3 R D C (m := -1) ?_ ?_ ?_ hd (-(psHom3 R D C * p1U R (aa R k)))
    (neg_mem (by have := SetLike.mul_mem_graded (psSec3_spec R D C).2.2.2.2.1 hak.spec.mem; rwa [add_zero] at this))
    (by rw [mul_neg, ← mul_assoc, (psSec3_spec R D C).2.2.2.2.2.1])
    (by rw [neg_mul, mul_assoc, hak.spec.right]) ?_
  · intro g; rw [show (-1 : ℤ) + 1 = 0 by decide]; change ent _ _ g ∈ (uAlg R).grading (0 - (psData R D).deg g)
    rw [hent g]; refine sub_mem ?_ ?_
    · have := SetLike.mul_mem_graded (ηVertPS_mem R D C 3 g) hak.spec.mem; rwa [add_zero] at this
    · split_ifs with h; subst h; exact (USpec.eU 4).mem; exact Submodule.zero_mem _
  · intro g hg; rw [hent g, show ηVertPSEnt R D C 3 g = 0 from ηVertPS_left R D C 3 g hg, zero_mul, if_neg (by rintro rfl; exact hg rfl), sub_zero]
  · intro g; rw [hent g, sub_mul, mul_assoc, hak.spec.right]; split_ifs <;> simp [(USpec.eU 4).left]
  · simp_rw [hent, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
    rw [show (∑ i : { g : PSIdx // g.vert = 3 }, (psPi3 R D C).φ () i * if i.1 = mkPS (.r1a k) .e rfl then eU R 4 else 0) =
          (psPi3 R D C).φ () ⟨mkPS (.r1a k) .e rfl, rfl⟩ * eU R 4 from by
        rw [Finset.sum_eq_single ⟨mkPS (.r1a k) .e rfl, rfl⟩ (fun i _ hi ↦ by
              rw [if_neg (fun h ↦ hi (Subtype.ext h)), mul_zero]) (by simp), if_pos rfl]]
    rw [show ∑ i : { g : PSIdx // g.vert = 3 }, (psPi3 R D C).φ () i * ηVertPSEnt R D C 3 i.1 =
        eU R 3 - (uAlg R).d (psHom3 R D C) from eq_sub_of_add_eq (by
          exact (congrArg (· + _) (Finset.sum_congr rfl fun x _ ↦ by
            change (psPi3 R D C).φ () x * (if h : x.1.vert = 3 then psSec3 R D C ⟨x.1, h⟩ else 0) = _
            rw [dif_pos x.2])).trans (psSec3_spec R D C).2.2.2.2.2.2.2),
      show (psPi3 R D C).φ () ⟨mkPS (.r1a k) .e rfl, rfl⟩ = p1U R (aa R k) from rfl,
      sub_mul, hak.spec.left, hak.spec.right, ud_neg, ud_mul_rcl (psSec3_spec R D C).2.2.2.2.1 hak.closed]; abel

theorem psArrDiff_b_exists (k : Fin 3)
    (hb : (σ.comp (p1LocUHom R true)).toAlgebraHom (ab R k) = predB R D k)
    (hd : (module (psData R D)).d (psArrDiff R D C σ 4 3 (ab R k)) = 0) :
    ∃ u ∈ (module (psData R D)).grading (-1),
      (∀ g : PSIdx, g.vert ≠ 3 → ent (psData R D) u g = 0) ∧
      (∀ g : PSIdx, ent (psData R D) u g * eU R 4 = ent (psData R D) u g) ∧
      (module (psData R D)).d u = psArrDiff R D C σ 4 3 (ab R k) := by
  have hbk := UClosed0.ofC0 (c0_ab (withPin := true) R k)
  have hent : ∀ g : PSIdx, ent (psData R D) (psArrDiff R D C σ 4 3 (ab R k)) g =
      ηVertPSEnt R D C 3 g * p1U R (ab R k) - (if g = mkPS (.r1b k) .e rfl then eU R 4 else 0) := fun g ↦ by
    rw [psArrDiff_ent, Finset.sum_eq_single (mkPS .e .e rfl) (fun i _ hi ↦ by simp [ηVertPSEnt, hi]) (by simp),
      hb, predB, val_pSingle]
    congr 1; rcases g with ⟨⟨b, a⟩, hab⟩
    by_cases hbb : b = .r1b k
    · subst hbb; cases a <;> try (simp [PredIdx.base, SuccIdx.vert] at hab; done)
      simp [ηVertPSEnt, mkPS, PredIdx.base, SuccIdx.base, eV_idem, succVal_eV, (USpec.eU 4).left]
    · simp [hbb, mkPS, succVal_zero]
  refine psExistsLift3 R D C (m := -1) ?_ ?_ ?_ hd (-(psHom3 R D C * p1U R (ab R k)))
    (neg_mem (by have := SetLike.mul_mem_graded (psSec3_spec R D C).2.2.2.2.1 hbk.spec.mem; rwa [add_zero] at this))
    (by rw [mul_neg, ← mul_assoc, (psSec3_spec R D C).2.2.2.2.2.1])
    (by rw [neg_mul, mul_assoc, hbk.spec.right]) ?_
  · intro g; rw [show (-1 : ℤ) + 1 = 0 by decide]; change ent _ _ g ∈ (uAlg R).grading (0 - (psData R D).deg g)
    rw [hent g]; refine sub_mem ?_ ?_
    · have := SetLike.mul_mem_graded (ηVertPS_mem R D C 3 g) hbk.spec.mem; rwa [add_zero] at this
    · split_ifs with h; subst h; exact (USpec.eU 4).mem; exact Submodule.zero_mem _
  · intro g hg; rw [hent g, show ηVertPSEnt R D C 3 g = 0 from ηVertPS_left R D C 3 g hg, zero_mul, if_neg (by rintro rfl; exact hg rfl), sub_zero]
  · intro g; rw [hent g, sub_mul, mul_assoc, hbk.spec.right]; split_ifs <;> simp [(USpec.eU 4).left]
  · simp_rw [hent, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
    rw [show (∑ i : { g : PSIdx // g.vert = 3 }, (psPi3 R D C).φ () i * if i.1 = mkPS (.r1b k) .e rfl then eU R 4 else 0) =
          (psPi3 R D C).φ () ⟨mkPS (.r1b k) .e rfl, rfl⟩ * eU R 4 from by
        rw [Finset.sum_eq_single ⟨mkPS (.r1b k) .e rfl, rfl⟩ (fun i _ hi ↦ by
              rw [if_neg (fun h ↦ hi (Subtype.ext h)), mul_zero]) (by simp), if_pos rfl]]
    rw [show ∑ i : { g : PSIdx // g.vert = 3 }, (psPi3 R D C).φ () i * ηVertPSEnt R D C 3 i.1 =
        eU R 3 - (uAlg R).d (psHom3 R D C) from eq_sub_of_add_eq (by
          exact (congrArg (· + _) (Finset.sum_congr rfl fun x _ ↦ by
            change (psPi3 R D C).φ () x * (if h : x.1.vert = 3 then psSec3 R D C ⟨x.1, h⟩ else 0) = _
            rw [dif_pos x.2])).trans (psSec3_spec R D C).2.2.2.2.2.2.2),
      show (psPi3 R D C).φ () ⟨mkPS (.r1b k) .e rfl, rfl⟩ = p1U R (ab R k) from rfl,
      sub_mul, hbk.spec.left, hbk.spec.right, ud_neg, ud_mul_rcl (psSec3_spec R D C).2.2.2.2.1 hbk.closed]; abel

theorem psArrDiff_c_exists (k : Fin 4)
    (hc : (σ.comp (p1LocUHom R true)).toAlgebraHom (ac R k) = predC R D k)
    (hd : (module (psData R D)).d (psArrDiff R D C σ 4 3 (ac R k)) = 0) :
    ∃ u ∈ (module (psData R D)).grading (-1),
      (∀ g : PSIdx, g.vert ≠ 3 → ent (psData R D) u g = 0) ∧
      (∀ g : PSIdx, ent (psData R D) u g * eU R 4 = ent (psData R D) u g) ∧
      (module (psData R D)).d u = psArrDiff R D C σ 4 3 (ac R k) := by
  have hck := UClosed0.ofC0 (c0_ac (withPin := true) R k)
  have hent : ∀ g : PSIdx, ent (psData R D) (psArrDiff R D C σ 4 3 (ac R k)) g =
      ηVertPSEnt R D C 3 g * p1U R (ac R k) - (if g = mkPS (.r1c k) .e rfl then eU R 4 else 0) := fun g ↦ by
    rw [psArrDiff_ent, Finset.sum_eq_single (mkPS .e .e rfl) (fun i _ hi ↦ by simp [ηVertPSEnt, hi]) (by simp),
      hc, predC, val_pSingle]
    congr 1; rcases g with ⟨⟨b, a⟩, hab⟩
    by_cases hcc : b = .r1c k
    · subst hcc; cases a <;> try (simp [PredIdx.base, SuccIdx.vert] at hab; done)
      simp [ηVertPSEnt, mkPS, PredIdx.base, SuccIdx.base, eV_idem, succVal_eV, (USpec.eU 4).left]
    · simp [hcc, mkPS, succVal_zero]
  refine psExistsLift3 R D C (m := -1) ?_ ?_ ?_ hd (-(psHom3 R D C * p1U R (ac R k)))
    (neg_mem (by have := SetLike.mul_mem_graded (psSec3_spec R D C).2.2.2.2.1 hck.spec.mem; rwa [add_zero] at this))
    (by rw [mul_neg, ← mul_assoc, (psSec3_spec R D C).2.2.2.2.2.1])
    (by rw [neg_mul, mul_assoc, hck.spec.right]) ?_
  · intro g; rw [show (-1 : ℤ) + 1 = 0 by decide]; change ent _ _ g ∈ (uAlg R).grading (0 - (psData R D).deg g)
    rw [hent g]; refine sub_mem ?_ ?_
    · have := SetLike.mul_mem_graded (ηVertPS_mem R D C 3 g) hck.spec.mem; rwa [add_zero] at this
    · split_ifs with h; subst h; exact (USpec.eU 4).mem; exact Submodule.zero_mem _
  · intro g hg; rw [hent g, show ηVertPSEnt R D C 3 g = 0 from ηVertPS_left R D C 3 g hg, zero_mul, if_neg (by rintro rfl; exact hg rfl), sub_zero]
  · intro g; rw [hent g, sub_mul, mul_assoc, hck.spec.right]; split_ifs <;> simp [(USpec.eU 4).left]
  · simp_rw [hent, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
    rw [show (∑ i : { g : PSIdx // g.vert = 3 }, (psPi3 R D C).φ () i * if i.1 = mkPS (.r1c k) .e rfl then eU R 4 else 0) =
          (psPi3 R D C).φ () ⟨mkPS (.r1c k) .e rfl, rfl⟩ * eU R 4 from by
        rw [Finset.sum_eq_single ⟨mkPS (.r1c k) .e rfl, rfl⟩ (fun i _ hi ↦ by
              rw [if_neg (fun h ↦ hi (Subtype.ext h)), mul_zero]) (by simp), if_pos rfl]]
    rw [show ∑ i : { g : PSIdx // g.vert = 3 }, (psPi3 R D C).φ () i * ηVertPSEnt R D C 3 i.1 =
        eU R 3 - (uAlg R).d (psHom3 R D C) from eq_sub_of_add_eq (by
          exact (congrArg (· + _) (Finset.sum_congr rfl fun x _ ↦ by
            change (psPi3 R D C).φ () x * (if h : x.1.vert = 3 then psSec3 R D C ⟨x.1, h⟩ else 0) = _
            rw [dif_pos x.2])).trans (psSec3_spec R D C).2.2.2.2.2.2.2),
      show (psPi3 R D C).φ () ⟨mkPS (.r1c k) .e rfl, rfl⟩ = p1U R (ac R k) from rfl,
      sub_mul, hck.spec.left, hck.spec.right, ud_neg, ud_mul_rcl (psSec3_spec R D C).2.2.2.2.1 hck.closed]; abel

end ArrowCompat

end IntegralARC.ProjectiveLine
