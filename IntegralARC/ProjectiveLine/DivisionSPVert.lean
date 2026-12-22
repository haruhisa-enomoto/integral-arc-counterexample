/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.DivisionCore
public import IntegralARC.ProjectiveLine.PredTests

/-! # Vertex maps, acyclic cones, and basic arrow compatibility for `Succ ∘ Pred`

Over an arbitrary commutative ring `R : Type`, parameterized by `(D : PredData R)`,
`(H : PredHData R D)`, and any DG algebra map
`σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))` satisfying `P1PredDiagVertexMap`
and `PredBasicAgree` on `σ.comp (p1LocUHom R true)`:

1. **General `Succ ∘ Pred` setup and cone-section helpers** (`SPIdx`, `spData`, `spRho`,
   `spRho_idem`, `spVertSub`, `idemVData`, `exists_section_of_acyclic_cone`,
   `exists_d_eq_of_acyclic_cone`): turns any augmentation `π : T ⟶ idemVData R v` with acyclic
   cone into a closed degree-`0` section `η` with `π(η) = eV R v - d s`, acyclic cone `cone η`,
   and a homotopy-lifting lemma `exists_d_eq_of_acyclic_cone`.
2. **Vertex `3` (`R₁`) augmentation** (`spPi3`, `spPi3_acyclic`): `cone (spPi3)` matches
   `p1TestTri2_0` directly (12 generators).
3. **Vertex `2` (`R₀`) augmentation** (`spPi2`, `spPi2_acyclic`): maps `shift (cone spPi2) 1`
   into `p1TestTri2_1` via `spPhi2` whose 28-generator cone splits into two 2-generator identity
   pairs (`0 ↔ 0'`, `16 ↔ qr`) and two 12-generator shifted/sign-changed copies of `p1TestTri2_0`.
4. **All 8 vertex cocycles and acyclic cones** (`ηVertSP`, `ηVertSP_mem`, `ηVertSP_left`,
   `ηVertSP_right`, `ηVertSP_d`, `spVertexMapData`, `spVertexCone`, `spVertexCone_acyclic`,
   `spVertexCone_acyclic_of_eq`): explicit signs `v = 0 ↦ -e_0`, `1, 4, 5, 6 ↦ +e_v`,
   `7 ↦ (-e_7, xQ, yQ)`, and `v = 2, 3` from `spPi2`/`spPi3`.
5. **Basic arrow compatibility** locking in all 8 vertex normalizations:
   - strict zero-homotopy on `t, g, η, xQ, yQ, q0, q1, v, z, M, N`, and the composites
     `pa0, pa1, pb0, pb1`;
   - explicit homotopies `ηArrSP_xP`, `ηArrSP_yP`;
   - existence of homotopies on `a, b, c, xR, yR` via `spExistsLift3` / `spExistsLift2`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open MulOpposite TauCeti TauCeti.PathAlgebra
open DifferentialGraded DifferentialGradedAlgebra
open IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA IntegralARC.Kernel IntegralARC.Kernel.TwistCol IntegralARC.PuncturedSquare
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

/-! ## Section 1: Generic `TwistCol` acyclicity and section helpers -/

section GenericHelpers

variable {R : Type} [CommRing R]

private lemma isAcyclic_of_reindex_sp {ι ι' : Type} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {T : Data (vAlg R) ι}
    (e : ι' ≃ ι) (h : IsAcyclic (reindex T e)) : IsAcyclic T :=
  isAcyclic_of_congr (fun i ↦ by simp [reindex]) (fun i ↦ by simp [reindex])
    (fun j i ↦ by simp [reindex]) (isAcyclic_reindex e.symm h)

/-- Explicit `TwistCol.Data` for a `P1Test R true` without colliding with `Fin 8`'s preorder quiver. -/
abbrev p1T (R : Type) [CommRing R] (t : P1Test R true) : Data (p1Alg R true) (Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver true) (p1QD R true) t)) :=
  @DrinfeldTest.toTwistCol R _ 8 (p1DiagQuiver true) (p1QD R true) t

private lemma isAcyclic_p1VTest (k : Fin 10 ⊕ Fin 2) :
    IsAcyclic (push (p1LocVHom R true) (p1T R (p1TestsV R true k))) :=
  @isAcyclic_of_drinTest R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2)
    (p1TestsV R true) k

/-- One-step 2-block upper-triangular split on `α ⊕ β` (`δ (.inr _) (.inl _) = 0`). -/
private lemma isAcyclic_of_sum_split {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (T : Data (vAlg R) (α ⊕ β))
    (hzero : ∀ b a, T.δ (.inr b) (.inl a) = 0)
    (hL : IsAcyclic (Data.mk (A := vAlg R) (fun a ↦ T.deg (.inl a)) (fun a ↦ T.f (.inl a))
      (fun a ↦ T.f_mem _) (fun a ↦ T.f_idem _) (fun a ↦ T.f_d _)
      (fun a' a ↦ T.δ (.inl a') (.inl a)) (fun _ _ ↦ T.δ_mem _ _)
      (fun _ _ ↦ T.δ_left _ _) (fun _ _ ↦ T.δ_right _ _)
      (fun a' a ↦ by
        have h := T.mc (.inl a') (.inl a)
        rw [Fintype.sum_sum_type,
          show (∑ b : β, T.δ (.inl a') (.inr b) * T.δ (.inr b) (.inl a)) = 0 from
            Finset.sum_eq_zero fun b _ ↦ by rw [hzero b a, mul_zero], add_zero] at h
        exact h)))
    (hR : IsAcyclic (Data.mk (A := vAlg R) (fun b ↦ T.deg (.inr b)) (fun b ↦ T.f (.inr b))
      (fun b ↦ T.f_mem _) (fun b ↦ T.f_idem _) (fun b ↦ T.f_d _)
      (fun b' b ↦ T.δ (.inr b') (.inr b)) (fun _ _ ↦ T.δ_mem _ _)
      (fun _ _ ↦ T.δ_left _ _) (fun _ _ ↦ T.δ_right _ _)
      (fun b' b ↦ by
        have h := T.mc (.inr b') (.inr b)
        rw [Fintype.sum_sum_type,
          show (∑ a : α, T.δ (.inr b') (.inl a) * T.δ (.inl a) (.inr b)) = 0 from
            Finset.sum_eq_zero fun a _ ↦ by rw [hzero b' a, zero_mul], zero_add] at h
        exact h))) :
    IsAcyclic T := by
  have hp : ∀ j i : α ⊕ β, i.isLeft → ¬ j.isLeft → T.δ j i = 0 := by
    rintro (_ | b) (a | _) hi hj
    · exact absurd rfl hj
    · exact absurd hi (by simp)
    · exact hzero b a
    · exact absurd hi (by simp)
  let eL : α ≃ { x : α ⊕ β // x.isLeft } :=
    { toFun := fun a ↦ ⟨.inl a, rfl⟩
      invFun := fun p ↦ match p with | ⟨.inl x, _⟩ => x | ⟨.inr _, hx⟩ => absurd hx (by simp)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by cases x; rfl; simp at hx }
  let eR : β ≃ { x : α ⊕ β // ¬ x.isLeft } :=
    { toFun := fun b ↦ ⟨.inr b, by simp⟩
      invFun := fun p ↦ match p with | ⟨.inr x, _⟩ => x | ⟨.inl _, hx⟩ => absurd rfl hx
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by cases x; simp at hx; rfl }
  refine isAcyclic_of_split T (fun x ↦ x.isLeft) hp
    (isAcyclic_of_reindex_sp eL (isAcyclic_of_congr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) hL))
    (isAcyclic_of_reindex_sp eR (isAcyclic_of_congr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) hR))

/-- A 1-to-1 identity pair `(a, b)` with `deg a = deg b + 1`, `f a = f b = e`, `δ a b = s • e` is acyclic. -/
private lemma isAcyclic_pair1 (T : Data (vAlg R) (Unit ⊕ Unit)) (s : ℤˣ)
    (hdeg : T.deg (.inl ()) = T.deg (.inr ()) + 1)
    (hf : T.f (.inl ()) = T.f (.inr ()))
    (hz : T.δ (.inr ()) (.inl ()) = 0)
    (hd : T.δ (.inl ()) (.inr ()) = (s : ℤ) • T.f (.inl ())) :
    IsAcyclic T :=
  isAcyclic_pairMatch T (fun _ ↦ s) (fun _ ↦ hdeg) (fun _ ↦ hf) (fun _ _ ↦ hz)
    (fun _ _ ↦ by simpa using hd)

/-- The 1-generator twisted complex `eV R v · (vAlg R)` in degree `0`. -/
def idemVData (R : Type) [CommRing R] (v : Fin 8) : Data (vAlg R) Unit :=
  idemLeftData (eV R v)
    ((p1LocVHom R true).map_grading 0 _ (eP1_mem R v))
    (by rw [show eV R v = (p1LocVHom R true).toAlgebraHom (eP1 R v) from rfl, ← map_mul, eP1_idem])
    (((p1LocVHom R true).map_d _).symm.trans
      (by rw [show (p1Alg R true).d _ = dP1 R _ from rfl, eP1_d, map_zero]))

private lemma eV_mem_sp (v : Fin 8) : eV R v ∈ (vAlg R).grading 0 := (idemVData R v).f_mem ()
private lemma eV_idem_sp (v : Fin 8) : eV R v * eV R v = eV R v := (idemVData R v).f_idem ()
private lemma eV_d_sp (v : Fin 8) : (vAlg R).d (eV R v) = 0 := (idemVData R v).f_d ()

/-- Build a degree-`0` `MapData (idemVData R v) T` from a closed entry family `η`. -/
def mkSecMap {ι : Type} [Fintype ι] [DecidableEq ι] {T : Data (vAlg R) ι} {v : Fin 8}
    (η : ι → (vAlg R).A)
    (hmem : ∀ g, η g ∈ (vAlg R).grading (0 - T.deg g))
    (hL : ∀ g, T.f g * η g = η g)
    (hR : ∀ g, η g * eV R v = η g)
    (hd : ∀ g, ∑ i, T.δ g i * η i + sgn T g • (vAlg R).d (η g) = 0) :
    MapData (idemVData R v) T where
  φ g _ := η g
  mem g _ := hmem g
  left g _ := hL g
  right g _ := hR g
  chain g _ := by
    conv_rhs => rw [Fintype.sum_unique]
    change ∑ i, T.δ g i * η i + sgn T g • (vAlg R).d (η g) = η g * 0
    rw [mul_zero]; exact hd g

/-- Given `π : T ⟶ idemVData R v` with acyclic cone, lift a cocycle `z` in `T^{m+1}` (right-cut by
`eV R r`) whose image under `π` equals `d w` to a primitive `u` in `T^m` (right-cut by `eV R r`). -/
theorem exists_d_eq_of_acyclic_cone {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Data (vAlg R) ι} {v : Fin 8} (π : MapData T (idemVData R v))
    (hπ : IsAcyclic (cone π)) {r : Fin 8} {m : ℤ}
    (z : ι → (vAlg R).A) (hz_mem : ∀ g, z g ∈ (vAlg R).grading (m + 1 - T.deg g))
    (hz_L : ∀ g, T.f g * z g = z g) (hz_R : ∀ g, z g * eV R r = z g)
    (hz_d : ∀ g, ∑ i, T.δ g i * z i + sgn T g • (vAlg R).d (z g) = 0)
    (w : (vAlg R).A) (hw_mem : w ∈ (vAlg R).grading m)
    (hw_L : eV R v * w = w) (hw_R : w * eV R r = w)
    (hπz : ∑ i, π.φ () i * z i = (vAlg R).d w) :
    ∃ u : ι → (vAlg R).A,
      (∀ g, u g ∈ (vAlg R).grading (m - T.deg g)) ∧
      (∀ g, T.f g * u g = u g) ∧
      (∀ g, u g * eV R r = u g) ∧
      (∀ g, ∑ i, T.δ g i * u i + sgn T g • (vAlg R).d (u g) = z g) := by
  let x : (module (cone π)).M :=
    (⟨fun s ↦ match s with | .inl () => -w | .inr g => z g,
      fun s ↦ match s with
        | .inl () => by change eV R v * -w = -w; rw [mul_neg, hw_L]
        | .inr g => hz_L g⟩ : sub (cone π))
  have hx_mem : x ∈ (module (cone π)).grading (m - 1 + 1) := by
    rintro (_ | g)
    · change -w ∈ (vAlg R).grading (m - 1 + 1 - 0)
      rw [sub_add_cancel, sub_zero]; exact neg_mem hw_mem
    · change z g ∈ (vAlg R).grading (m - 1 + 1 - (T.deg g - 1))
      rw [show m - 1 + 1 - (T.deg g - 1) = m + 1 - T.deg g by ring]; exact hz_mem g
  have hx_d : (module (cone π)).d x = 0 := ent_ext (cone π) (funext fun
    | .inl () => by
      rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique]
      change (0 : (vAlg R).A) * -w + ∑ i, π.φ () i * z i + ((0 : ℤ).negOnePow : ℤ) • (vAlg R).d (-w) = 0
      rw [zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul, map_neg, hπz, add_neg_cancel]
    | .inr g => by
      rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique]
      change (0 : (vAlg R).A) * -w + ∑ i, (-T.δ g i) * z i +
        ((T.deg g - 1).negOnePow : ℤ) • (vAlg R).d (z g) = 0
      have hs : ((T.deg g - 1).negOnePow : ℤ) = -sgn T g := by
        rw [sgn, show T.deg g - 1 = T.deg g + (-1) by ring, Int.negOnePow_add, Int.negOnePow_neg,
          Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]
      rw [zero_mul, zero_add, hs, neg_zsmul]
      simp_rw [neg_mul, Finset.sum_neg_distrib, ← neg_add, hz_d g, neg_zero])
  have hx_R : ∀ s, ent (cone π) x s * eV R r = ent (cone π) x s
    | .inl () => by change (-w) * eV R r = -w; rw [neg_mul, hw_R]
    | .inr g => hz_R g
  obtain ⟨y, hy_mem, hy_d, hy_R⟩ := exists_d_eq_right hπ (eV_mem_sp r) (eV_idem_sp r) (eV_d_sp r)
    hx_mem hx_d hx_R
  refine ⟨fun g ↦ -ent (cone π) y (.inr g),
    fun g ↦ neg_mem (by
      have h := hy_mem (.inr g)
      change ent (cone π) y (.inr g) ∈ (vAlg R).grading (m - 1 - (T.deg g - 1)) at h
      rwa [show m - 1 - (T.deg g - 1) = m - T.deg g by ring] at h),
    fun g ↦ by rw [mul_neg]; exact congrArg (-·) (f_ent (cone π) y (.inr g)),
    fun g ↦ by rw [neg_mul]; exact congrArg (-·) (hy_R (.inr g)),
    fun g ↦ ?_⟩
  have hg := congrArg (fun a ↦ ent (cone π) a (.inr g)) hy_d
  rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique] at hg
  change (0 : (vAlg R).A) * _ + ∑ i, (-T.δ g i) * ent (cone π) y (.inr i) +
    ((T.deg g - 1).negOnePow : ℤ) • (vAlg R).d (ent (cone π) y (.inr g)) = z g at hg
  have hs : ((T.deg g - 1).negOnePow : ℤ) = -sgn T g := by
    rw [sgn, show T.deg g - 1 = T.deg g + (-1) by ring, Int.negOnePow_add, Int.negOnePow_neg,
      Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]
  rw [zero_mul, zero_add, hs, neg_zsmul] at hg
  simp_rw [mul_neg, map_neg, smul_neg]
  simpa only [neg_mul] using hg

/-- Given `π : T ⟶ idemVData R v` with acyclic cone, construct a closed degree-`0` section `η`
with `∑ g, π.φ () g * η g + d s = eV R v` whose own mapping cone is acyclic. -/
theorem exists_section_of_acyclic_cone {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Data (vAlg R) ι} {v : Fin 8} (π : MapData T (idemVData R v))
    (hπ : IsAcyclic (cone π)) :
    ∃ (η : ι → (vAlg R).A) (s : (vAlg R).A)
      (hmem : ∀ g, η g ∈ (vAlg R).grading (0 - T.deg g))
      (hL : ∀ g, T.f g * η g = η g)
      (hR : ∀ g, η g * eV R v = η g)
      (hd : ∀ g, ∑ i, T.δ g i * η i + sgn T g • (vAlg R).d (η g) = 0),
      s ∈ (vAlg R).grading (-1) ∧ eV R v * s = s ∧ s * eV R v = s ∧
      (∑ g, π.φ () g * η g + (vAlg R).d s = eV R v) ∧
      IsAcyclic (cone (mkSecMap η hmem hL hR hd)) := by
  let x0 : (module (cone π)).M := gen (cone π) (.inl ())
  have hx0_mem : x0 ∈ (module (cone π)).grading (-1 + 1) := by
    rw [neg_add_cancel]
    exact (TwistCol.basis (cone π)).gen_mem (.inl ())
  have hx0_l : ent (cone π) x0 (.inl ()) = eV R v := by simp [x0, ent_gen, cone, idemVData, idemLeftData]
  have hx0_r : ∀ g, ent (cone π) x0 (.inr g) = 0 := fun g ↦ by simp [x0, ent_gen]
  have hx0_d : (module (cone π)).d x0 = 0 := ent_ext (cone π) (funext fun
    | .inl () => by
      rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique]
      change (0 : (vAlg R).A) * ent (cone π) x0 (.inl ()) + ∑ i, π.φ () i * ent (cone π) x0 (.inr i) +
        ((0 : ℤ).negOnePow : ℤ) • (vAlg R).d (ent (cone π) x0 (.inl ())) = 0
      simp only [hx0_l, hx0_r, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, eV_d_sp, smul_zero]
    | .inr g => by
      rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique]
      change (0 : (vAlg R).A) * ent (cone π) x0 (.inl ()) + ∑ i, (-T.δ g i) * ent (cone π) x0 (.inr i) +
        sgn (cone π) (.inr g) • (vAlg R).d (ent (cone π) x0 (.inr g)) = 0
      simp only [hx0_l, hx0_r, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, map_zero, smul_zero])
  have hx0_R : ∀ t, ent (cone π) x0 t * eV R v = ent (cone π) x0 t
    | .inl () => by rw [hx0_l]; exact eV_idem_sp v
    | .inr g => by rw [hx0_r g, zero_mul]
  obtain ⟨y0, hy0_mem, hy0_d, hy0_R⟩ := exists_d_eq_right hπ (eV_mem_sp v) (eV_idem_sp v) (eV_d_sp v)
    hx0_mem hx0_d hx0_R
  let s : (vAlg R).A := ent (cone π) y0 (.inl ())
  let η : ι → (vAlg R).A := fun g ↦ ent (cone π) y0 (.inr g)
  have hs_mem : s ∈ (vAlg R).grading (-1) := by
    have h := hy0_mem (.inl ())
    change s ∈ (vAlg R).grading (-1 - 0) at h; rwa [sub_zero] at h
  have hs_L : eV R v * s = s := f_ent (cone π) y0 (.inl ())
  have hs_R : s * eV R v = s := hy0_R (.inl ())
  have hη_mem : ∀ g, η g ∈ (vAlg R).grading (0 - T.deg g) := fun g ↦ by
    have h := hy0_mem (.inr g)
    change η g ∈ (vAlg R).grading (-1 - (T.deg g - 1)) at h
    rwa [show (-1 : ℤ) - (T.deg g - 1) = 0 - T.deg g by ring] at h
  have hη_L : ∀ g, T.f g * η g = η g := fun g ↦ f_ent (cone π) y0 (.inr g)
  have hη_R : ∀ g, η g * eV R v = η g := fun g ↦ hy0_R (.inr g)
  have hsec : ∑ g, π.φ () g * η g + (vAlg R).d s = eV R v := by
    have h := congrArg (fun a ↦ ent (cone π) a (.inl ())) hy0_d
    rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique, hx0_l] at h
    change (0 : (vAlg R).A) * s + ∑ g, π.φ () g * η g + ((0 : ℤ).negOnePow : ℤ) • (vAlg R).d s = eV R v at h
    rwa [zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
  have hη_d : ∀ g, ∑ i, T.δ g i * η i + sgn T g • (vAlg R).d (η g) = 0 := fun g ↦ by
    have h := congrArg (fun a ↦ ent (cone π) a (.inr g)) hy0_d
    rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique, hx0_r g] at h
    change (0 : (vAlg R).A) * s + ∑ i, (-T.δ g i) * η i +
      ((T.deg g - 1).negOnePow : ℤ) • (vAlg R).d (η g) = 0 at h
    have hs : ((T.deg g - 1).negOnePow : ℤ) = -sgn T g := by
      rw [sgn, show T.deg g - 1 = T.deg g + (-1) by ring, Int.negOnePow_add, Int.negOnePow_neg,
        Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]
    rw [zero_mul, zero_add, hs, neg_zsmul] at h
    simp_rw [neg_mul, Finset.sum_neg_distrib, ← neg_add, neg_eq_zero] at h
    exact h
  refine ⟨η, s, hη_mem, hη_L, hη_R, hη_d, hs_mem, hs_L, hs_R, hsec, ?_⟩
  let F := mkSecMap η hη_mem hη_L hη_R hη_d
  refine acyclic_of_exists_d_eq fun m x hx hdx ↦ ?_
  let c : (vAlg R).A := ent (cone F) x (.inr ())
  have hc_mem : c ∈ (vAlg R).grading (m + 2) := by
    have h := hx (.inr ())
    change c ∈ (vAlg R).grading (m + 1 - (0 - 1)) at h
    rwa [show m + 1 - (0 - 1) = m + 2 by ring] at h
  have hc_L : eV R v * c = c := f_ent (cone F) x (.inr ())
  have hc_d : (vAlg R).d c = 0 := by
    have h := congrArg (fun a ↦ ent (cone F) a (.inr ())) hdx
    rw [ent_d] at h
    rw [show (∑ i : ι ⊕ Unit, (cone F).δ (.inr ()) i * ent (cone F) x i) =
        (∑ i : ι, (cone F).δ (.inr ()) (.inl i) * ent (cone F) x (.inl i)) +
        (cone F).δ (.inr ()) (.inr ()) * c from
      (Fintype.sum_sum_type _).trans (congrArg (_ + ·) (Fintype.sum_unique _))] at h
    change (∑ _ : ι, (0 : (vAlg R).A) * _) + (-(0 : (vAlg R).A)) * c +
      (((0 : ℤ) - 1).negOnePow : ℤ) • (vAlg R).d c = 0 at h
    simp only [zero_mul, Finset.sum_const_zero, neg_zero, zero_add, zero_sub, Int.negOnePow_neg,
      Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul, neg_eq_zero] at h
    exact h
  have hdx_g : ∀ g, ∑ i, T.δ g i * ent (cone F) x (.inl i) +
      sgn T g • (vAlg R).d (ent (cone F) x (.inl g)) = -(η g * c) := fun g ↦ by
    have h := congrArg (fun a ↦ ent (cone F) a (.inl g)) hdx
    rw [ent_d] at h
    rw [show (∑ i : ι ⊕ Unit, (cone F).δ (.inl g) i * ent (cone F) x i) =
        (∑ i : ι, T.δ g i * ent (cone F) x (.inl i)) + η g * c from
      (Fintype.sum_sum_type _).trans (congrArg (_ + ·) (Fintype.sum_unique _))] at h
    change (∑ i, T.δ g i * ent (cone F) x (.inl i)) + η g * c +
      sgn T g • (vAlg R).d (ent (cone F) x (.inl g)) = 0 at h
    exact eq_neg_of_add_eq_zero_left (by rw [← h]; abel)
  let xT : (module T).M := (⟨fun g ↦ ent (cone F) x (.inl g), fun g ↦ f_ent (cone F) x (.inl g)⟩ : sub T)
  let px : (vAlg R).A := ∑ g, π.φ () g * ent (cone F) x (.inl g)
  have hpx_mem : px ∈ (vAlg R).grading (m + 1) := Submodule.sum_mem _ fun g _ ↦ by
    have hm := SetLike.mul_mem_graded (π.mem () g) (hx (.inl g))
    change π.φ () g * ent (cone F) x (.inl g) ∈ (vAlg R).grading (T.deg g - 0 + (m + 1 - T.deg g)) at hm
    rwa [show T.deg g - 0 + (m + 1 - T.deg g) = m + 1 by ring] at hm
  have hpx_L : eV R v * px = px := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ by rw [← mul_assoc]; exact congrArg (· * _) (π.left () g)
  have hpx_d : (vAlg R).d px = -(∑ g, π.φ () g * η g) * c := by
    have hmap := LinearMap.congr_fun (map π).map_d xT
    have h0 := congrArg (fun a ↦ ent (idemVData R v) a ()) hmap
    change ∑ g, π.φ () g * ent T ((module T).d xT) g =
      ent (idemVData R v) ((module (idemVData R v)).d (mapLin π xT)) () at h0
    rw [ent_d] at h0
    conv at h0 => rhs; rw [Fintype.sum_unique]
    change ∑ g, π.φ () g * ent T ((module T).d xT) g =
      (0 : (vAlg R).A) * px + ((0 : ℤ).negOnePow : ℤ) • (vAlg R).d px at h0
    rw [zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul] at h0
    rw [← h0, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [show ent T ((module T).d xT) g = -(η g * c) from by rw [ent_d]; exact hdx_g g, mul_neg, mul_assoc]
  let u : (vAlg R).A := s * c - px
  have hu_mem : u ∈ (vAlg R).grading (m + 1) := sub_mem
    (by have hm := SetLike.mul_mem_graded hs_mem hc_mem; rwa [show (-1 : ℤ) + (m + 2) = m + 1 by ring] at hm)
    hpx_mem
  have hu_d : (vAlg R).d u = c := by
    rw [map_sub, (vAlg R).leibniz (-1) (m + 2) s c hs_mem hc_mem, hc_d, mul_zero, smul_zero, add_zero,
      hpx_d, neg_mul, sub_neg_eq_add, add_comm, ← add_mul, hsec, hc_L]
  let w : (vAlg R).A := s * u
  have hw_mem : w ∈ (vAlg R).grading m := by
    have hm := SetLike.mul_mem_graded hs_mem hu_mem; rwa [show (-1 : ℤ) + (m + 1) = m by ring] at hm
  have hw_d : (vAlg R).d w = -(px + (∑ g, π.φ () g * η g) * u) := by
    rw [(vAlg R).leibniz (-1) (m + 1) s u hs_mem hu_mem, hu_d, Int.negOnePow_neg, Int.negOnePow_one,
      Units.val_neg, Units.val_one, neg_one_zsmul,
      show ∑ g, π.φ () g * η g = eV R v - (vAlg R).d s from eq_sub_of_add_eq hsec,
      sub_mul, show eV R v * u = u from by rw [mul_sub, ← mul_assoc, hs_L, hpx_L]]
    dsimp only [u]; abel
  let z : ι → (vAlg R).A := fun g ↦ ent (cone F) x (.inl g) + η g * u
  have hz_mem : ∀ g, z g ∈ (vAlg R).grading (m + 1 - T.deg g) := fun g ↦ add_mem (hx (.inl g)) (by
    have hm := SetLike.mul_mem_graded (hη_mem g) hu_mem
    rwa [show 0 - T.deg g + (m + 1) = m + 1 - T.deg g by ring] at hm)
  have hz_L : ∀ g, T.f g * z g = z g := fun g ↦ by
    rw [mul_add, ← mul_assoc, hη_L g]; exact congrArg (· + _) (f_ent (cone F) x (.inl g))
  have hz_d : ∀ g, ∑ i, T.δ g i * z i + sgn T g • (vAlg R).d (z g) = 0 := fun g ↦ by
    simp_rw [z, mul_add, Finset.sum_add_distrib, map_add, smul_add,
      (vAlg R).leibniz (0 - T.deg g) (m + 1) (η g) u (hη_mem g) hu_mem, hu_d, smul_add]
    have hs1 : sgn T g • ((0 - T.deg g).negOnePow : ℤ) • (η g * c) = η g * c := by
      rw [smul_smul, sgn, ← Units.val_mul, ← Int.negOnePow_add,
        show T.deg g + (0 - T.deg g) = 0 by ring, Int.negOnePow_zero, Units.val_one, one_zsmul]
    have h1 : (∑ i, T.δ g i * ent (cone F) x (.inl i)) +
        sgn T g • (vAlg R).d (ent (cone F) x (.inl g)) = -(η g * c) := hdx_g g
    have h2 : (∑ i, T.δ g i * (η i * u)) + sgn T g • ((vAlg R).d (η g) * u) = 0 := by
      simp_rw [← mul_assoc, ← smul_mul_assoc, ← Finset.sum_mul, ← add_mul, hη_d g, zero_mul]
    rw [hs1]
    have hrearr : (∑ i, T.δ g i * ent (cone F) x (.inl i)) + (∑ i, T.δ g i * (η i * u)) +
        (sgn T g • (vAlg R).d (ent (cone F) x (.inl g)) +
          (sgn T g • ((vAlg R).d (η g) * u) + η g * c)) =
        ((∑ i, T.δ g i * ent (cone F) x (.inl i)) + sgn T g • (vAlg R).d (ent (cone F) x (.inl g))) +
        ((∑ i, T.δ g i * (η i * u)) + sgn T g • ((vAlg R).d (η g) * u)) + η g * c := by abel
    rw [hrearr, h1, h2, add_zero, neg_add_cancel]
  -- Solve `(w, z)` as a boundary in `cone π`
  let xz : (module (cone π)).M :=
    (⟨fun t ↦ match t with | .inl () => w | .inr g => z g,
      fun t ↦ match t with
        | .inl () => by change eV R v * (s * u) = s * u; rw [← mul_assoc, hs_L]
        | .inr g => hz_L g⟩ : sub (cone π))
  have hxz_mem : xz ∈ (module (cone π)).grading (m - 1 + 1) := by
    rintro (_ | g)
    · change w ∈ (vAlg R).grading (m - 1 + 1 - 0); rwa [sub_add_cancel, sub_zero]
    · change z g ∈ (vAlg R).grading (m - 1 + 1 - (T.deg g - 1))
      rw [show m - 1 + 1 - (T.deg g - 1) = m + 1 - T.deg g by ring]; exact hz_mem g
  have hxz_d : (module (cone π)).d xz = 0 := ent_ext (cone π) (funext fun
    | .inl () => by
      rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique]
      change (0 : (vAlg R).A) * w + ∑ g, π.φ () g * (ent (cone F) x (.inl g) + η g * u) +
        ((0 : ℤ).negOnePow : ℤ) • (vAlg R).d w = 0
      simp_rw [zero_mul, zero_add, mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
        Int.negOnePow_zero, Units.val_one, one_zsmul, hw_d]
      exact add_neg_cancel _
    | .inr g => by
      rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique]
      change (0 : (vAlg R).A) * w + ∑ i, (-T.δ g i) * z i +
        ((T.deg g - 1).negOnePow : ℤ) • (vAlg R).d (z g) = 0
      have hs : ((T.deg g - 1).negOnePow : ℤ) = -sgn T g := by
        rw [sgn, show T.deg g - 1 = T.deg g + (-1) by ring, Int.negOnePow_add, Int.negOnePow_neg,
          Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]
      rw [zero_mul, zero_add, hs, neg_zsmul]
      simp_rw [neg_mul, Finset.sum_neg_distrib, ← neg_add, hz_d g, neg_zero])
  obtain ⟨yz, hyz_mem, hyz_d⟩ := (acyclic_iff_exists_d_eq (module (cone π))).mp hπ (m - 1) xz hxz_mem hxz_d
  let y : (module (cone F)).M :=
    (⟨fun t ↦ match t with | .inl g => -ent (cone π) yz (.inr g) | .inr () => -u,
      fun t ↦ match t with
        | .inl g => by rw [mul_neg]; exact congrArg (-·) (f_ent (cone π) yz (.inr g))
        | .inr () => by
            change eV R v * -u = -u; rw [mul_neg, mul_sub, ← mul_assoc, hs_L, hpx_L]⟩ : sub (cone F))
  refine ⟨y, (fun s ↦ match s with
    | .inl g => neg_mem (by
      have h := hyz_mem (.inr g)
      change ent (cone π) yz (.inr g) ∈ (vAlg R).grading (m - 1 - (T.deg g - 1)) at h
      rwa [show m - 1 - (T.deg g - 1) = m - T.deg g by ring] at h)
    | .inr () => neg_mem (by
      change u ∈ (vAlg R).grading (m - (0 - 1))
      rwa [show m - (0 - 1) = m + 1 by ring])),
    ent_ext (cone F) (funext fun
    | .inl g => by
      rw [ent_d, show (∑ i : ι ⊕ Unit, (cone F).δ (.inl g) i * ent (cone F) y i) =
          (∑ i : ι, T.δ g i * -ent (cone π) yz (.inr i)) + η g * -u from
        (Fintype.sum_sum_type _).trans (congrArg (_ + ·) (Fintype.sum_unique _))]
      have hg := congrArg (fun a ↦ ent (cone π) a (.inr g)) hyz_d
      rw [ent_d, Fintype.sum_sum_type, Fintype.sum_unique] at hg
      change (0 : (vAlg R).A) * _ + ∑ i, (-T.δ g i) * ent (cone π) yz (.inr i) +
        ((T.deg g - 1).negOnePow : ℤ) • (vAlg R).d (ent (cone π) yz (.inr g)) =
        ent (cone F) x (.inl g) + η g * u at hg
      have hs : ((T.deg g - 1).negOnePow : ℤ) = -sgn T g := by
        rw [sgn, show T.deg g - 1 = T.deg g + (-1) by ring, Int.negOnePow_add, Int.negOnePow_neg,
          Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]
      rw [zero_mul, zero_add, hs, neg_zsmul] at hg
      change (∑ i, T.δ g i * -ent (cone π) yz (.inr i)) + η g * -u +
        sgn T g • (vAlg R).d (-ent (cone π) yz (.inr g)) = ent (cone F) x (.inl g)
      simp_rw [mul_neg, map_neg, smul_neg]
      have h1 : (∑ i, -(T.δ g i * ent (cone π) yz (.inr i))) +
          -(sgn T g • (vAlg R).d (ent (cone π) yz (.inr g))) =
          ent (cone F) x (.inl g) + η g * u := by simpa only [neg_mul] using hg
      rw [show (∑ i, -(T.δ g i * ent (cone π) yz (.inr i))) + -(η g * u) +
          -(sgn T g • (vAlg R).d (ent (cone π) yz (.inr g))) =
          ((∑ i, -(T.δ g i * ent (cone π) yz (.inr i))) +
          -(sgn T g • (vAlg R).d (ent (cone π) yz (.inr g)))) - η g * u by abel, h1, add_sub_cancel_right]
    | .inr () => by
      rw [ent_d, show (∑ i : ι ⊕ Unit, (cone F).δ (.inr ()) i * ent (cone F) y i) =
          (∑ _ : ι, (0 : (vAlg R).A) * _) + (-(0 : (vAlg R).A)) * -u from
        (Fintype.sum_sum_type _).trans (congrArg (_ + ·) (Fintype.sum_unique _))]
      change (∑ _ : ι, (0 : (vAlg R).A) * _) + (-(0 : (vAlg R).A)) * -u +
        (((0 : ℤ) - 1).negOnePow : ℤ) • (vAlg R).d (-u) = c
      simp only [zero_mul, Finset.sum_const_zero, neg_zero, zero_add, zero_sub, Int.negOnePow_neg,
        Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul, map_neg, neg_neg, hu_d])⟩

end GenericHelpers

/-! ## Section 2: `Succ ∘ Pred` composite shorthands -/

section SPSetup

variable (R : Type) [CommRing R]

/-- Compressed index type for `Succ ∘ Pred`. -/
abbrev SPIdx : Type := CompIdx fun (a : SuccIdx) (b : PredIdx) ↦ b.vert = a.base

/-- Target vertex `v : Fin 8` of an `SPIdx` element. -/
@[reducible] def SPIdx.vert (g : SPIdx) : Fin 8 := g.1.1.vert

/-- Base vertex in `vAlg R` of an `SPIdx` element. -/
@[reducible] def SPIdx.base (g : SPIdx) : Fin 8 := g.1.2.base

/-- Construct an `SPIdx` pair when `b.vert = a.base` holds definitionally. -/
abbrev mkSP (a : SuccIdx) (b : PredIdx) (h : b.vert = a.base := by rfl) : SPIdx :=
  ⟨(a, b), h⟩

/-- Diagonal-idempotent hypothesis for `σ : p1LocU R true → TwistEnd (p1PredData R D)`. -/
def spDiagHyp (D : PredData R) (σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))) : Prop :=
  ∀ k j i, TwistEnd.val (p1PredData R D)
    ((σ.comp (p1LocUHom R true)).toAlgebraHom (eP1 (withPin := true) R k)) j i =
    if j = i ∧ j.vert = k then (p1PredData R D).f j else 0

lemma spDiagHyp_of_predDiag {D : PredData R}
    {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    (hvm : P1PredDiagVertexMap R D (σ.comp (p1LocUHom R true))) :
    spDiagHyp R D σ := hvm

/-- Composite twisted complex `Succ ∘ Pred` over `vAlg R = p1LocV R true`. -/
abbrev spData (D : PredData R) (σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D)))
    (hv : spDiagHyp R D σ) : Data (vAlg R) SPIdx :=
  p1CompSPData R (p1PredData R D) σ PredIdx.vert hv

/-- Restricted left `p1Alg R true`-action on `spData`. -/
abbrev spRho (D : PredData R) (σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D)))
    (hv : spDiagHyp R D σ) : (p1Alg R true).Hom (TwistEnd.dga (spData R D σ hv)) :=
  (p1CompSPHom R (p1PredData R D) σ PredIdx.vert hv).comp (p1LocVHom R true)

lemma spRho_idem (D : PredData R) (σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D)))
    (hv : spDiagHyp R D σ) (m : Fin 8) (j i : SPIdx) :
    TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (eP1 (withPin := true) R m)) j i =
      if j = i ∧ j.vert = m then (spData R D σ hv).f j else 0 := by
  have hc := compTwistHom_comp (p1PredData R D) σ (p1SuccDataU R true) _ (p1CompSP_hdiag R (p1PredData R D) σ PredIdx.vert hv)
    (p1SuccHom R true) (p1LocVHom R true)
  exact (congrArg (fun f ↦ TwistEnd.val (spData R D σ hv) (f.toAlgebraHom (eP1 (withPin := true) R m)) j i) hc).trans
    (compTwistHom_idem (p1PredData R D) σ (p1SuccDataU R true) _ _
      ((p1SuccHom R true).comp (p1LocVHom R true)) SuccIdx.vert (fun t ↦ eP1 (withPin := true) R t)
      (p1SuccHom_idem_val R) m j i)

/-- Vertex-`v` summand of `spData`. -/
abbrev spVertSub (D : PredData R) (σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D)))
    (hv : spDiagHyp R D σ) (v : Fin 8) : Data (vAlg R) { g : SPIdx // g.vert = v } :=
  p1VertexSubData (spData R D σ hv) (spRho R D σ hv) SPIdx.vert (spRho_idem R D σ hv) v

variable {R}

lemma sp_δ_eq {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : spDiagHyp R D σ} (j i : SPIdx) :
    (spData R D σ hv).δ j i =
      pVal R (D := D) ((σ.comp (p1LocUHom R true)).toAlgebraHom (p1SuccDelta R true j.1.1 i.1.1)) j.1.2 i.1.2 +
        if j.1.1 = i.1.1 then (i.1.1.deg.negOnePow : ℤ) • p1PredDelta R D j.1.2 i.1.2 else 0 := rfl

lemma sp_δ_ne {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : spDiagHyp R D σ} {a' a : SuccIdx} {b' b : PredIdx}
    {h' : b'.vert = a'.base} {h : b.vert = a.base} (hne : a' ≠ a) :
    (spData R D σ hv).δ ⟨(a', b'), h'⟩ ⟨(a, b), h⟩ =
      pVal R (D := D) ((σ.comp (p1LocUHom R true)).toAlgebraHom (p1SuccDelta R true a' a)) b' b := by
  rw [sp_δ_eq, ite_eq_right hne, add_zero]

lemma sp_δ_eq_a {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : spDiagHyp R D σ} {a : SuccIdx} {b' b : PredIdx}
    {h' : b'.vert = a.base} {h : b.vert = a.base} (h0 : p1SuccDelta R true a a = 0 := by rfl) :
    (spData R D σ hv).δ ⟨(a, b'), h'⟩ ⟨(a, b), h⟩ =
      (a.deg.negOnePow : ℤ) • p1PredDelta R D b' b := by
  rw [sp_δ_eq, ite_eq_left rfl, h0, map_zero]
  exact zero_add _

lemma sp_rho_val {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : spDiagHyp R D σ} (x : (p1Alg R true).A) (j i : SPIdx) :
    TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom x) j i =
      pVal R (D := D) (σ.toAlgebraHom
        (TwistEnd.val (p1SuccDataU R true)
          ((p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom x) j.1.1 i.1.1)) j.1.2 i.1.2 := by
  change TwistEnd.val (p1PredData R D) (σ.toAlgebraHom
    (TwistEnd.val (p1SuccDataU R true)
      (((p1SuccHom R true).comp (p1LocVHom R true)).toAlgebraHom x) j.1.1 i.1.1)) j.1.2 i.1.2 = _
  rw [p1SuccHom_comp_incl]

lemma sp_rho_sToU {D : PredData R} {σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))}
    {hv : spDiagHyp R D σ} {x : (p1Alg R true).A} {M : SMat (withPin := true) R}
    (hx : (p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom x = sToUMat R true M)
    (j i : SPIdx) :
    TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom x) j i =
      pVal R (D := D) ((σ.comp (p1LocUHom R true)).toAlgebraHom (sVal R M j.1.1 i.1.1)) j.1.2 i.1.2 := by
  rw [sp_rho_val, hx]; rfl

private lemma sp_succBase_pA (l : P1Label) (hl : l.isPin = false) :
    (p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom (pA (withPin := true) R l hl) =
      p1SuccLabelImg R true (p1SuccNu R true) l :=
  p1SuccBaseHom_pA R true (p1SuccNu R true) l hl

private lemma p1V_mul_eL {v w : Fin 8} {x : pathAlgebra R (P1V true)}
    (hx : HasSpec R (P1V.of true v) (P1V.of true w) 0 x) : eV R v * p1V R x = p1V R x := by
  rw [show eV R v * p1V R x = p1V R (eP1 R v * x) from (map_mul _ _ _).symm, hx.left]

private lemma p1V_mul_eR {v w : Fin 8} {x : pathAlgebra R (P1V true)}
    (hx : HasSpec R (P1V.of true v) (P1V.of true w) 0 x) : p1V R x * eV R w = p1V R x := by
  rw [show p1V R x * eV R w = p1V R (x * eP1 R w) from (p1V_mul _ _ _).symm, hx.right]

lemma p1V_sum {ι : Type*} (s : Finset ι) (f : ι → pathAlgebra R (P1V true)) :
    p1V R (∑ i ∈ s, f i) = ∑ i ∈ s, p1V R (f i) :=
  map_sum (p1LocVHom R true).toAlgebraHom f s

lemma pVal_predT_mul_mkQ (D : PredData R) {f : PredQIdx → (vAlg R).A}
    (hf : VSpec R 5 6 0 (f .q0x) ∧ VSpec R 5 6 0 (f .q0y) ∧ VSpec R 5 7 (-1) (f .q0r)) :
    pVal R (D := D) (predT R D * mkQMat R D f) .e .q0x = p1V R (at_ R) * f .q0x ∧
    pVal R (D := D) (predT R D * mkQMat R D f) .e .q0y = p1V R (at_ R) * f .q0y ∧
    pVal R (D := D) (predT R D * mkQMat R D f) .e .q0r = -(p1V R (at_ R) * f .q0r) := by
  have ht : VSpec R 4 5 0 (p1V R (at_ R)) := VSpec.ofC0 (c0_t (withPin := true) R)
  have h1 : predT R D * mkQMat R D f =
      pSingle R .e .q0x (p1V R (at_ R) * f .q0x) +
      pSingle R .e .q0y (p1V R (at_ R) * f .q0y) +
      pSingle R .e .q0r (p1V R (at_ R) * (-f .q0r)) := by
    simp only [predT, mkQMat, mul_add, pSingle_mul_eq R .e .h _ ht]
  rw [h1]
  have hx := ht.mul hf.1; have hy := ht.mul hf.2.1; have hr := (ht.mul hf.2.2).neg
  refine ⟨?_, ?_, ?_⟩
  · simp [pVal_add, val_pSingle, hx.left, hx.right]
  · simp [pVal_add, val_pSingle, hy.left, hy.right]
  · simp [pVal_add, val_pSingle, mul_neg, hr.left, hr.right]

private lemma pVal_mkQ_mul_xQ (D : PredData R) {f : PredQIdx → (vAlg R).A}
    (hf : VSpec R 5 6 0 (f .q0x) ∧ VSpec R 5 6 0 (f .q0y) ∧ VSpec R 5 7 (-1) (f .q0r)) :
    pVal R (D := D) (mkQMat R D f * predXQ R D) .h .q1 = f .q0x := by
  simp only [mkQMat, predXQ, add_mul, pSingle_mul_eq R .h .q0x .q1 hf.1,
    pSingle_mul_ne R (by decide : PredIdx.q0y ≠ .q0x),
    pSingle_mul_ne R (by decide : PredIdx.q0r ≠ .q0x), add_zero, val_pSingle]
  simp [hf.1.left, hf.1.right]

private lemma pVal_mkQ_mul_yQ (D : PredData R) {f : PredQIdx → (vAlg R).A}
    (hf : VSpec R 5 6 0 (f .q0x) ∧ VSpec R 5 6 0 (f .q0y) ∧ VSpec R 5 7 (-1) (f .q0r)) :
    pVal R (D := D) (mkQMat R D f * predYQ R D) .h .q1 = f .q0y := by
  simp only [mkQMat, predYQ, add_mul, pSingle_mul_eq R .h .q0y .q1 hf.2.1,
    pSingle_mul_ne R (by decide : PredIdx.q0x ≠ .q0y),
    pSingle_mul_ne R (by decide : PredIdx.q0r ≠ .q0y), zero_add, add_zero, val_pSingle]
  simp [hf.2.1.left, hf.2.1.right]

lemma pVal_predT_mul_mkQ_xQ (D : PredData R) {f : PredQIdx → (vAlg R).A}
    (hf : VSpec R 5 6 0 (f .q0x) ∧ VSpec R 5 6 0 (f .q0y) ∧ VSpec R 5 7 (-1) (f .q0r)) :
    pVal R (D := D) (predT R D * mkQMat R D f * predXQ R D) .e .q1 = p1V R (at_ R) * f .q0x := by
  have ht : VSpec R 4 5 0 (p1V R (at_ R)) := VSpec.ofC0 (c0_t (withPin := true) R)
  rw [mul_assoc, predT, pVal_mul, Finset.sum_eq_single .h (fun l _ hl ↦ by
    rw [val_pSingle, ite_eq_right (fun h ↦ hl h.2), zero_mul]) (by simp),
    val_pSingle, ite_eq_left ⟨rfl, rfl⟩, ht.left, ht.right, pVal_mkQ_mul_xQ D hf]

lemma pVal_predT_mul_mkQ_yQ (D : PredData R) {f : PredQIdx → (vAlg R).A}
    (hf : VSpec R 5 6 0 (f .q0x) ∧ VSpec R 5 6 0 (f .q0y) ∧ VSpec R 5 7 (-1) (f .q0r)) :
    pVal R (D := D) (predT R D * mkQMat R D f * predYQ R D) .e .q1 = p1V R (at_ R) * f .q0y := by
  have ht : VSpec R 4 5 0 (p1V R (at_ R)) := VSpec.ofC0 (c0_t (withPin := true) R)
  rw [mul_assoc, predT, pVal_mul, Finset.sum_eq_single .h (fun l _ hl ↦ by
    rw [val_pSingle, ite_eq_right (fun h ↦ hl h.2), zero_mul]) (by simp),
    val_pSingle, ite_eq_left ⟨rfl, rfl⟩, ht.left, ht.right, pVal_mkQ_mul_yQ D hf]

end SPSetup

/-! ## Section 3: Vertex 3 (`R₁`) augmentation `spPi3` and acyclicity -/

section Vertex3

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)
  (σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))) (hv : spDiagHyp R D σ)

/-- Explicit 11-element enumeration of vertex `3` of `SPIdx`. -/
def sp3OfNat : Fin 11 → { g : SPIdx // g.vert = 3 }
  | ⟨0, _⟩ => ⟨mkSP (.r1a 0) .e, rfl⟩
  | ⟨1, _⟩ => ⟨mkSP (.r1a 1) .e, rfl⟩
  | ⟨2, _⟩ => ⟨mkSP (.r1a 2) .e, rfl⟩
  | ⟨3, _⟩ => ⟨mkSP (.r1b 0) .e, rfl⟩
  | ⟨4, _⟩ => ⟨mkSP (.r1b 1) .e, rfl⟩
  | ⟨5, _⟩ => ⟨mkSP (.r1b 2) .e, rfl⟩
  | ⟨6, _⟩ => ⟨mkSP (.r1c 0) .e, rfl⟩
  | ⟨7, _⟩ => ⟨mkSP (.r1c 1) .e, rfl⟩
  | ⟨8, _⟩ => ⟨mkSP (.r1c 2) .e, rfl⟩
  | ⟨9, _⟩ => ⟨mkSP (.r1c 3) .e, rfl⟩
  | ⟨10, _⟩ => ⟨mkSP .r1q .q1, rfl⟩

/-- Entrywise augmentation `spVertSub 3 ⟶ idemVData 3` in `p1Alg R true`. -/
def spPi3Raw : SPIdx → pathAlgebra R (P1V true)
  | ⟨(.r1a k, .e), _⟩ => aa R k
  | ⟨(.r1b k, .e), _⟩ => ab R k
  | ⟨(.r1c k, .e), _⟩ => ac R k
  | ⟨(.r1q, .q1), _⟩ => ar2 R
  | _ => 0

lemma sp3_delta_r1q (hφ : PredBasicAgree R D H (σ.comp (p1LocUHom R true)))
    (g : { g : SPIdx // g.vert = 3 }) :
    (spData R D σ hv).δ g.1 (mkSP .r1q .q1) =
      match g.1.1.1 with
      | .r1a k => p1V R (at_ R * aq0 R k)
      | .r1b k => p1V R (at_ R * aq1 R k)
      | .r1c k => p1V R (-(at_ R * aV R k))
      | _ => 0 := by
  rcases g with ⟨⟨⟨a, b⟩, hab⟩, hav⟩
  have h1 : ∀ x y : pathAlgebra R (P1V true), p1V R (x * y) = p1V R x * p1V R y := fun _ _ ↦ map_mul _ _ _
  have hφ_m : ∀ x y : pathAlgebra R (P1V true),
      (σ.comp (p1LocUHom R true)).toAlgebraHom (x * y) =
      (σ.comp (p1LocUHom R true)).toAlgebraHom x * (σ.comp (p1LocUHom R true)).toAlgebraHom y :=
    fun _ _ ↦ map_mul _ _ _
  cases a with
  | r1a k =>
    cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
    rw [sp_δ_ne (by intro h; cases h)]
    change pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (at_ R * aq0 R k * yQ R)) .e .q1 = p1V R (at_ R * aq0 R k)
    rw [hφ_m, hφ_m, hφ.t, hφ.q0, hφ.yQ, predQ0Mat,
      pVal_predT_mul_mkQ_yQ D (predQ0_spec R D.zero k), h1]
    fin_cases k <;> rfl
  | r1b k =>
    cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
    rw [sp_δ_ne (by intro h; cases h)]
    change pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (at_ R * aq1 R k * xQ R)) .e .q1 = p1V R (at_ R * aq1 R k)
    rw [hφ_m, hφ_m, hφ.t, hφ.q1, hφ.xQ, predQ1Mat,
      pVal_predT_mul_mkQ_xQ D (predQ1_spec R D.inf k), h1]
    fin_cases k <;> rfl
  | r1c k =>
    cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
    rw [sp_δ_ne (by intro h; cases h)]
    change pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (-(at_ R * aV R k * yQ R))) .e .q1 = p1V R (-(at_ R * aV R k))
    rw [map_neg, hφ_m, hφ_m, hφ.t, hφ.v, hφ.yQ, pVal_neg, predVMat,
      pVal_predT_mul_mkQ_yQ D (predV_spec R D.zero k), p1V_neg, h1]
    fin_cases k <;> rfl
  | r1q =>
    cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
    rw [sp_δ_eq_a]; simp [p1PredDelta]
  | _ => simp [SPIdx.vert, SuccIdx.vert] at hav

lemma sp3_delta_nonq (g l : { g : SPIdx // g.vert = 3 }) (hl : l.1 ≠ mkSP .r1q .q1) :
    (spData R D σ hv).δ g.1 l.1 = 0 := by
  rcases g with ⟨⟨⟨a, b⟩, hab⟩, hav⟩
  rcases l with ⟨⟨⟨a', b'⟩, hab'⟩, hav'⟩
  cases a' with
  | r1a k =>
    cases b' <;> try (simp [SuccIdx.base, PredIdx.vert] at hab'; done)
    by_cases ha : a = .r1a k
    · subst ha; cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
      rw [sp_δ_eq_a]; simp [p1PredDelta]
    · rw [sp_δ_ne ha, show p1SuccDelta R true a (.r1a k) = 0 from by cases a <;> rfl, map_zero]; rfl
  | r1b k =>
    cases b' <;> try (simp [SuccIdx.base, PredIdx.vert] at hab'; done)
    by_cases ha : a = .r1b k
    · subst ha; cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
      rw [sp_δ_eq_a]; simp [p1PredDelta]
    · rw [sp_δ_ne ha, show p1SuccDelta R true a (.r1b k) = 0 from by cases a <;> rfl, map_zero]; rfl
  | r1c k =>
    cases b' <;> try (simp [SuccIdx.base, PredIdx.vert] at hab'; done)
    by_cases ha : a = .r1c k
    · subst ha; cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
      rw [sp_δ_eq_a]; simp [p1PredDelta]
    · rw [sp_δ_ne ha, show p1SuccDelta R true a (.r1c k) = 0 from by cases a <;> rfl, map_zero]; rfl
  | r1q =>
    cases b' <;> try (simp [SuccIdx.base, PredIdx.vert] at hab'; done)
    exact absurd rfl hl
  | _ => simp [SPIdx.vert, SuccIdx.vert] at hav'

private def sp3_equiv : Fin 11 ≃ { g : SPIdx // g.vert = 3 } where
  toFun := sp3OfNat
  invFun := fun ⟨⟨⟨a, b⟩, _⟩, _⟩ ↦ match a, b with
    | .r1a k, .e => ⟨k.1, by omega⟩
    | .r1b k, .e => ⟨3 + k.1, by omega⟩
    | .r1c k, .e => ⟨6 + k.1, by omega⟩
    | .r1q, .q1 => 10
    | _, _ => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun ⟨⟨⟨a, b⟩, hab⟩, hav⟩ ↦ by
    cases a with
    | r1a k | r1b k => fin_cases k <;> (cases b <;> simp [SuccIdx.base, PredIdx.vert, sp3OfNat] at hab ⊢)
    | r1c k => fin_cases k <;> (cases b <;> simp [SuccIdx.base, PredIdx.vert, sp3OfNat] at hab ⊢)
    | r1q => cases b <;> simp [SuccIdx.base, PredIdx.vert, sp3OfNat] at hab ⊢
    | _ => simp [SPIdx.vert, SuccIdx.vert] at hav

private lemma sum_fin11 {M : Type*} [AddCommMonoid M] (f : Fin 11 → M) :
    ∑ i : Fin 11, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
      f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl

set_option maxHeartbeats 400000 in
/-- The augmentation `spPi3 : spVertSub 3 ⟶ idemVData 3`. -/
def spPi3 (hφ : PredBasicAgree R D H (σ.comp (p1LocUHom R true))) :
    MapData (spVertSub R D σ hv 3) (idemVData R 3) where
  φ _ g := p1V R (spPi3Raw R g.1)
  mem _ g := by
    obtain ⟨i, rfl⟩ := sp3_equiv.surjective g
    fin_cases i
    · exact (VSpec.ofC0 (c0_aa R 0)).mem
    · exact (VSpec.ofC0 (c0_aa R 1)).mem
    · exact (VSpec.ofC0 (c0_aa R 2)).mem
    · exact (VSpec.ofC0 (c0_ab R 0)).mem
    · exact (VSpec.ofC0 (c0_ab R 1)).mem
    · exact (VSpec.ofC0 (c0_ab R 2)).mem
    · exact (VSpec.ofC0 (c0_ac R 0)).mem
    · exact (VSpec.ofC0 (c0_ac R 1)).mem
    · exact (VSpec.ofC0 (c0_ac R 2)).mem
    · exact (VSpec.ofC0 (c0_ac R 3)).mem
    · exact (VSpec.ofHS (HasSpec.ofLabel R .rel2 rfl)).mem
  left _ g := by
    obtain ⟨i, rfl⟩ := sp3_equiv.surjective g
    fin_cases i
    · exact (VSpec.ofC0 (c0_aa R 0)).left
    · exact (VSpec.ofC0 (c0_aa R 1)).left
    · exact (VSpec.ofC0 (c0_aa R 2)).left
    · exact (VSpec.ofC0 (c0_ab R 0)).left
    · exact (VSpec.ofC0 (c0_ab R 1)).left
    · exact (VSpec.ofC0 (c0_ab R 2)).left
    · exact (VSpec.ofC0 (c0_ac R 0)).left
    · exact (VSpec.ofC0 (c0_ac R 1)).left
    · exact (VSpec.ofC0 (c0_ac R 2)).left
    · exact (VSpec.ofC0 (c0_ac R 3)).left
    · exact (VSpec.ofHS (HasSpec.ofLabel R .rel2 rfl)).left
  right _ g := by
    obtain ⟨i, rfl⟩ := sp3_equiv.surjective g
    fin_cases i
    · exact (VSpec.ofC0 (c0_aa R 0)).right
    · exact (VSpec.ofC0 (c0_aa R 1)).right
    · exact (VSpec.ofC0 (c0_aa R 2)).right
    · exact (VSpec.ofC0 (c0_ab R 0)).right
    · exact (VSpec.ofC0 (c0_ab R 1)).right
    · exact (VSpec.ofC0 (c0_ab R 2)).right
    · exact (VSpec.ofC0 (c0_ac R 0)).right
    · exact (VSpec.ofC0 (c0_ac R 1)).right
    · exact (VSpec.ofC0 (c0_ac R 2)).right
    · exact (VSpec.ofC0 (c0_ac R 3)).right
    · exact (VSpec.ofHS (HasSpec.ofLabel R .rel2 rfl)).right
  chain _ l := by
    rw [Fintype.sum_unique]
    change (0 : (vAlg R).A) * _ + ((0 : ℤ).negOnePow : ℤ) • (vAlg R).d (p1V R (spPi3Raw R l.1)) =
      ∑ i : { g : SPIdx // g.vert = 3 }, p1V R (spPi3Raw R i.1) * (spData R D σ hv).δ i.1 l.1
    rw [zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul, ← (p1LocVHom R true).map_d]
    rcases l with ⟨⟨⟨a, b⟩, hab⟩, hav⟩
    by_cases hq : (⟨⟨a, b⟩, hab⟩ : SPIdx) = mkSP .r1q .q1
    · have : (⟨⟨⟨a, b⟩, hab⟩, hav⟩ : { g : SPIdx // g.vert = 3 }) = ⟨mkSP .r1q .q1, rfl⟩ := Subtype.ext hq
      rw [this]
      simp_rw [sp3_delta_r1q R D H σ hv hφ]
      rw [← Equiv.sum_comp sp3_equiv, sum_fin11]
      dsimp only [sp3_equiv, Equiv.coe_fn_mk, sp3OfNat, spPi3Raw]
      change p1V R (dP1 R (ar2 R)) = _
      rw [dP1_ar2]
      have hd : dot3 (withPin := true) R (aa R) (at_ R) (aq0 R) + dot3 R (ab R) (at_ R) (aq1 R) -
          dot4 R (ac R) (at_ R) (aV R) =
          aa R 0 * (at_ R * aq0 R 0) + aa R 1 * (at_ R * aq0 R 1) + aa R 2 * (at_ R * aq0 R 2) +
          ab R 0 * (at_ R * aq1 R 0) + ab R 1 * (at_ R * aq1 R 1) + ab R 2 * (at_ R * aq1 R 2) +
          ac R 0 * -(at_ R * aV R 0) + ac R 1 * -(at_ R * aV R 1) + ac R 2 * -(at_ R * aV R 2) +
          ac R 3 * -(at_ R * aV R 3) := by
        simp only [dot3, dot4, mul_neg, mul_assoc]; abel
      rw [hd]
      simp only [p1V_add, p1V_mul, mul_zero, add_zero]
    · rw [Finset.sum_eq_zero fun i _ ↦ by rw [sp3_delta_nonq R D σ hv i _ hq, mul_zero]]
      cases a with
      | r1a k =>
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        change p1V R (dP1 R (aa R k)) = 0; rw [(c0_aa R k).closed]; exact p1V_zero R
      | r1b k =>
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        change p1V R (dP1 R (ab R k)) = 0; rw [(c0_ab R k).closed]; exact p1V_zero R
      | r1c k =>
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        change p1V R (dP1 R (ac R k)) = 0; rw [(c0_ac R k).closed]; exact p1V_zero R
      | r1q =>
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        exact absurd rfl hq
      | _ => simp [SPIdx.vert, SuccIdx.vert] at hav

/-- `cone (spPi3)` is acyclic because `shift (cone spPi3) 1` is isomorphic to `p1TestTri2_0`. -/
theorem spPi3_acyclic (hφ : PredBasicAgree R D H (σ.comp (p1LocUHom R true))) :
    IsAcyclic (cone (spPi3 R D H σ hv hφ)) := by
  let P := push (p1LocVHom R true) (p1T R (p1TestTri2_0 R true))
  have hP : IsAcyclic P := isAcyclic_p1VTest (.inl 7)
  let e : Fin 12 ≃ Unit ⊕ { g : SPIdx // g.vert = 3 } :=
    { toFun := fun i ↦ if h : i.1 = 0 then .inl () else .inr (sp3OfNat ⟨i.1 - 1, by omega⟩)
      invFun := fun | .inl () => 0 | .inr g => ⟨(sp3_equiv.symm g).1 + 1, by omega⟩
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun
        | .inl () => rfl
        | .inr g => by
          obtain ⟨i, rfl⟩ := sp3_equiv.surjective g
          fin_cases i <;> rfl }
  let ε : Fin 12 → ℤˣ := fun i ↦ if i.1 = 0 then -1 else 1
  have hS : IsAcyclic (shift (cone (spPi3 R D H σ hv hφ)) 1) := by
    refine isAcyclic_of_reindex_sp e ?_
    refine isAcyclic_of_congr (T₁ := changeSign P ε) (fun (i : Fin 12) ↦ ?_) (fun (i : Fin 12) ↦ ?_) (fun (j i : Fin 12) ↦ ?_)
      (isAcyclic_changeSign ε hP)
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · have hnp1 : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
      have hP_d : ∀ a b : Fin 12, (changeSign P ε).δ a b =
          ((ε a * ε b : ℤˣ) : ℤ) • p1V R (if a.1 = 0 ∧ b.1 = 11 then ar2 R
            else if a.1 = 0 then tri2_0In R b.1 else if b.1 = 11 then tri2_0Out R a.1 else 0) :=
        fun _ _ ↦ rfl
      have hR_d : ∀ a b : Fin 12, (reindex (shift (cone (spPi3 R D H σ hv hφ)) 1) e).δ a b =
          (-1 : ℤ) • (cone (spPi3 R D H σ hv hφ)).δ (e a) (e b) := fun a b ↦ by
        change ((1 : ℤ).negOnePow : ℤ) • _ = _; rw [hnp1]
      rw [hP_d, hR_d]
      rcases j with ⟨j, hj_lt⟩; rcases i with ⟨i, hi_lt⟩
      by_cases hj : j = 0
      · subst hj; interval_cases i
        · simp [ε, e, cone, idemVData, idemLeftData, tri2_0In, p1V_zero]
        all_goals
          dsimp only [ε, e, cone, spPi3]
          simp only [↓reduceIte, Nat.reduceEqDiff, and_true, and_false, mul_one,
            Units.val_neg, Units.val_one, tri2_0In, spPi3Raw, sp3OfNat]
          rfl
      · by_cases hi0 : i = 0
        · subst hi0; simp [hj, e, cone, p1V_zero]
        · by_cases hi11 : i = 11
          · subst hi11
            have h11 : e ⟨11, hi_lt⟩ = .inr ⟨mkSP .r1q .q1, rfl⟩ := rfl
            have hε11 : ε ⟨11, hi_lt⟩ = 1 := rfl
            rw [h11, hε11]
            interval_cases j
            · exact absurd rfl hj
            all_goals
              dsimp only [ε, e, Equiv.coe_fn_mk, cone, spVertSub, p1VertexSubData, subData]
              simp only [Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte, and_false, and_true, mul_one, Units.val_one]
              rw [sp3_delta_r1q R D H σ hv hφ]
              simp only [tri2_0Out, sp3OfNat, one_zsmul, neg_one_zsmul, neg_neg, p1V_zero]; rfl
          · have hl : (sp3OfNat ⟨i - 1, by omega⟩).1 ≠ mkSP .r1q .q1 := by
              intro hc; interval_cases i <;> first | omega | cases hc
            have hL0 : ((ε ⟨j, hj_lt⟩ * ε ⟨i, hi_lt⟩ : ℤˣ) : ℤ) •
                p1V R (if j = 0 ∧ i = 11 then ar2 R else if j = 0 then tri2_0In R i else if i = 11 then tri2_0Out R j else 0) = 0 := by
              simp only [hj, hi11, false_and, ↓reduceIte, p1V_zero, smul_zero]
            rw [hL0]
            change 0 = (-1 : ℤ) • (cone (spPi3 R D H σ hv hφ)).δ (if h : j = 0 then .inl () else .inr (sp3OfNat ⟨j - 1, by omega⟩))
              (if h : i = 0 then .inl () else .inr (sp3OfNat ⟨i - 1, by omega⟩))
            rw [dite_eq_right hj, dite_eq_right hi0]
            change 0 = (-1 : ℤ) • -(spData R D σ hv).δ _ _
            rw [sp3_delta_nonq R D σ hv _ _ hl, neg_zero, smul_zero]
  exact isAcyclic_of_congr (T₁ := shift (shift (cone (spPi3 R D H σ hv hφ)) 1) (-1))
    (fun _ ↦ by dsimp [shift]; ring) (fun _ ↦ rfl)
    (fun _ _ ↦ by dsimp [shift]; rw [smul_smul]; simp) (isAcyclic_shift (-1) hS)

end Vertex3

/-! ## Section 4: Vertex 2 (`R₀`) augmentation `spPi2` and acyclicity -/

section Vertex2

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)
  (σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))) (hv : spDiagHyp R D σ)

/-- Clean 10-element enum for vertex `2` of `SPIdx`. -/
inductive SP2Idx : Type
  | a (k : Fin 2) | b (k : Fin 2) | c (k : Fin 3) | qx | qy | qr
  deriving DecidableEq

def sp2All : List SP2Idx :=
  [.a 0, .a 1, .b 0, .b 1, .c 0, .c 1, .c 2, .qx, .qy, .qr]

instance : Fintype SP2Idx :=
  Fintype.ofList sp2All fun i ↦ by cases i with | a k | b k | c k => fin_cases k <;> decide | _ => decide

def sp2ToSub : SP2Idx → { g : SPIdx // g.vert = 2 }
  | .a k => ⟨mkSP (.r0a k) .e, rfl⟩
  | .b k => ⟨mkSP (.r0b k) .e, rfl⟩
  | .c k => ⟨mkSP (.r0c k) .e, rfl⟩
  | .qx => ⟨mkSP .r0q .q0x, rfl⟩
  | .qy => ⟨mkSP .r0q .q0y, rfl⟩
  | .qr => ⟨mkSP .r0q .q0r, rfl⟩

def sp2Equiv : SP2Idx ≃ { g : SPIdx // g.vert = 2 } where
  toFun := sp2ToSub
  invFun := fun ⟨⟨⟨a, b⟩, _⟩, _⟩ ↦ match a, b with
    | .r0a k, .e => .a k
    | .r0b k, .e => .b k
    | .r0c k, .e => .c k
    | .r0q, .q0x => .qx
    | .r0q, .q0y => .qy
    | .r0q, .q0r => .qr
    | _, _ => .qx
  left_inv i := by cases i <;> rfl
  right_inv := fun ⟨⟨⟨a, b⟩, hab⟩, hav⟩ ↦ by
    cases a with
    | r0a k | r0b k | r0c k => cases b <;> simp [SuccIdx.base, PredIdx.vert, sp2ToSub] at hab ⊢
    | r0q => cases b <;> simp [SuccIdx.base, PredIdx.vert, sp2ToSub] at hab ⊢
    | _ => simp [SPIdx.vert, SuccIdx.vert] at hav

/-- Explicit `p1Alg R true` entries of `spVertSub 2`'s internal differential. -/
def sp2DeltaRaw : SP2Idx → SP2Idx → pathAlgebra R (P1V true)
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

lemma sp2_delta_eq (hφ : PredBasicAgree R D H (σ.comp (p1LocUHom R true)))
    (j i : SP2Idx) :
    (spData R D σ hv).δ (sp2ToSub j).1 (sp2ToSub i).1 = p1V R (sp2DeltaRaw R j i) := by
  have hφ_m : ∀ x y : pathAlgebra R (P1V true),
      (σ.comp (p1LocUHom R true)).toAlgebraHom (x * y) =
      (σ.comp (p1LocUHom R true)).toAlgebraHom x * (σ.comp (p1LocUHom R true)).toAlgebraHom y :=
    fun _ _ ↦ map_mul _ _ _
  have h1 : ∀ x y : pathAlgebra R (P1V true), p1V R (x * y) = p1V R x * p1V R y := fun _ _ ↦ map_mul _ _ _
  have hq0 := fun k ↦ pVal_predT_mul_mkQ D (predQ0_spec R D.zero k)
  have hq1 := fun k ↦ pVal_predT_mul_mkQ D (predQ1_spec R D.inf k)
  have hvv := fun k ↦ pVal_predT_mul_mkQ D (predV_spec R D.zero k)
  have hzero : ∀ {j i : SP2Idx}, (sp2ToSub j).1.1.1 ≠ (sp2ToSub i).1.1.1 →
      p1SuccDelta R true (sp2ToSub j).1.1.1 (sp2ToSub i).1.1.1 = 0 → sp2DeltaRaw R j i = 0 →
      (spData R D σ hv).δ (sp2ToSub j).1 (sp2ToSub i).1 = p1V R (sp2DeltaRaw R j i) := by
    intro j i hne hδ hr
    rw [sp_δ_eq, ite_eq_right hne, add_zero, hδ, map_zero, hr, p1V_zero]; rfl
  cases j with
  | a k =>
    cases i with
    | a k' =>
      by_cases h : k = k'
      · subst h; rw [sp_δ_eq_a]; change (1 : ℤ) • (0 : (vAlg R).A) = p1V R 0; rw [one_zsmul, p1V_zero]
      · exact hzero (by intro hc; exact h (by cases hc; rfl)) rfl rfl
    | qx =>
      rw [sp_δ_ne (by intro h; cases h)]
      change pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (at_ R * aq0 R k.succ)) .e .q0x = _
      rw [hφ_m, hφ.t, hφ.q0, predQ0Mat, (hq0 k.succ).1, sp2DeltaRaw, h1]; fin_cases k <;> rfl
    | qy =>
      rw [sp_δ_ne (by intro h; cases h)]
      change pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (at_ R * aq0 R k.succ)) .e .q0y = _
      rw [hφ_m, hφ.t, hφ.q0, predQ0Mat, (hq0 k.succ).2.1, sp2DeltaRaw, h1]; fin_cases k <;> rfl
    | qr =>
      rw [sp_δ_ne (by intro h; cases h)]
      change pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (at_ R * aq0 R k.succ)) .e .q0r = _
      rw [hφ_m, hφ.t, hφ.q0, predQ0Mat, (hq0 k.succ).2.2, sp2DeltaRaw, h1]
      fin_cases k <;> simp [predQ0, p1V_neg, mul_neg]
    | _ => exact hzero (by intro h; cases h) rfl rfl
  | b k =>
    cases i with
    | b k' =>
      by_cases h : k = k'
      · subst h; rw [sp_δ_eq_a]; change (1 : ℤ) • (0 : (vAlg R).A) = p1V R 0; rw [one_zsmul, p1V_zero]
      · exact hzero (by intro hc; exact h (by cases hc; rfl)) rfl rfl
    | qx =>
      rw [sp_δ_ne (by intro h; cases h)]
      change pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (at_ R * aq1 R k.castSucc)) .e .q0x = _
      rw [hφ_m, hφ.t, hφ.q1, predQ1Mat, (hq1 k.castSucc).1, sp2DeltaRaw, h1]; fin_cases k <;> rfl
    | qy =>
      rw [sp_δ_ne (by intro h; cases h)]
      change pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (at_ R * aq1 R k.castSucc)) .e .q0y = _
      rw [hφ_m, hφ.t, hφ.q1, predQ1Mat, (hq1 k.castSucc).2.1, sp2DeltaRaw, h1]; fin_cases k <;> rfl
    | qr =>
      rw [sp_δ_ne (by intro h; cases h)]
      change pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (at_ R * aq1 R k.castSucc)) .e .q0r = _
      rw [hφ_m, hφ.t, hφ.q1, predQ1Mat, (hq1 k.castSucc).2.2, sp2DeltaRaw, h1]
      fin_cases k <;> simp [predQ1, p1V_neg, mul_neg]
    | _ => exact hzero (by intro h; cases h) rfl rfl
  | c k =>
    cases i with
    | c k' =>
      by_cases h : k = k'
      · subst h; rw [sp_δ_eq_a]; change (1 : ℤ) • (0 : (vAlg R).A) = p1V R 0; rw [one_zsmul, p1V_zero]
      · exact hzero (by intro hc; exact h (by cases hc; rfl)) rfl rfl
    | qx =>
      rw [sp_δ_ne (by intro h; cases h)]
      change pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (-(at_ R * aV R k.succ))) .e .q0x = _
      rw [map_neg, hφ_m, hφ.t, hφ.v, pVal_neg, predVMat, (hvv k.succ).1, sp2DeltaRaw, p1V_neg, h1]
      fin_cases k <;> rfl
    | qy =>
      rw [sp_δ_ne (by intro h; cases h)]
      change pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (-(at_ R * aV R k.succ))) .e .q0y = _
      rw [map_neg, hφ_m, hφ.t, hφ.v, pVal_neg, predVMat, (hvv k.succ).2.1, sp2DeltaRaw, p1V_neg, h1]
      fin_cases k <;> rfl
    | qr =>
      rw [sp_δ_ne (by intro h; cases h)]
      change pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (-(at_ R * aV R k.succ))) .e .q0r = _
      rw [map_neg, hφ_m, hφ.t, hφ.v, pVal_neg, predVMat, (hvv k.succ).2.2, sp2DeltaRaw, p1V_neg, h1]
      fin_cases k <;> simp [predV, p1V_neg, mul_neg]
    | _ => exact hzero (by intro h; cases h) rfl rfl
  | qx =>
    cases i with
    | qx => dsimp only [sp2ToSub]; rw [sp_δ_eq_a]; change (-1 : ℤ) • (0 : (vAlg R).A) = p1V R 0; rw [smul_zero, p1V_zero]
    | qy => dsimp only [sp2ToSub]; rw [sp_δ_eq_a]; change (-1 : ℤ) • (0 : (vAlg R).A) = p1V R 0; rw [smul_zero, p1V_zero]
    | qr => dsimp only [sp2ToSub]; rw [sp_δ_eq_a]; change (-1 : ℤ) • p1V R (yQ R) = p1V R (-yQ R); rw [neg_one_zsmul, p1V_neg]
    | _ => exact hzero (by intro h; cases h) rfl rfl
  | qy =>
    cases i with
    | qx => dsimp only [sp2ToSub]; rw [sp_δ_eq_a]; change (-1 : ℤ) • (0 : (vAlg R).A) = p1V R 0; rw [smul_zero, p1V_zero]
    | qy => dsimp only [sp2ToSub]; rw [sp_δ_eq_a]; change (-1 : ℤ) • (0 : (vAlg R).A) = p1V R 0; rw [smul_zero, p1V_zero]
    | qr => dsimp only [sp2ToSub]; rw [sp_δ_eq_a]; change (-1 : ℤ) • -p1V R (xQ R) = p1V R (xQ R); rw [neg_one_zsmul, neg_neg]
    | _ => exact hzero (by intro h; cases h) rfl rfl
  | qr =>
    cases i with
    | qx | qy | qr => dsimp only [sp2ToSub]; rw [sp_δ_eq_a]; change (-1 : ℤ) • (0 : (vAlg R).A) = p1V R 0; rw [smul_zero, p1V_zero]
    | _ => exact hzero (by intro h; cases h) rfl rfl

/-- Explicit `p1Alg R true` entries of the augmentation `spPi2 : spVertSub 2 ⟶ idemVData 2`. -/
def spPi2Raw : SP2Idx → pathAlgebra R (P1V true)
  | .a k => xR R * aa R k.castSucc
  | .b k => xR R * ab R k.castSucc
  | .c k => xR R * ac R k.castSucc
  | .qx => xR R * ar2 R - aaR R 3 * at_ R * aq0 R 2 - abR R 3 * at_ R * aq1 R 2 + acR R 4 * at_ R * aV R 3
  | .qy => yR R * ar2 R -
      aaR R 0 * at_ R * aq0 R 0 + aaR R 1 * at_ R * aq0 R 1 + aaR R 2 * at_ R * aq0 R 2 -
      abR R 0 * at_ R * aq1 R 0 + abR R 1 * at_ R * aq1 R 1 + abR R 2 * at_ R * aq1 R 2 +
      acR R 0 * at_ R * aV R 0 - acR R 1 * at_ R * aV R 1 - acR R 2 * at_ R * aV R 2 - acR R 3 * at_ R * aV R 3
  | .qr => pA R .rel2S rfl

lemma sp2Base (i : SP2Idx) : (sp2ToSub i).1.base = match i with | .qx | .qy => 6 | .qr => 7 | _ => 4 := by
  cases i <;> rfl

lemma spPi2Raw_spec (i : SP2Idx) :
    HasSpec R (P1V.of true 2) (P1V.of true (sp2ToSub i).1.base)
      ((sp2ToSub i).1.1.1.deg + (sp2ToSub i).1.1.2.deg) (spPi2Raw R i) := by
  have hx := (c0_xR (withPin := true) R).spec
  have hy := (c0_yR (withPin := true) R).spec
  have ht := (c0_t (withPin := true) R).spec
  have hr2 := HasSpec.ofLabel (withPin := true) R .rel2 rfl
  have haR := fun k ↦ HasSpec.ofLabel (withPin := true) R (.abvR 0 k) rfl
  have hbR := fun k ↦ HasSpec.ofLabel (withPin := true) R (.abvR 1 k) rfl
  have hcR := fun k ↦ HasSpec.ofLabel (withPin := true) R (.cR k) rfl
  cases i with
  | a k => exact (hx.mul (c0_aa R _).spec)
  | b k => exact (hx.mul (c0_ab R _).spec)
  | c k => exact (hx.mul (c0_ac R _).spec)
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

private lemma dP1_abvR_mul (l : P1Label) (hl : l.isPin = false) {u : pathAlgebra R (P1V true)}
    {v2 : Fin 8} (hdeg : l.deg = -1) (hu : Closed0 (withPin := true) R 5 v2 u) (htgt : l.src = 4) :
    dP1 (withPin := true) R (pA R l hl * at_ R * u) = p1LabelBoundary R l * at_ R * u := by
  have hs : HasSpec (withPin := true) R (P1V.of true l.tgt) (P1V.of true l.src) (-1) (pA R l hl) :=
    hdeg ▸ HasSpec.ofLabel R l hl
  rw [mul_assoc, dP1_mul_right_closed R hs ((c0_t R).mul hu).closed, dP1_pA, mul_assoc]

private lemma dP1_abvR_mul' (l : P1Label) (hl : l.isPin = false) {u : pathAlgebra R (P1V true)}
    {v2 : Fin 8} (hdeg : l.deg = -1) (hu : Closed0 (withPin := true) R 5 v2 u) (htgt : l.src = 4) :
    dP1 (withPin := true) R (pA R l hl * (at_ R * u)) = p1LabelBoundary R l * (at_ R * u) := by
  have h := dP1_abvR_mul R l hl hdeg hu htgt
  rwa [mul_assoc, mul_assoc] at h

set_option maxHeartbeats 800000 in
lemma spPi2Raw_d (l : SP2Idx) :
    dP1 R (spPi2Raw R l) = ∑ i : SP2Idx, spPi2Raw R i * sp2DeltaRaw R i l := by
  have hsum : ∀ f : SP2Idx → pathAlgebra R (P1V true), ∑ i : SP2Idx, f i =
      f (.a 0) + f (.a 1) + f (.b 0) + f (.b 1) + f (.c 0) + f (.c 1) + f (.c 2) + f .qx + f .qy + f .qr :=
    fun f ↦ by
      change sp2All.toFinset.sum f = _
      rw [List.sum_toFinset _ (by decide)]
      simp only [sp2All, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
  rw [hsum]
  cases l with
  | a k =>
    simp only [sp2DeltaRaw, spPi2Raw, mul_zero, add_zero]
    exact ((c0_xR R).mul (c0_aa R _)).closed
  | b k =>
    simp only [sp2DeltaRaw, spPi2Raw, mul_zero, add_zero]
    exact ((c0_xR R).mul (c0_ab R _)).closed
  | c k =>
    simp only [sp2DeltaRaw, spPi2Raw, mul_zero, add_zero]
    exact ((c0_xR R).mul (c0_ac R _)).closed
  | qx =>
    simp only [sp2DeltaRaw, spPi2Raw, mul_zero, add_zero, map_add, map_sub,
      dP1_mul_deg0 R (c0_xR R).spec (c0_xR R).closed, dP1_ar2, dot3, dot4,
      show aaR (withPin := true) R 3 = pA R (.abvR 0 3) rfl from rfl,
      show abR (withPin := true) R 3 = pA R (.abvR 1 3) rfl from rfl,
      show acR (withPin := true) R 4 = pA R (.cR 4) rfl from rfl,
      dP1_abvR_mul' R (.abvR 0 3) rfl rfl (c0_aq0 R 2) rfl,
      dP1_abvR_mul' R (.abvR 1 3) rfl rfl (c0_aq1 R 2) rfl,
      dP1_abvR_mul' R (.cR 4) rfl rfl (c0_aV R 3) rfl,
      p1LabelBoundary,
      show pA (withPin := true) R (.abv 0 2) rfl = aa R 2 from rfl,
      show pA (withPin := true) R (.abv 1 2) rfl = ab R 2 from rfl,
      show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).castSucc = 1 from rfl,
      show (0 : Fin 3).castSucc = 0 from rfl, show (1 : Fin 3).castSucc = 1 from rfl,
      show (2 : Fin 3).castSucc = 2 from rfl,
      mul_add, mul_sub, add_mul, sub_mul, mul_neg, mul_assoc]
    abel
  | qy =>
    have ha : yR (withPin := true) R * (aa R 0 * at_ R * aq0 R 0 + aa R 1 * at_ R * aq0 R 1 + aa R 2 * at_ R * aq0 R 2) -
        dP1 R (aaR R 0 * at_ R * aq0 R 0) + dP1 R (aaR R 1 * at_ R * aq0 R 1) + dP1 R (aaR R 2 * at_ R * aq0 R 2) =
        xR R * aa R 0 * (at_ R * aq0 R 1) + xR R * aa R 1 * (at_ R * aq0 R 2) := by
      simp only [show aaR (withPin := true) R 0 = pA R (.abvR 0 0) rfl from rfl,
        show aaR (withPin := true) R 1 = pA R (.abvR 0 1) rfl from rfl,
        show aaR (withPin := true) R 2 = pA R (.abvR 0 2) rfl from rfl,
        dP1_abvR_mul' R (.abvR 0 0) rfl rfl (c0_aq0 R 0) rfl,
        dP1_abvR_mul' R (.abvR 0 1) rfl rfl (c0_aq0 R 1) rfl,
        dP1_abvR_mul' R (.abvR 0 2) rfl rfl (c0_aq0 R 2) rfl,
        p1LabelBoundary, aa, mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel
    have hb : yR (withPin := true) R * (ab R 0 * at_ R * aq1 R 0 + ab R 1 * at_ R * aq1 R 1 + ab R 2 * at_ R * aq1 R 2) -
        dP1 R (abR R 0 * at_ R * aq1 R 0) + dP1 R (abR R 1 * at_ R * aq1 R 1) + dP1 R (abR R 2 * at_ R * aq1 R 2) =
        xR R * ab R 0 * (at_ R * aq1 R 1) + xR R * ab R 1 * (at_ R * aq1 R 2) := by
      simp only [show abR (withPin := true) R 0 = pA R (.abvR 1 0) rfl from rfl,
        show abR (withPin := true) R 1 = pA R (.abvR 1 1) rfl from rfl,
        show abR (withPin := true) R 2 = pA R (.abvR 1 2) rfl from rfl,
        dP1_abvR_mul' R (.abvR 1 0) rfl rfl (c0_aq1 R 0) rfl,
        dP1_abvR_mul' R (.abvR 1 1) rfl rfl (c0_aq1 R 1) rfl,
        dP1_abvR_mul' R (.abvR 1 2) rfl rfl (c0_aq1 R 2) rfl,
        p1LabelBoundary, ab, mul_add, mul_sub, add_mul, sub_mul, mul_assoc]; abel
    have hc : -(yR (withPin := true) R * (ac R 0 * at_ R * aV R 0 + ac R 1 * at_ R * aV R 1 + ac R 2 * at_ R * aV R 2 + ac R 3 * at_ R * aV R 3)) +
        dP1 R (acR R 0 * at_ R * aV R 0) - dP1 R (acR R 1 * at_ R * aV R 1) -
        dP1 R (acR R 2 * at_ R * aV R 2) - dP1 R (acR R 3 * at_ R * aV R 3) =
        xR R * ac R 0 * -(at_ R * aV R 1) + xR R * ac R 1 * -(at_ R * aV R 2) + xR R * ac R 2 * -(at_ R * aV R 3) := by
      simp only [show acR (withPin := true) R 0 = pA R (.cR 0) rfl from rfl,
        show acR (withPin := true) R 1 = pA R (.cR 1) rfl from rfl,
        show acR (withPin := true) R 2 = pA R (.cR 2) rfl from rfl,
        show acR (withPin := true) R 3 = pA R (.cR 3) rfl from rfl,
        dP1_abvR_mul' R (.cR 0) rfl rfl (c0_aV R 0) rfl,
        dP1_abvR_mul' R (.cR 1) rfl rfl (c0_aV R 1) rfl,
        dP1_abvR_mul' R (.cR 2) rfl rfl (c0_aV R 2) rfl,
        dP1_abvR_mul' R (.cR 3) rfl rfl (c0_aV R 3) rfl,
        p1LabelBoundary, ac, mul_add, mul_sub, add_mul, sub_mul, mul_neg, mul_assoc]; abel
    simp only [sp2DeltaRaw, spPi2Raw, mul_zero, add_zero, map_add, map_sub,
      dP1_mul_deg0 R (c0_yR R).spec (c0_yR R).closed, dP1_ar2, dot3, dot4, mul_add, mul_sub]
    calc _ = (yR R * (aa R 0 * at_ R * aq0 R 0 + aa R 1 * at_ R * aq0 R 1 + aa R 2 * at_ R * aq0 R 2) -
                dP1 R (aaR R 0 * at_ R * aq0 R 0) + dP1 R (aaR R 1 * at_ R * aq0 R 1) + dP1 R (aaR R 2 * at_ R * aq0 R 2)) +
              (yR R * (ab R 0 * at_ R * aq1 R 0 + ab R 1 * at_ R * aq1 R 1 + ab R 2 * at_ R * aq1 R 2) -
                dP1 R (abR R 0 * at_ R * aq1 R 0) + dP1 R (abR R 1 * at_ R * aq1 R 1) + dP1 R (abR R 2 * at_ R * aq1 R 2)) +
              (-(yR R * (ac R 0 * at_ R * aV R 0 + ac R 1 * at_ R * aV R 1 + ac R 2 * at_ R * aV R 2 + ac R 3 * at_ R * aV R 3)) +
                dP1 R (acR R 0 * at_ R * aV R 0) - dP1 R (acR R 1 * at_ R * aV R 1) -
                dP1 R (acR R 2 * at_ R * aV R 2) - dP1 R (acR R 3 * at_ R * aV R 3)) := by
            simp only [mul_add]; abel
      _ = _ := by
        rw [show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).castSucc = 1 from rfl,
          show (0 : Fin 3).castSucc = 0 from rfl, show (1 : Fin 3).castSucc = 1 from rfl,
          show (2 : Fin 3).castSucc = 2 from rfl,
          show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl,
          show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl,
          show (2 : Fin 3).succ = 3 from rfl, ha, hb, hc]; abel
  | qr =>
    have hfin : (0 : Fin 2).castSucc = 0 ∧ (1 : Fin 2).castSucc = 1 ∧
        (0 : Fin 3).castSucc = 0 ∧ (1 : Fin 3).castSucc = 1 ∧ (2 : Fin 3).castSucc = 2 :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp only [sp2DeltaRaw, spPi2Raw, mul_zero, add_zero, hfin,
      show dP1 R (pA (withPin := true) R .rel2S rfl) = dP1 R (ar2S R) from rfl,
      dP1_ar2S, tele3, tele4, mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, neg_neg, mul_assoc]
    abel

/-- The augmentation `spPi2 : spVertSub 2 ⟶ idemVData 2`. -/
def spPi2 (hφ : PredBasicAgree R D H (σ.comp (p1LocUHom R true))) :
    MapData (spVertSub R D σ hv 2) (idemVData R 2) where
  φ _ g := p1V R (spPi2Raw R (sp2Equiv.symm g))
  mem _ g := by
    obtain ⟨i, rfl⟩ := sp2Equiv.surjective g
    rw [Equiv.symm_apply_apply]
    convert (VSpec.ofHS (spPi2Raw_spec R i)).mem using 2
    simp [idemVData, idemLeftData, sp2Equiv]; rfl
  left _ g := by
    obtain ⟨i, rfl⟩ := sp2Equiv.surjective g
    rw [Equiv.symm_apply_apply]
    exact (VSpec.ofHS (spPi2Raw_spec R i)).left
  right _ g := by
    obtain ⟨i, rfl⟩ := sp2Equiv.surjective g
    rw [Equiv.symm_apply_apply]
    exact (VSpec.ofHS (spPi2Raw_spec R i)).right
  chain _ l := by
    obtain ⟨i, rfl⟩ := sp2Equiv.surjective l
    rw [Fintype.sum_unique, Equiv.symm_apply_apply]
    change (0 : (vAlg R).A) * _ + ((0 : ℤ).negOnePow : ℤ) • (vAlg R).d (p1V R (spPi2Raw R i)) =
      ∑ j : { g : SPIdx // g.vert = 2 }, p1V R (spPi2Raw R (sp2Equiv.symm j)) * (spData R D σ hv).δ j.1 (sp2Equiv i).1
    rw [zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul, ← (p1LocVHom R true).map_d,
      ← Equiv.sum_comp sp2Equiv]
    change p1V R (dP1 R (spPi2Raw R i)) = _
    rw [show p1V R (dP1 R (spPi2Raw R i)) = p1V R (∑ j : SP2Idx, spPi2Raw R j * sp2DeltaRaw R j i) from
      congrArg (p1V R) (spPi2Raw_d R i), p1V_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Equiv.symm_apply_apply, show sp2Equiv j = sp2ToSub j from rfl, show sp2Equiv i = sp2ToSub i from rfl,
      sp2_delta_eq R D H σ hv hφ, p1V_mul]

/-- Explicit `p1Alg R true` entries of `spPhi2 : shift (cone spPi2) 1 ⟶ p1TestTri2_1`. -/
def spPhi2Raw (j : Fin 17) (i : Unit ⊕ SP2Idx) : pathAlgebra R (P1V true) :=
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

private def sp2ConeDeg : Unit ⊕ SP2Idx → ℤ
  | .inl () => 1
  | .inr (.a _) | .inr (.b _) | .inr (.c _) => 0
  | .inr .qx | .inr .qy => -1
  | .inr .qr => -2

private def sp2ConeVert : Unit ⊕ SP2Idx → Fin 8
  | .inl () => 2
  | .inr (.a _) | .inr (.b _) | .inr (.c _) => 4
  | .inr .qx | .inr .qy => 6
  | .inr .qr => 7

private def sp2ConeDel : Unit ⊕ SP2Idx → Unit ⊕ SP2Idx → pathAlgebra R (P1V true)
  | .inl (), .inr i => -spPi2Raw R i
  | .inr j, .inr i => sp2DeltaRaw R j i
  | _, _ => 0

private def t21V (j : Fin 17) : Fin 8 :=
  if j.1 = 0 then 2 else if j.1 = 1 ∨ j.1 = 2 then 3 else if j.1 = 16 then 7 else 4

private def t21D (j : Fin 17) : ℤ :=
  if j.1 = 0 then 1 else if j.1 = 1 ∨ j.1 = 2 then 0 else if j.1 = 16 then -2 else -1

private lemma spPhi2Raw_spec (j : Fin 17) (i : Unit ⊕ SP2Idx) :
    HasSpec R (P1V.of true (t21V j)) (P1V.of true (sp2ConeVert i))
      (sp2ConeDeg i - t21D j) (spPhi2Raw R j i) := by
  have ht := c0_t (withPin := true) R
  rcases j with ⟨j, hj⟩; unfold spPhi2Raw; dsimp only; split
  · exact ⟨eP1_idem R _, eP1_idem R _, eP1_mem R _⟩
  · exact (HasSpec.ofLabel R .rel2 rfl).neg
  · exact (c0_aa R _).spec
  · exact (c0_ab R _).spec
  · exact (c0_ac R _).spec
  · exact HasSpec.ofLabel R .rel2 rfl
  · exact (ht.mul (c0_aq0 R 0)).spec
  · exact (ht.mul (c0_aq0 R 1)).spec
  · exact (ht.mul (c0_aq0 R 2)).spec
  · exact (ht.mul (c0_aq0 R 2)).spec.neg
  · exact (ht.mul (c0_aq1 R 0)).spec
  · exact (ht.mul (c0_aq1 R 1)).spec
  · exact (ht.mul (c0_aq1 R 2)).spec
  · exact (ht.mul (c0_aq1 R 2)).spec.neg
  · exact (ht.mul (c0_aV R 0)).spec.neg
  · exact (ht.mul (c0_aV R 1)).spec.neg
  · exact (ht.mul (c0_aV R 2)).spec.neg
  · exact (ht.mul (c0_aV R 3)).spec.neg
  · exact (ht.mul (c0_aV R 3)).spec
  · exact ⟨eP1_idem R _, eP1_idem R _, eP1_mem R _⟩
  · exact HasSpec.zero R

private lemma sum_sp2Cone {M : Type*} [AddCommMonoid M] (f : Unit ⊕ SP2Idx → M) :
    ∑ i : Unit ⊕ SP2Idx, f i =
      f (.inl ()) + f (.inr (.a 0)) + f (.inr (.a 1)) + f (.inr (.b 0)) + f (.inr (.b 1)) +
      f (.inr (.c 0)) + f (.inr (.c 1)) + f (.inr (.c 2)) + f (.inr .qx) + f (.inr .qy) + f (.inr .qr) := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique]
  change f (.inl ()) + sp2All.toFinset.sum (fun i ↦ f (.inr i)) = _
  rw [List.sum_toFinset _ (by decide)]
  simp only [sp2All, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]

set_option maxHeartbeats 800000 in
private lemma spPhi2Raw_chain (j : Fin 17) (l : Unit ⊕ SP2Idx) :
    (∑ i : Fin 17, tri2_1Del (withPin := true) R j i * spPhi2Raw R i l) +
      ((t21D j).negOnePow : ℤ) • dP1 R (spPhi2Raw R j l) =
    ∑ i : Unit ⊕ SP2Idx, spPhi2Raw R j i * sp2ConeDel R i l := by
  have hS : ∀ (f : Fin 17 → pathAlgebra R (P1V true)),
      ∑ i : Fin 17, f i =
        f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
        f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
        f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ +
        f ⟨12, by decide⟩ + f ⟨13, by decide⟩ + f ⟨14, by decide⟩ + f ⟨15, by decide⟩ +
        f ⟨16, by decide⟩ := fun f ↦ by
    simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
  have hxRL := (c0_xR (withPin := true) R).spec.left
  have hyRL := (c0_yR (withPin := true) R).spec.left
  have hr2SL := (HasSpec.ofLabel (withPin := true) R .rel2S rfl).left
  have hr2SR := (HasSpec.ofLabel (withPin := true) R .rel2S rfl).right
  have haRL := fun k ↦ (HasSpec.ofLabel (withPin := true) R (.abvR 0 k) rfl).left
  have hbRL := fun k ↦ (HasSpec.ofLabel (withPin := true) R (.abvR 1 k) rfl).left
  have hcRL := fun k ↦ (HasSpec.ofLabel (withPin := true) R (.cR k) rfl).left
  have hxQR := (c0_xQ (withPin := true) R).spec.right
  have hyQR := (c0_yQ (withPin := true) R).spec.right
  have ha0 := fun k ↦ (c0_aa (withPin := true) R k).closed
  have hb0 := fun k ↦ (c0_ab (withPin := true) R k).closed
  have hc0 := fun k ↦ (c0_ac (withPin := true) R k).closed
  have hq0 := fun k ↦ ((c0_t (withPin := true) R).mul (c0_aq0 R k)).closed
  have hq1 := fun k ↦ ((c0_t (withPin := true) R).mul (c0_aq1 R k)).closed
  have hv0 := fun k ↦ ((c0_t (withPin := true) R).mul (c0_aV R k)).closed
  have hq0R := fun k ↦ (HasSpec.ofLabel (withPin := true) R (.qR 0 k) rfl).right
  have hq1R := fun k ↦ (HasSpec.ofLabel (withPin := true) R (.qR 1 k) rfl).right
  have hvR := fun k ↦ (HasSpec.ofLabel (withPin := true) R (.vzR 0 k) rfl).right
  have hmid (j : Fin 17) (a : SP2Idx) (u : pathAlgebra R (P1V true))
      (h1 : ∀ i : Fin 17, i ≠ 16 → tri2_1Del (withPin := true) R j i = 0)
      (h2 : ∀ i : Unit ⊕ SP2Idx, i ≠ .inr a → spPhi2Raw R j i = 0)
      (h3 : spPhi2Raw R j (.inr a) = u) (hdu : dP1 R u = 0)
      (ha_ne : a ≠ .qr) (ha_del : ∀ s : Unit ⊕ SP2Idx, s ≠ .inr .qr → sp2ConeDel R (.inr a) s = 0)
      (hqr : tri2_1Del (withPin := true) R j 16 * eP1 R 7 = u * sp2DeltaRaw R a .qr)
      (l : Unit ⊕ SP2Idx) :
      (∑ i : Fin 17, tri2_1Del (withPin := true) R j i * spPhi2Raw R i l) +
        ((t21D j).negOnePow : ℤ) • dP1 R (spPhi2Raw R j l) =
      ∑ i : Unit ⊕ SP2Idx, spPhi2Raw R j i * sp2ConeDel R i l := by
    rw [Finset.sum_eq_single 16 (fun i _ hi ↦ by rw [h1 i hi, zero_mul]) (by simp),
      Finset.sum_eq_single (.inr a) (fun i _ hi ↦ by rw [h2 i hi, zero_mul]) (by simp), h3]
    by_cases hl : l = .inr .qr
    · subst hl
      rw [h2 _ (by intro h; cases h; exact ha_ne rfl), map_zero, smul_zero, add_zero]
      exact hqr
    · rw [ha_del l hl, mul_zero,
        show spPhi2Raw R 16 l = 0 from by rcases l with ⟨⟩ | s; rfl; cases s <;> first | rfl | exact absurd rfl hl,
        mul_zero, zero_add]
      by_cases hla : l = .inr a
      · subst hla; rw [h3, hdu, smul_zero]
      · rw [h2 l hla, map_zero, smul_zero]
  have h16_del : ∀ (j : Fin 17), 3 ≤ j.1 → j.1 ≤ 15 → ∀ i : Fin 17, i ≠ 16 → tri2_1Del (withPin := true) R j i = 0 := by
    intro j hj1 hj2 i hi; unfold tri2_1Del
    have : i.1 ≠ 16 := fun h ↦ hi (Fin.ext h)
    split_ifs <;> first | rfl | omega
  have h16_eq : ∀ (j : Fin 17), 3 ≤ j.1 → j.1 ≤ 15 → tri2_1Del (withPin := true) R j 16 = tri2_1Out R j.1 := by
    intro j hj1 hj2; unfold tri2_1Del; split_ifs <;> first | rfl | omega
  have hqy_del : ∀ s : Unit ⊕ SP2Idx, s ≠ .inr .qr → sp2ConeDel R (.inr .qy) s = 0 := by
    rintro (⟨⟩ | s) hs; rfl; cases s <;> first | rfl | exact absurd rfl hs
  have hqx_del : ∀ s : Unit ⊕ SP2Idx, s ≠ .inr .qr → sp2ConeDel R (.inr .qx) s = 0 := by
    rintro (⟨⟩ | s) hs; rfl; cases s <;> first | rfl | exact absurd rfl hs
  fin_cases j
  · -- j = 0
    rw [hS, sum_sp2Cone]
    rcases l with ⟨⟩ | (k | k | k | _ | _ | _)
    · dsimp only [spPhi2Raw, sp2ConeDel, t21D]
      simp only [mul_zero, zero_mul, add_zero, zero_add, eP1_d, smul_zero]
      exact zero_mul _
    · dsimp only [spPhi2Raw, sp2ConeDel, spPi2Raw, t21D]
      simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero]
      change -(xR R) * aa R k.castSucc = eP1 R 2 * -(xR R * aa R k.castSucc)
      rw [neg_mul, mul_neg, ← mul_assoc]; exact congrArg (fun u ↦ -(u * _)) hxRL.symm
    · dsimp only [spPhi2Raw, sp2ConeDel, spPi2Raw, t21D]
      simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero]
      change -(xR R) * ab R k.castSucc = eP1 R 2 * -(xR R * ab R k.castSucc)
      rw [neg_mul, mul_neg, ← mul_assoc]; exact congrArg (fun u ↦ -(u * _)) hxRL.symm
    · dsimp only [spPhi2Raw, sp2ConeDel, spPi2Raw, t21D]
      simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero]
      change -(xR R) * ac R k.castSucc = eP1 R 2 * -(xR R * ac R k.castSucc)
      rw [neg_mul, mul_neg, ← mul_assoc]; exact congrArg (fun u ↦ -(u * _)) hxRL.symm
    · dsimp only [spPhi2Raw, sp2ConeDel, t21D]
      simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero,
        tri2_1Del, tri2_1In0, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceLeDiff,
        and_self, and_false, false_and, true_and, mul_neg, neg_mul, neg_neg, mul_assoc]
      have hL : eP1 R 2 * spPi2Raw R .qx = spPi2Raw R .qx := (spPi2Raw_spec R .qx).left
      rw [hL]; simp only [spPi2Raw, mul_assoc]; abel
    · dsimp only [spPhi2Raw, sp2ConeDel, t21D]
      simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero,
        tri2_1Del, tri2_1In0, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceLeDiff,
        and_self, and_false, false_and, true_and, mul_neg, neg_mul, neg_neg, mul_assoc]
      have hL : eP1 R 2 * spPi2Raw R .qy = spPi2Raw R .qy := (spPi2Raw_spec R .qy).left
      rw [hL]; simp only [spPi2Raw, mul_assoc]; abel
    · dsimp only [spPhi2Raw, sp2ConeDel, spPi2Raw, t21D]
      simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero, mul_neg, hr2SL]
      change -(pA R .rel2S rfl) * eP1 R 7 = -(pA R .rel2S rfl)
      rw [neg_mul, hr2SR]
  · -- j = 1
    rw [hS, sum_sp2Cone]
    rcases l with ⟨⟩ | (k | k | k | _ | _ | _)
    · dsimp only [spPhi2Raw, sp2ConeDel]; simp only [mul_zero, zero_mul, add_zero, map_zero, smul_zero]
      exact zero_mul _
    · dsimp only [spPhi2Raw, sp2ConeDel, sp2DeltaRaw]; simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero]
      change (0 : pathAlgebra R (P1V true)) * _ = 0; exact zero_mul _
    · dsimp only [spPhi2Raw, sp2ConeDel, sp2DeltaRaw]; simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero]
      change (0 : pathAlgebra R (P1V true)) * _ = 0; exact zero_mul _
    · dsimp only [spPhi2Raw, sp2ConeDel, sp2DeltaRaw]; simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero]
      change (0 : pathAlgebra R (P1V true)) * _ = 0; exact zero_mul _
    · dsimp only [spPhi2Raw, sp2ConeDel, sp2DeltaRaw]
      simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero,
        tri2_1Del, tri2_1In1, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceLeDiff,
        and_self, and_false, false_and, true_and]
    · dsimp only [spPhi2Raw, sp2ConeDel, sp2DeltaRaw, t21D]
      simp only [mul_zero, zero_mul, add_zero, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul, map_neg,
        tri2_1Del, tri2_1In1, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceLeDiff,
        and_self, and_false, false_and, true_and, or_false, true_or, dP1_ar2, dot3, dot4, mul_neg, mul_assoc]
      abel
    · dsimp only [spPhi2Raw, sp2ConeDel, sp2DeltaRaw, t21D]
      simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero]
      change -(ar2 R * xQ R) * eP1 R 7 = -ar2 R * xQ R
      rw [neg_mul, mul_assoc]
      exact (congrArg (fun u ↦ -(ar2 R * u)) hxQR).trans (neg_mul _ _).symm
  · -- j = 2
    rw [hS, sum_sp2Cone]
    rcases l with ⟨⟩ | (k | k | k | _ | _ | _)
    · dsimp only [spPhi2Raw, sp2ConeDel]; simp only [mul_zero, zero_mul, add_zero, map_zero, smul_zero]
      exact zero_mul _
    · dsimp only [spPhi2Raw, sp2ConeDel, sp2DeltaRaw]; simp only [mul_zero, zero_mul, add_zero, zero_add, ha0, smul_zero]
      change (0 : pathAlgebra R (P1V true)) * _ = 0; exact zero_mul _
    · dsimp only [spPhi2Raw, sp2ConeDel, sp2DeltaRaw]; simp only [mul_zero, zero_mul, add_zero, zero_add, hb0, smul_zero]
      change (0 : pathAlgebra R (P1V true)) * _ = 0; exact zero_mul _
    · dsimp only [spPhi2Raw, sp2ConeDel, sp2DeltaRaw]; simp only [mul_zero, zero_mul, add_zero, zero_add, hc0, smul_zero]
      change (0 : pathAlgebra R (P1V true)) * _ = 0; exact zero_mul _
    · dsimp only [spPhi2Raw, sp2ConeDel, sp2DeltaRaw, t21D]
      simp only [mul_zero, zero_mul, add_zero, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul,
        tri2_1Del, tri2_1In2, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceLeDiff,
        and_self, and_false, false_and, true_and, false_or, or_true, dP1_ar2, dot3, dot4, mul_neg, mul_assoc,
        show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).castSucc = 1 from rfl,
        show (0 : Fin 3).castSucc = 0 from rfl, show (1 : Fin 3).castSucc = 1 from rfl,
        show (2 : Fin 3).castSucc = 2 from rfl]
      abel
    · dsimp only [spPhi2Raw, sp2ConeDel, sp2DeltaRaw, t21D]
      simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero,
        tri2_1Del, tri2_1In2, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceLeDiff,
        and_self, and_false, false_and, true_and, false_or, or_true,
        show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl,
        show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl,
        show (2 : Fin 3).succ = 3 from rfl,
        show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).castSucc = 1 from rfl,
        show (0 : Fin 3).castSucc = 0 from rfl, show (1 : Fin 3).castSucc = 1 from rfl,
        show (2 : Fin 3).castSucc = 2 from rfl]
    · dsimp only [spPhi2Raw, sp2ConeDel, sp2DeltaRaw, t21D]
      simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero, smul_zero]
      change (-(ar2 R * yQ R) + tri2_1Corr2 R) * eP1 R 7 = _
      have hyQR' : yQ R * eP1 R 7 = yQ R := hyQR
      have hq0R' : ∀ k : Fin 2, aq0R (withPin := true) R k * eP1 R 7 = aq0R R k := hq0R
      have hq1R' : ∀ k : Fin 2, aq1R (withPin := true) R k * eP1 R 7 = aq1R R k := hq1R
      have hvR' : ∀ k : Fin 3, aVR (withPin := true) R k * eP1 R 7 = aVR R k := hvR
      simp only [tri2_1Corr2, add_mul, sub_mul, neg_mul, mul_neg, mul_assoc, hyQR', hq0R', hq1R', hvR',
        show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).castSucc = 1 from rfl,
        show (0 : Fin 3).castSucc = 0 from rfl, show (1 : Fin 3).castSucc = 1 from rfl,
        show (2 : Fin 3).castSucc = 2 from rfl]; abel
  · exact hmid 3 .qy (at_ R * aq0 R 0) (h16_del 3 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (hq0 0) (by decide) hqy_del (by change at_ R * aq0 R 0 * xQ R * eP1 R 7 = at_ R * aq0 R 0 * xQ R; rw [mul_assoc, mul_assoc, mul_assoc]; exact congrArg (fun u ↦ at_ R * (aq0 R 0 * u)) hxQR) l
  · exact hmid 4 .qy (at_ R * aq0 R 1) (h16_del 4 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (hq0 1) (by decide) hqy_del (by change at_ R * aq0 R 1 * xQ R * eP1 R 7 = at_ R * aq0 R 1 * xQ R; rw [mul_assoc, mul_assoc, mul_assoc]; exact congrArg (fun u ↦ at_ R * (aq0 R 1 * u)) hxQR) l
  · exact hmid 5 .qy (at_ R * aq0 R 2) (h16_del 5 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (hq0 2) (by decide) hqy_del (by change at_ R * aq0 R 2 * xQ R * eP1 R 7 = at_ R * aq0 R 2 * xQ R; rw [mul_assoc, mul_assoc, mul_assoc]; exact congrArg (fun u ↦ at_ R * (aq0 R 2 * u)) hxQR) l
  · exact hmid 6 .qx (-(at_ R * aq0 R 2)) (h16_del 6 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (by rw [map_neg, hq0 2, neg_zero]) (by decide) hqx_del (by change at_ R * aq0 R 2 * yQ R * eP1 R 7 = -(at_ R * aq0 R 2) * -yQ R; rw [neg_mul, mul_neg, neg_neg, mul_assoc, mul_assoc, mul_assoc]; exact congrArg (fun u ↦ at_ R * (aq0 R 2 * u)) hyQR) l
  · exact hmid 7 .qy (at_ R * aq1 R 0) (h16_del 7 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (hq1 0) (by decide) hqy_del (by change at_ R * aq1 R 0 * xQ R * eP1 R 7 = at_ R * aq1 R 0 * xQ R; rw [mul_assoc, mul_assoc, mul_assoc]; exact congrArg (fun u ↦ at_ R * (aq1 R 0 * u)) hxQR) l
  · exact hmid 8 .qy (at_ R * aq1 R 1) (h16_del 8 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (hq1 1) (by decide) hqy_del (by change at_ R * aq1 R 1 * xQ R * eP1 R 7 = at_ R * aq1 R 1 * xQ R; rw [mul_assoc, mul_assoc, mul_assoc]; exact congrArg (fun u ↦ at_ R * (aq1 R 1 * u)) hxQR) l
  · exact hmid 9 .qy (at_ R * aq1 R 2) (h16_del 9 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (hq1 2) (by decide) hqy_del (by change at_ R * aq1 R 2 * xQ R * eP1 R 7 = at_ R * aq1 R 2 * xQ R; rw [mul_assoc, mul_assoc, mul_assoc]; exact congrArg (fun u ↦ at_ R * (aq1 R 2 * u)) hxQR) l
  · exact hmid 10 .qx (-(at_ R * aq1 R 2)) (h16_del 10 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (by rw [map_neg, hq1 2, neg_zero]) (by decide) hqx_del (by change at_ R * aq1 R 2 * yQ R * eP1 R 7 = -(at_ R * aq1 R 2) * -yQ R; rw [neg_mul, mul_neg, neg_neg, mul_assoc, mul_assoc, mul_assoc]; exact congrArg (fun u ↦ at_ R * (aq1 R 2 * u)) hyQR) l
  · exact hmid 11 .qy (-(at_ R * aV R 0)) (h16_del 11 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (by rw [map_neg, hv0 0, neg_zero]) (by decide) hqy_del (by change -(at_ R * aV R 0 * xQ R) * eP1 R 7 = -(at_ R * aV R 0) * xQ R; rw [neg_mul, neg_mul, mul_assoc, mul_assoc, mul_assoc]; exact congrArg (fun u ↦ -(at_ R * (aV R 0 * u))) hxQR) l
  · exact hmid 12 .qy (-(at_ R * aV R 1)) (h16_del 12 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (by rw [map_neg, hv0 1, neg_zero]) (by decide) hqy_del (by change -(at_ R * aV R 1 * xQ R) * eP1 R 7 = -(at_ R * aV R 1) * xQ R; rw [neg_mul, neg_mul, mul_assoc, mul_assoc, mul_assoc]; exact congrArg (fun u ↦ -(at_ R * (aV R 1 * u))) hxQR) l
  · exact hmid 13 .qy (-(at_ R * aV R 2)) (h16_del 13 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (by rw [map_neg, hv0 2, neg_zero]) (by decide) hqy_del (by change -(at_ R * aV R 2 * xQ R) * eP1 R 7 = -(at_ R * aV R 2) * xQ R; rw [neg_mul, neg_mul, mul_assoc, mul_assoc, mul_assoc]; exact congrArg (fun u ↦ -(at_ R * (aV R 2 * u))) hxQR) l
  · exact hmid 14 .qy (-(at_ R * aV R 3)) (h16_del 14 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (by rw [map_neg, hv0 3, neg_zero]) (by decide) hqy_del (by change -(at_ R * aV R 3 * xQ R) * eP1 R 7 = -(at_ R * aV R 3) * xQ R; rw [neg_mul, neg_mul, mul_assoc, mul_assoc, mul_assoc]; exact congrArg (fun u ↦ -(at_ R * (aV R 3 * u))) hxQR) l
  · exact hmid 15 .qx (at_ R * aV R 3) (h16_del 15 (by omega) (by omega)) (by rintro (⟨⟩ | s) h; rfl; cases s <;> first | rfl | exact absurd rfl h) rfl (hv0 3) (by decide) hqx_del (by change -(at_ R * aV R 3 * yQ R) * eP1 R 7 = (at_ R * aV R 3) * -yQ R; rw [neg_mul, mul_neg, mul_assoc, mul_assoc, mul_assoc]; exact congrArg (fun u ↦ -(at_ R * (aV R 3 * u))) hyQR) l
  · -- j = 16
    have h16z : ∀ i : Fin 17, tri2_1Del (withPin := true) R ⟨16, by decide⟩ i = 0 := fun i ↦ by
      fin_cases i <;> rfl
    rw [Finset.sum_eq_zero fun i _ ↦ by
        exact (congrArg (· * _) (h16z i)).trans (zero_mul _),
      zero_add, Finset.sum_eq_zero fun i _ ↦ by
        rcases i with ⟨⟩ | s
        · exact zero_mul _
        · cases s with
          | qr =>
            rw [show sp2ConeDel R (.inr .qr) l = 0 from by rcases l with ⟨⟩ | t; rfl; cases t <;> rfl, mul_zero]
          | _ => exact zero_mul _]
    rcases l with ⟨⟩ | s
    · simp only [spPhi2Raw, map_zero, smul_zero]
    · cases s <;> simp only [spPhi2Raw, map_zero, eP1_d, smul_zero]

/-- Chain map `shift (cone spPi2) 1 ⟶ push (p1LocVHom R true) p1TestTri2_1`. -/
def spPhi2 (hφ : PredBasicAgree R D H (σ.comp (p1LocUHom R true))) :
    MapData (shift (cone (spPi2 R D H σ hv hφ)) 1)
      (push (p1LocVHom R true) (p1T R (p1TestTri2_1 R true))) where
  φ j i := p1V R (spPhi2Raw R j (i.map id sp2Equiv.symm))
  mem j i := by
    have h := (VSpec.ofHS (spPhi2Raw_spec R j (i.map id sp2Equiv.symm))).mem
    convert h using 2
    rcases i with ⟨⟩ | g
    · rfl
    · obtain ⟨s, rfl⟩ := sp2Equiv.surjective g
      rw [Sum.map_inr, Equiv.symm_apply_apply]
      cases s <;> rfl
  left j i := by
    exact (VSpec.ofHS (spPhi2Raw_spec R j (i.map id sp2Equiv.symm))).left
  right j i := by
    have h := (VSpec.ofHS (spPhi2Raw_spec R j (i.map id sp2Equiv.symm))).right
    rcases i with ⟨⟩ | g
    · exact h
    · obtain ⟨s, rfl⟩ := sp2Equiv.surjective g
      rw [Sum.map_inr, Equiv.symm_apply_apply] at h ⊢
      cases s <;> exact h
  chain j l := by
    let eS : Unit ⊕ SP2Idx ≃ Unit ⊕ { g : SPIdx // g.vert = 2 } := Equiv.sumCongr (.refl Unit) sp2Equiv
    obtain ⟨s, rfl⟩ := eS.surjective l
    rw [← Equiv.sum_comp eS]
    have hmap := congrArg (p1V R) (spPhi2Raw_chain R j s)
    rw [p1V_add, p1V_sum, p1V_zsmul, p1V_sum] at hmap
    have hL1 : ∑ i : Fin 17, p1V R (tri2_1Del R j i) * p1V R (spPhi2Raw R i ((eS s).map id sp2Equiv.symm)) =
        ∑ i : Fin 17, p1V R (tri2_1Del R j i * spPhi2Raw R i s) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [p1V_mul]; cases s <;> simp [eS]
    have hL2 : ((t21D j).negOnePow : ℤ) • (vAlg R).d (p1V R (spPhi2Raw R j ((eS s).map id sp2Equiv.symm))) =
        ((t21D j).negOnePow : ℤ) • p1V R (dP1 R (spPhi2Raw R j s)) := by
      rw [p1V_d]; cases s <;> simp [eS]
    have hR : ∑ i : Unit ⊕ SP2Idx, p1V R (spPhi2Raw R j ((eS i).map id sp2Equiv.symm)) *
          (shift (cone (spPi2 R D H σ hv hφ)) 1).δ (eS i) (eS s) =
        ∑ i : Unit ⊕ SP2Idx, p1V R (spPhi2Raw R j i * sp2ConeDel R i s) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [p1V_mul]; congr 1
        · cases i <;> simp [eS]
        · rcases i with ⟨⟩ | i' <;> rcases s with ⟨⟩ | s'
          · simp [eS, shift, cone, sp2ConeDel, idemVData, idemLeftData, p1V_zero]
          · simp only [eS, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, shift, cone,
              spPi2, sp2ConeDel, Equiv.symm_apply_apply, Int.negOnePow_one, Units.val_neg,
              Units.val_one, neg_one_zsmul, p1V_neg]
          · simp [eS, shift, cone, sp2ConeDel, p1V_zero]
          · simp only [eS, Equiv.sumCongr_apply, Sum.map_inr, shift, cone, sp2ConeDel,
              Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul, neg_neg]
            exact sp2_delta_eq R D H σ hv hφ i' s'
    exact (congrArg₂ (· + ·) hL1 hL2).trans (hmap.trans hR.symm)

private def sp2Copy2 : Fin 12 → Fin 17 ⊕ (Unit ⊕ SP2Idx)
  | ⟨0, _⟩ => .inl 2
  | ⟨1, _⟩ => .inr (.inr (.a 0))
  | ⟨2, _⟩ => .inr (.inr (.a 1))
  | ⟨3, _⟩ => .inl 6
  | ⟨4, _⟩ => .inr (.inr (.b 0))
  | ⟨5, _⟩ => .inr (.inr (.b 1))
  | ⟨6, _⟩ => .inl 10
  | ⟨7, _⟩ => .inr (.inr (.c 0))
  | ⟨8, _⟩ => .inr (.inr (.c 1))
  | ⟨9, _⟩ => .inr (.inr (.c 2))
  | ⟨10, _⟩ => .inl 15
  | ⟨11, _⟩ => .inr (.inr .qx)

private def sp2Copy1 : Fin 12 → Fin 17 ⊕ (Unit ⊕ SP2Idx)
  | ⟨0, _⟩ => .inl 1
  | ⟨1, _⟩ => .inl 3
  | ⟨2, _⟩ => .inl 4
  | ⟨3, _⟩ => .inl 5
  | ⟨4, _⟩ => .inl 7
  | ⟨5, _⟩ => .inl 8
  | ⟨6, _⟩ => .inl 9
  | ⟨7, _⟩ => .inl 11
  | ⟨8, _⟩ => .inl 12
  | ⟨9, _⟩ => .inl 13
  | ⟨10, _⟩ => .inl 14
  | ⟨11, _⟩ => .inr (.inr .qy)

private abbrev SP2SplitIdx := (Unit ⊕ Unit) ⊕ ((Fin 12 ⊕ Fin 12) ⊕ (Unit ⊕ Unit))

private def sp2SplitEquiv : SP2SplitIdx ≃ Fin 17 ⊕ (Unit ⊕ SP2Idx) where
  toFun
    | .inl (.inl ()) => .inl 0
    | .inl (.inr ()) => .inr (.inl ())
    | .inr (.inl (.inl k)) => sp2Copy2 k
    | .inr (.inl (.inr k)) => sp2Copy1 k
    | .inr (.inr (.inl ())) => .inl 16
    | .inr (.inr (.inr ())) => .inr (.inr .qr)
  invFun
    | .inl ⟨0, _⟩ => .inl (.inl ())
    | .inl ⟨1, _⟩ => .inr (.inl (.inr 0))
    | .inl ⟨2, _⟩ => .inr (.inl (.inl 0))
    | .inl ⟨3, _⟩ => .inr (.inl (.inr 1))
    | .inl ⟨4, _⟩ => .inr (.inl (.inr 2))
    | .inl ⟨5, _⟩ => .inr (.inl (.inr 3))
    | .inl ⟨6, _⟩ => .inr (.inl (.inl 3))
    | .inl ⟨7, _⟩ => .inr (.inl (.inr 4))
    | .inl ⟨8, _⟩ => .inr (.inl (.inr 5))
    | .inl ⟨9, _⟩ => .inr (.inl (.inr 6))
    | .inl ⟨10, _⟩ => .inr (.inl (.inl 6))
    | .inl ⟨11, _⟩ => .inr (.inl (.inr 7))
    | .inl ⟨12, _⟩ => .inr (.inl (.inr 8))
    | .inl ⟨13, _⟩ => .inr (.inl (.inr 9))
    | .inl ⟨14, _⟩ => .inr (.inl (.inr 10))
    | .inl ⟨15, _⟩ => .inr (.inl (.inl 10))
    | .inl ⟨16, _⟩ => .inr (.inr (.inl ()))
    | .inr (.inl ()) => .inl (.inr ())
    | .inr (.inr (.a ⟨0, _⟩)) => .inr (.inl (.inl 1))
    | .inr (.inr (.a ⟨1, _⟩)) => .inr (.inl (.inl 2))
    | .inr (.inr (.b ⟨0, _⟩)) => .inr (.inl (.inl 4))
    | .inr (.inr (.b ⟨1, _⟩)) => .inr (.inl (.inl 5))
    | .inr (.inr (.c ⟨0, _⟩)) => .inr (.inl (.inl 7))
    | .inr (.inr (.c ⟨1, _⟩)) => .inr (.inl (.inl 8))
    | .inr (.inr (.c ⟨2, _⟩)) => .inr (.inl (.inl 9))
    | .inr (.inr .qx) => .inr (.inl (.inl 11))
    | .inr (.inr .qy) => .inr (.inl (.inr 11))
    | .inr (.inr .qr) => .inr (.inr (.inr ()))
    | _ => .inl (.inl ())
  left_inv x := by
    rcases x with (⟨⟩ | ⟨⟩) | ((k | k) | (⟨⟩ | ⟨⟩))
    all_goals first | rfl | (fin_cases k <;> rfl)
  right_inv x := by
    rcases x with j | (⟨⟩ | s)
    · fin_cases j <;> rfl
    · rfl
    · cases s with | a k | b k | c k => fin_cases k <;> rfl | _ => rfl

set_option maxHeartbeats 400000 in
/-- `cone (spPi2)` is acyclic via `spPhi2` into `p1TestTri2_1` and two copies of `p1TestTri2_0`. -/
theorem spPi2_acyclic (hφ : PredBasicAgree R D H (σ.comp (p1LocUHom R true))) :
    IsAcyclic (cone (spPi2 R D H σ hv hφ)) := by
  let P21 := push (p1LocVHom R true) (p1T R (p1TestTri2_1 R true))
  let P20 := push (p1LocVHom R true) (p1T R (p1TestTri2_0 R true))
  have hP21 : IsAcyclic P21 := isAcyclic_p1VTest (.inl 8)
  have hP20 : IsAcyclic P20 := isAcyclic_p1VTest (.inl 7)
  let eRaw : Fin 17 ⊕ (Unit ⊕ SP2Idx) ≃ Fin 17 ⊕ (Unit ⊕ { g : SPIdx // g.vert = 2 }) :=
    Equiv.sumCongr (.refl _) (Equiv.sumCongr (.refl _) sp2Equiv)
  let e : SP2SplitIdx ≃ Fin 17 ⊕ (Unit ⊕ { g : SPIdx // g.vert = 2 }) := sp2SplitEquiv.trans eRaw
  let C := cone (spPhi2 R D H σ hv hφ)
  have hC_raw : ∀ x y : Fin 17 ⊕ (Unit ⊕ SP2Idx), C.δ (eRaw x) (eRaw y) =
      p1V R (match x, y with
      | .inl j, .inl l => tri2_1Del R j l
      | .inl j, .inr i => spPhi2Raw R j i
      | .inr _, .inl _ => 0
      | .inr j, .inr i => -sp2ConeDel R j i) := by
    intro x y
    rcases x with j | (⟨⟩ | j) <;> rcases y with l | (⟨⟩ | i)
    · rfl
    · rfl
    · simp [C, cone, spPhi2, eRaw]
    · exact (p1V_zero R).symm
    · simp only [C, cone, shift, eRaw, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        idemVData, idemLeftData, sp2ConeDel, neg_zero, smul_zero, p1V_zero]
    · simp only [C, cone, shift, spPi2, eRaw, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        sp2ConeDel, Equiv.symm_apply_apply, Int.negOnePow_one, Units.val_neg, Units.val_one,
        neg_one_zsmul, neg_neg]
    · exact (p1V_zero R).symm
    · simp only [C, cone, shift, eRaw, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        sp2ConeDel, neg_zero, smul_zero, p1V_zero]
    · simp only [C, cone, shift, eRaw, Equiv.sumCongr_apply, Sum.map_inr, sp2ConeDel,
        Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul, neg_neg]
      rw [p1V_neg]; exact congrArg (-·) (sp2_delta_eq R D H σ hv hφ j i)
  have hC : IsAcyclic C := by
    refine isAcyclic_of_reindex_sp e ?_
    refine isAcyclic_of_sum_split _ ?_ ?_ ?_
    · intro b a
      change C.δ (eRaw (sp2SplitEquiv (.inr b))) (eRaw (sp2SplitEquiv (.inl a))) = 0
      rw [hC_raw]
      have hz : ∀ x : Fin 17 ⊕ (Unit ⊕ SP2Idx), x = sp2SplitEquiv (.inr b) →
          (match x, sp2SplitEquiv (.inl a) with
            | .inl j, .inl l => tri2_1Del R j l | .inl j, .inr i => spPhi2Raw R j i
            | .inr _, .inl _ => 0 | .inr j, .inr i => -sp2ConeDel R j i) = 0 := by
        rintro _ rfl
        rcases b with ((k | k) | (⟨⟩ | ⟨⟩)) <;> rcases a with ⟨⟩ | ⟨⟩
        all_goals try (fin_cases k)
        all_goals first | rfl | exact neg_zero
      rw [hz _ rfl]; exact p1V_zero R
    · refine isAcyclic_pair1 _ 1 rfl rfl ?_ ?_
      · change C.δ (eRaw (.inr (.inl ()))) (eRaw (.inl 0)) = 0; rw [hC_raw]; exact p1V_zero R
      · change C.δ (eRaw (.inl 0)) (eRaw (.inr (.inl ()))) = (1 : ℤ) • eV R 2
        rw [hC_raw, one_zsmul]; rfl
    · refine isAcyclic_of_sum_split _ ?_ ?_ ?_
      · intro b a
        change C.δ (eRaw (sp2SplitEquiv (.inr (.inr b)))) (eRaw (sp2SplitEquiv (.inr (.inl a)))) = 0
        rw [hC_raw]
        have hz : (match sp2SplitEquiv (.inr (.inr b)), sp2SplitEquiv (.inr (.inl a)) with
            | .inl j, .inl l => tri2_1Del R j l | .inl j, .inr i => spPhi2Raw R j i
            | .inr _, .inl _ => 0 | .inr j, .inr i => -sp2ConeDel R j i) = 0 := by
          rcases b with ⟨⟩ | ⟨⟩ <;> rcases a with k | k
          all_goals fin_cases k
          all_goals first | rfl | exact neg_zero
        rw [hz]; exact p1V_zero R
      · refine isAcyclic_of_sum_split _ ?_ ?_ ?_
        · intro b a
          change C.δ (eRaw (sp2Copy1 b)) (eRaw (sp2Copy2 a)) = 0
          rw [hC_raw]
          have hz : (match sp2Copy1 b, sp2Copy2 a with
              | .inl j, .inl l => tri2_1Del R j l | .inl j, .inr i => spPhi2Raw R j i
              | .inr _, .inl _ => 0 | .inr j, .inr i => -sp2ConeDel R j i) = 0 := by
            fin_cases b <;> fin_cases a <;> first | rfl | exact neg_zero
          rw [hz]; exact p1V_zero R
        · let ε₂ : Fin 12 → ℤˣ := fun i ↦ if i.1 = 0 then 1 else -1
          refine isAcyclic_of_congr (T₁ := changeSign (shift P20 (-1)) ε₂)
            (fun (i : Fin 12) ↦ by fin_cases i <;> rfl) (fun (i : Fin 12) ↦ by fin_cases i <;> rfl)
            (fun (j i : Fin 12) ↦ ?_) (isAcyclic_changeSign ε₂ (isAcyclic_shift (-1) hP20))
          change ((ε₂ j * ε₂ i : ℤˣ) : ℤ) • ((-1 : ℤ).negOnePow : ℤ) •
            p1V R (if j.1 = 0 ∧ i.1 = 11 then ar2 R else if j.1 = 0 then tri2_0In R i.1
              else if i.1 = 11 then tri2_0Out R j.1 else 0) = C.δ (eRaw (sp2Copy2 j)) (eRaw (sp2Copy2 i))
          rw [hC_raw, show ((-1 : ℤ).negOnePow : ℤ) = -1 by decide, smul_smul, ← p1V_zsmul]
          congr 1
          rcases j with ⟨j, hj_lt⟩; rcases i with ⟨i, hi_lt⟩
          by_cases hj : j = 0
          · subst hj; interval_cases i <;>
              simp [ε₂, sp2Copy2, tri2_0In, tri2_0Out, tri2_1Del, tri2_1In2, spPhi2Raw, sp2ConeDel, sp2DeltaRaw]
          · by_cases hi : i = 11
            · subst hi; interval_cases j <;>
                first | omega
                      | simp [ε₂, sp2Copy2, tri2_0In, tri2_0Out, tri2_1Del, tri2_1In2, spPhi2Raw, sp2ConeDel, sp2DeltaRaw]
            · simp only [hj, hi, false_and, ↓reduceIte, smul_zero]
              interval_cases j <;> interval_cases i <;>
                first | omega | rfl | exact neg_zero.symm
        · let ε₁ : Fin 12 → ℤˣ := fun i ↦ if i.1 = 0 ∨ i.1 = 11 then 1 else -1
          refine isAcyclic_of_congr (T₁ := changeSign (shift P20 (-1)) ε₁)
            (fun (i : Fin 12) ↦ by fin_cases i <;> rfl) (fun (i : Fin 12) ↦ by fin_cases i <;> rfl)
            (fun (j i : Fin 12) ↦ ?_) (isAcyclic_changeSign ε₁ (isAcyclic_shift (-1) hP20))
          change ((ε₁ j * ε₁ i : ℤˣ) : ℤ) • ((-1 : ℤ).negOnePow : ℤ) •
            p1V R (if j.1 = 0 ∧ i.1 = 11 then ar2 R else if j.1 = 0 then tri2_0In R i.1
              else if i.1 = 11 then tri2_0Out R j.1 else 0) = C.δ (eRaw (sp2Copy1 j)) (eRaw (sp2Copy1 i))
          rw [hC_raw, show ((-1 : ℤ).negOnePow : ℤ) = -1 by decide, smul_smul, ← p1V_zsmul]
          congr 1
          rcases j with ⟨j, hj_lt⟩; rcases i with ⟨i, hi_lt⟩
          by_cases hj : j = 0
          · subst hj; interval_cases i <;>
              simp [ε₁, sp2Copy1, tri2_0In, tri2_0Out, tri2_1Del, tri2_1In1, spPhi2Raw, sp2ConeDel, sp2DeltaRaw]
          · by_cases hi : i = 11
            · subst hi; interval_cases j <;>
                first | omega
                      | simp [ε₁, sp2Copy1, tri2_0In, tri2_0Out, tri2_1Del, tri2_1In1, spPhi2Raw, sp2ConeDel, sp2DeltaRaw]
            · simp only [hj, hi, false_and, ↓reduceIte, smul_zero]
              interval_cases j <;> interval_cases i <;>
                first | omega | rfl | exact neg_zero.symm
      · refine isAcyclic_pair1 _ 1 rfl rfl ?_ ?_
        · change C.δ (eRaw (.inr (.inr .qr))) (eRaw (.inl 16)) = 0; rw [hC_raw]; exact p1V_zero R
        · change C.δ (eRaw (.inl 16)) (eRaw (.inr (.inr .qr))) = (1 : ℤ) • eV R 7
          rw [hC_raw, one_zsmul]; rfl
  have hS : IsAcyclic (shift (cone (spPi2 R D H σ hv hφ)) 1) :=
    isAcyclic_of_cone (spPhi2 R D H σ hv hφ) hP21 hC
  exact isAcyclic_of_congr (T₁ := shift (shift (cone (spPi2 R D H σ hv hφ)) 1) (-1))
    (fun _ ↦ by dsimp [shift]; ring) (fun _ ↦ rfl)
    (fun _ _ ↦ by dsimp [shift]; rw [smul_smul]; simp) (isAcyclic_shift (-1) hS)

end Vertex2

/-! ## Section 5: The 8 vertex cocycles `ηVertSP` and 8 acyclic cones -/

section EightVertices

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)
  (σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))) (hv : spDiagHyp R D σ)
  (hφ : PredBasicAgree R D H (σ.comp (p1LocUHom R true)))

/-- Bundled section data for `spPi2` (`v = 2`) and `spPi3` (`v = 3`). -/
def spSec2 (g : { g : SPIdx // g.vert = 2 }) : (vAlg R).A :=
  (exists_section_of_acyclic_cone (spPi2 R D H σ hv hφ) (spPi2_acyclic R D H σ hv hφ)).choose g

def spHom2 : (vAlg R).A :=
  (exists_section_of_acyclic_cone (spPi2 R D H σ hv hφ) (spPi2_acyclic R D H σ hv hφ)).choose_spec.choose

lemma spSec2_spec :
    (∀ g, spSec2 R D H σ hv hφ g ∈ (vAlg R).grading (0 - (spVertSub R D σ hv 2).deg g)) ∧
    (∀ g, (spVertSub R D σ hv 2).f g * spSec2 R D H σ hv hφ g = spSec2 R D H σ hv hφ g) ∧
    (∀ g, spSec2 R D H σ hv hφ g * eV R 2 = spSec2 R D H σ hv hφ g) ∧
    (∀ g, ∑ i, (spVertSub R D σ hv 2).δ g i * spSec2 R D H σ hv hφ i +
      sgn (spVertSub R D σ hv 2) g • (vAlg R).d (spSec2 R D H σ hv hφ g) = 0) ∧
    spHom2 R D H σ hv hφ ∈ (vAlg R).grading (-1) ∧
    eV R 2 * spHom2 R D H σ hv hφ = spHom2 R D H σ hv hφ ∧
    spHom2 R D H σ hv hφ * eV R 2 = spHom2 R D H σ hv hφ ∧
    (∑ g, (spPi2 R D H σ hv hφ).φ () g * spSec2 R D H σ hv hφ g +
      (vAlg R).d (spHom2 R D H σ hv hφ) = eV R 2) := by
  obtain ⟨hmem, hL, hR, hd, hs1, hs2, hs3, hsec, _⟩ :=
    (exists_section_of_acyclic_cone (spPi2 R D H σ hv hφ) (spPi2_acyclic R D H σ hv hφ)).choose_spec.choose_spec
  exact ⟨hmem, hL, hR, hd, hs1, hs2, hs3, hsec⟩

def spSec3 (g : { g : SPIdx // g.vert = 3 }) : (vAlg R).A :=
  (exists_section_of_acyclic_cone (spPi3 R D H σ hv hφ) (spPi3_acyclic R D H σ hv hφ)).choose g

def spHom3 : (vAlg R).A :=
  (exists_section_of_acyclic_cone (spPi3 R D H σ hv hφ) (spPi3_acyclic R D H σ hv hφ)).choose_spec.choose

lemma spSec3_spec :
    (∀ g, spSec3 R D H σ hv hφ g ∈ (vAlg R).grading (0 - (spVertSub R D σ hv 3).deg g)) ∧
    (∀ g, (spVertSub R D σ hv 3).f g * spSec3 R D H σ hv hφ g = spSec3 R D H σ hv hφ g) ∧
    (∀ g, spSec3 R D H σ hv hφ g * eV R 3 = spSec3 R D H σ hv hφ g) ∧
    (∀ g, ∑ i, (spVertSub R D σ hv 3).δ g i * spSec3 R D H σ hv hφ i +
      sgn (spVertSub R D σ hv 3) g • (vAlg R).d (spSec3 R D H σ hv hφ g) = 0) ∧
    spHom3 R D H σ hv hφ ∈ (vAlg R).grading (-1) ∧
    eV R 3 * spHom3 R D H σ hv hφ = spHom3 R D H σ hv hφ ∧
    spHom3 R D H σ hv hφ * eV R 3 = spHom3 R D H σ hv hφ ∧
    (∑ g, (spPi3 R D H σ hv hφ).φ () g * spSec3 R D H σ hv hφ g +
      (vAlg R).d (spHom3 R D H σ hv hφ) = eV R 3) := by
  obtain ⟨hmem, hL, hR, hd, hs1, hs2, hs3, hsec, _⟩ :=
    (exists_section_of_acyclic_cone (spPi3 R D H σ hv hφ) (spPi3_acyclic R D H σ hv hφ)).choose_spec.choose_spec
  exact ⟨hmem, hL, hR, hd, hs1, hs2, hs3, hsec⟩

/-- Reusable lift lemma for vertex `2` (`R₀`) cocycles whose `spPi2`-image is `d w`. -/
theorem spExistsLift2 {r : Fin 8} {m : ℤ} {z : (module (spData R D σ hv)).M}
    (hz_mem : z ∈ (module (spData R D σ hv)).grading (m + 1))
    (hz_left : ∀ g : SPIdx, g.vert ≠ 2 → ent (spData R D σ hv) z g = 0)
    (hz_right : ∀ g : SPIdx, ent (spData R D σ hv) z g * eV R r = ent (spData R D σ hv) z g)
    (hz_d : (module (spData R D σ hv)).d z = 0)
    (w : (vAlg R).A) (hw_mem : w ∈ (vAlg R).grading m) (hw_L : eV R 2 * w = w) (hw_R : w * eV R r = w)
    (hπz : ∑ i : { g : SPIdx // g.vert = 2 }, (spPi2 R D H σ hv hφ).φ () i * ent (spData R D σ hv) z i.1 =
      (vAlg R).d w) :
    ∃ u ∈ (module (spData R D σ hv)).grading m,
      (∀ g : SPIdx, g.vert ≠ 2 → ent (spData R D σ hv) u g = 0) ∧
      (∀ g : SPIdx, ent (spData R D σ hv) u g * eV R r = ent (spData R D σ hv) u g) ∧
      (module (spData R D σ hv)).d u = z := by
  obtain ⟨u, hu_mem, hu_L, hu_R, hu_d⟩ := exists_d_eq_of_acyclic_cone (spPi2 R D H σ hv hφ)
    (spPi2_acyclic R D H σ hv hφ) (fun g ↦ ent (spData R D σ hv) z g.1)
    (fun g ↦ hz_mem g.1) (fun g ↦ f_ent _ z g.1) (fun g ↦ hz_right g.1)
    (fun g ↦ by
      have h := congrArg (fun a ↦ ent (spData R D σ hv) a g.1) hz_d
      rw [ent_d] at h
      rwa [sum_subtype_of_zero (fun i : SPIdx ↦ i.vert = 2) _ fun i hi ↦ by rw [hz_left i hi, mul_zero]] at h)
    w hw_mem hw_L hw_R hπz
  let uM : (module (spData R D σ hv)).M :=
    (⟨fun g ↦ if hg : g.vert = 2 then u ⟨g, hg⟩ else 0, fun g ↦ by
      dsimp only; split_ifs with hg
      · exact hu_L ⟨g, hg⟩
      · exact mul_zero _⟩ : sub (spData R D σ hv))
  refine ⟨uM, fun g ↦ by
      change (if hg : g.vert = 2 then u ⟨g, hg⟩ else 0) ∈ _; split_ifs with hg
      · exact hu_mem ⟨g, hg⟩
      · exact Submodule.zero_mem _,
    fun g hg ↦ dif_neg hg,
    fun g ↦ by
      change (if hg : g.vert = 2 then u ⟨g, hg⟩ else 0) * eV R r = (if hg : g.vert = 2 then u ⟨g, hg⟩ else 0); split_ifs with hg
      · exact hu_R ⟨g, hg⟩
      · exact zero_mul _,
    ent_ext _ (funext fun g ↦ ?_)⟩
  rw [ent_d]
  by_cases hg : g.vert = 2
  · rw [sum_subtype_of_zero (fun i : SPIdx ↦ i.vert = 2) _ fun i hi ↦ by
      change _ * (if h : i.vert = 2 then u ⟨i, h⟩ else 0) = 0; rw [dif_neg hi, mul_zero]]
    exact (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ by
        change (spData R D σ hv).δ g i.1 * (if h : i.1.vert = 2 then u ⟨i.1, h⟩ else 0) = (spData R D σ hv).δ g i.1 * u i
        rw [dite_eq_left i.2])
      (by change sgn (spData R D σ hv) g • (vAlg R).d (if h : g.vert = 2 then u ⟨g, h⟩ else 0) = sgn (spData R D σ hv) g • (vAlg R).d (u ⟨g, hg⟩)
          rw [dite_eq_left hg])).trans
      (hu_d ⟨g, hg⟩)
  · rw [hz_left g hg, Finset.sum_eq_zero fun i _ ↦ ?_, zero_add]
    · change _ • (vAlg R).d (if h : g.vert = 2 then u ⟨g, h⟩ else 0) = 0; rw [dif_neg hg, map_zero, smul_zero]
    · by_cases hi : i.vert = 2
      · rw [p1Diag_delta_eq_zero_of_ne_vert (spData R D σ hv) (spRho R D σ hv) SPIdx.vert
          (spRho_idem R D σ hv) (by omega), zero_mul]
      · change _ * (if h : i.vert = 2 then u ⟨i, h⟩ else 0) = 0; rw [dif_neg hi, mul_zero]

/-- Reusable lift lemma for vertex `3` (`R₁`) cocycles whose `spPi3`-image is `d w`. -/
theorem spExistsLift3 {r : Fin 8} {m : ℤ} {z : (module (spData R D σ hv)).M}
    (hz_mem : z ∈ (module (spData R D σ hv)).grading (m + 1))
    (hz_left : ∀ g : SPIdx, g.vert ≠ 3 → ent (spData R D σ hv) z g = 0)
    (hz_right : ∀ g : SPIdx, ent (spData R D σ hv) z g * eV R r = ent (spData R D σ hv) z g)
    (hz_d : (module (spData R D σ hv)).d z = 0)
    (w : (vAlg R).A) (hw_mem : w ∈ (vAlg R).grading m) (hw_L : eV R 3 * w = w) (hw_R : w * eV R r = w)
    (hπz : ∑ i : { g : SPIdx // g.vert = 3 }, (spPi3 R D H σ hv hφ).φ () i * ent (spData R D σ hv) z i.1 =
      (vAlg R).d w) :
    ∃ u ∈ (module (spData R D σ hv)).grading m,
      (∀ g : SPIdx, g.vert ≠ 3 → ent (spData R D σ hv) u g = 0) ∧
      (∀ g : SPIdx, ent (spData R D σ hv) u g * eV R r = ent (spData R D σ hv) u g) ∧
      (module (spData R D σ hv)).d u = z := by
  obtain ⟨u, hu_mem, hu_L, hu_R, hu_d⟩ := exists_d_eq_of_acyclic_cone (spPi3 R D H σ hv hφ)
    (spPi3_acyclic R D H σ hv hφ) (fun g ↦ ent (spData R D σ hv) z g.1)
    (fun g ↦ hz_mem g.1) (fun g ↦ f_ent _ z g.1) (fun g ↦ hz_right g.1)
    (fun g ↦ by
      have h := congrArg (fun a ↦ ent (spData R D σ hv) a g.1) hz_d
      rw [ent_d] at h
      rwa [sum_subtype_of_zero (fun i : SPIdx ↦ i.vert = 3) _ fun i hi ↦ by rw [hz_left i hi, mul_zero]] at h)
    w hw_mem hw_L hw_R hπz
  let uM : (module (spData R D σ hv)).M :=
    (⟨fun g ↦ if hg : g.vert = 3 then u ⟨g, hg⟩ else 0, fun g ↦ by
      dsimp only; split_ifs with hg
      · exact hu_L ⟨g, hg⟩
      · exact mul_zero _⟩ : sub (spData R D σ hv))
  refine ⟨uM, fun g ↦ by
      change (if hg : g.vert = 3 then u ⟨g, hg⟩ else 0) ∈ _; split_ifs with hg
      · exact hu_mem ⟨g, hg⟩
      · exact Submodule.zero_mem _,
    fun g hg ↦ dif_neg hg,
    fun g ↦ by
      change (if hg : g.vert = 3 then u ⟨g, hg⟩ else 0) * eV R r = (if hg : g.vert = 3 then u ⟨g, hg⟩ else 0); split_ifs with hg
      · exact hu_R ⟨g, hg⟩
      · exact zero_mul _,
    ent_ext _ (funext fun g ↦ ?_)⟩
  rw [ent_d]
  by_cases hg : g.vert = 3
  · rw [sum_subtype_of_zero (fun i : SPIdx ↦ i.vert = 3) _ fun i hi ↦ by
      change _ * (if h : i.vert = 3 then u ⟨i, h⟩ else 0) = 0; rw [dif_neg hi, mul_zero]]
    exact (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ by
        change (spData R D σ hv).δ g i.1 * (if h : i.1.vert = 3 then u ⟨i.1, h⟩ else 0) = (spData R D σ hv).δ g i.1 * u i
        rw [dite_eq_left i.2])
      (by change sgn (spData R D σ hv) g • (vAlg R).d (if h : g.vert = 3 then u ⟨g, h⟩ else 0) = sgn (spData R D σ hv) g • (vAlg R).d (u ⟨g, hg⟩)
          rw [dite_eq_left hg])).trans
      (hu_d ⟨g, hg⟩)
  · rw [hz_left g hg, Finset.sum_eq_zero fun i _ ↦ ?_, zero_add]
    · change _ • (vAlg R).d (if h : g.vert = 3 then u ⟨g, h⟩ else 0) = 0; rw [dif_neg hg, map_zero, smul_zero]
    · by_cases hi : i.vert = 3
      · rw [p1Diag_delta_eq_zero_of_ne_vert (spData R D σ hv) (spRho R D σ hv) SPIdx.vert
          (spRho_idem R D σ hv) (by omega), zero_mul]
      · change _ * (if h : i.vert = 3 then u ⟨i, h⟩ else 0) = 0; rw [dif_neg hi, mul_zero]

/-- Entry function for the 8 canonical degree-`0` vertex cocycles `ηVertSP`. -/
def ηVertSPEnt (v : Fin 8) (g : SPIdx) : (vAlg R).A :=
  match v.1 with
  | 0 => if g = mkSP .p0r .p1r then -eV R 0 else 0
  | 1 => if g = mkSP .p1 .p0 then eV R 1 else 0
  | 2 => if hg : g.vert = 2 then spSec2 R D H σ hv hφ ⟨g, hg⟩ else 0
  | 3 => if hg : g.vert = 3 then spSec3 R D H σ hv hφ ⟨g, hg⟩ else 0
  | 4 => if g = mkSP .e .e then eV R 4 else 0
  | 5 => if g = mkSP .h .h then eV R 5 else 0
  | 6 => if g = mkSP .q0 .q1 then eV R 6 else 0
  | _ => if g = mkSP .q1r .q0r then -eV R 7
         else if g = mkSP .q1x .q1 then p1V R (xQ R)
         else if g = mkSP .q1y .q1 then p1V R (yQ R)
         else 0

/-- The 8 canonical degree-`0` vertex cocycles `eV R v → spData` for `Succ ∘ Pred`. -/
def ηVertSP (v : Fin 8) : (module (spData R D σ hv)).M :=
  (⟨ηVertSPEnt R D H σ hv hφ v, fun g ↦ by
    change (spData R D σ hv).f g * ηVertSPEnt R D H σ hv hφ v g = ηVertSPEnt R D H σ hv hφ v g
    rcases v with ⟨v, hv'⟩; interval_cases v
    · by_cases h : g = mkSP .p0r .p1r
      · subst h; simp only [ηVertSPEnt, ↓reduceIte]; change eV R 0 * -eV R 0 = -eV R 0; rw [mul_neg, eV_idem_sp]
      · simp [ηVertSPEnt, h]
    · by_cases h : g = mkSP .p1 .p0
      · subst h; simp only [ηVertSPEnt, ↓reduceIte]; exact eV_idem_sp 1
      · simp [ηVertSPEnt, h]
    · by_cases h : g.vert = 2
      · simp only [ηVertSPEnt, h, ↓reduceDIte]; exact (spSec2_spec R D H σ hv hφ).2.1 ⟨g, h⟩
      · simp [ηVertSPEnt, h]
    · by_cases h : g.vert = 3
      · simp only [ηVertSPEnt, h, ↓reduceDIte]; exact (spSec3_spec R D H σ hv hφ).2.1 ⟨g, h⟩
      · simp [ηVertSPEnt, h]
    · by_cases h : g = mkSP .e .e
      · subst h; simp only [ηVertSPEnt, ↓reduceIte]; exact eV_idem_sp 4
      · simp [ηVertSPEnt, h]
    · by_cases h : g = mkSP .h .h
      · subst h; simp only [ηVertSPEnt, ↓reduceIte]; exact eV_idem_sp 5
      · simp [ηVertSPEnt, h]
    · by_cases h : g = mkSP .q0 .q1
      · subst h; simp only [ηVertSPEnt, ↓reduceIte]; exact eV_idem_sp 6
      · simp [ηVertSPEnt, h]
    · by_cases h1 : g = mkSP .q1r .q0r
      · subst h1; simp only [ηVertSPEnt, ↓reduceIte]; change eV R 7 * -eV R 7 = -eV R 7; rw [mul_neg, eV_idem_sp]
      · by_cases h2 : g = mkSP .q1x .q1
        · subst h2; simp only [ηVertSPEnt, h1, ↓reduceIte]; exact (VSpec.ofC0 (c0_xQ R)).left
        · by_cases h3 : g = mkSP .q1y .q1
          · subst h3; simp only [ηVertSPEnt, h1, h2, ↓reduceIte]; exact (VSpec.ofC0 (c0_yQ R)).left
          · simp [ηVertSPEnt, h1, h2, h3]⟩ : sub (spData R D σ hv))

theorem ηVertSP_mem (v : Fin 8) : ηVertSP R D H σ hv hφ v ∈ (module (spData R D σ hv)).grading 0 := by
  intro g; change ηVertSPEnt R D H σ hv hφ v g ∈ (vAlg R).grading (0 - (spData R D σ hv).deg g)
  rcases v with ⟨v, hv'⟩; interval_cases v
  · by_cases h : g = mkSP .p0r .p1r
    · subst h; exact neg_mem (eV_mem_sp 0)
    · simp [ηVertSPEnt, h]
  · by_cases h : g = mkSP .p1 .p0
    · subst h; exact eV_mem_sp 1
    · simp [ηVertSPEnt, h]
  · by_cases h : g.vert = 2
    · simp only [ηVertSPEnt, h, ↓reduceDIte]; exact (spSec2_spec R D H σ hv hφ).1 ⟨g, h⟩
    · simp [ηVertSPEnt, h]
  · by_cases h : g.vert = 3
    · simp only [ηVertSPEnt, h, ↓reduceDIte]; exact (spSec3_spec R D H σ hv hφ).1 ⟨g, h⟩
    · simp [ηVertSPEnt, h]
  · by_cases h : g = mkSP .e .e
    · subst h; exact eV_mem_sp 4
    · simp [ηVertSPEnt, h]
  · by_cases h : g = mkSP .h .h
    · subst h; exact eV_mem_sp 5
    · simp [ηVertSPEnt, h]
  · by_cases h : g = mkSP .q0 .q1
    · subst h; exact eV_mem_sp 6
    · simp [ηVertSPEnt, h]
  · by_cases h1 : g = mkSP .q1r .q0r
    · subst h1; exact neg_mem (eV_mem_sp 7)
    · by_cases h2 : g = mkSP .q1x .q1
      · subst h2; exact (VSpec.ofC0 (c0_xQ R)).mem
      · by_cases h3 : g = mkSP .q1y .q1
        · subst h3; exact (VSpec.ofC0 (c0_yQ R)).mem
        · simp [ηVertSPEnt, h1, h2, h3]

theorem ηVertSP_left (v : Fin 8) (g : SPIdx) (hg : g.vert ≠ v) :
    ent (spData R D σ hv) (ηVertSP R D H σ hv hφ v) g = 0 := by
  change ηVertSPEnt R D H σ hv hφ v g = 0
  rcases v with ⟨v, hv'⟩; interval_cases v
  · by_cases h : g = mkSP .p0r .p1r
    · subst h; exact absurd rfl hg
    · simp [ηVertSPEnt, h]
  · by_cases h : g = mkSP .p1 .p0
    · subst h; exact absurd rfl hg
    · simp [ηVertSPEnt, h]
  · by_cases h : g.vert = 2
    · exact absurd h hg
    · simp [ηVertSPEnt, h]
  · by_cases h : g.vert = 3
    · exact absurd h hg
    · simp [ηVertSPEnt, h]
  · by_cases h : g = mkSP .e .e
    · subst h; exact absurd rfl hg
    · simp [ηVertSPEnt, h]
  · by_cases h : g = mkSP .h .h
    · subst h; exact absurd rfl hg
    · simp [ηVertSPEnt, h]
  · by_cases h : g = mkSP .q0 .q1
    · subst h; exact absurd rfl hg
    · simp [ηVertSPEnt, h]
  · by_cases h1 : g = mkSP .q1r .q0r
    · subst h1; exact absurd rfl hg
    · by_cases h2 : g = mkSP .q1x .q1
      · subst h2; exact absurd rfl hg
      · by_cases h3 : g = mkSP .q1y .q1
        · subst h3; exact absurd rfl hg
        · simp [ηVertSPEnt, h1, h2, h3]

theorem ηVertSP_right (v : Fin 8) :
    (module (spData R D σ hv)).rmodule.smul
      (op ((p1LocVHom R true).toAlgebraHom (eP1 (withPin := true) R v)))
      (ηVertSP R D H σ hv hφ v) = ηVertSP R D H σ hv hφ v := by
  refine ent_ext _ (funext fun g ↦ ?_)
  change ηVertSPEnt R D H σ hv hφ v g * eV R v = ηVertSPEnt R D H σ hv hφ v g
  rcases v with ⟨v, hv'⟩; interval_cases v
  · by_cases h : g = mkSP .p0r .p1r
    · simp only [ηVertSPEnt, h, ↓reduceIte]; change -eV R 0 * eV R 0 = -eV R 0; rw [neg_mul, eV_idem_sp]
    · simp [ηVertSPEnt, h]
  · by_cases h : g = mkSP .p1 .p0
    · simp only [ηVertSPEnt, h, ↓reduceIte]; exact eV_idem_sp 1
    · simp [ηVertSPEnt, h]
  · by_cases h : g.vert = 2
    · simp only [ηVertSPEnt, h, ↓reduceDIte]; exact (spSec2_spec R D H σ hv hφ).2.2.1 ⟨g, h⟩
    · simp [ηVertSPEnt, h]
  · by_cases h : g.vert = 3
    · simp only [ηVertSPEnt, h, ↓reduceDIte]; exact (spSec3_spec R D H σ hv hφ).2.2.1 ⟨g, h⟩
    · simp [ηVertSPEnt, h]
  · by_cases h : g = mkSP .e .e
    · simp only [ηVertSPEnt, h, ↓reduceIte]; exact eV_idem_sp 4
    · simp [ηVertSPEnt, h]
  · by_cases h : g = mkSP .h .h
    · simp only [ηVertSPEnt, h, ↓reduceIte]; exact eV_idem_sp 5
    · simp [ηVertSPEnt, h]
  · by_cases h : g = mkSP .q0 .q1
    · simp only [ηVertSPEnt, h, ↓reduceIte]; exact eV_idem_sp 6
    · simp [ηVertSPEnt, h]
  · by_cases h1 : g = mkSP .q1r .q0r
    · simp only [ηVertSPEnt, h1, ↓reduceIte]; change -eV R 7 * eV R 7 = -eV R 7; rw [neg_mul, eV_idem_sp]
    · by_cases h2 : g = mkSP .q1x .q1
      · simp only [ηVertSPEnt, h1, h2, ↓reduceIte]; exact (VSpec.ofC0 (c0_xQ R)).right
      · by_cases h3 : g = mkSP .q1y .q1
        · simp only [ηVertSPEnt, h1, h2, h3, ↓reduceIte]; exact (VSpec.ofC0 (c0_yQ R)).right
        · simp [ηVertSPEnt, h1, h2, h3]

lemma sp0_delta (hφ : PredBasicAgree R D H (σ.comp (p1LocUHom R true)))
    (g h : SPIdx) (hg : g.vert = 0) (hh : h.vert = 0) :
    (spData R D σ hv).δ g h =
      if g = mkSP .p0x .p0 ∧ h = mkSP .p0r .p1y then eV R 1
      else if g = mkSP .p0y .p0 ∧ h = mkSP .p0r .p1x then -eV R 1
      else if g = mkSP .p0r .p1r ∧ h = mkSP .p0r .p1x then -p1V R (yP R)
      else if g = mkSP .p0r .p1r ∧ h = mkSP .p0r .p1y then p1V R (xP R)
      else 0 := by
  have hyP : ∀ b b' : PredIdx, pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (yP R)) b b' =
      if b = .p0 ∧ b' = .p1y then eV R 1 else 0 := fun b b' ↦ by
    rw [hφ.yP, predYP, val_pSingle_spec R (a := .p0) (b := .p1y) (eV_spec R 1)]
  have hxP : ∀ b b' : PredIdx, pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (-xP R)) b b' =
      if b = .p0 ∧ b' = .p1x then -eV R 1 else 0 := fun b b' ↦ by
    rw [map_neg, hφ.xP, predXP, pVal_neg, val_pSingle_spec R (a := .p0) (b := .p1x) (eV_spec R 1), apply_ite Neg.neg, neg_zero]
  rcases g with ⟨⟨a, b⟩, hab⟩; rcases h with ⟨⟨a', b'⟩, hab'⟩
  cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hg; done)
  all_goals cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
  all_goals cases a' <;> try (simp [SPIdx.vert, SuccIdx.vert] at hh; done)
  all_goals cases b' <;> try (simp [SuccIdx.base, PredIdx.vert] at hab'; done)
  all_goals first
    | (rw [sp_δ_eq_a]; simp [p1PredDelta, mkSP])
    | (rw [sp_δ_ne (by decide)]; exact (hyP _ _).trans (by simp [mkSP]))
    | (rw [sp_δ_ne (by decide)]; exact (hxP _ _).trans (by simp [mkSP]))
    | (rw [sp_δ_ne (by decide), show p1SuccDelta R true _ _ = 0 from rfl, map_zero]; simp [mkSP]; rfl)

lemma sp7_delta (hφ : PredBasicAgree R D H (σ.comp (p1LocUHom R true)))
    (g h : SPIdx) (hg : g.vert = 7) (hh : h.vert = 7) :
    (spData R D σ hv).δ g h =
      if g = mkSP .q1r .q0x ∧ h = mkSP .q1r .q0r then -p1V R (yQ R)
      else if g = mkSP .q1r .q0y ∧ h = mkSP .q1r .q0r then p1V R (xQ R)
      else if g = mkSP .q1r .q0y ∧ h = mkSP .q1x .q1 then eV R 6
      else if g = mkSP .q1r .q0x ∧ h = mkSP .q1y .q1 then -eV R 6
      else 0 := by
  have hyQ : ∀ b b' : PredIdx, pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (yQ R)) b b' =
      if b = .q0y ∧ b' = .q1 then eV R 6 else 0 := fun b b' ↦ by
    rw [hφ.yQ, predYQ, val_pSingle_spec R (a := .q0y) (b := .q1) (eV_spec R 6)]
  have hxQ : ∀ b b' : PredIdx, pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (-xQ R)) b b' =
      if b = .q0x ∧ b' = .q1 then -eV R 6 else 0 := fun b b' ↦ by
    rw [map_neg, hφ.xQ, predXQ, pVal_neg, val_pSingle_spec R (a := .q0x) (b := .q1) (eV_spec R 6), apply_ite Neg.neg, neg_zero]
  rcases g with ⟨⟨a, b⟩, hab⟩; rcases h with ⟨⟨a', b'⟩, hab'⟩
  cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hg; done)
  all_goals cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
  all_goals cases a' <;> try (simp [SPIdx.vert, SuccIdx.vert] at hh; done)
  all_goals cases b' <;> try (simp [SuccIdx.base, PredIdx.vert] at hab'; done)
  all_goals first
    | (rw [sp_δ_eq_a]; simp [p1PredDelta, mkSP])
    | (rw [sp_δ_ne (by decide)]; exact (hyQ _ _).trans (by simp [mkSP]))
    | (rw [sp_δ_ne (by decide)]; exact (hxQ _ _).trans (by simp [mkSP]))
    | (rw [sp_δ_ne (by decide), show p1SuccDelta R true _ _ = 0 from rfl, map_zero]; simp [mkSP]; rfl)

theorem ηVertSP_d (v : Fin 8) : (module (spData R D σ hv)).d (ηVertSP R D H σ hv hφ v) = 0 := by
  refine ent_ext _ (funext fun g ↦ ?_)
  rw [ent_d]
  by_cases hg : g.vert = v
  · rw [sum_subtype_of_zero (fun i : SPIdx ↦ i.vert = v) _ fun i hi ↦ by
      rw [ηVertSP_left R D H σ hv hφ v i hi, mul_zero]]
    rcases v with ⟨v, hv'⟩; interval_cases v
    · have hd0 : (vAlg R).d (ent (spData R D σ hv) (ηVertSP R D H σ hv hφ ⟨0, hv'⟩) g) = 0 := by
        change (vAlg R).d (if g = mkSP .p0r .p1r then -eV R 0 else 0) = 0
        split_ifs <;> simp [eV_d_sp]
      rw [hd0, smul_zero, add_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by
        by_cases hi : i.1 = mkSP .p0r .p1r
        · change (spData R D σ hv).δ g i.1 * (if i.1 = mkSP .p0r .p1r then -eV R 0 else 0) = 0
          rw [hi, sp0_delta R D H σ hv hφ g (mkSP .p0r .p1r) hg rfl]; simp [mkSP]
        · change _ * (if i.1 = mkSP .p0r .p1r then -eV R 0 else 0) = 0; rw [ite_eq_right hi, mul_zero]
    · have hd0 : (vAlg R).d (ent (spData R D σ hv) (ηVertSP R D H σ hv hφ ⟨1, hv'⟩) g) = 0 := by
        change (vAlg R).d (if g = mkSP .p1 .p0 then eV R 1 else 0) = 0
        split_ifs <;> simp [eV_d_sp]
      rw [hd0, smul_zero, add_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hg' : g = mkSP .p1 .p0 := by
        rcases g with ⟨⟨a, b⟩, hab⟩; cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hg; done)
        cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab; rfl
      have hi' : i.1 = mkSP .p1 .p0 := by
        rcases i with ⟨⟨⟨a, b⟩, hab⟩, hi⟩; cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hi; done)
        cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab; rfl
      rw [hg', hi', sp_δ_eq_a]; simp [p1PredDelta]
    · have := (spSec2_spec R D H σ hv hφ).2.2.2.1 ⟨g, hg⟩
      change ∑ i : { i : SPIdx // i.vert = ⟨2, hv'⟩ }, (spData R D σ hv).δ g i.1 *
          (if h : i.1.vert = 2 then spSec2 R D H σ hv hφ ⟨i.1, h⟩ else 0) +
        sgn (spData R D σ hv) g • (vAlg R).d (if h : g.vert = 2 then spSec2 R D H σ hv hφ ⟨g, h⟩ else 0) = 0
      rw [dite_eq_left (show g.vert = 2 from hg)]
      exact (congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ by
        rw [dite_eq_left (show i.1.vert = 2 from i.2)]; rfl)).trans this
    · have := (spSec3_spec R D H σ hv hφ).2.2.2.1 ⟨g, hg⟩
      change ∑ i : { i : SPIdx // i.vert = ⟨3, hv'⟩ }, (spData R D σ hv).δ g i.1 *
          (if h : i.1.vert = 3 then spSec3 R D H σ hv hφ ⟨i.1, h⟩ else 0) +
        sgn (spData R D σ hv) g • (vAlg R).d (if h : g.vert = 3 then spSec3 R D H σ hv hφ ⟨g, h⟩ else 0) = 0
      rw [dite_eq_left (show g.vert = 3 from hg)]
      exact (congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ by
        rw [dite_eq_left (show i.1.vert = 3 from i.2)]; rfl)).trans this
    · have hg' : g = mkSP .e .e := by
        rcases g with ⟨⟨a, b⟩, hab⟩; cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hg; done)
        cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab; rfl
      subst hg'
      rw [Finset.sum_eq_zero fun i _ ↦ by
        have hi' : i.1 = mkSP .e .e := by
          rcases i with ⟨⟨⟨a, b⟩, hab⟩, hi⟩; cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hi; done)
          cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab; rfl
        rw [hi', sp_δ_eq_a]; simp [p1PredDelta], zero_add]
      change _ • (vAlg R).d (eV R 4) = 0; rw [eV_d_sp, smul_zero]
    · have hg' : g = mkSP .h .h := by
        rcases g with ⟨⟨a, b⟩, hab⟩; cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hg; done)
        cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab; rfl
      subst hg'
      rw [Finset.sum_eq_zero fun i _ ↦ by
        have hi' : i.1 = mkSP .h .h := by
          rcases i with ⟨⟨⟨a, b⟩, hab⟩, hi⟩; cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hi; done)
          cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab; rfl
        rw [hi', sp_δ_eq_a]; simp [p1PredDelta], zero_add]
      change _ • (vAlg R).d (eV R 5) = 0; rw [eV_d_sp, smul_zero]
    · have hg' : g = mkSP .q0 .q1 := by
        rcases g with ⟨⟨a, b⟩, hab⟩; cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hg; done)
        cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab; rfl
      subst hg'
      rw [Finset.sum_eq_zero fun i _ ↦ by
        have hi' : i.1 = mkSP .q0 .q1 := by
          rcases i with ⟨⟨⟨a, b⟩, hab⟩, hi⟩; cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hi; done)
          cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab; rfl
        rw [hi', sp_δ_eq_a]; simp [p1PredDelta], zero_add]
      change _ • (vAlg R).d (eV R 6) = 0; rw [eV_d_sp, smul_zero]
    · have hd0 : (vAlg R).d (ent (spData R D σ hv) (ηVertSP R D H σ hv hφ ⟨7, hv'⟩) g) = 0 := by
        change (vAlg R).d (if g = mkSP .q1r .q0r then -eV R 7 else if g = mkSP .q1x .q1 then p1V R (xQ R)
          else if g = mkSP .q1y .q1 then p1V R (yQ R) else 0) = 0
        split_ifs
        · rw [map_neg, eV_d_sp, neg_zero]
        · exact (VClosed0.ofC0 (c0_xQ R)).closed
        · exact (VClosed0.ofC0 (c0_yQ R)).closed
        · exact map_zero _
      rw [hd0, smul_zero, add_zero]
      let e7 : Fin 5 ≃ { i : SPIdx // i.vert = ⟨7, hv'⟩ } :=
        { toFun := fun | 0 => ⟨mkSP .q1r .q0x, rfl⟩ | 1 => ⟨mkSP .q1r .q0y, rfl⟩
                       | 2 => ⟨mkSP .q1r .q0r, rfl⟩ | 3 => ⟨mkSP .q1x .q1, rfl⟩ | 4 => ⟨mkSP .q1y .q1, rfl⟩
          invFun := fun ⟨⟨⟨a, b⟩, _⟩, _⟩ ↦ match a, b with
            | .q1r, .q0x => 0 | .q1r, .q0y => 1 | .q1r, .q0r => 2 | .q1x, .q1 => 3 | .q1y, .q1 => 4 | _, _ => 0
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun ⟨⟨⟨a, b⟩, hab⟩, hi⟩ ↦ by
            cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hi; done)
            all_goals cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab ⊢ <;> rfl }
      rw [← Equiv.sum_comp e7]
      obtain ⟨k, hk⟩ := e7.surjective ⟨g, hg⟩
      have hgk : g = (e7 k).1 := (congrArg Subtype.val hk).symm
      rw [hgk]
      simp_rw [sp7_delta R D H σ hv hφ _ _ (e7 k).2 (e7 _).2]
      fin_cases k <;>
        simp [Fin.sum_univ_five, e7, ηVertSP, ηVertSPEnt, ent, mkSP,
          show eV R 6 * p1V R (xQ R) = p1V R (xQ R) from (VSpec.ofC0 (c0_xQ R)).left,
          show eV R 6 * p1V R (yQ R) = p1V R (yQ R) from (VSpec.ofC0 (c0_yQ R)).left,
          show p1V R (xQ R) * eV R 7 = p1V R (xQ R) from (VSpec.ofC0 (c0_xQ R)).right,
          show p1V R (yQ R) * eV R 7 = p1V R (yQ R) from (VSpec.ofC0 (c0_yQ R)).right]
  · rw [ηVertSP_left R D H σ hv hφ v g hg, map_zero, smul_zero, add_zero]
    exact Finset.sum_eq_zero fun i _ ↦ by
      by_cases hi : i.vert = v
      · rw [p1Diag_delta_eq_zero_of_ne_vert (spData R D σ hv) (spRho R D σ hv) SPIdx.vert
          (spRho_idem R D σ hv) (hi ▸ hg), zero_mul]
      · rw [ηVertSP_left R D H σ hv hφ v i hi, mul_zero]

/-- Degree-`0` map `idemVData R v ⟶ spVertSub v` induced by `ηVertSP v`. -/
def spVertexMapData (v : Fin 8) :
    MapData (idemVData R v) (spVertSub R D σ hv v) where
  φ g _ := ent (spData R D σ hv) (ηVertSP R D H σ hv hφ v) g.1
  mem g _ := ηVertSP_mem R D H σ hv hφ v g.1
  left g _ := f_ent _ (ηVertSP R D H σ hv hφ v) g.1
  right g _ := congrArg (fun a ↦ ent _ a g.1) (ηVertSP_right R D H σ hv hφ v)
  chain g _ := by
    have hd := congrArg (fun a ↦ ent (spData R D σ hv) a g.1) (ηVertSP_d R D H σ hv hφ v)
    rw [ent_d] at hd
    conv_rhs => rw [Fintype.sum_unique]
    change (∑ i : { i : SPIdx // i.vert = v }, (spData R D σ hv).δ g.1 i.1 *
        ent (spData R D σ hv) (ηVertSP R D H σ hv hφ v) i.1) +
      sgn (spData R D σ hv) g.1 • (vAlg R).d (ent (spData R D σ hv) (ηVertSP R D H σ hv hφ v) g.1) = _ * 0
    rw [mul_zero]
    rw [sum_subtype_of_zero (fun i : SPIdx ↦ i.vert = v) _
      fun i hi ↦ by rw [ηVertSP_left R D H σ hv hφ v i hi, mul_zero]] at hd
    exact hd

/-- Mapping cone of `spVertexMapData v`. -/
abbrev spVertexCone (v : Fin 8) := cone (spVertexMapData R D H σ hv hφ v)

private lemma isAcyclic_of_congr' {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    {ι : Type} [Fintype ι] [DecidableEq ι] {T₁ T₂ : Data A ι}
    (h1 : IsAcyclic T₁) (hdeg : ∀ i, T₁.deg i = T₂.deg i)
    (hf : ∀ i, T₁.f i = T₂.f i) (hδ : ∀ j i, T₁.δ j i = T₂.δ j i) : IsAcyclic T₂ :=
  isAcyclic_of_congr hdeg hf hδ h1

set_option maxHeartbeats 400000 in
/-- **All 8 vertex mapping cones `spVertexCone v` are acyclic.** -/
theorem spVertexCone_acyclic (v : Fin 8) : IsAcyclic (spVertexCone R D H σ hv hφ v) := by
  rcases v with ⟨v, hv'⟩; interval_cases v
  · -- `v = 0`: split `(p0r, p1r) ↔ ()` (deg `0, -1`) from the 2-to-2 pair `(p0x, p0y) ↔ (p0r.p1y, p0r.p1x)`.
    let e0 : (Unit ⊕ Unit) ⊕ (Bool ⊕ Bool) ≃ { g : SPIdx // g.vert = 0 } ⊕ Unit :=
      { toFun := fun
          | .inl (.inl ()) => .inl ⟨mkSP .p0r .p1r, rfl⟩
          | .inl (.inr ()) => .inr ()
          | .inr (.inl false) => .inl ⟨mkSP .p0x .p0, rfl⟩
          | .inr (.inl true) => .inl ⟨mkSP .p0y .p0, rfl⟩
          | .inr (.inr false) => .inl ⟨mkSP .p0r .p1y, rfl⟩
          | .inr (.inr true) => .inl ⟨mkSP .p0r .p1x, rfl⟩
        invFun := fun
          | .inr () => .inl (.inr ())
          | .inl ⟨⟨⟨.p0r, .p1r⟩, _⟩, _⟩ => .inl (.inl ())
          | .inl ⟨⟨⟨.p0x, .p0⟩, _⟩, _⟩ => .inr (.inl false)
          | .inl ⟨⟨⟨.p0y, .p0⟩, _⟩, _⟩ => .inr (.inl true)
          | .inl ⟨⟨⟨.p0r, .p1y⟩, _⟩, _⟩ => .inr (.inr false)
          | .inl ⟨⟨⟨.p0r, .p1x⟩, _⟩, _⟩ => .inr (.inr true)
          | _ => .inl (.inr ())
        left_inv := fun
          | .inl (.inl ()) | .inl (.inr ()) => rfl
          | .inr (.inl b) | .inr (.inr b) => by cases b <;> rfl
        right_inv := fun
          | .inr () => rfl
          | .inl ⟨⟨⟨a, b⟩, hab⟩, ha⟩ => by
            cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at ha; done)
            all_goals cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab ⊢ <;> rfl }
    refine isAcyclic_of_reindex_sp e0 (isAcyclic_of_sum_split _ ?_ ?_ ?_)
    · rintro (b | b) (⟨⟩ | ⟨⟩)
      all_goals try (cases b)
      all_goals first
        | (change (spData R D σ hv).δ _ _ = 0; rw [sp0_delta R D H σ hv hφ _ _ rfl rfl]; simp [mkSP])
        | rfl
    · refine isAcyclic_pair1 _ (-1) rfl rfl rfl ?_
      change -eV R 0 = (-1 : ℤ) • eV R 0; simp
    · refine isAcyclic_pairMatch _ (fun | false => 1 | true => -1)
        (fun | false => rfl | true => rfl) (fun | false => rfl | true => rfl)
        (fun a b ↦ by cases a <;> cases b <;> (change (spData R D σ hv).δ _ _ = 0; rw [sp0_delta R D H σ hv hφ _ _ rfl rfl]; simp [mkSP]))
        (fun a b ↦ by cases a <;> cases b <;> (change (spData R D σ hv).δ _ _ = _; rw [sp0_delta R D H σ hv hφ _ _ rfl rfl]; simp [mkSP]; try rfl))
  · -- `v = 1`
    let e1 : Unit ⊕ Unit ≃ { g : SPIdx // g.vert = 1 } ⊕ Unit :=
      Equiv.sumCongr
        { toFun := fun _ ↦ ⟨mkSP .p1 .p0, rfl⟩
          invFun := fun _ ↦ ()
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨⟨a, b⟩, hab⟩, ha⟩ ↦ by
            cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at ha; done)
            cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab; rfl } (.refl _)
    exact isAcyclic_of_reindex_sp e1 (isAcyclic_pair1 _ 1 rfl rfl rfl (by change eV R 1 = (1 : ℤ) • eV R 1; exact (one_zsmul _).symm))
  · -- `v = 2`
    change IsAcyclic (spVertexCone R D H σ hv hφ 2)
    have hspec := (exists_section_of_acyclic_cone (spPi2 R D H σ hv hφ) (spPi2_acyclic R D H σ hv hφ)).choose_spec.choose_spec
    exact isAcyclic_of_congr' hspec.2.2.2.2.2.2.2.2 (fun _ ↦ rfl) (fun _ ↦ rfl) (fun j i ↦ by
      rcases j with g | ⟨⟩ <;> rcases i with g' | ⟨⟩
      · rfl
      · change spSec2 R D H σ hv hφ g = if hg : g.1.vert = 2 then spSec2 R D H σ hv hφ ⟨g.1, hg⟩ else 0
        split_ifs with hg
        · exact congrArg _ (Subtype.ext rfl)
        · exact absurd g.2 hg
      · rfl
      · rfl)
  · -- `v = 3`
    change IsAcyclic (spVertexCone R D H σ hv hφ 3)
    have hspec := (exists_section_of_acyclic_cone (spPi3 R D H σ hv hφ) (spPi3_acyclic R D H σ hv hφ)).choose_spec.choose_spec
    exact isAcyclic_of_congr' hspec.2.2.2.2.2.2.2.2 (fun _ ↦ rfl) (fun _ ↦ rfl) (fun j i ↦ by
      rcases j with g | ⟨⟩ <;> rcases i with g' | ⟨⟩
      · rfl
      · change spSec3 R D H σ hv hφ g = if hg : g.1.vert = 3 then spSec3 R D H σ hv hφ ⟨g.1, hg⟩ else 0
        split_ifs with hg
        · exact congrArg _ (Subtype.ext rfl)
        · exact absurd g.2 hg
      · rfl
      · rfl)
  · -- `v = 4`
    let e4 : Unit ⊕ Unit ≃ { g : SPIdx // g.vert = 4 } ⊕ Unit :=
      Equiv.sumCongr
        { toFun := fun _ ↦ ⟨mkSP .e .e, rfl⟩
          invFun := fun _ ↦ ()
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨⟨a, b⟩, hab⟩, ha⟩ ↦ by
            cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at ha; done)
            cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab; rfl } (.refl _)
    exact isAcyclic_of_reindex_sp e4 (isAcyclic_pair1 _ 1 rfl rfl rfl (by change eV R 4 = (1 : ℤ) • eV R 4; exact (one_zsmul _).symm))
  · -- `v = 5`
    let e5 : Unit ⊕ Unit ≃ { g : SPIdx // g.vert = 5 } ⊕ Unit :=
      Equiv.sumCongr
        { toFun := fun _ ↦ ⟨mkSP .h .h, rfl⟩
          invFun := fun _ ↦ ()
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨⟨a, b⟩, hab⟩, ha⟩ ↦ by
            cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at ha; done)
            cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab; rfl } (.refl _)
    exact isAcyclic_of_reindex_sp e5 (isAcyclic_pair1 _ 1 rfl rfl rfl (by change eV R 5 = (1 : ℤ) • eV R 5; exact (one_zsmul _).symm))
  · -- `v = 6`
    let e6 : Unit ⊕ Unit ≃ { g : SPIdx // g.vert = 6 } ⊕ Unit :=
      Equiv.sumCongr
        { toFun := fun _ ↦ ⟨mkSP .q0 .q1, rfl⟩
          invFun := fun _ ↦ ()
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨⟨a, b⟩, hab⟩, ha⟩ ↦ by
            cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at ha; done)
            cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab; rfl } (.refl _)
    exact isAcyclic_of_reindex_sp e6 (isAcyclic_pair1 _ 1 rfl rfl rfl (by change eV R 6 = (1 : ℤ) • eV R 6; exact (one_zsmul _).symm))
  · -- `v = 7`: split the 2-to-2 pair `(q1r.q0x, q1r.q0y) ↔ (q1y.q1, q1x.q1)` above `(q1r.q0r) ↔ ()`.
    let e7 : (Bool ⊕ Bool) ⊕ (Unit ⊕ Unit) ≃ { g : SPIdx // g.vert = 7 } ⊕ Unit :=
      { toFun := fun
          | .inl (.inl false) => .inl ⟨mkSP .q1r .q0x, rfl⟩
          | .inl (.inl true) => .inl ⟨mkSP .q1r .q0y, rfl⟩
          | .inl (.inr false) => .inl ⟨mkSP .q1y .q1, rfl⟩
          | .inl (.inr true) => .inl ⟨mkSP .q1x .q1, rfl⟩
          | .inr (.inl ()) => .inl ⟨mkSP .q1r .q0r, rfl⟩
          | .inr (.inr ()) => .inr ()
        invFun := fun
          | .inr () => .inr (.inr ())
          | .inl ⟨⟨⟨.q1r, .q0x⟩, _⟩, _⟩ => .inl (.inl false)
          | .inl ⟨⟨⟨.q1r, .q0y⟩, _⟩, _⟩ => .inl (.inl true)
          | .inl ⟨⟨⟨.q1y, .q1⟩, _⟩, _⟩ => .inl (.inr false)
          | .inl ⟨⟨⟨.q1x, .q1⟩, _⟩, _⟩ => .inl (.inr true)
          | .inl ⟨⟨⟨.q1r, .q0r⟩, _⟩, _⟩ => .inr (.inl ())
          | _ => .inr (.inr ())
        left_inv := fun
          | .inl (.inl b) | .inl (.inr b) => by cases b <;> rfl
          | .inr (.inl ()) | .inr (.inr ()) => rfl
        right_inv := fun
          | .inr () => rfl
          | .inl ⟨⟨⟨a, b⟩, hab⟩, ha⟩ => by
            cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at ha; done)
            all_goals cases b <;> simp [SuccIdx.base, PredIdx.vert] at hab ⊢ <;> rfl }
    refine isAcyclic_of_reindex_sp e7 (isAcyclic_of_sum_split _ ?_ ?_ ?_)
    · rintro (⟨⟩ | ⟨⟩) (b | b)
      all_goals try (cases b)
      all_goals first
        | (change (spData R D σ hv).δ _ _ = 0; rw [sp7_delta R D H σ hv hφ _ _ rfl rfl]; simp [mkSP])
        | rfl
    · refine isAcyclic_pairMatch _ (fun | false => -1 | true => 1)
        (fun | false => rfl | true => rfl) (fun | false => rfl | true => rfl)
        (fun a b ↦ by cases a <;> cases b <;> (change (spData R D σ hv).δ _ _ = 0; rw [sp7_delta R D H σ hv hφ _ _ rfl rfl]; simp [mkSP]))
        (fun a b ↦ by cases a <;> cases b <;> (change (spData R D σ hv).δ _ _ = _; rw [sp7_delta R D H σ hv hφ _ _ rfl rfl]; simp [mkSP]; try rfl))
    · refine isAcyclic_pair1 _ (-1) rfl rfl rfl ?_
      change -eV R 7 = (-1 : ℤ) • eV R 7; simp

/-- Transfer `spVertexCone_acyclic` to any `P1IdBimMap` whose `ηVert` agrees with `ηVertSP`. -/
theorem spVertexCone_acyclic_of_idBimMap
    (B : P1IdBimMap (p1LocVHom R true) (spData R D σ hv) (spRho R D σ hv) SPIdx.vert)
    (hB : B.ηVert = ηVertSP R D H σ hv hφ) (v : Fin 8) :
    IsAcyclic (B.vertexCone (spRho_idem R D σ hv) v) :=
  isAcyclic_of_congr' (spVertexCone_acyclic R D H σ hv hφ v) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun j i ↦ by
    rcases j with g | ⟨⟩ <;> rcases i with g' | ⟨⟩
    · rfl
    · change ent _ (ηVertSP R D H σ hv hφ v) g.1 = ent _ (B.ηVert v) g.1; rw [hB]
    · rfl
    · rfl)

end EightVertices

/-! ## Section 6: Basic arrow compatibility (locking in all 8 normalizations) -/

section ArrowCompat

variable (R : Type) [CommRing R] (D : PredData R) (H : PredHData R D)
  (σ : (p1LocU R true).Hom (TwistEnd.dga (p1PredData R D))) (hv : spDiagHyp R D σ)
  (hφ : PredBasicAgree R D H (σ.comp (p1LocUHom R true)))

/-- The degree-`m` obstruction cocycle `op (p1V x) • ηVertSP vT - mulVec (spRho x) (ηVertSP vS)`. -/
def spArrDiff (vS vT : Fin 8) (x : (p1Alg R true).A) : (module (spData R D σ hv)).M :=
  (module (spData R D σ hv)).rmodule.smul (op (p1V R x)) (ηVertSP R D H σ hv hφ vT) -
    TwistEnd.mulVec (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom x) (ηVertSP R D H σ hv hφ vS)

private lemma spArrDiff_ent (vS vT : Fin 8) (x : (p1Alg R true).A) (g : SPIdx) :
    ent (spData R D σ hv) (spArrDiff R D H σ hv hφ vS vT x) g =
      ηVertSPEnt R D H σ hv hφ vT g * p1V R x -
        ∑ i : SPIdx, TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom x) g i *
          ηVertSPEnt R D H σ hv hφ vS i := rfl

private lemma spArrDiff_eq_zero_of_single {vS vT : Fin 8} {x : (p1Alg R true).A}
    {gS gT : SPIdx} (cS cT val : (vAlg R).A)
    (hS : ∀ i, ηVertSPEnt R D H σ hv hφ vS i = if i = gS then cS else 0)
    (hT : ∀ g, ηVertSPEnt R D H σ hv hφ vT g = if g = gT then cT else 0)
    (hρ : ∀ g, TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom x) g gS =
      if g = gT then val else 0)
    (heq : cT * p1V R x = val * cS) :
    spArrDiff R D H σ hv hφ vS vT x = 0 := by
  refine ent_ext _ (funext fun g ↦ ?_)
  rw [spArrDiff_ent, Finset.sum_eq_single gS (fun i _ hi ↦ by rw [hS i, ite_eq_right hi, mul_zero]) (by simp),
    hS gS, ite_eq_left rfl, hT g, hρ g]
  split_ifs
  · exact (sub_eq_zero.mpr heq)
  · simp; rfl

theorem spArrDiff_t : spArrDiff R D H σ hv hφ 5 4 (at_ R) = 0 :=
  spArrDiff_eq_zero_of_single R D H σ hv hφ (eV R 5) (eV R 4) (p1V R (at_ R))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun g ↦ by
      rw [sp_rho_sToU (sp_succBase_pA .t rfl), succT, val_sSingle_spec R (a := .e) (b := .h) (c0_t R).spec]
      by_cases hg : g = mkSP .e .e
      · subst hg
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, hφ.t, predT, val_pSingle_spec R (a := .e) (b := .h) (VSpec.ofC0 (c0_t R))]
        exact ite_eq_left ⟨rfl, rfl⟩
      · by_cases ha : g.1.1 = .e
        · rcases g with ⟨⟨a, b⟩, hab⟩; dsimp only at ha; subst ha
          cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
          exact absurd rfl hg
        · rw [ite_eq_right (fun h ↦ ha h.1), ite_eq_right hg, map_zero]; rfl)
    ((VSpec.ofC0 (c0_t R)).left.trans (VSpec.ofC0 (c0_t R)).right.symm)

theorem spArrDiff_g (hg : (σ.comp (p1LocUHom R true)).toAlgebraHom (ag R) = predG R D) :
    spArrDiff R D H σ hv hφ 5 4 (ag R) = 0 :=
  spArrDiff_eq_zero_of_single R D H σ hv hφ (eV R 5) (eV R 4) (p1V R (ag R))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun g ↦ by
      rw [sp_rho_sToU (sp_succBase_pA .g rfl), succG, val_sSingle_spec R (a := .e) (b := .h) (c0_g R).spec]
      by_cases he : g.1.1 = .e
      · rcases g with ⟨⟨a, b⟩, hab⟩; dsimp only at he; subst he
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, hg, predG, val_pSingle_spec R (a := .e) (b := .h) (VSpec.ofC0 (c0_g R))]
        exact ite_eq_left ⟨rfl, rfl⟩
      · rw [ite_eq_right (fun h ↦ he h.1), ite_eq_right (by rintro rfl; exact he rfl), map_zero]; rfl)
    ((VSpec.ofC0 (c0_g R)).left.trans (VSpec.ofC0 (c0_g R)).right.symm)

theorem spArrDiff_eta (heta : (σ.comp (p1LocUHom R true)).toAlgebraHom (aEta R) = predEta R D) :
    spArrDiff R D H σ hv hφ 5 4 (aEta R) = 0 :=
  spArrDiff_eq_zero_of_single R D H σ hv hφ (eV R 5) (eV R 4) (p1V R (aEta R))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun g ↦ by
      have hη_succ : (p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom (aEta R) =
          sToUMat R true (succEta R) := by
        rw [← p1SuccHom_comp_incl]
        exact p1SuccHom_eta R
      rw [sp_rho_sToU hη_succ, succEta, val_sSingle_spec R (a := .e) (b := .h) (hs_aEta R)]
      by_cases he : g.1.1 = .e
      · rcases g with ⟨⟨a, b⟩, hab⟩; dsimp only at he; subst he
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, heta, predEta, val_pSingle_spec R (a := .e) (b := .h) (VSpec.ofHS (hs_aEta R))]
        exact ite_eq_left ⟨rfl, rfl⟩
      · rw [ite_eq_right (fun h ↦ he h.1), ite_eq_right (by rintro rfl; exact he rfl), map_zero]; rfl)
    ((VSpec.ofHS (hs_aEta R)).left.trans (VSpec.ofHS (hs_aEta R)).right.symm)

theorem spArrDiff_q0 (k : Fin 3) : spArrDiff R D H σ hv hφ 6 5 (aq0 R k) = 0 :=
  spArrDiff_eq_zero_of_single R D H σ hv hφ (eV R 6) (eV R 5) (p1V R (aq0 R k))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun g ↦ by
      rw [sp_rho_sToU (sp_succBase_pA (.q 0 k) rfl), succQ0,
        val_sSingle_spec R (a := .h) (b := .q0) ((c0_aq0 R k).mul (c0_yQ R)).spec]
      by_cases hh : g.1.1 = .h
      · rcases g with ⟨⟨a, b⟩, hab⟩; dsimp only at hh; subst hh
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        simp only [and_self, ↓reduceIte, mkSP, map_mul, hφ.q0, hφ.yQ, predQ0Mat]
        rw [pVal_mkQ_mul_yQ D (predQ0_spec R D.zero k)]
        fin_cases k <;> rfl
      · rw [ite_eq_right (fun h ↦ hh h.1), ite_eq_right (by rintro rfl; exact hh rfl), map_zero]; rfl)
    ((VSpec.ofC0 (c0_aq0 R k)).left.trans (VSpec.ofC0 (c0_aq0 R k)).right.symm)

theorem spArrDiff_q1 (k : Fin 3) : spArrDiff R D H σ hv hφ 6 5 (aq1 R k) = 0 :=
  spArrDiff_eq_zero_of_single R D H σ hv hφ (eV R 6) (eV R 5) (p1V R (aq1 R k))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun g ↦ by
      rw [sp_rho_sToU (sp_succBase_pA (.q 1 k) rfl), succQ1,
        val_sSingle_spec R (a := .h) (b := .q0) ((c0_aq1 R k).mul (c0_xQ R)).spec]
      by_cases hh : g.1.1 = .h
      · rcases g with ⟨⟨a, b⟩, hab⟩; dsimp only at hh; subst hh
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        simp only [and_self, ↓reduceIte, mkSP, map_mul, hφ.q1, hφ.xQ, predQ1Mat]
        rw [pVal_mkQ_mul_xQ D (predQ1_spec R D.inf k)]
        fin_cases k <;> rfl
      · rw [ite_eq_right (fun h ↦ hh h.1), ite_eq_right (by rintro rfl; exact hh rfl), map_zero]; rfl)
    ((VSpec.ofC0 (c0_aq1 R k)).left.trans (VSpec.ofC0 (c0_aq1 R k)).right.symm)

theorem spArrDiff_xQ : spArrDiff R D H σ hv hφ 7 6 (xQ R) = 0 := by
  refine ent_ext _ (funext fun g ↦ ?_)
  rw [spArrDiff_ent]
  have hsum : ∑ i : SPIdx, TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (xQ R)) g i *
      ηVertSPEnt R D H σ hv hφ 7 i =
      TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (xQ R)) g (mkSP .q1x .q1) * p1V R (xQ R) := by
    rw [Finset.sum_eq_single (mkSP .q1x .q1) (fun i _ hi ↦ by
      rw [sp_rho_sToU (sp_succBase_pA (.kron 2 true) rfl), succXQ, val_sSingle]
      by_cases ha : i.1.1 = .q1x
      · rcases i with ⟨⟨a, b⟩, hab⟩; dsimp only at ha; subst ha
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        exact absurd rfl hi
      · rw [ite_eq_right (fun h ↦ ha h.2), map_zero]; exact zero_mul _) (by simp)]
    simp [ηVertSPEnt, mkSP]
  rw [hsum, sp_rho_sToU (sp_succBase_pA (.kron 2 true) rfl), succXQ, val_sSingle]
  by_cases hg : g = mkSP .q0 .q1
  · subst hg
    change eV R 6 * p1V R (xQ R) - pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom
        (if SuccIdx.q0 = .q0 ∧ SuccIdx.q1x = .q1x then eP1 R 7 * eP1 R 7 * eP1 R 7 else 0)) .q1 .q1 * p1V R (xQ R) = 0
    rw [ite_eq_left ⟨rfl, rfl⟩, eP1_idem, eP1_idem,
      show pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (eP1 (withPin := true) R 7)) .q1 .q1 = eV R 6 from
        (hv 7 .q1 .q1).trans (ite_eq_left ⟨rfl, rfl⟩)]
    exact sub_self _
  · have h0 : ηVertSPEnt R D H σ hv hφ 6 g = 0 := ite_eq_right hg
    have h1 : g.1.1 ≠ .q0 := by
      intro ha; rcases g with ⟨⟨a, b⟩, hab⟩; dsimp only at ha; subst ha
      cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
      exact hg rfl
    rw [h0, ite_eq_right (fun h ↦ h1 h.1), map_zero]; change 0 * _ - 0 * _ = 0; simp

theorem spArrDiff_yQ : spArrDiff R D H σ hv hφ 7 6 (yQ R) = 0 := by
  refine ent_ext _ (funext fun g ↦ ?_)
  rw [spArrDiff_ent]
  have hsum : ∑ i : SPIdx, TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (yQ R)) g i *
      ηVertSPEnt R D H σ hv hφ 7 i =
      TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (yQ R)) g (mkSP .q1y .q1) * p1V R (yQ R) := by
    rw [Finset.sum_eq_single (mkSP .q1y .q1) (fun i _ hi ↦ by
      rw [sp_rho_sToU (sp_succBase_pA (.kron 2 false) rfl), succYQ, val_sSingle]
      by_cases ha : i.1.1 = .q1y
      · rcases i with ⟨⟨a, b⟩, hab⟩; dsimp only at ha; subst ha
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        exact absurd rfl hi
      · rw [ite_eq_right (fun h ↦ ha h.2), map_zero]; exact zero_mul _) (by simp)]
    simp [ηVertSPEnt, mkSP]
  rw [hsum, sp_rho_sToU (sp_succBase_pA (.kron 2 false) rfl), succYQ, val_sSingle]
  by_cases hg : g = mkSP .q0 .q1
  · subst hg
    change eV R 6 * p1V R (yQ R) - pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom
        (if SuccIdx.q0 = .q0 ∧ SuccIdx.q1y = .q1y then eP1 R 7 * eP1 R 7 * eP1 R 7 else 0)) .q1 .q1 * p1V R (yQ R) = 0
    rw [ite_eq_left ⟨rfl, rfl⟩, eP1_idem, eP1_idem,
      show pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (eP1 (withPin := true) R 7)) .q1 .q1 = eV R 6 from
        (hv 7 .q1 .q1).trans (ite_eq_left ⟨rfl, rfl⟩)]
    exact sub_self _
  · have h0 : ηVertSPEnt R D H σ hv hφ 6 g = 0 := ite_eq_right hg
    have h1 : g.1.1 ≠ .q0 := by
      intro ha; rcases g with ⟨⟨a, b⟩, hab⟩; dsimp only at ha; subst ha
      cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
      exact hg rfl
    rw [h0, ite_eq_right (fun h ↦ h1 h.1), map_zero]; change 0 * _ - 0 * _ = 0; simp

theorem spArrDiff_M (hM : (σ.comp (p1LocUHom R true)).toAlgebraHom (aM R) = predM R D) :
    spArrDiff R D H σ hv hφ 4 1 (aM R) = 0 :=
  spArrDiff_eq_zero_of_single R D H σ hv hφ (eV R 4) (eV R 1) (p1V R (aM R))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun g ↦ by
      rw [sp_rho_sToU (sp_succBase_pA (.mn 0) rfl), succM,
        val_sSingle_spec R (a := .p1) (b := .e) ((c0_xP R).mul (c0_aM R)).spec]
      by_cases hp : g.1.1 = .p1
      · rcases g with ⟨⟨a, b⟩, hab⟩; dsimp only at hp; subst hp
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        simp only [and_self, ↓reduceIte, mkSP, map_mul, hφ.xP, hM, predM]
        rw [predXP_mul_mkP1Mat_e R D (VSpec.ofC0 (c0_aM R)),
          val_pSingle_spec R (a := .p0) (b := .e) (VSpec.ofC0 (c0_aM R))]; simp
      · rw [ite_eq_right (fun h ↦ hp h.1), ite_eq_right (by rintro rfl; exact hp rfl), map_zero]; rfl)
    ((VSpec.ofC0 (c0_aM R)).left.trans (VSpec.ofC0 (c0_aM R)).right.symm)

theorem spArrDiff_N (hN : (σ.comp (p1LocUHom R true)).toAlgebraHom (aN R) = predN R D) :
    spArrDiff R D H σ hv hφ 4 1 (aN R) = 0 :=
  spArrDiff_eq_zero_of_single R D H σ hv hφ (eV R 4) (eV R 1) (p1V R (aN R))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun g ↦ by
      rw [sp_rho_sToU (sp_succBase_pA (.mn 1) rfl), succN,
        val_sSingle_spec R (a := .p1) (b := .e) ((c0_yP R).mul (c0_aN R)).spec]
      by_cases hp : g.1.1 = .p1
      · rcases g with ⟨⟨a, b⟩, hab⟩; dsimp only at hp; subst hp
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        simp only [and_self, ↓reduceIte, mkSP, map_mul, hφ.yP, hN, predN]
        rw [predYP_mul_mkP1Mat_e R D (VSpec.ofC0 (c0_aN R)),
          val_pSingle_spec R (a := .p0) (b := .e) (VSpec.ofC0 (c0_aN R))]; simp
      · rw [ite_eq_right (fun h ↦ hp h.1), ite_eq_right (by rintro rfl; exact hp rfl), map_zero]; rfl)
    ((VSpec.ofC0 (c0_aN R)).left.trans (VSpec.ofC0 (c0_aN R)).right.symm)

/-- Strict zero-homotopy for `pa0 = ah1 * xR * aa 0` (`4 ⟶ 1`). -/
private lemma sToUMat_mul_sp {R : Type} [CommRing R] (A B : SMat (withPin := true) R) :
    sToUMat R true (A * B) = sToUMat R true A * sToUMat R true B :=
  (TwistEnd.pushHom (p1LocUHom R true) (p1SuccData R true)).toAlgebraHom.map_mul A B

theorem spArrDiff_pa0 : spArrDiff R D H σ hv hφ 4 1 (pa0 R) = 0 :=
  spArrDiff_eq_zero_of_single R D H σ hv hφ (eV R 4) (eV R 1) (p1V R (pa0 R))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun g ↦ by
      have hs : (p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom (pa0 R) =
          sToUMat R true (sSingle R .p1 .e (xP R * pa0 R)) := by
        rw [pa0, map_mul, map_mul, sp_succBase_pA .h1 rfl, sp_succBase_pA (.kron 1 true) rfl,
          sp_succBase_pA (.abv 0 0) rfl]
        change sToUMat R true (succH1 R) * sToUMat R true (succXR R) * sToUMat R true (succA R 0) = _
        rw [← sToUMat_mul_sp, ← sToUMat_mul_sp, succPa0_eq]; rfl
      rw [sp_rho_sToU hs, val_sSingle_spec R (a := .p1) (b := .e) ((c0_xP R).mul (c0_pa0 R)).spec]
      by_cases hp : g.1.1 = .p1
      · rcases g with ⟨⟨a, b⟩, hab⟩; dsimp only at hp; subst hp
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, pa0, map_mul, map_mul, map_mul,
          hφ.xP, hφ.h1, hφ.xR, hφ.a, (predH1_mul_predPa R D H).1, predPa0,
          predXP_mul_mkP1Mat_e R D (VSpec.ofC0 (c0_pa0 R)),
          val_pSingle_spec R (a := .p0) (b := .e) (VSpec.ofC0 (c0_pa0 R))]
        exact ite_eq_left ⟨rfl, rfl⟩
      · rw [ite_eq_right (fun h ↦ hp h.1), ite_eq_right (by rintro rfl; exact hp rfl), map_zero]; rfl)
    ((VSpec.ofC0 (c0_pa0 R)).left.trans (VSpec.ofC0 (c0_pa0 R)).right.symm)

/-- Strict zero-homotopy for `pa1 = ah1 * xR * aa 1` (`4 ⟶ 1`). -/
theorem spArrDiff_pa1 : spArrDiff R D H σ hv hφ 4 1 (pa1 R) = 0 :=
  spArrDiff_eq_zero_of_single R D H σ hv hφ (eV R 4) (eV R 1) (p1V R (pa1 R))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun g ↦ by
      have hs : (p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom (pa1 R) =
          sToUMat R true (sSingle R .p1 .e (xP R * pa1 R)) := by
        rw [pa1, map_mul, map_mul, sp_succBase_pA .h1 rfl, sp_succBase_pA (.kron 1 true) rfl,
          sp_succBase_pA (.abv 0 1) rfl]
        change sToUMat R true (succH1 R) * sToUMat R true (succXR R) * sToUMat R true (succA R 1) = _
        rw [← sToUMat_mul_sp, ← sToUMat_mul_sp, succPa1_eq]; rfl
      rw [sp_rho_sToU hs, val_sSingle_spec R (a := .p1) (b := .e) ((c0_xP R).mul (c0_pa1 R)).spec]
      by_cases hp : g.1.1 = .p1
      · rcases g with ⟨⟨a, b⟩, hab⟩; dsimp only at hp; subst hp
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, pa1, map_mul, map_mul, map_mul,
          hφ.xP, hφ.h1, hφ.xR, hφ.a, (predH1_mul_predPa R D H).2.1, predPa1,
          predXP_mul_mkP1Mat_e R D (VSpec.ofC0 (c0_pa1 R)),
          val_pSingle_spec R (a := .p0) (b := .e) (VSpec.ofC0 (c0_pa1 R))]
        exact ite_eq_left ⟨rfl, rfl⟩
      · rw [ite_eq_right (fun h ↦ hp h.1), ite_eq_right (by rintro rfl; exact hp rfl), map_zero]; rfl)
    ((VSpec.ofC0 (c0_pa1 R)).left.trans (VSpec.ofC0 (c0_pa1 R)).right.symm)

/-- Strict zero-homotopy for `pb0 = ah1 * xR * ab 0` (`4 ⟶ 1`). -/
theorem spArrDiff_pb0 : spArrDiff R D H σ hv hφ 4 1 (pb0 R) = 0 :=
  spArrDiff_eq_zero_of_single R D H σ hv hφ (eV R 4) (eV R 1) (p1V R (pb0 R))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun g ↦ by
      have hs : (p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom (pb0 R) =
          sToUMat R true (sSingle R .p1 .e (yP R * pb0 R)) := by
        rw [pb0, map_mul, map_mul, sp_succBase_pA .h1 rfl, sp_succBase_pA (.kron 1 true) rfl,
          sp_succBase_pA (.abv 1 0) rfl]
        change sToUMat R true (succH1 R) * sToUMat R true (succXR R) * sToUMat R true (succB R 0) = _
        rw [← sToUMat_mul_sp, ← sToUMat_mul_sp, succPb0_eq]; rfl
      rw [sp_rho_sToU hs, val_sSingle_spec R (a := .p1) (b := .e) ((c0_yP R).mul (c0_pb0 R)).spec]
      by_cases hp : g.1.1 = .p1
      · rcases g with ⟨⟨a, b⟩, hab⟩; dsimp only at hp; subst hp
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, pb0, map_mul, map_mul, map_mul,
          hφ.yP, hφ.h1, hφ.xR, hφ.b, (predH1_mul_predPa R D H).2.2.1, predPb0,
          predYP_mul_mkP1Mat_e R D (VSpec.ofC0 (c0_pb0 R)),
          val_pSingle_spec R (a := .p0) (b := .e) (VSpec.ofC0 (c0_pb0 R))]
        exact ite_eq_left ⟨rfl, rfl⟩
      · rw [ite_eq_right (fun h ↦ hp h.1), ite_eq_right (by rintro rfl; exact hp rfl), map_zero]; rfl)
    ((VSpec.ofC0 (c0_pb0 R)).left.trans (VSpec.ofC0 (c0_pb0 R)).right.symm)

/-- Strict zero-homotopy for `pb1 = ah1 * xR * ab 1` (`4 ⟶ 1`). -/
theorem spArrDiff_pb1 : spArrDiff R D H σ hv hφ 4 1 (pb1 R) = 0 :=
  spArrDiff_eq_zero_of_single R D H σ hv hφ (eV R 4) (eV R 1) (p1V R (pb1 R))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun g ↦ by
      have hs : (p1SuccBaseHom R true (p1SuccNu R true)).toAlgebraHom (pb1 R) =
          sToUMat R true (sSingle R .p1 .e (yP R * pb1 R)) := by
        rw [pb1, map_mul, map_mul, sp_succBase_pA .h1 rfl, sp_succBase_pA (.kron 1 true) rfl,
          sp_succBase_pA (.abv 1 1) rfl]
        change sToUMat R true (succH1 R) * sToUMat R true (succXR R) * sToUMat R true (succB R 1) = _
        rw [← sToUMat_mul_sp, ← sToUMat_mul_sp, succPb1_eq]; rfl
      rw [sp_rho_sToU hs, val_sSingle_spec R (a := .p1) (b := .e) ((c0_yP R).mul (c0_pb1 R)).spec]
      by_cases hp : g.1.1 = .p1
      · rcases g with ⟨⟨a, b⟩, hab⟩; dsimp only at hp; subst hp
        cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, pb1, map_mul, map_mul, map_mul,
          hφ.yP, hφ.h1, hφ.xR, hφ.b, (predH1_mul_predPa R D H).2.2.2, predPb1,
          predYP_mul_mkP1Mat_e R D (VSpec.ofC0 (c0_pb1 R)),
          val_pSingle_spec R (a := .p0) (b := .e) (VSpec.ofC0 (c0_pb1 R))]
        exact ite_eq_left ⟨rfl, rfl⟩
      · rw [ite_eq_right (fun h ↦ hp h.1), ite_eq_right (by rintro rfl; exact hp rfl), map_zero]; rfl)
    ((VSpec.ofC0 (c0_pb1 R)).left.trans (VSpec.ofC0 (c0_pb1 R)).right.symm)

/-- Explicit degree-`-1` homotopy for `xP` (`1 ⟶ 0`). -/
def ηArrSP_xP : (module (spData R D σ hv)).M :=
  (⟨fun g ↦ if g = mkSP .p0r .p1y then -eV R 1 else 0, fun g ↦ by
    dsimp only; split_ifs with h
    · subst h; change eV R 1 * -eV R 1 = -eV R 1; rw [mul_neg, eV_idem_sp]
    · exact mul_zero _⟩ : sub (spData R D σ hv))

/-- Explicit degree-`-1` homotopy for `yP` (`1 ⟶ 0`). -/
def ηArrSP_yP : (module (spData R D σ hv)).M :=
  (⟨fun g ↦ if g = mkSP .p0r .p1x then eV R 1 else 0, fun g ↦ by
    dsimp only; split_ifs with h
    · subst h; exact eV_idem_sp 1
    · exact mul_zero _⟩ : sub (spData R D σ hv))

theorem ηArrSP_xP_d :
    (module (spData R D σ hv)).d (ηArrSP_xP R D σ hv) = spArrDiff R D H σ hv hφ 1 0 (xP R) := by
  refine ent_ext _ (funext fun g ↦ ?_)
  rw [ent_d, spArrDiff_ent]
  have hd0 : (vAlg R).d (ent (spData R D σ hv) (ηArrSP_xP R D σ hv) g) = 0 := by
    change (vAlg R).d (if g = mkSP .p0r .p1y then -eV R 1 else 0) = 0
    split_ifs <;> simp [eV_d_sp]
  rw [hd0, smul_zero, add_zero,
    Finset.sum_eq_single (mkSP .p0r .p1y) (fun i _ hi ↦ by
      change _ * (if i = mkSP .p0r .p1y then -eV R 1 else 0) = 0; rw [ite_eq_right hi, mul_zero]) (by simp),
    Finset.sum_eq_single (mkSP .p1 .p0) (fun i _ hi ↦ by
      change _ * (if i = mkSP .p1 .p0 then eV R 1 else 0) = 0; rw [ite_eq_right hi, mul_zero]) (by simp)]
  by_cases hg : g.vert = 0
  · have hv0 : pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (eP1 (withPin := true) R 0)) .p0 .p0 = eV R 1 :=
      (hv 0 .p0 .p0).trans (ite_eq_left ⟨rfl, rfl⟩)
    rw [sp0_delta R D H σ hv hφ g (mkSP .p0r .p1y) hg rfl,
      sp_rho_sToU (sp_succBase_pA (.kron 0 true) rfl), succXP,
      val_sSingle_spec R (a := .p0x) (b := .p1) (show HasSpec R 0 0 0 (eP1 (withPin := true) R 0) from ⟨eP1_idem R _, eP1_idem R _, eP1_mem R _⟩)]
    rcases g with ⟨⟨a, b⟩, hab⟩
    cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hg; done)
    all_goals cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
    · change eV R 1 * -eV R 1 = 0 * _ - pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (eP1 R 0)) .p0 .p0 * eV R 1
      rw [hv0]; simp [eV_idem_sp]
    · change 0 * _ = 0 * _ - pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom 0) .p0 .p0 * eV R 1
      rw [map_zero]; simp; rfl
    · change p1V R (xP R) * -eV R 1 = -eV R 0 * p1V R (xP R) - pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom 0) .p1r .p0 * eV R 1
      rw [map_zero, show pVal R (0 : PMat R D) .p1r .p0 = 0 from rfl, zero_mul, sub_zero, mul_neg, neg_mul]
      exact congrArg (-·) ((VSpec.ofC0 (c0_xP R)).right.trans (VSpec.ofC0 (c0_xP R)).left.symm)
    · change 0 * _ = 0 * _ - pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom 0) .p1x .p0 * eV R 1
      rw [map_zero]; simp; rfl
    · change 0 * _ = 0 * _ - pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom 0) .p1y .p0 * eV R 1
      rw [map_zero]; simp; rfl
  · rw [p1Diag_delta_eq_zero_of_ne_vert (spData R D σ hv) (spRho R D σ hv) SPIdx.vert
      (spRho_idem R D σ hv) hg, zero_mul, show ηVertSPEnt R D H σ hv hφ 0 g = 0 from ηVertSP_left R D H σ hv hφ 0 g hg, zero_mul,
      sp_rho_sToU (sp_succBase_pA (.kron 0 true) rfl), succXP, val_sSingle,
      ite_eq_right (by rintro ⟨ha, _⟩; exact hg (by simp [SPIdx.vert, ha])), map_zero]
    change 0 = 0 - 0 * _; simp

theorem ηArrSP_yP_d :
    (module (spData R D σ hv)).d (ηArrSP_yP R D σ hv) = spArrDiff R D H σ hv hφ 1 0 (yP R) := by
  refine ent_ext _ (funext fun g ↦ ?_)
  rw [ent_d, spArrDiff_ent]
  have hd0 : (vAlg R).d (ent (spData R D σ hv) (ηArrSP_yP R D σ hv) g) = 0 := by
    change (vAlg R).d (if g = mkSP .p0r .p1x then eV R 1 else 0) = 0
    split_ifs <;> simp [eV_d_sp]
  rw [hd0, smul_zero, add_zero,
    Finset.sum_eq_single (mkSP .p0r .p1x) (fun i _ hi ↦ by
      change _ * (if i = mkSP .p0r .p1x then eV R 1 else 0) = 0; rw [ite_eq_right hi, mul_zero]) (by simp),
    Finset.sum_eq_single (mkSP .p1 .p0) (fun i _ hi ↦ by
      change _ * (if i = mkSP .p1 .p0 then eV R 1 else 0) = 0; rw [ite_eq_right hi, mul_zero]) (by simp)]
  by_cases hg : g.vert = 0
  · have hv0 : pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (eP1 (withPin := true) R 0)) .p0 .p0 = eV R 1 :=
      (hv 0 .p0 .p0).trans (ite_eq_left ⟨rfl, rfl⟩)
    rw [sp0_delta R D H σ hv hφ g (mkSP .p0r .p1x) hg rfl,
      sp_rho_sToU (sp_succBase_pA (.kron 0 false) rfl), succYP,
      val_sSingle_spec R (a := .p0y) (b := .p1) (show HasSpec R 0 0 0 (eP1 (withPin := true) R 0) from ⟨eP1_idem R _, eP1_idem R _, eP1_mem R _⟩)]
    rcases g with ⟨⟨a, b⟩, hab⟩
    cases a <;> try (simp [SPIdx.vert, SuccIdx.vert] at hg; done)
    all_goals cases b <;> try (simp [SuccIdx.base, PredIdx.vert] at hab; done)
    · change 0 * _ = 0 * _ - pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom 0) .p0 .p0 * eV R 1
      rw [map_zero]; simp; rfl
    · change -eV R 1 * eV R 1 = 0 * _ - pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (eP1 R 0)) .p0 .p0 * eV R 1
      rw [hv0]; simp [eV_idem_sp]
    · change -p1V R (yP R) * eV R 1 = -eV R 0 * p1V R (yP R) - pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom 0) .p1r .p0 * eV R 1
      rw [map_zero, show pVal R (0 : PMat R D) .p1r .p0 = 0 from rfl, zero_mul, sub_zero, neg_mul, neg_mul]
      exact congrArg (-·) ((VSpec.ofC0 (c0_yP R)).right.trans (VSpec.ofC0 (c0_yP R)).left.symm)
    · change 0 * _ = 0 * _ - pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom 0) .p1x .p0 * eV R 1
      rw [map_zero]; simp; rfl
    · change 0 * _ = 0 * _ - pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom 0) .p1y .p0 * eV R 1
      rw [map_zero]; simp; rfl
  · rw [p1Diag_delta_eq_zero_of_ne_vert (spData R D σ hv) (spRho R D σ hv) SPIdx.vert
      (spRho_idem R D σ hv) hg, zero_mul, show ηVertSPEnt R D H σ hv hφ 0 g = 0 from ηVertSP_left R D H σ hv hφ 0 g hg, zero_mul,
      sp_rho_sToU (sp_succBase_pA (.kron 0 false) rfl), succYP, val_sSingle,
      ite_eq_right (by rintro ⟨ha, _⟩; exact hg (by simp [SPIdx.vert, ha])), map_zero]
    change 0 = 0 - 0 * _; simp

/-- Closed degree-`0` `spArrDiff` properties helper. -/
private lemma spArrDiff_closed0_specs {vS vT : Fin 8} {x : pathAlgebra R (P1V true)}
    (hx : Closed0 (withPin := true) R vT vS x) :
    spArrDiff R D H σ hv hφ vS vT x ∈ (module (spData R D σ hv)).grading 0 ∧
    (∀ g, g.vert ≠ vT → ent (spData R D σ hv) (spArrDiff R D H σ hv hφ vS vT x) g = 0) ∧
    (∀ g, ent (spData R D σ hv) (spArrDiff R D H σ hv hφ vS vT x) g * eV R vS =
      ent (spData R D σ hv) (spArrDiff R D H σ hv hφ vS vT x) g) ∧
    (module (spData R D σ hv)).d (spArrDiff R D H σ hv hφ vS vT x) = 0 := by
  have hxV := VClosed0.ofC0 hx
  have hρx_mem : (spRho R D σ hv).toAlgebraHom x ∈ (TwistEnd.dga (spData R D σ hv)).grading 0 :=
    (spRho R D σ hv).map_grading 0 x hx.spec.deg
  refine ⟨sub_mem ?_ ?_, fun g hg ↦ ?_, fun g ↦ ?_, ?_⟩
  · have h := (module (spData R D σ hv)).smul_mem 0 0 _ _ (ηVertSP_mem R D H σ hv hφ vT) hxV.spec.mem
    rwa [add_zero] at h
  · intro g; change (∑ i, TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom x) g i *
        ent (spData R D σ hv) (ηVertSP R D H σ hv hφ vS) i) ∈ (vAlg R).grading (0 - (spData R D σ hv).deg g)
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have h := SetLike.mul_mem_graded (hρx_mem g i) (ηVertSP_mem R D H σ hv hφ vS i)
    rwa [show 0 + (spData R D σ hv).deg i - (spData R D σ hv).deg g + (0 - (spData R D σ hv).deg i) =
      0 - (spData R D σ hv).deg g by ring] at h
  · rw [spArrDiff_ent, show ηVertSPEnt R D H σ hv hφ vT g = 0 from ηVertSP_left R D H σ hv hφ vT g hg, zero_mul, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hL : (spRho R D σ hv).toAlgebraHom (eP1 (withPin := true) R vT * x) = (spRho R D σ hv).toAlgebraHom x :=
      congrArg (spRho R D σ hv).toAlgebraHom hx.spec.left
    rw [← hL, map_mul]
    change (∑ l, TwistEnd.val _ ((spRho R D σ hv).toAlgebraHom (eP1 R vT)) g l *
      TwistEnd.val _ ((spRho R D σ hv).toAlgebraHom x) l i) * _ = 0
    rw [Finset.sum_eq_zero fun l _ ↦ by
      rw [spRho_idem, ite_eq_right (fun h ↦ hg h.2), zero_mul], zero_mul]
  · rw [spArrDiff_ent, sub_mul, mul_assoc, show p1V R x * eV R vS = p1V R x from hxV.spec.right, Finset.sum_mul]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ ↦
      (mul_assoc _ _ _).trans (congrArg (_ * ·)
        (congrArg (fun a ↦ ent (spData R D σ hv) a i) (ηVertSP_right R D H σ hv hφ vS))))
  · change (module (spData R D σ hv)).d
        ((op (p1V R x) • ηVertSP R D H σ hv hφ vT) -
          TwistEnd.mulVec (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom x) (ηVertSP R D H σ hv hφ vS)) = 0
    rw [map_sub, (module (spData R D σ hv)).leibniz 0 0 _ _ (ηVertSP_mem R D H σ hv hφ vT) hxV.spec.mem,
      ηVertSP_d, hxV.closed, op_zero, smul_zero, zero_smul, smul_zero, add_zero, zero_sub, neg_eq_zero]
    have hρd : TwistEnd.dLin (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom x) = 0 := by
      change (TwistEnd.dga (spData R D σ hv)).d ((spRho R D σ hv).toAlgebraHom x) = 0
      rw [← (spRho R D σ hv).map_d]
      change (spRho R D σ hv).toAlgebraHom (dP1 R x) = 0; rw [hx.closed, map_zero]
    have h := TwistEnd.mulVec_d (spData R D σ hv) hρx_mem (ηVertSP R D H σ hv hφ vS)
    have hmv0 : TwistEnd.mulVec (spData R D σ hv) 0 (ηVertSP R D H σ hv hφ vS) = 0 :=
      ent_ext _ (funext fun _ ↦ by
        rw [TwistEnd.ent_mulVec]
        exact Finset.sum_eq_zero fun _ _ ↦ by
          change (0 : (vAlg R).A) * _ = (0 : (vAlg R).A); exact zero_mul _)
    have hmv0' : TwistEnd.mulVec (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom x) 0 = 0 :=
      ent_ext _ (funext fun _ ↦ by
        rw [TwistEnd.ent_mulVec]
        exact Finset.sum_eq_zero fun _ _ ↦ by
          change TwistEnd.val _ _ _ _ * (0 : (vAlg R).A) = (0 : (vAlg R).A); exact mul_zero _)
    rw [hρd, ηVertSP_d, hmv0, hmv0', smul_zero, sub_zero] at h
    exact h.symm

private lemma spExists_arr_abc {l : P1Label} (hl : l.isPin = false)
    {s : SuccIdx} (hs : s.vert = 3) (hb : s.base = 4)
    (himg : p1SuccLabelImg R true (p1SuccNu R true) l = sToUMat R true (sSingle R s .e (eP1 R 4)))
    (hc0 : Closed0 (withPin := true) R 3 4 (pA R l hl))
    (hπ : spPi3Raw R ⟨(s, .e), hb.symm⟩ = pA R l hl) :
    ∃ u ∈ (module (spData R D σ hv)).grading (-1),
      (∀ g : SPIdx, g.vert ≠ 3 → ent (spData R D σ hv) u g = 0) ∧
      (∀ g : SPIdx, ent (spData R D σ hv) u g * eV R 4 = ent (spData R D σ hv) u g) ∧
      (module (spData R D σ hv)).d u = spArrDiff R D H σ hv hφ 4 3 (pA R l hl) := by
  obtain ⟨hmem, hL, hR, hd⟩ := spArrDiff_closed0_specs R D H σ hv hφ hc0
  refine spExistsLift3 R D H σ hv hφ (r := 4) (m := -1) (by simpa using hmem) hL hR hd
    (-spHom3 R D H σ hv hφ * p1V R (pA R l hl))
    (by have h := SetLike.mul_mem_graded (neg_mem (spSec3_spec R D H σ hv hφ).2.2.2.2.1) (VSpec.ofC0 hc0).mem
        rwa [add_zero] at h)
    (by rw [← mul_assoc, mul_neg, (spSec3_spec R D H σ hv hφ).2.2.2.2.2.1])
    (by rw [mul_assoc]; exact congrArg (_ * ·) (VSpec.ofC0 hc0).right) ?_
  rw [(vAlg R).leibniz (-1) 0 _ _ (neg_mem (spSec3_spec R D H σ hv hφ).2.2.2.2.1) (VSpec.ofC0 hc0).mem,
    (VClosed0.ofC0 hc0).closed, mul_zero, smul_zero, add_zero, map_neg, neg_mul]
  have hsec := (spSec3_spec R D H σ hv hφ).2.2.2.2.2.2.2
  simp_rw [spArrDiff_ent, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  have h1 : (∑ i : { g : SPIdx // g.vert = 3 }, (spPi3 R D H σ hv hφ).φ () i *
      ηVertSPEnt R D H σ hv hφ 3 i.1) = eV R 3 - (vAlg R).d (spHom3 R D H σ hv hφ) := by
    have : ∑ i : { g : SPIdx // g.vert = 3 }, (spPi3 R D H σ hv hφ).φ () i *
        ηVertSPEnt R D H σ hv hφ 3 i.1 =
        ∑ i : { g : SPIdx // g.vert = 3 }, (spPi3 R D H σ hv hφ).φ () i * spSec3 R D H σ hv hφ i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [ηVertSPEnt, i.2]
    rw [this]; exact eq_sub_of_add_eq hsec
  have h2 : ∑ i : { g : SPIdx // g.vert = 3 }, (spPi3 R D H σ hv hφ).φ () i *
      ∑ j : SPIdx, TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (pA R l hl)) i.1 j *
        ηVertSPEnt R D H σ hv hφ 4 j = p1V R (pA R l hl) := by
    rw [Finset.sum_eq_single ⟨⟨(s, .e), hb.symm⟩, hs⟩ (fun i _ hi ↦ by
      rw [Finset.sum_eq_single (mkSP .e .e) (fun j _ hj ↦ by
        change _ * (if j = mkSP .e .e then eV R 4 else 0) = 0; rw [ite_eq_right hj, mul_zero]) (by simp),
        sp_rho_sToU ((sp_succBase_pA l hl).trans himg), val_sSingle,
        ite_eq_right (fun h ↦ hi (Subtype.ext (Subtype.ext (Prod.ext h.1 (by
          rcases i with ⟨⟨⟨a, b⟩, hab⟩, _⟩; dsimp only at h
          rcases h with ⟨h1, _⟩; subst h1
          have hb' : b.vert = 4 := hab.trans hb
          cases b <;> simp [PredIdx.vert] at hb' ⊢))))),
        map_zero]; change _ * (0 * _) = 0; simp) (by simp),
      Finset.sum_eq_single (mkSP .e .e) (fun j _ hj ↦ by
        change _ * (if j = mkSP .e .e then eV R 4 else 0) = 0; rw [ite_eq_right hj, mul_zero]) (by simp),
      sp_rho_sToU ((sp_succBase_pA l hl).trans himg), val_sSingle, ite_eq_left ⟨rfl, rfl⟩]
    have he4 : eP1 (withPin := true) R s.base * eP1 R 4 * eP1 R 4 = eP1 R 4 := by rw [hb, eP1_idem, eP1_idem]
    have hv4 : pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (eP1 (withPin := true) R 4)) .e .e = eV R 4 :=
      (hv 4 .e .e).trans (ite_eq_left ⟨rfl, rfl⟩)
    change p1V R (spPi3Raw R ⟨(s, .e), hb.symm⟩) * (pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom _) .e .e * eV R 4) = p1V R (pA R l hl)
    rw [he4, hv4, hπ, eV_idem_sp]
    exact (VSpec.ofC0 hc0).right
  rw [h1, h2, sub_mul, show eV R 3 * p1V R (pA R l hl) = p1V R (pA R l hl) from (VSpec.ofC0 hc0).left]; abel

theorem spExists_arr_a (k : Fin 3) :
    ∃ u ∈ (module (spData R D σ hv)).grading (-1),
      (∀ g : SPIdx, g.vert ≠ 3 → ent (spData R D σ hv) u g = 0) ∧
      (∀ g : SPIdx, ent (spData R D σ hv) u g * eV R 4 = ent (spData R D σ hv) u g) ∧
      (module (spData R D σ hv)).d u = spArrDiff R D H σ hv hφ 4 3 (aa R k) :=
  spExists_arr_abc R D H σ hv hφ (l := .abv 0 k) rfl rfl rfl rfl (c0_aa R k) rfl

theorem spExists_arr_b (k : Fin 3) :
    ∃ u ∈ (module (spData R D σ hv)).grading (-1),
      (∀ g : SPIdx, g.vert ≠ 3 → ent (spData R D σ hv) u g = 0) ∧
      (∀ g : SPIdx, ent (spData R D σ hv) u g * eV R 4 = ent (spData R D σ hv) u g) ∧
      (module (spData R D σ hv)).d u = spArrDiff R D H σ hv hφ 4 3 (ab R k) :=
  spExists_arr_abc R D H σ hv hφ (l := .abv 1 k) rfl rfl rfl rfl (c0_ab R k) rfl

theorem spExists_arr_c (k : Fin 4) :
    ∃ u ∈ (module (spData R D σ hv)).grading (-1),
      (∀ g : SPIdx, g.vert ≠ 3 → ent (spData R D σ hv) u g = 0) ∧
      (∀ g : SPIdx, ent (spData R D σ hv) u g * eV R 4 = ent (spData R D σ hv) u g) ∧
      (module (spData R D σ hv)).d u = spArrDiff R D H σ hv hφ 4 3 (ac R k) :=
  spExists_arr_abc R D H σ hv hφ (l := .c k) rfl rfl rfl rfl (c0_ac R k) rfl

set_option maxHeartbeats 800000 in
/-- Existence of homotopy for `xR` (`3 ⟶ 2`), locking in the relative sign of `ηVertSP 2` and `ηVertSP 3`. -/
theorem spExists_arr_xR :
    ∃ u ∈ (module (spData R D σ hv)).grading (-1),
      (∀ g : SPIdx, g.vert ≠ 2 → ent (spData R D σ hv) u g = 0) ∧
      (∀ g : SPIdx, ent (spData R D σ hv) u g * eV R 3 = ent (spData R D σ hv) u g) ∧
      (module (spData R D σ hv)).d u = spArrDiff R D H σ hv hφ 3 2 (xR R) := by
  obtain ⟨hmem, hL, hR, hd⟩ := spArrDiff_closed0_specs R D H σ hv hφ (c0_xR R)
  let e3 := spSec3 R D H σ hv hφ
  let h3 := spHom3 R D H σ hv hφ
  let h2 := spHom2 R D H σ hv hφ
  let wCorr : (vAlg R).A :=
    p1V R (aaR R 3) * e3 (sp3OfNat 2) + p1V R (abR R 3) * e3 (sp3OfNat 5) + p1V R (acR R 4) * e3 (sp3OfNat 9)
  let w : (vAlg R).A := -h2 * p1V R (xR R) + p1V R (xR R) * h3 + wCorr
  have hS3 := spSec3_spec R D H σ hv hφ
  have hS2 := spSec2_spec R D H σ hv hφ
  have hwC_mem : wCorr ∈ (vAlg R).grading (-1) :=
    add_mem (add_mem
      (by have h := SetLike.mul_mem_graded (VSpec.ofHS (HasSpec.ofLabel R (.abvR 0 3) rfl)).mem (hS3.1 (sp3OfNat 2))
          exact h)
      (by have h := SetLike.mul_mem_graded (VSpec.ofHS (HasSpec.ofLabel R (.abvR 1 3) rfl)).mem (hS3.1 (sp3OfNat 5))
          exact h))
      (by have h := SetLike.mul_mem_graded (VSpec.ofHS (HasSpec.ofLabel R (.cR 4) rfl)).mem (hS3.1 (sp3OfNat 9))
          exact h)
  have hwC_L : eV R 2 * wCorr = wCorr := by
    simp only [wCorr, mul_add, mul_sub, ← mul_assoc,
      show eV R 2 * p1V R (aaR R 3) = p1V R (aaR R 3) from (VSpec.ofHS (HasSpec.ofLabel R (.abvR 0 3) rfl)).left,
      show eV R 2 * p1V R (abR R 3) = p1V R (abR R 3) from (VSpec.ofHS (HasSpec.ofLabel R (.abvR 1 3) rfl)).left,
      show eV R 2 * p1V R (acR R 4) = p1V R (acR R 4) from (VSpec.ofHS (HasSpec.ofLabel R (.cR 4) rfl)).left]
  have hwC_R : wCorr * eV R 3 = wCorr := by
    simp only [wCorr, e3, add_mul, sub_mul, mul_assoc, hS3.2.2.1]
  refine spExistsLift2 R D H σ hv hφ (r := 3) (m := -1) (by simpa using hmem) hL hR hd w
    (add_mem (add_mem
      (by have h := SetLike.mul_mem_graded (neg_mem hS2.2.2.2.2.1) (VSpec.ofC0 (c0_xR R)).mem; simpa using h)
      (by have h := SetLike.mul_mem_graded (VSpec.ofC0 (c0_xR R)).mem hS3.2.2.2.2.1; simpa using h)) hwC_mem)
    (by simp only [w, h2, mul_add, ← mul_assoc, mul_neg, hS2.2.2.2.2.2.1, show eV R 2 * p1V R (xR R) = p1V R (xR R) from (VSpec.ofC0 (c0_xR R)).left, hwC_L])
    (by simp only [w, h3, add_mul, mul_assoc, show p1V R (xR R) * eV R 3 = p1V R (xR R) from (VSpec.ofC0 (c0_xR R)).right, hS3.2.2.2.2.2.2.1, hwC_R]) ?_
  have hd_e3 : ∀ k : Fin 10, (vAlg R).d (e3 (sp3OfNat ⟨k.1, by omega⟩)) =
      -(spData R D σ hv).δ (sp3OfNat ⟨k.1, by omega⟩).1 (mkSP .r1q .q1) * e3 (sp3OfNat 10) := fun k ↦ by
    have h := hS3.2.2.2.1 (sp3OfNat ⟨k.1, by omega⟩)
    rw [Finset.sum_eq_single (sp3OfNat 10) (fun i _ hi ↦ by
      change (spData R D σ hv).δ _ i.1 * _ = 0
      rw [sp3_delta_nonq R D σ hv _ i (fun heq ↦ hi (Subtype.ext heq)), zero_mul]) (by simp)] at h
    have hs : sgn (spVertSub R D σ hv 3) (sp3OfNat ⟨k.1, by omega⟩) = 1 := by fin_cases k <;> rfl
    rw [hs, one_zsmul] at h
    rw [neg_mul]; exact eq_neg_of_add_eq_zero_right h
  have hρ_row : ∀ g : { g : SPIdx // g.vert = 2 }, ∀ i : { i : SPIdx // i.vert = 3 },
      TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (xR R)) g.1 i.1 =
        match sp2Equiv.symm g, sp3_equiv.symm i with
        | .a k, j => if j.1 = k.1 then eV R 4 else 0
        | .b k, j => if j.1 = 3 + k.1 then eV R 4 else 0
        | .c k, j => if j.1 = 6 + k.1 then eV R 4 else 0
        | .qx, ⟨10, _⟩ => eV R 6
        | _, _ => 0 := by
    intro g i
    obtain ⟨g', rfl⟩ := sp2Equiv.surjective g
    obtain ⟨i', rfl⟩ := sp3_equiv.surjective i
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, sp_rho_sToU (sp_succBase_pA (.kron 1 true) rfl), succXR]
    have hv4 : pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (eP1 (withPin := true) R 4)) .e .e = eV R 4 :=
      (hv 4 .e .e).trans (ite_eq_left ⟨rfl, rfl⟩)
    have hq0R : ∀ k : Fin 2, (σ.comp (p1LocUHom R true)).toAlgebraHom (at_ R * aq0R R k) = 0 := fun k ↦ by
      rw [map_mul, show aq0R R k = pA R (.qR 0 k) rfl from rfl, hφ.qR, mul_zero]
    have hvR0 : ∀ k : Fin 3, (σ.comp (p1LocUHom R true)).toAlgebraHom (-(at_ R * aVR R k)) = 0 := fun k ↦ by
      rw [map_neg, map_mul, show aVR R k = pA R (.vzR 0 k) rfl from rfl, hφ.vzR, mul_zero, neg_zero]
    have hxQ_v : ∀ b : PredIdx, pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (xQ R)) b .q1 =
        if b = .q0x then eV R 6 else 0 := fun b ↦ by
      rw [hφ.xQ, predXQ, val_pSingle_spec R (a := .q0x) (b := .q1) (eV_spec R 6)]; simp
    have he4s : HasSpec (withPin := true) R 4 4 0 (eP1 R 4) := ⟨eP1_idem R _, eP1_idem R _, eP1_mem R _⟩
    have hs4a := fun k : Fin 2 ↦ val_sSingle_spec R (a := .r0a k) (b := .r1a k.castSucc) he4s
    have hs4b := fun k : Fin 2 ↦ val_sSingle_spec R (a := .r0b k) (b := .r1b k.castSucc) he4s
    have hs4c := fun k : Fin 3 ↦ val_sSingle_spec R (a := .r0c k) (b := .r1c k.castSucc) he4s
    have hz : ∀ j' i' : PredIdx, pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom 0) j' i' = 0 := fun _ _ ↦ by
      rw [map_zero]; rfl
    have hz0 : ∀ j' i' : PredIdx, pVal R (0 : PMat R D) j' i' = 0 := fun _ _ ↦ rfl
    have hq0Rs := fun k : Fin 2 ↦ val_sSingle_spec R (a := .r0a k) (b := .r1q)
      ((c0_t (withPin := true) R).spec.mul (HasSpec.ofLabel R (.qR 0 k) rfl))
    have hvRs := fun k : Fin 3 ↦ val_sSingle_spec R (a := .r0c k) (b := .r1q)
      ((c0_t (withPin := true) R).spec.mul (HasSpec.ofLabel R (.vzR 0 k) rfl)).neg
    have hxQs := val_sSingle_spec R (a := .r0q) (b := .r1q) (c0_xQ (withPin := true) R).spec
    rw [sVal_add, sVal_add, sVal_add, sVal_add, sVal_add, sVal_sum, sVal_sum, sVal_sum, sVal_sum, sVal_sum]
    rcases i' with ⟨n, hn⟩
    cases g' with
    | a k =>
      fin_cases k <;> interval_cases n <;>
        (simp only [sp2Equiv, sp2ToSub, sp3_equiv, sp3OfNat, Equiv.coe_fn_mk, mkSP,
          Fin.sum_univ_two, Fin.sum_univ_three, hs4a, hs4b, hs4c, hxQs, hq0Rs, hvRs,
          reduceCtorEq, false_and, and_false, and_true, true_and, ↓reduceIte,
          SuccIdx.r0a.injEq, SuccIdx.r1a.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, Fin.reduceEq, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
          add_zero, zero_add, hz, hz0, hv4, hq0R, Nat.reduceEqDiff]; try rfl)
    | b k =>
      fin_cases k <;> interval_cases n <;>
        (simp only [sp2Equiv, sp2ToSub, sp3_equiv, sp3OfNat, Equiv.coe_fn_mk, mkSP,
          Fin.sum_univ_two, Fin.sum_univ_three, hs4a, hs4b, hs4c, hxQs, hq0Rs, hvRs,
          reduceCtorEq, false_and, and_false, and_true, true_and, ↓reduceIte,
          SuccIdx.r0b.injEq, SuccIdx.r1b.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, Fin.reduceEq, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
          add_zero, zero_add, hz, hz0, hv4, Nat.reduceEqDiff]; try rfl)
    | c k =>
      fin_cases k <;> interval_cases n <;>
        (simp only [sp2Equiv, sp2ToSub, sp3_equiv, sp3OfNat, Equiv.coe_fn_mk, mkSP,
          Fin.sum_univ_two, Fin.sum_univ_three, hs4a, hs4b, hs4c, hxQs, hq0Rs, hvRs,
          reduceCtorEq, false_and, and_false, and_true, true_and, ↓reduceIte,
          SuccIdx.r0c.injEq, SuccIdx.r1c.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, Fin.reduceEq, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
          show (2 : Fin 3).castSucc = 2 from rfl,
          add_zero, zero_add, hz, hz0, hv4, hvR0, Nat.reduceEqDiff]; try rfl)
    | qx | qy | qr =>
      interval_cases n <;>
        (simp only [sp2Equiv, sp2ToSub, sp3_equiv, sp3OfNat, Equiv.coe_fn_mk, mkSP,
          Fin.sum_univ_two, Fin.sum_univ_three, hs4a, hs4b, hs4c, hxQs, hq0Rs, hvRs,
          reduceCtorEq, false_and, and_false, and_true, true_and, ↓reduceIte,
          add_zero, zero_add, hz, hz0, hxQ_v]; try rfl)
  simp_rw [spArrDiff_ent, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  have h1 : (∑ i : { g : SPIdx // g.vert = 2 }, (spPi2 R D H σ hv hφ).φ () i *
      ηVertSPEnt R D H σ hv hφ 2 i.1) = eV R 2 - (vAlg R).d h2 := by
    rw [show ∑ i : { g : SPIdx // g.vert = 2 }, (spPi2 R D H σ hv hφ).φ () i *
        ηVertSPEnt R D H σ hv hφ 2 i.1 =
        ∑ i : { g : SPIdx // g.vert = 2 }, (spPi2 R D H σ hv hφ).φ () i * spSec2 R D H σ hv hφ i from
      Finset.sum_congr rfl fun i _ ↦ by simp [ηVertSPEnt, i.2]]
    exact eq_sub_of_add_eq hS2.2.2.2.2.2.2.2
  have h2_sum : ∑ g : { g : SPIdx // g.vert = 2 }, (spPi2 R D H σ hv hφ).φ () g *
      ∑ j : SPIdx, TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (xR R)) g.1 j *
        ηVertSPEnt R D H σ hv hφ 3 j =
      ∑ i : { i : SPIdx // i.vert = 3 },
        (∑ g : { g : SPIdx // g.vert = 2 }, (spPi2 R D H σ hv hφ).φ () g *
          TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (xR R)) g.1 i.1) * e3 i := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm, sum_subtype_of_zero (fun j : SPIdx ↦ j.vert = 3) _ fun j hj ↦
      Finset.sum_eq_zero fun g _ ↦ by simp [ηVertSPEnt, hj]]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_mul, ηVertSPEnt, i.2, e3]
  have hπ_ρ : ∀ i : { i : SPIdx // i.vert = 3 },
      (∑ g : { g : SPIdx // g.vert = 2 }, (spPi2 R D H σ hv hφ).φ () g *
        TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (xR R)) g.1 i.1) =
      match sp3_equiv.symm i with
      | ⟨0, _⟩ => p1V R (xR R * aa R 0) | ⟨1, _⟩ => p1V R (xR R * aa R 1) | ⟨2, _⟩ => 0
      | ⟨3, _⟩ => p1V R (xR R * ab R 0) | ⟨4, _⟩ => p1V R (xR R * ab R 1) | ⟨5, _⟩ => 0
      | ⟨6, _⟩ => p1V R (xR R * ac R 0) | ⟨7, _⟩ => p1V R (xR R * ac R 1)
      | ⟨8, _⟩ => p1V R (xR R * ac R 2) | ⟨9, _⟩ => 0
      | ⟨10, _⟩ => p1V R (spPi2Raw R .qx) := by
    intro i; obtain ⟨k, rfl⟩ := sp3_equiv.surjective i
    rw [← Equiv.sum_comp sp2Equiv]
    have hsp : ∀ f : SP2Idx → (vAlg R).A, ∑ g : SP2Idx, f g =
        f (.a 0) + f (.a 1) + f (.b 0) + f (.b 1) + f (.c 0) + f (.c 1) + f (.c 2) + f .qx + f .qy + f .qr :=
      fun f ↦ by
        change sp2All.toFinset.sum f = _; rw [List.sum_toFinset _ (by decide)]
        simp [sp2All, add_assoc]
    have hpi2 : ∀ x : SP2Idx, (spPi2 R D H σ hv hφ).φ () (sp2Equiv x) = p1V R (spPi2Raw R x) :=
      fun x ↦ by dsimp only [spPi2]; rw [Equiv.symm_apply_apply]
    rw [hsp]; simp_rw [hρ_row, hpi2, Equiv.symm_apply_apply]
    have ha4 : ∀ k : Fin 3, p1V R (xR R * aa R k) * eV R 4 = p1V R (xR R * aa R k) := fun k ↦ (VSpec.ofC0 ((c0_xR R).mul (c0_aa R k))).right
    have hb4 : ∀ k : Fin 3, p1V R (xR R * ab R k) * eV R 4 = p1V R (xR R * ab R k) := fun k ↦ (VSpec.ofC0 ((c0_xR R).mul (c0_ab R k))).right
    have hc4 : ∀ k : Fin 4, p1V R (xR R * ac R k) * eV R 4 = p1V R (xR R * ac R k) := fun k ↦ (VSpec.ofC0 ((c0_xR R).mul (c0_ac R k))).right
    have hqx6 : p1V R (spPi2Raw R .qx) * eV R 6 = p1V R (spPi2Raw R .qx) := (VSpec.ofHS (spPi2Raw_spec R .qx)).right
    rcases k with ⟨k, hk⟩
    have hcs : (0 : Fin 2).castSucc = 0 ∧ (1 : Fin 2).castSucc = 1 ∧
        (0 : Fin 3).castSucc = 0 ∧ (1 : Fin 3).castSucc = 1 ∧ (2 : Fin 3).castSucc = 2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    interval_cases k
    all_goals first
      | (simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero, Nat.zero_add, Nat.reduceAdd,
          ↓reduceIte, Nat.reduceEqDiff, mul_zero, zero_mul, add_zero, zero_add, hqx6]; done)
      | (simp only [spPi2Raw, hcs, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero, Nat.zero_add, Nat.reduceAdd,
          ↓reduceIte, Nat.reduceEqDiff, mul_zero, zero_mul, add_zero, zero_add, ha4, hb4, hc4]; done)
  rw [h1, h2_sum]
  simp_rw [hπ_ρ]
  rw [← Equiv.sum_comp sp3_equiv]
  simp_rw [Equiv.symm_apply_apply]
  have hsec3 : p1V R (xR R) * (vAlg R).d h3 = p1V R (xR R) -
      ∑ k : Fin 11, p1V R (xR R) * (spPi3 R D H σ hv hφ).φ () (sp3OfNat k) * e3 (sp3OfNat k) := by
    have := eq_sub_of_add_eq' hS3.2.2.2.2.2.2.2
    rw [this, mul_sub, show p1V R (xR R) * eV R 3 = p1V R (xR R) from (VSpec.ofC0 (c0_xR R)).right, Finset.mul_sum, ← Equiv.sum_comp sp3_equiv]
    simp_rw [← mul_assoc]; rfl
  have hdw : (vAlg R).d w = -(vAlg R).d h2 * p1V R (xR R) + p1V R (xR R) * (vAlg R).d h3 + (vAlg R).d wCorr := by
    dsimp only [w]
    rw [map_add, map_add,
      (vAlg R).leibniz (-1) 0 _ _ (neg_mem hS2.2.2.2.2.1) (VSpec.ofC0 (c0_xR R)).mem,
      (VClosed0.ofC0 (c0_xR R)).closed, mul_zero, smul_zero, add_zero, map_neg, neg_mul,
      (vAlg R).leibniz 0 (-1) _ _ (VSpec.ofC0 (c0_xR R)).mem hS3.2.2.2.2.1,
      (VClosed0.ofC0 (c0_xR R)).closed, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul]
  have hdwC : (vAlg R).d wCorr =
      p1V R (xR R * aa R 2) * e3 (sp3OfNat 2) + p1V R (aaR R 3 * at_ R * aq0 R 2) * e3 (sp3OfNat 10) +
      p1V R (xR R * ab R 2) * e3 (sp3OfNat 5) + p1V R (abR R 3 * at_ R * aq1 R 2) * e3 (sp3OfNat 10) +
      p1V R (xR R * ac R 3) * e3 (sp3OfNat 9) - p1V R (acR R 4 * at_ R * aV R 3) * e3 (sp3OfNat 10) := by
    dsimp only [wCorr]
    rw [map_add, map_add,
      (vAlg R).leibniz (-1) 0 _ _ (VSpec.ofHS (HasSpec.ofLabel R (.abvR 0 3) rfl)).mem (hS3.1 (sp3OfNat 2)),
      (vAlg R).leibniz (-1) 0 _ _ (VSpec.ofHS (HasSpec.ofLabel R (.abvR 1 3) rfl)).mem (hS3.1 (sp3OfNat 5)),
      (vAlg R).leibniz (-1) 0 _ _ (VSpec.ofHS (HasSpec.ofLabel R (.cR 4) rfl)).mem (hS3.1 (sp3OfNat 9)),
      show (vAlg R).d (e3 (sp3OfNat 2)) = -(spData R D σ hv).δ (sp3OfNat 2).1 (mkSP .r1q .q1) * e3 (sp3OfNat 10) from hd_e3 2,
      show (vAlg R).d (e3 (sp3OfNat 5)) = -(spData R D σ hv).δ (sp3OfNat 5).1 (mkSP .r1q .q1) * e3 (sp3OfNat 10) from hd_e3 5,
      show (vAlg R).d (e3 (sp3OfNat 9)) = -(spData R D σ hv).δ (sp3OfNat 9).1 (mkSP .r1q .q1) * e3 (sp3OfNat 10) from hd_e3 9,
      show (spData R D σ hv).δ (sp3OfNat 2).1 (mkSP .r1q .q1) = p1V R (at_ R * aq0 R 2) from sp3_delta_r1q R D H σ hv hφ (sp3OfNat 2),
      show (spData R D σ hv).δ (sp3OfNat 5).1 (mkSP .r1q .q1) = p1V R (at_ R * aq1 R 2) from sp3_delta_r1q R D H σ hv hφ (sp3OfNat 5),
      show (spData R D σ hv).δ (sp3OfNat 9).1 (mkSP .r1q .q1) = p1V R (-(at_ R * aV R 3)) from sp3_delta_r1q R D H σ hv hφ (sp3OfNat 9),
      ← (p1LocVHom R true).map_d, ← (p1LocVHom R true).map_d, ← (p1LocVHom R true).map_d]
    change (p1V R (dP1 R (aaR R 3)) * _ + _) + (p1V R (dP1 R (abR R 3)) * _ + _) + (p1V R (dP1 R (acR R 4)) * _ + _) = _
    simp only [show aaR R 3 = pA R (.abvR 0 3) rfl from rfl, show abR R 3 = pA R (.abvR 1 3) rfl from rfl,
      show acR R 4 = pA R (.cR 4) rfl from rfl, dP1_pA, p1LabelBoundary, aa, ab, ac,
      Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul,
      p1V, map_mul, map_neg, neg_mul, mul_neg, neg_neg, mul_assoc, e3]
    abel
  rw [hdw, hsec3, hdwC, sub_mul, show eV R 2 * p1V R (xR R) = p1V R (xR R) from (VSpec.ofC0 (c0_xR R)).left]
  simp_rw [sum_fin11, show ∀ k : Fin 11, sp3_equiv k = sp3OfNat k from fun _ ↦ rfl]
  simp only [spPi3, spPi3Raw, spPi2Raw, sp3OfNat, zero_mul, add_zero, zero_add,
    p1V, map_add, map_sub, map_mul, map_neg, add_mul, sub_mul, neg_mul, mul_neg, neg_neg, mul_assoc]
  abel

private lemma yR_ring_identity {M : Type} [AddCommGroup M]
    (yr dh2 a0 a1 a2 b0 b1 b2 c0 c1 c2 c3 r2 : M)
    (xa0 xa1 xb0 xb1 xc0 xc1 xc2 : M)
    (qa0 qa1 qa2 qb0 qb1 qb2 qc0 qc1 qc2 qc3 : M) :
    (yr - dh2) - (xa0 + xa1 + xb0 + xb1 + xc0 + xc1 + xc2 +
      (r2 - qa0 + qa1 + qa2 - qb0 + qb1 + qb2 + qc0 - qc1 - qc2 - qc3)) =
    (-dh2 + (yr - (a0 + a1 + a2 + b0 + b1 + b2 + c0 + c1 + c2 + c3 + r2))) +
      ((a0 + qa0) - ((xa0 - a1) + qa1) - ((xa1 - a2) + qa2) +
       (b0 + qb0) - ((xb0 - b1) + qb1) - ((xb1 - b2) + qb2) +
       (c0 + -qc0) - ((xc0 - c1) + -qc1) - ((xc1 - c2) + -qc2) - ((xc2 - c3) + -qc3)) := by
  abel

set_option maxHeartbeats 400000 in
private lemma spYRRhoRow (hφ : PredBasicAgree R D H (σ.comp (p1LocUHom R true)))
    (g : { g : SPIdx // g.vert = 2 }) (i : { i : SPIdx // i.vert = 3 }) :
    TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (yR R)) g.1 i.1 =
      match sp2Equiv.symm g, sp3_equiv.symm i with
      | .a k, j => if j.1 = k.1 + 1 then eV R 4 else 0
      | .b k, j => if j.1 = 4 + k.1 then eV R 4 else 0
      | .c k, j => if j.1 = 7 + k.1 then eV R 4 else 0
      | .qy, ⟨10, _⟩ => eV R 6
      | _, _ => 0 := by
  obtain ⟨g', rfl⟩ := sp2Equiv.surjective g
  obtain ⟨i', rfl⟩ := sp3_equiv.surjective i
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, sp_rho_sToU (sp_succBase_pA (.kron 1 false) rfl), succYR]
  have hv4 : pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (eP1 (withPin := true) R 4)) .e .e = eV R 4 :=
    (hv 4 .e .e).trans (ite_eq_left ⟨rfl, rfl⟩)
  have hq1R0 : ∀ k : Fin 2, (σ.comp (p1LocUHom R true)).toAlgebraHom (-(at_ R * aq1R R k)) = 0 := fun k ↦ by
    rw [map_neg, map_mul, show aq1R R k = pA R (.qR 1 k) rfl from rfl, hφ.qR, mul_zero, neg_zero]
  have hyQ_v : ∀ b : PredIdx, pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom (yQ R)) b .q1 =
      if b = .q0y then eV R 6 else 0 := fun b ↦ by
    rw [hφ.yQ, predYQ, val_pSingle_spec R (a := .q0y) (b := .q1) (eV_spec R 6)]; simp
  have he4s : HasSpec (withPin := true) R 4 4 0 (eP1 R 4) := ⟨eP1_idem R _, eP1_idem R _, eP1_mem R _⟩
  have hs4a := fun k : Fin 2 ↦ val_sSingle_spec R (a := .r0a k) (b := .r1a k.succ) he4s
  have hs4b := fun k : Fin 2 ↦ val_sSingle_spec R (a := .r0b k) (b := .r1b k.succ) he4s
  have hs4c := fun k : Fin 3 ↦ val_sSingle_spec R (a := .r0c k) (b := .r1c k.succ) he4s
  have hz : ∀ j' i' : PredIdx, pVal R ((σ.comp (p1LocUHom R true)).toAlgebraHom 0) j' i' = 0 := fun _ _ ↦ by
    rw [map_zero]; rfl
  have hz0 : ∀ j' i' : PredIdx, pVal R (0 : PMat R D) j' i' = 0 := fun _ _ ↦ rfl
  have hq1Rs := fun k : Fin 2 ↦ val_sSingle_spec R (a := .r0b k) (b := .r1q)
    ((c0_t (withPin := true) R).spec.mul (HasSpec.ofLabel R (.qR 1 k) rfl)).neg
  have hyQs := val_sSingle_spec R (a := .r0q) (b := .r1q) (c0_yQ (withPin := true) R).spec
  rw [sVal_add, sVal_add, sVal_add, sVal_add, sVal_sum, sVal_sum, sVal_sum, sVal_sum]
  rcases i' with ⟨n, hn⟩
  cases g' with
  | a k =>
    fin_cases k <;> interval_cases n <;>
      (simp only [sp2Equiv, sp2ToSub, sp3_equiv, sp3OfNat, Equiv.coe_fn_mk, mkSP,
        Fin.sum_univ_two, Fin.sum_univ_three, hs4a, hs4b, hs4c, hyQs, hq1Rs,
        reduceCtorEq, false_and, and_false, and_true, ↓reduceIte,
        SuccIdx.r0a.injEq, SuccIdx.r1a.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, Fin.reduceEq, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        add_zero, zero_add, hz, hz0, hv4, Nat.reduceEqDiff]; try rfl)
  | b k =>
    fin_cases k <;> interval_cases n <;>
      (simp only [sp2Equiv, sp2ToSub, sp3_equiv, sp3OfNat, Equiv.coe_fn_mk, mkSP,
        Fin.sum_univ_two, Fin.sum_univ_three, hs4a, hs4b, hs4c, hyQs, hq1Rs,
        reduceCtorEq, false_and, and_false, and_true, ↓reduceIte,
        SuccIdx.r0b.injEq, SuccIdx.r1b.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, Fin.reduceEq, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        add_zero, zero_add, hz, hz0, hv4, hq1R0, Nat.reduceEqDiff]; try rfl)
  | c k =>
    fin_cases k <;> interval_cases n <;>
      (simp only [sp2Equiv, sp2ToSub, sp3_equiv, sp3OfNat, Equiv.coe_fn_mk, mkSP,
        Fin.sum_univ_two, Fin.sum_univ_three, hs4a, hs4b, hs4c, hyQs, hq1Rs,
        reduceCtorEq, false_and, and_false, and_true, ↓reduceIte,
        SuccIdx.r0c.injEq, SuccIdx.r1c.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, Fin.reduceEq, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).succ = 3 from rfl,
        add_zero, zero_add, hz, hz0, hv4, Nat.reduceEqDiff]; try rfl)
  | qx | qy | qr =>
    interval_cases n <;>
      (simp only [sp2Equiv, sp2ToSub, sp3_equiv, sp3OfNat, Equiv.coe_fn_mk, mkSP,
        Fin.sum_univ_two, Fin.sum_univ_three, hs4a, hs4b, hs4c, hyQs, hq1Rs,
        reduceCtorEq, false_and, and_false, and_true, true_and, ↓reduceIte,
        add_zero, zero_add, hz, hz0, hyQ_v]; try rfl)

set_option maxHeartbeats 800000 in
/-- Existence of homotopy for `yR` (`3 ⟶ 2`), locking in the relative sign of `ηVertSP 2` and `ηVertSP 3`. -/
theorem spExists_arr_yR :
    ∃ u ∈ (module (spData R D σ hv)).grading (-1),
      (∀ g : SPIdx, g.vert ≠ 2 → ent (spData R D σ hv) u g = 0) ∧
      (∀ g : SPIdx, ent (spData R D σ hv) u g * eV R 3 = ent (spData R D σ hv) u g) ∧
      (module (spData R D σ hv)).d u = spArrDiff R D H σ hv hφ 3 2 (yR R) := by
  obtain ⟨hmem, hL, hR, hd⟩ := spArrDiff_closed0_specs R D H σ hv hφ (c0_yR R)
  let e3 := spSec3 R D H σ hv hφ
  let h3 := spHom3 R D H σ hv hφ
  let h2 := spHom2 R D H σ hv hφ
  let wCorr : (vAlg R).A :=
    p1V R (aaR R 0) * e3 (sp3OfNat 0) - p1V R (aaR R 1) * e3 (sp3OfNat 1) - p1V R (aaR R 2) * e3 (sp3OfNat 2) +
    p1V R (abR R 0) * e3 (sp3OfNat 3) - p1V R (abR R 1) * e3 (sp3OfNat 4) - p1V R (abR R 2) * e3 (sp3OfNat 5) +
    p1V R (acR R 0) * e3 (sp3OfNat 6) - p1V R (acR R 1) * e3 (sp3OfNat 7) -
    p1V R (acR R 2) * e3 (sp3OfNat 8) - p1V R (acR R 3) * e3 (sp3OfNat 9)
  let w : (vAlg R).A := -h2 * p1V R (yR R) + p1V R (yR R) * h3 + wCorr
  have hS3 := spSec3_spec R D H σ hv hφ
  have hS2 := spSec2_spec R D H σ hv hφ
  have htm : ∀ (l : P1Label) (hl : l.isPin = false) (k : Fin 10),
      l.deg = -1 → l.tgt = 2 → l.src = 4 →
      p1V R (pA R l hl) * e3 (sp3OfNat ⟨k.1, by omega⟩) ∈ (vAlg R).grading (-1) := fun l hl k hd' ht' hs' ↦ by
    have hs : VSpec R 2 4 (-1) (p1V R (pA R l hl)) := by
      rw [← ht', ← hs', ← hd']; exact VSpec.ofHS (HasSpec.ofLabel R l hl)
    have h := SetLike.mul_mem_graded hs.mem (hS3.1 (sp3OfNat ⟨k.1, by omega⟩))
    fin_cases k <;> exact h
  have htL : ∀ (l : P1Label) (hl : l.isPin = false) (k : Fin 11),
      l.tgt = 2 → eV R 2 * (p1V R (pA R l hl) * e3 (sp3OfNat k)) =
        p1V R (pA R l hl) * e3 (sp3OfNat k) := fun l hl k ht' ↦ by
    rw [← mul_assoc]
    have h1 : eV R 2 * p1V R (pA R l hl) = p1V R (pA R l hl) := by
      have := (VSpec.ofHS (HasSpec.ofLabel R l hl)).left; rwa [ht'] at this
    exact congrArg (· * _) h1
  refine spExistsLift2 R D H σ hv hφ (r := 3) (m := -1) (by simpa using hmem) hL hR hd w
    (add_mem (add_mem
      (by have h := SetLike.mul_mem_graded (neg_mem hS2.2.2.2.2.1) (VSpec.ofC0 (c0_yR R)).mem; simpa using h)
      (by have h := SetLike.mul_mem_graded (VSpec.ofC0 (c0_yR R)).mem hS3.2.2.2.2.1; simpa using h))
      (sub_mem (sub_mem (sub_mem (add_mem (sub_mem (sub_mem (add_mem (sub_mem (sub_mem
        (htm (.abvR 0 0) rfl 0 rfl rfl rfl) (htm (.abvR 0 1) rfl 1 rfl rfl rfl))
        (htm (.abvR 0 2) rfl 2 rfl rfl rfl)) (htm (.abvR 1 0) rfl 3 rfl rfl rfl))
        (htm (.abvR 1 1) rfl 4 rfl rfl rfl)) (htm (.abvR 1 2) rfl 5 rfl rfl rfl))
        (htm (.cR 0) rfl 6 rfl rfl rfl)) (htm (.cR 1) rfl 7 rfl rfl rfl))
        (htm (.cR 2) rfl 8 rfl rfl rfl)) (htm (.cR 3) rfl 9 rfl rfl rfl)))
    (by
      have hL_c : eV R 2 * wCorr = wCorr := by
        simp only [wCorr, mul_add, mul_sub, show aaR R 0 = pA R (.abvR 0 0) rfl from rfl,
          show aaR R 1 = pA R (.abvR 0 1) rfl from rfl, show aaR R 2 = pA R (.abvR 0 2) rfl from rfl,
          show abR R 0 = pA R (.abvR 1 0) rfl from rfl, show abR R 1 = pA R (.abvR 1 1) rfl from rfl,
          show abR R 2 = pA R (.abvR 1 2) rfl from rfl, show acR R 0 = pA R (.cR 0) rfl from rfl,
          show acR R 1 = pA R (.cR 1) rfl from rfl, show acR R 2 = pA R (.cR 2) rfl from rfl,
          show acR R 3 = pA R (.cR 3) rfl from rfl,           htL (.abvR 0 0) rfl 0 rfl, htL (.abvR 0 1) rfl 1 rfl, htL (.abvR 0 2) rfl 2 rfl,
          htL (.abvR 1 0) rfl 3 rfl, htL (.abvR 1 1) rfl 4 rfl, htL (.abvR 1 2) rfl 5 rfl,
          htL (.cR 0) rfl 6 rfl, htL (.cR 1) rfl 7 rfl, htL (.cR 2) rfl 8 rfl, htL (.cR 3) rfl 9 rfl]
      simp only [w, h2, mul_add, ← mul_assoc, mul_neg, hS2.2.2.2.2.2.1, show eV R 2 * p1V R (yR R) = p1V R (yR R) from (VSpec.ofC0 (c0_yR R)).left, hL_c])
    (by simp only [w, wCorr, h3, e3, add_mul, sub_mul, mul_assoc, show p1V R (yR R) * eV R 3 = p1V R (yR R) from (VSpec.ofC0 (c0_yR R)).right, hS3.2.2.2.2.2.2.1, hS3.2.2.1]) ?_
  have hd_term : ∀ (l : P1Label) (hl : l.isPin = false) (k : Fin 11),
      k.1 < 10 → l.deg = -1 →
      (vAlg R).d (p1V R (pA R l hl) * e3 (sp3OfNat k)) =
        p1V R (p1LabelBoundary R l) * e3 (sp3OfNat k) +
        p1V R (pA R l hl) * ((spData R D σ hv).δ (sp3OfNat k).1 (mkSP .r1q .q1) * e3 (sp3OfNat 10)) := by
    intro l hl k hk hd'
    have hme : p1V R (pA R l hl) ∈ (vAlg R).grading (-1) := by
      rw [← hd']; exact (VSpec.ofHS (HasSpec.ofLabel R l hl)).mem
    have hme3 : e3 (sp3OfNat k) ∈ (vAlg R).grading 0 := by
      have h := hS3.1 (sp3OfNat k); fin_cases k <;> first | exact absurd hk (by decide) | exact h
    have hde3 : (vAlg R).d (e3 (sp3OfNat k)) =
        -(spData R D σ hv).δ (sp3OfNat k).1 (mkSP .r1q .q1) * e3 (sp3OfNat 10) := by
      have h := hS3.2.2.2.1 (sp3OfNat k)
      rw [Finset.sum_eq_single (sp3OfNat 10) (fun i _ hi ↦ by
        change (spData R D σ hv).δ _ i.1 * _ = 0
        rw [sp3_delta_nonq R D σ hv _ i (fun heq ↦ hi (Subtype.ext heq)), zero_mul]) (by simp)] at h
      have hs : sgn (spVertSub R D σ hv 3) (sp3OfNat k) = 1 := by fin_cases k <;> first | exact absurd hk (by decide) | rfl
      rw [hs, one_zsmul] at h; rw [neg_mul]; exact eq_neg_of_add_eq_zero_right h
    rw [(vAlg R).leibniz (-1) 0 _ _ hme hme3, hde3, ← (p1LocVHom R true).map_d]
    change p1V R (dP1 R (pA R l hl)) * _ + _ = _
    rw [dP1_pA]; simp [neg_mul]
  have hρ_row := spYRRhoRow R D H σ hv hφ
  simp_rw [spArrDiff_ent, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  have h1 : (∑ i : { g : SPIdx // g.vert = 2 }, (spPi2 R D H σ hv hφ).φ () i *
      ηVertSPEnt R D H σ hv hφ 2 i.1) = eV R 2 - (vAlg R).d h2 := by
    rw [show ∑ i : { g : SPIdx // g.vert = 2 }, (spPi2 R D H σ hv hφ).φ () i *
        ηVertSPEnt R D H σ hv hφ 2 i.1 =
        ∑ i : { g : SPIdx // g.vert = 2 }, (spPi2 R D H σ hv hφ).φ () i * spSec2 R D H σ hv hφ i from
      Finset.sum_congr rfl fun i _ ↦ by simp [ηVertSPEnt, i.2]]
    exact eq_sub_of_add_eq hS2.2.2.2.2.2.2.2
  have h2_sum : ∑ g : { g : SPIdx // g.vert = 2 }, (spPi2 R D H σ hv hφ).φ () g *
      ∑ j : SPIdx, TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (yR R)) g.1 j *
        ηVertSPEnt R D H σ hv hφ 3 j =
      ∑ i : { i : SPIdx // i.vert = 3 },
        (∑ g : { g : SPIdx // g.vert = 2 }, (spPi2 R D H σ hv hφ).φ () g *
          TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (yR R)) g.1 i.1) * e3 i := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm, sum_subtype_of_zero (fun j : SPIdx ↦ j.vert = 3) _ fun j hj ↦
      Finset.sum_eq_zero fun g _ ↦ by simp [ηVertSPEnt, hj]]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_mul, ηVertSPEnt, i.2, e3]
  have hπ_ρ : ∀ i : { i : SPIdx // i.vert = 3 },
      (∑ g : { g : SPIdx // g.vert = 2 }, (spPi2 R D H σ hv hφ).φ () g *
        TwistEnd.val (spData R D σ hv) ((spRho R D σ hv).toAlgebraHom (yR R)) g.1 i.1) =
      match sp3_equiv.symm i with
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => p1V R (xR R * aa R 0) | ⟨2, _⟩ => p1V R (xR R * aa R 1)
      | ⟨3, _⟩ => 0 | ⟨4, _⟩ => p1V R (xR R * ab R 0) | ⟨5, _⟩ => p1V R (xR R * ab R 1)
      | ⟨6, _⟩ => 0 | ⟨7, _⟩ => p1V R (xR R * ac R 0) | ⟨8, _⟩ => p1V R (xR R * ac R 1)
      | ⟨9, _⟩ => p1V R (xR R * ac R 2) | ⟨10, _⟩ => p1V R (spPi2Raw R .qy) := by
    intro i; obtain ⟨k, rfl⟩ := sp3_equiv.surjective i
    rw [← Equiv.sum_comp sp2Equiv]
    have hsp : ∀ f : SP2Idx → (vAlg R).A, ∑ g : SP2Idx, f g =
        f (.a 0) + f (.a 1) + f (.b 0) + f (.b 1) + f (.c 0) + f (.c 1) + f (.c 2) + f .qx + f .qy + f .qr :=
      fun f ↦ by
        change sp2All.toFinset.sum f = _; rw [List.sum_toFinset _ (by decide)]
        simp [sp2All, add_assoc]
    have hpi2 : ∀ x : SP2Idx, (spPi2 R D H σ hv hφ).φ () (sp2Equiv x) = p1V R (spPi2Raw R x) :=
      fun x ↦ by dsimp only [spPi2]; rw [Equiv.symm_apply_apply]
    rw [hsp]; simp_rw [hρ_row, hpi2, Equiv.symm_apply_apply]
    have ha4 : ∀ k : Fin 3, p1V R (xR R * aa R k) * eV R 4 = p1V R (xR R * aa R k) := fun k ↦ (VSpec.ofC0 ((c0_xR R).mul (c0_aa R k))).right
    have hb4 : ∀ k : Fin 3, p1V R (xR R * ab R k) * eV R 4 = p1V R (xR R * ab R k) := fun k ↦ (VSpec.ofC0 ((c0_xR R).mul (c0_ab R k))).right
    have hc4 : ∀ k : Fin 4, p1V R (xR R * ac R k) * eV R 4 = p1V R (xR R * ac R k) := fun k ↦ (VSpec.ofC0 ((c0_xR R).mul (c0_ac R k))).right
    have hqy6 : p1V R (spPi2Raw R .qy) * eV R 6 = p1V R (spPi2Raw R .qy) := (VSpec.ofHS (spPi2Raw_spec R .qy)).right
    rcases k with ⟨k, hk⟩
    have hcs : (0 : Fin 2).castSucc = 0 ∧ (1 : Fin 2).castSucc = 1 ∧
        (0 : Fin 3).castSucc = 0 ∧ (1 : Fin 3).castSucc = 1 ∧ (2 : Fin 3).castSucc = 2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    interval_cases k
    all_goals first
      | (simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero, Nat.zero_add, Nat.reduceAdd,
          ↓reduceIte, Nat.reduceEqDiff, mul_zero, zero_mul, add_zero, zero_add, hqy6]; done)
      | (simp only [spPi2Raw, hcs, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero, Nat.zero_add, Nat.reduceAdd,
          ↓reduceIte, Nat.reduceEqDiff, mul_zero, zero_mul, add_zero, zero_add, ha4, hb4, hc4]; done)
  rw [h1, h2_sum]
  simp_rw [hπ_ρ]
  rw [← Equiv.sum_comp sp3_equiv]
  simp_rw [Equiv.symm_apply_apply]
  have hsec3 : p1V R (yR R) * (vAlg R).d h3 = p1V R (yR R) -
      ∑ k : Fin 11, p1V R (yR R) * (spPi3 R D H σ hv hφ).φ () (sp3OfNat k) * e3 (sp3OfNat k) := by
    have := eq_sub_of_add_eq' hS3.2.2.2.2.2.2.2
    rw [this, mul_sub, show p1V R (yR R) * eV R 3 = p1V R (yR R) from (VSpec.ofC0 (c0_yR R)).right, Finset.mul_sum, ← Equiv.sum_comp sp3_equiv]
    simp_rw [← mul_assoc]; rfl
  have hdw : (vAlg R).d w = -(vAlg R).d h2 * p1V R (yR R) + p1V R (yR R) * (vAlg R).d h3 + (vAlg R).d wCorr := by
    dsimp only [w]
    rw [map_add, map_add,
      (vAlg R).leibniz (-1) 0 _ _ (neg_mem hS2.2.2.2.2.1) (VSpec.ofC0 (c0_yR R)).mem,
      (VClosed0.ofC0 (c0_yR R)).closed, mul_zero, smul_zero, add_zero, map_neg, neg_mul,
      (vAlg R).leibniz 0 (-1) _ _ (VSpec.ofC0 (c0_yR R)).mem hS3.2.2.2.2.1,
      (VClosed0.ofC0 (c0_yR R)).closed, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul]
  rw [hdw, hsec3, sub_mul, show eV R 2 * p1V R (yR R) = p1V R (yR R) from (VSpec.ofC0 (c0_yR R)).left]
  simp_rw [sum_fin11, show ∀ k : Fin 11, sp3_equiv k = sp3OfNat k from fun _ ↦ rfl]
  simp only [wCorr, map_add, map_sub,
    show aaR R 0 = pA R (.abvR 0 0) rfl from rfl, show aaR R 1 = pA R (.abvR 0 1) rfl from rfl,
    show aaR R 2 = pA R (.abvR 0 2) rfl from rfl, show abR R 0 = pA R (.abvR 1 0) rfl from rfl,
    show abR R 1 = pA R (.abvR 1 1) rfl from rfl, show abR R 2 = pA R (.abvR 1 2) rfl from rfl,
    show acR R 0 = pA R (.cR 0) rfl from rfl, show acR R 1 = pA R (.cR 1) rfl from rfl,
    show acR R 2 = pA R (.cR 2) rfl from rfl, show acR R 3 = pA R (.cR 3) rfl from rfl]
  rw [hd_term (.abvR 0 0) rfl 0 (by decide) rfl, hd_term (.abvR 0 1) rfl 1 (by decide) rfl,
    hd_term (.abvR 0 2) rfl 2 (by decide) rfl, hd_term (.abvR 1 0) rfl 3 (by decide) rfl,
    hd_term (.abvR 1 1) rfl 4 (by decide) rfl, hd_term (.abvR 1 2) rfl 5 (by decide) rfl,
    hd_term (.cR 0) rfl 6 (by decide) rfl, hd_term (.cR 1) rfl 7 (by decide) rfl,
    hd_term (.cR 2) rfl 8 (by decide) rfl, hd_term (.cR 3) rfl 9 (by decide) rfl]
  simp_rw [sp3_delta_r1q R D H σ hv hφ]
  simp only [p1LabelBoundary, aa, ab, ac, aaR, abR, acR,
    spPi3, spPi3Raw, spPi2Raw, sp3OfNat]
  simp only [p1V, map_add, map_sub, map_mul, map_neg, zero_mul, add_zero, zero_add,
    add_mul, sub_mul, mul_neg, neg_mul, neg_neg, mul_assoc]
  exact yR_ring_identity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end ArrowCompat

end IntegralARC.ProjectiveLine
