/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccRelCmp
public import IntegralARC.Kernel.TwistSolve

/-! # The eight-slot comparison complex of the successor without the cells of `E`

The cells of `E` in `nuRelTotal` form a quotient, an invertible integer `6 × 6` block at the vertex
`4`. So the complex on the other `18` cells is acyclic too. Its entries and rows are written out.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Lift.FiniteDirectedDGA
  IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

variable (R : Type) [CommRing R] {withPin : Bool}

private lemma isAcyclic_of_reindex_s {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k}
    {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] {T : Data A ι} (e : ι' ≃ ι)
    (h : IsAcyclic (reindex T e)) : IsAcyclic T :=
  isAcyclic_of_congr (fun _ ↦ by simp [reindex]) (fun _ ↦ by simp [reindex])
    (fun _ _ ↦ by simp [reindex]) (isAcyclic_reindex e.symm h)

/-- Entries of `nuRelMat` away from the columns of `E`. -/
def nuRelVal (a b : Fin 8) (u v : Rm1EIdx) : pathAlgebra R (P1V withPin) :=
  match a.1, b.1 with
  | 0, 2 => -rm1EYPVal R u v
  | 0, 3 | 1, 4 => if u = .p0x then rm1EH1Val R .p1 v else 0
  | 1, 5 => if u = .p0y then rm1EH1Val R .p1 v else 0
  | 0, 6 => rm1EH0Val R u v
  | 1, 2 => -rm1EXPVal R u v
  | 1, 7 => -rm1EH0Val R u v
  | 2, 6 => if u = .p1 ∧ v = .r1 then xP R * ah1 R else 0
  | 3, 6 => rm1EYRVal R u v
  | 4, 6 | 5, 7 => rm1EXRVal R u v
  | 4, 7 => -rm1EYRVal R u v
  | _, _ => 0

lemma rm1EXRVal_r1 (i : Rm1EIdx) (hi : i ≠ .r0x) : rm1EXRVal (withPin := withPin) R i .r1 = 0 := by
  cases i with
  | e0 k => fin_cases k <;> rfl
  | r0x => exact absurd rfl hi
  | _ => rfl

lemma rm1EXRVal_ne (i v : Rm1EIdx) (hv : v ≠ .r1) (hE : v.isE = false) :
    rm1EXRVal (withPin := withPin) R i v = 0 := by
  cases v with
  | e0 _ | e1 _ => exact Bool.noConfusion hE
  | r1 => exact absurd rfl hv
  | _ =>
    cases i with
    | e0 k => fin_cases k <;> rfl
    | _ => rfl

lemma eVal_h1xr (u v : Rm1EIdx) (h : v.isE = false ∨ u.isE = true) :
    eVal R (rm1EH1 (withPin := withPin) R * rm1EXR R) u v =
      if u = .p1 ∧ v = .r1 then xP R * ah1 R else 0 := by
  change ∑ i, rm1EH1Val (withPin := withPin) R u i * rm1EXRVal R i v = _
  by_cases hu : u = .p1
  · subst hu
    have hv : v.isE = false := h.resolve_right (by decide)
    by_cases hv1 : v = .r1
    · subst hv1
      rw [Finset.sum_eq_single .r0x (fun i _ hi ↦ by
        rw [rm1EXRVal_r1 R i hi, mul_zero]) (by simp), ite_eq_left ⟨rfl, rfl⟩]
      exact mul_eP1_right R ((c0_xP R).mul (c0_h1 R)).spec 2
    · rw [ite_eq_right (fun h ↦ hv1 h.2)]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [rm1EXRVal_ne R i v hv1 hv, mul_zero]
  · rw [ite_eq_right (fun h ↦ hu h.1)]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have : rm1EH1Val (withPin := withPin) R u i = 0 := by cases u <;> first | rfl | exact absurd rfl hu
      rw [this, zero_mul]

set_option maxHeartbeats 3200000 in
lemma nuRel_val (a b : Fin 8) (u v : Rm1EIdx) (h : v.isE = false ∨ u.isE = true) :
    eVal R (nuRelMat (withPin := withPin) R a b) u v = nuRelVal R a b u v := by
  fin_cases a <;> fin_cases b <;> first
    | exact eVal_xph1 R u v
    | exact eVal_yph1 R u v
    | exact eVal_h1xr R u v h
    | rfl

lemma nuRelTotal_δ (p q : NuRelIdx) (h : q.1.2.isE = false ∨ p.1.2.isE = true) :
    (nuRelTotal R withPin).δ p q =
      (if p.1.1 = q.1.1 then ((relSlotDeg p.1.1).negOnePow : ℤ) • rm1EDelta R withPin p.1.2 q.1.2 else 0) +
        nuRelVal R p.1.1 q.1.1 p.1.2 q.1.2 := by
  rw [← nuRel_val R _ _ _ _ h]; rfl

/-! ### The cells of `E` -/

lemma nuRelTotal_δ_E (p q : NuRelIdx) (hq : q.1.2.isE = false) (hp : ¬ p.1.2.isE = false) :
    (nuRelTotal R withPin).δ p q = 0 := by
  rw [nuRelTotal_δ R p q (Or.inl hq)]
  rcases p with ⟨⟨a, u⟩, hu⟩; rcases q with ⟨⟨b, v⟩, hv⟩
  have hp' : u.isE = true := Bool.eq_true_of_not_eq_false hp
  have h1 : rm1EDelta R withPin u v = 0 := by
    cases u <;> first | rfl | exact absurd hp' (by decide)
  have h2 : nuRelVal (withPin := withPin) R a b u v = 0 := by
    have hz : ∀ {x : pathAlgebra R (P1V withPin)}, x = 0 → -x = 0 := fun h ↦ by rw [h, neg_zero]
    have hP : rm1EYPVal (withPin := withPin) R u v = 0 ∧ rm1EXPVal (withPin := withPin) R u v = 0 ∧
        rm1EH0Val (withPin := withPin) R u v = 0 := by
      cases u <;> first | exact ⟨rfl, rfl, rfl⟩ | exact absurd hp' (by decide)
    have hR : rm1EYRVal (withPin := withPin) R u v = 0 ∧ rm1EXRVal (withPin := withPin) R u v = 0 := by
      cases u with
      | e0 k => fin_cases k <;> cases v <;> first | exact ⟨rfl, rfl⟩ | (simp [Rm1EIdx.isE] at hq)
      | e1 k => exact ⟨rfl, rfl⟩
      | _ => exact absurd hp' (by decide)
    have hne : u ≠ .p0x ∧ u ≠ .p0y ∧ u ≠ .p1 := by
      refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd hp' (by decide))
    unfold nuRelVal
    split <;> first
      | rfl
      | exact hP.1 | exact hP.2.1 | exact hP.2.2 | exact hR.1 | exact hR.2
      | exact hz hP.1 | exact hz hP.2.1 | exact hz hP.2.2 | exact hz hR.1
      | exact ite_eq_right hne.1 | exact ite_eq_right hne.2.1
      | exact ite_eq_right fun h ↦ hne.2.2 h.1
  exact (congrArg₂ (· + ·) (by rw [h1, smul_zero, ite_self]; rfl) h2).trans (add_zero _)

private def eMat (i j : Fin 6) : ℤ :=
  match i.1, j.1 with
  | 0, 1 | 1, 2 | 2, 0 | 3, 1 | 4, 3 | 5, 4 => 1
  | 2, 4 | 3, 5 => -1
  | _, _ => 0

private def eInv (i j : Fin 6) : ℤ :=
  match i.1, j.1 with
  | 0, 2 | 0, 5 | 1, 0 | 2, 1 | 3, 4 | 4, 5 | 5, 0 => 1
  | 5, 3 => -1
  | _, _ => 0

/-- The cells of `E`. -/
def eCell : Fin 6 ⊕ Fin 6 → NuRelIdx
  | .inl 0 => ⟨(3, .e0 0), rfl⟩ | .inl 1 => ⟨(3, .e0 1), rfl⟩
  | .inl 2 => ⟨(4, .e0 0), rfl⟩ | .inl 3 => ⟨(4, .e0 1), rfl⟩
  | .inl 4 => ⟨(5, .e0 0), rfl⟩ | .inl 5 => ⟨(5, .e0 1), rfl⟩
  | .inr 0 => ⟨(6, .e1 0), rfl⟩ | .inr 1 => ⟨(6, .e1 1), rfl⟩ | .inr 2 => ⟨(6, .e1 2), rfl⟩
  | .inr 3 => ⟨(7, .e1 0), rfl⟩ | .inr 4 => ⟨(7, .e1 1), rfl⟩ | .inr 5 => ⟨(7, .e1 2), rfl⟩

private def eCellEquiv : Fin 6 ⊕ Fin 6 ≃ { p : NuRelIdx // ¬ p.1.2.isE = false } :=
  Equiv.ofBijective (fun x ↦ ⟨eCell x, by rcases x with i | i <;> fin_cases i <;> decide⟩) (by
    constructor
    · intro x y h
      have h' := congrArg (fun p : { p : NuRelIdx // ¬ p.1.2.isE = false } ↦ p.1.1) h
      rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd h' (by decide)
    · rintro ⟨⟨⟨a, u⟩, hu⟩, hp⟩
      cases u with
      | e0 k =>
        fin_cases a <;> (first | exact absurd hu (by decide +revert) | skip) <;> fin_cases k
        exacts [⟨.inl 0, rfl⟩, ⟨.inl 1, rfl⟩, ⟨.inl 2, rfl⟩, ⟨.inl 3, rfl⟩, ⟨.inl 4, rfl⟩, ⟨.inl 5, rfl⟩]
      | e1 k =>
        fin_cases a <;> (first | exact absurd hu (by decide +revert) | skip) <;> fin_cases k
        exacts [⟨.inr 0, rfl⟩, ⟨.inr 1, rfl⟩, ⟨.inr 2, rfl⟩, ⟨.inr 3, rfl⟩, ⟨.inr 4, rfl⟩, ⟨.inr 5, rfl⟩]
      | _ => exact absurd rfl hp)

private lemma eCell_δ (x y : Fin 6 ⊕ Fin 6) :
    (nuRelTotal R withPin).δ (eCell x) (eCell y) =
      match x, y with
      | .inl i, .inr j => eMat i j • eP1 R 4
      | _, _ => 0 := by
  rw [nuRelTotal_δ R _ _ (Or.inr (by rcases x with i | i <;> fin_cases i <;> rfl))]
  have h1 : rm1EDelta R withPin (eCell x).1.2 (eCell y).1.2 = 0 := by
    rcases x with i | i <;> fin_cases i <;> rfl
  refine (congrArg₂ (· + ·) (by rw [h1, smul_zero, ite_self]; rfl) rfl).trans ((zero_add _).trans ?_)
  rcases x with i | i <;> rcases y with j | j
  · fin_cases i <;> fin_cases j <;> first | rfl | exact neg_zero
  · fin_cases i <;> fin_cases j <;> first
      | exact (zero_zsmul _).symm
      | exact (one_zsmul _).symm
      | exact (neg_one_zsmul _).symm
      | exact (neg_zero (G := pathAlgebra R (P1V withPin))).trans (zero_zsmul _).symm
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl

/-- The complex on the cells outside `E`, over the localization. -/
def nuRelSub (withPin : Bool) : Data (p1LocU R withPin) { p : NuRelIdx // p.1.2.isE = false } :=
  subBy (push (p1LocUHom R withPin) (nuRelTotal R withPin)) (fun p ↦ p.1.2.isE = false)
    (fun p q hq hp ↦ (congrArg (p1LocUHom R withPin).toAlgebraHom (nuRelTotal_δ_E R p q hq hp)).trans
      (p1LocUHom R withPin).toAlgebraHom.map_zero)

theorem nuRelSub_isAcyclic (withPin : Bool) : IsAcyclic (nuRelSub R withPin) := by
  let f := p1LocUHom R withPin
  have he : f.toAlgebraHom (eP1 R 4) ∈ (p1LocU R withPin).grading 0 := f.map_grading 0 _ (hs_eP1 R 4).deg
  have hi : f.toAlgebraHom (eP1 R 4) * f.toAlgebraHom (eP1 R 4) = f.toAlgebraHom (eP1 R 4) :=
    (map_mul f.toAlgebraHom (eP1 R 4) (eP1 R 4)).symm.trans (congrArg f.toAlgebraHom (eP1_idem R 4))
  have hd : (p1LocU R withPin).d (f.toAlgebraHom (eP1 R 4)) = 0 :=
    (f.map_d _).symm.trans ((congrArg f.toAlgebraHom (eP1_d R 4)).trans f.toAlgebraHom.map_zero)
  refine isAcyclic_sub_of_split _ _ _ (nuRelTotal_isAcyclic R withPin) ?_
  refine isAcyclic_of_reindex_s eCellEquiv (isAcyclic_of_congr
    (T₁ := intMatCol (f.toAlgebraHom (eP1 R 4)) he hi hd 0 eMat) ?_ ?_ ?_
    (isAcyclic_of_intMatInv (f.toAlgebraHom (eP1 R 4)) he hi hd 0 eMat eInv (by decide) (by decide)))
  · rintro (i | i) <;> fin_cases i <;> rfl
  · rintro (i | i) <;> fin_cases i <;> rfl
  · intro x y
    refine Eq.trans ?_ (congrArg f.toAlgebraHom (eCell_δ R x y)).symm
    rcases x with i | i <;> rcases y with j | j
    · exact f.toAlgebraHom.map_zero.symm
    · exact (map_zsmul f.toAlgebraHom (eMat i j) (eP1 R 4)).symm
    · exact f.toAlgebraHom.map_zero.symm
    · exact f.toAlgebraHom.map_zero.symm

/-! ### Explicit form -/

/-- Cells outside `E`: `P(-1)₀` (two slots), `P(-1)₁` (one slot), `R(-1)₀` (three slots) and
`R(-1)₁` (two slots). -/
abbrev SRelIdx := (Fin 2 × Fin 3) ⊕ Unit ⊕ (Fin 3 × Fin 3) ⊕ Fin 2

/-- Generators of `P(-1)₀`. -/
@[reducible] def eP0 (p : Fin 3) : Rm1EIdx := match p with | 0 => .p0x | 1 => .p0y | 2 => .p0r
/-- Generators of `R(-1)₀`. -/
@[reducible] def eR0 (p : Fin 3) : Rm1EIdx := match p with | 0 => .r0x | 1 => .r0y | 2 => .r0r

/-- The slot cell of a cell outside `E`. -/
def sRelCell : SRelIdx → Fin 8 × Rm1EIdx
  | .inl (a, p) => (⟨a.1, by omega⟩, eP0 p)
  | .inr (.inl ()) => (2, .p1)
  | .inr (.inr (.inl (a, c))) => (⟨a.1 + 3, by omega⟩, eR0 c)
  | .inr (.inr (.inr b)) => (⟨b.1 + 6, by omega⟩, .r1)

lemma sRelCell_vert (x : SRelIdx) : (sRelCell x).2.vert = relSlotVert (sRelCell x).1 := by
  rcases x with ⟨a, p⟩ | ⟨⟩ | ⟨a, c⟩ | b
  · fin_cases a <;> fin_cases p <;> rfl
  · rfl
  · fin_cases a <;> fin_cases c <;> rfl
  · fin_cases b <;> rfl

lemma sRelCell_isE (x : SRelIdx) : (sRelCell x).2.isE = false := by
  rcases x with ⟨a, p⟩ | ⟨⟩ | ⟨a, c⟩ | b
  · fin_cases p <;> rfl
  · rfl
  · fin_cases c <;> rfl
  · rfl

/-- The numbering of the cells outside `E`. -/
def sRelEquiv : SRelIdx ≃ { p : NuRelIdx // p.1.2.isE = false } where
  toFun x := ⟨⟨sRelCell x, sRelCell_vert x⟩, sRelCell_isE x⟩
  invFun p := match p.1.1.2 with
    | .p0x => .inl (⟨p.1.1.1.1 % 2, by omega⟩, 0)
    | .p0y => .inl (⟨p.1.1.1.1 % 2, by omega⟩, 1)
    | .p0r => .inl (⟨p.1.1.1.1 % 2, by omega⟩, 2)
    | .r0x => .inr (.inr (.inl (⟨(p.1.1.1.1 - 3) % 3, by omega⟩, 0)))
    | .r0y => .inr (.inr (.inl (⟨(p.1.1.1.1 - 3) % 3, by omega⟩, 1)))
    | .r0r => .inr (.inr (.inl (⟨(p.1.1.1.1 - 3) % 3, by omega⟩, 2)))
    | .r1 => .inr (.inr (.inr ⟨(p.1.1.1.1 - 6) % 2, by omega⟩))
    | _ => .inr (.inl ())
  left_inv x := by
    rcases x with ⟨a, p⟩ | ⟨⟩ | ⟨a, c⟩ | b
    · fin_cases a <;> fin_cases p <;> rfl
    · rfl
    · fin_cases a <;> fin_cases c <;> rfl
    · fin_cases b <;> rfl
  right_inv := fun ⟨⟨⟨a, u⟩, hu⟩, hp⟩ ↦ by
    cases u with
    | e0 _ | e1 _ => exact absurd hp (by simp [Rm1EIdx.isE])
    | _ => fin_cases a <;> first | exact absurd hu (by decide) | rfl

/-- Entries of the complex outside `E`. -/
def sRelDelta : SRelIdx → SRelIdx → pathAlgebra R (P1V withPin)
  | .inl (a, p), .inl (b, q) => if a = b then p0Delta R p q else 0
  | .inl (a, p), .inr (.inl ()) =>
      match a, p with | 0, 1 | 1, 0 => -eP1 R 0 | _, _ => 0
  | .inl (a, p), .inr (.inr (.inl (b, c))) =>
      match a, p, b with | 0, 0, 0 | 1, 0, 1 | 1, 1, 2 => rm1H1 R c | _, _, _ => 0
  | .inl (a, p), .inr (.inr (.inr b)) =>
      match a, b with | 0, 0 => rm1H0 R p | 1, 1 => -rm1H0 R p | _, _ => 0
  | .inr (.inl ()), .inr (.inr (.inr b)) => match b with | 0 => xP R * ah1 R | 1 => 0
  | .inr (.inr (.inl (a, c))), .inr (.inr (.inl (b, c'))) => if a = b then -rm1Delta0 R c c' else 0
  | .inr (.inr (.inl (a, c))), .inr (.inr (.inr b)) =>
      match a, b with
      | 0, 0 => rm1YR0 R c
      | 1, 0 | 2, 1 => rm1XR0 R c
      | 1, 1 => -rm1YR0 R c
      | _, _ => 0
  | _, _ => 0

lemma nuRelTotal_sRel (x y : SRelIdx) :
    (nuRelTotal R withPin).δ ⟨sRelCell x, sRelCell_vert x⟩ ⟨sRelCell y, sRelCell_vert y⟩ =
      sRelDelta R x y := by
  rw [nuRelTotal_δ R _ _ (Or.inl (sRelCell_isE y))]
  have h1 : ∀ z : pathAlgebra R (P1V withPin), (((2 : ℤ).negOnePow : ℤˣ) : ℤ) • z = z := fun z ↦ by
    rw [show (((2 : ℤ).negOnePow : ℤˣ) : ℤ) = 1 from rfl, one_zsmul]
  have h2 : ∀ z : pathAlgebra R (P1V withPin), (((1 : ℤ).negOnePow : ℤˣ) : ℤ) • z = -z := fun z ↦ by
    rw [show (((1 : ℤ).negOnePow : ℤˣ) : ℤ) = -1 from rfl, neg_one_zsmul]
  have key : ∀ (s z v t : pathAlgebra R (P1V withPin)), s = z → v = 0 → z = t → s + v = t :=
    fun s z v t h h' h'' ↦ by rw [h, h', add_zero, h'']
  have key' : ∀ (c : Prop) [Decidable c] (s v t : pathAlgebra R (P1V withPin)), ¬ c → v = t →
      (if c then s else 0) + v = t := fun c _ s v t h h' ↦ by rw [ite_eq_right h, zero_add, h']
  have nz : -(0 : pathAlgebra R (P1V withPin)) = 0 := neg_zero
  rcases x with ⟨a, p⟩ | ⟨⟩ | ⟨a, c⟩ | a <;> rcases y with ⟨b, q⟩ | ⟨⟩ | ⟨b, c'⟩ | b
  · by_cases hab : a = b
    · subst hab
      fin_cases a <;> fin_cases p <;> fin_cases q <;> exact key _ _ _ _ (h1 _) rfl rfl
    · refine Eq.trans ?_ (ite_eq_right hab).symm
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl hab
        | (fin_cases p <;> fin_cases q <;> exact key' _ _ _ _ (by decide +revert) rfl)
  · fin_cases a <;> fin_cases p <;> exact key' _ _ _ _ (by decide +revert) (by first | rfl | exact nz)
  · fin_cases a <;> fin_cases p <;> fin_cases b <;> fin_cases c' <;> exact key' _ _ _ _ (by decide +revert) rfl
  · fin_cases a <;> fin_cases p <;> fin_cases b <;>
      exact key' _ _ _ _ (by decide +revert) (by first | rfl | exact nz)
  · fin_cases b <;> fin_cases q <;> exact key' _ _ _ _ (by decide +revert) rfl
  · exact key _ _ _ _ (h2 _) rfl nz
  · fin_cases b <;> fin_cases c' <;> exact key' _ _ _ _ (by decide +revert) rfl
  · fin_cases b <;> exact key' _ _ _ _ (by decide +revert) rfl
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases q <;> exact key' _ _ _ _ (by decide +revert) rfl
  · fin_cases a <;> fin_cases c <;> exact key' _ _ _ _ (by decide +revert) rfl
  · by_cases hab : a = b
    · subst hab
      fin_cases a <;> fin_cases c <;> fin_cases c' <;> exact key _ _ _ _ (h2 _) rfl rfl
    · refine Eq.trans ?_ (ite_eq_right hab).symm
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl hab
        | (fin_cases c <;> fin_cases c' <;> exact key' _ _ _ _ (by decide +revert) rfl)
  · fin_cases a <;> fin_cases c <;> fin_cases b <;>
      exact key' _ _ _ _ (by decide +revert) (by first | rfl | exact nz)
  · fin_cases a <;> fin_cases b <;> fin_cases q <;> exact key' _ _ _ _ (by decide +revert) rfl
  · fin_cases a <;> exact key' _ _ _ _ (by decide +revert) rfl
  · fin_cases a <;> fin_cases b <;> fin_cases c' <;> exact key' _ _ _ _ (by decide +revert) rfl
  · have h0 : ∀ z : pathAlgebra R (P1V withPin), z = 0 → (((0 : ℤ).negOnePow : ℤˣ) : ℤ) • z = 0 :=
      fun z h ↦ by rw [h, smul_zero]
    fin_cases a <;> fin_cases b <;> first
      | exact key _ _ _ _ (h0 _ rfl) rfl rfl
      | exact key' _ _ _ _ (by decide +revert) rfl

/-- Degree of a cell outside `E`. -/
@[reducible] def sRelDeg : SRelIdx → ℤ
  | .inl (_, p) => 2 + p0Deg p
  | .inr (.inl ()) => 1
  | .inr (.inr (.inl (_, c))) => 1 + rm1Deg0 c
  | .inr (.inr (.inr _)) => 0

/-- Vertex of a cell outside `E`. -/
@[reducible] def sRelBase : SRelIdx → Fin 8
  | .inl (_, p) => p0Base p
  | .inr (.inl ()) => 0
  | .inr (.inr (.inl (_, c))) => rm1Base0 c
  | .inr (.inr (.inr _)) => 2

/-- Weight of a cell outside `E`. -/
def sRelWt : SRelIdx → ℕ
  | .inl (a, p) => 10 * a.1 + p.1
  | .inr (.inl ()) => 20
  | .inr (.inr (.inl (a, c))) => 30 + 10 * a.1 + c.1
  | .inr (.inr (.inr b)) => 60 + b.1

lemma sRelDelta_wt (x y : SRelIdx) (h : sRelDelta (withPin := withPin) R x y ≠ 0) :
    sRelWt x < sRelWt y := by
  rcases x with ⟨a, p⟩ | ⟨⟩ | ⟨a, c⟩ | a <;> rcases y with ⟨b, q⟩ | ⟨⟩ | ⟨b, c'⟩ | b <;>
    dsimp only [sRelWt]
  · by_cases hab : a = b
    · subst hab
      fin_cases p <;> fin_cases q <;> first
        | exact absurd (ite_eq_left rfl) h
        | (dsimp only; omega)
    · exact absurd (ite_eq_right hab) h
  · omega
  · omega
  · omega
  · exact absurd rfl h
  · exact absurd rfl h
  · exact absurd rfl h
  · omega
  · exact absurd rfl h
  · exact absurd rfl h
  · by_cases hab : a = b
    · subst hab
      have hn : -(0 : pathAlgebra R (P1V withPin)) = 0 := neg_zero
      fin_cases c <;> fin_cases c' <;> first
        | exact absurd ((ite_eq_left rfl).trans hn) h
        | (dsimp only; omega)
    · exact absurd (ite_eq_right hab) h
  · omega
  · exact absurd rfl h
  · exact absurd rfl h
  · exact absurd rfl h
  · exact absurd rfl h

/-- A contraction of the complex outside `E`. -/
theorem exists_sRelContr (withPin : Bool) :
    ∃ C : Contr (p1LocU R withPin) SRelIdx, C.deg = sRelDeg ∧
      C.f = (fun x ↦ p1U R (eP1 R (sRelBase x))) ∧ C.δ = (fun x y ↦ p1U R (sRelDelta R x y)) := by
  have hac := isAcyclic_reindex sRelEquiv (nuRelSub_isAcyclic R withPin)
  have hδ : ∀ x y, (reindex (nuRelSub R withPin) sRelEquiv).δ x y = p1U R (sRelDelta R x y) :=
    fun x y ↦ congrArg (p1U R) (nuRelTotal_sRel R x y)
  obtain ⟨C, h1, h2, h3⟩ := exists_contr _ sRelWt (fun x y h ↦ sRelDelta_wt (withPin := withPin) R x y
    fun h0 ↦ h (by rw [hδ, h0]; exact (p1LocUHom R withPin).toAlgebraHom.map_zero)) hac
  refine ⟨C, h1.trans (funext fun x ↦ ?_), h2.trans (funext fun x ↦ ?_),
    h3.trans (funext fun x ↦ funext fun y ↦ hδ x y)⟩
  · rcases x with ⟨a, p⟩ | ⟨⟩ | ⟨a, c⟩ | b
    · fin_cases a <;> fin_cases p <;> rfl
    · rfl
    · fin_cases a <;> fin_cases c <;> rfl
    · fin_cases b <;> rfl
  · rcases x with ⟨a, p⟩ | ⟨⟩ | ⟨a, c⟩ | b
    · fin_cases p <;> rfl
    · rfl
    · fin_cases c <;> rfl
    · rfl

end IntegralARC.ProjectiveLine
