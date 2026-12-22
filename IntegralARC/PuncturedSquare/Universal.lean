/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.PuncturedSquare.Pushout
public import IntegralARC.Kernel.KunnethTensor

/-! # Universal property of the punctured pushout DG algebra `C`

Establishes the strict DG algebra pushout universal property of `C = puncturedSquareFD R`:

1. `psLiftPair`: given two DG algebra maps `f₁ f₂ : (p1PinFD R).toDGA.Hom E` such that
   `f₁` on pin-free elements graded-commutes with all of `f₂` and all of `f₁` graded-commutes
   with `f₂` on pin-free elements, constructs a strict DG algebra homomorphism
   `C → E` sending `(d0, j1, j2, u12, u21)` to `psMul12 f₁ f₂ (d0 + j1 + j2 + u12) + psMul21 f₁ f₂ u21`,
   where `psMul12 (a ⊗ b) = f₁ a * f₂ b` and `psMul21 (a ⊗ b) = (-1)^{|a||b|} f₂ b * f₁ a`.
2. `psLift`: the standard pushout universal property taking
   `g₁ : ((p1PinFD R).tensorFD (p1DiagFD R)).toDGA.Hom E` and
   `g₂ : ((p1DiagFD R).tensorFD (p1PinFD R)).toDGA.Hom E` agreeing on
   `(p1DiagFD R).tensorFD (p1DiagFD R)`, together with `psLift_comp_incl1`, `psLift_comp_incl2`.
3. `psHom_ext`: two DG algebra homomorphisms out of `C` agree iff their restrictions along
   `psIncl1` and `psIncl2` agree.
-/

@[expose] public noncomputable section

namespace IntegralARC.PuncturedSquare

open TauCeti TauCeti.PathAlgebra DifferentialGraded DifferentialGradedAlgebra
  IntegralARC.Lift IntegralARC.ProjectiveLine
open scoped TensorProduct GradedTensorProduct DirectSum

set_option backward.isDefEq.respectTransparency false

local instance (priority := high) psUnivAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

section Universal

variable {R : Type} [CommRing R] {E : DifferentialGradedAlgebra.{0, 0} R}

/-- Left-then-right product map `a ⊗ b ↦ f₁ a * f₂ b` on `A ⊗ A`. -/
def psMul12 (f₁ f₂ : (p1PinFD R).toDGA.Hom E) : (p1AA R).A →ₗ[R] E.A :=
  TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun b ↦ f₁.toAlgebraHom a * f₂.toAlgebraHom b
          map_add' := fun b₁ b₂ ↦ by rw [map_add, mul_add]
          map_smul' := fun r b ↦ by rw [map_smul, mul_smul_comm]; rfl }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ by simp [map_add, add_mul]
      map_smul' := fun r a ↦ LinearMap.ext fun b ↦ by simp [map_smul, smul_mul_assoc] } ∘ₗ
    (aaOf R).symm.toLinearMap

@[simp] lemma psMul12_tmul (f₁ f₂ : (p1PinFD R).toDGA.Hom E) (a b : (p1PinFD R).toDGA.A) :
    psMul12 f₁ f₂ (aaOf R (a ⊗ₜ[R] b)) = f₁.toAlgebraHom a * f₂.toAlgebraHom b := by
  simp [psMul12]

/-- Sign-twisted right-then-left product map `a ⊗ b ↦ (-1)^{|a||b|} • (f₂ b * f₁ a)` on `A ⊗ A`. -/
def psMul21 (f₁ f₂ : (p1PinFD R).toDGA.Hom E) : (p1AA R).A →ₗ[R] E.A :=
  (aaPathBasis R).constr R fun pq ↦
    let da := pq.1.2.2.addWeight (p1DiagDeg (withPin := true))
    let db := pq.2.2.2.addWeight (p1DiagDeg (withPin := true))
    ((da * db).negOnePow : ℤ) •
      (f₂.toAlgebraHom (pinOfPath R pq.2) * f₁.toAlgebraHom (pinOfPath R pq.1))

private lemma basis_mem_grading_deg {ι : Type} (A : DifferentialGradedAlgebra.{0, 0} R)
    (B : Module.Basis ι R A.A) (deg : ι → ℤ) (hB : ∀ i, B i ∈ A.grading (deg i))
    {k : ℤ} {x : A.A} (hx : x ∈ A.grading k) {i : ι} (hi : B.repr x i ≠ 0) :
    deg i = k := by
  classical
  have hexp : x = ∑ j ∈ (B.repr x).support, B.repr x j • B j :=
    (B.linearCombination_repr x).symm.trans rfl
  have hdec : DirectSum.decomposeLinearEquiv A.grading x =
      ∑ j ∈ (B.repr x).support, DirectSum.of (fun d ↦ A.grading d) (deg j)
        ⟨B.repr x j • B j, Submodule.smul_mem _ _ (hB j)⟩ := by
    conv_lhs => rw [hexp, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ DirectSum.decompose_of_mem _ _
  have hx' : DirectSum.decomposeLinearEquiv A.grading x =
      DirectSum.of (fun d ↦ A.grading d) k ⟨x, hx⟩ :=
    DirectSum.decompose_of_mem _ hx
  by_contra hne
  have hcomp := congrArg (fun d ↦ (d (deg i)).1) (hdec.symm.trans hx')
  have hof : DirectSum.of (fun d ↦ A.grading d) k (⟨x, hx⟩ : A.grading k) (deg i) = 0 := by
    rw [DirectSum.of]; exact DFinsupp.single_eq_of_ne hne
  have hsum_ev : ∀ s : Finset ι, ∀ g : ι → ⨁ d : ℤ, A.grading d,
      ((∑ j ∈ s, g j) (deg i) : A.A) = ∑ j ∈ s, (g j (deg i) : A.A) := fun s g ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s hj ih =>
      rw [Finset.sum_cons, Finset.sum_cons, DirectSum.add_apply, Submodule.coe_add, ih]
  rw [hof, hsum_ev, ZeroMemClass.coe_zero] at hcomp
  have hrepr : ∑ j ∈ (B.repr x).support,
      B.repr ((DirectSum.of (fun d ↦ A.grading d) (deg j)
        ⟨B.repr x j • B j, Submodule.smul_mem _ _ (hB j)⟩) (deg i)).1 i = 0 := by
    have h1 := congrArg (fun y ↦ B.repr y i) hcomp
    have h2 : (Finsupp.lapply (R := R) (M := R) (α := ι) i) (B.repr
        (∑ j ∈ (B.repr x).support, ((DirectSum.of (fun d ↦ A.grading d) (deg j)
          ⟨B.repr x j • B j, Submodule.smul_mem _ _ (hB j)⟩) (deg i)).1)) = 0 := by
      simpa using h1
    rw [map_sum B.repr, map_sum] at h2
    exact h2
  have hterm : ∀ j ∈ (B.repr x).support,
      B.repr ((DirectSum.of (fun d ↦ A.grading d) (deg j)
        ⟨B.repr x j • B j, Submodule.smul_mem _ _ (hB j)⟩) (deg i)).1 i =
      if j = i then B.repr x i else 0 := by
    intro j _
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, DirectSum.of_eq_same, map_smul, B.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · rw [if_neg hji]
      by_cases hw : deg j = deg i
      · have hcast : ∀ (m : ℤ) (v : A.grading m) (hm : m = deg i),
            ((DirectSum.of (fun t ↦ A.grading t) m v) (deg i)).1 = v.1 := by
          intro m v hm; cases hm; simp
        rw [hcast (deg j) _ hw, map_smul, Finsupp.smul_apply, B.repr_self,
          Finsupp.single_eq_of_ne (Ne.symm hji), smul_zero]
      · have hofj : DirectSum.of (fun d ↦ A.grading d) (deg j)
            ⟨B.repr x j • B j, Submodule.smul_mem _ _ (hB j)⟩ (deg i) = 0 := by
          rw [DirectSum.of]; exact DFinsupp.single_eq_of_ne (Ne.symm hw)
        rw [hofj, ZeroMemClass.coe_zero, map_zero, Finsupp.zero_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    if_pos (Finsupp.mem_support_iff.mpr hi)] at hrepr
  exact hi hrepr

private lemma psMul21_tmul_homog (f₁ f₂ : (p1PinFD R).toDGA.Hom E) {n m : ℤ}
    {a b : (p1PinFD R).toDGA.A}
    (ha : a ∈ (p1PinFD R).toDGA.grading n) (hb : b ∈ (p1PinFD R).toDGA.grading m) :
    psMul21 f₁ f₂ (aaOf R (a ⊗ₜ[R] b)) =
      ((n * m).negOnePow : ℤ) • (f₂.toAlgebraHom b * f₁.toAlgebraHom a) := by
  let B : Module.Basis (TauCeti.Quiver.TotalPath (P1V true)) R (p1PinFD R).toDGA.A :=
    pathAlgebraBasis R (P1V true)
  let w : TauCeti.Quiver.TotalPath (P1V true) → ℤ :=
    fun p ↦ p.2.2.addWeight (p1DiagDeg (withPin := true))
  have hBp : ∀ p, B p = pinOfPath R p := fun p ↦ by
    change pathAlgebraBasis R (P1V true) p = ofPath (k := R) (Q := P1V true) p
    rw [coe_pathAlgebraBasis]
  have hBgr : ∀ p, B p ∈ (p1PinFD R).toDGA.grading (w p) := fun p ↦ by
    rw [hBp]; exact ofPath_mem_gradeBy _ p
  have hexp : ∀ x : (p1PinFD R).toDGA.A,
      x = ∑ p ∈ (B.repr x).support, B.repr x p • pinOfPath R p := fun x ↦ by
    conv_lhs => rw [← B.linearCombination_repr x]
    change ∑ p ∈ (B.repr x).support, B.repr x p • B p = _
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hBp]
  conv_lhs => rw [hexp a, hexp b]
  conv_rhs => rw [hexp a, hexp b]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, Finset.smul_sum]
  rw [Finset.sum_comm (s := (B.repr b).support)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hsmul : ∀ (c : R) (u v : (p1PinFD R).toDGA.A),
      psMul21 f₁ f₂ (aaOf R ((c • u) ⊗ₜ[R] v)) = c • psMul21 f₁ f₂ (aaOf R (u ⊗ₜ[R] v)) :=
    fun c u v ↦ by
      rw [show (c • u) ⊗ₜ[R] v = c • (u ⊗ₜ[R] v) from rfl, map_smul, map_smul]
  rw [smul_comm ((B.repr b) q) ((B.repr a) p), hsmul, hsmul,
    smul_comm ((n * m).negOnePow : ℤ), smul_comm ((n * m).negOnePow : ℤ)]
  congr 1; congr 1
  have hab : aaOf R (pinOfPath R p ⊗ₜ[R] pinOfPath R q) = aaPathBasis R (p, q) :=
    (aaPathBasis_apply R p q).symm
  rw [hab]
  simp only [psMul21, Module.Basis.constr_basis]
  have hwp : w p = n := basis_mem_grading_deg (p1PinFD R).toDGA B w hBgr ha
    (Finsupp.mem_support_iff.mp hp)
  have hwq : w q = m := basis_mem_grading_deg (p1PinFD R).toDGA B w hBgr hb
    (Finsupp.mem_support_iff.mp hq)
  dsimp only [w] at hwp hwq
  rw [hwp, hwq]

private lemma aaSub_ind {a b : Bool} {P : (p1AA R).A → Prop}
    {z : (p1AA R).A} (hz : z ∈ aaSub R a b)
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : R) x, P x → P (r • x))
    (hbasis : ∀ (p : pinPath a) (q : pinPath b), P (aaPathBasis R (p.1, q.1))) : P z := by
  let B := aaSubBasis R a b
  have hval : z = ∑ pq ∈ (B.repr ⟨z, hz⟩).support,
      B.repr ⟨z, hz⟩ pq • (B pq : (p1AA R).A) := by
    have h := congrArg Subtype.val (B.linearCombination_repr ⟨z, hz⟩).symm
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using h
  rw [hval]
  refine Finset.sum_induction _ _ hadd h0 fun pq _ ↦ hsmul _ _ ?_
  have hbv : (B pq : (p1AA R).A) = aaPathBasis R (pq.1.1, pq.2.1) := by simp [B, aaSubBasis]
  rw [hbv]
  exact hbasis pq.1 pq.2

private lemma aa_ind {P : (p1AA R).A → Prop} (z : (p1AA R).A)
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : R) x, P x → P (r • x))
    (hbasis : ∀ (p q : TauCeti.Quiver.TotalPath (P1V true)), P (aaPathBasis R (p, q))) : P z := by
  have hval : z = ∑ pq ∈ ((aaPathBasis R).repr z).support,
      (aaPathBasis R).repr z pq • aaPathBasis R pq := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
      ((aaPathBasis R).linearCombination_repr z).symm
  rw [hval]
  exact Finset.sum_induction _ _ hadd h0 fun pq _ ↦ hsmul _ _ (hbasis pq.1 pq.2)

private lemma path_weight_eq_lift {i j : P1V true} (p : Quiver.Path i j)
    (hp : pathHasPin p = false) :
    (liftPinFreePath p hp).addWeight (p1DiagDeg (withPin := false)) =
      p.addWeight (p1DiagDeg (withPin := true)) := by
  induction p with
  | nil => simp [liftPinFreePath, Quiver.Path.addWeight]
  | @cons j k q e ih =>
    have hq : pathHasPin q = false := by
      simp only [pathHasPin_cons, Bool.or_eq_false_iff] at hp; exact hp.1
    simp only [liftPinFreePath, Quiver.Path.addWeight_cons]
    rw [ih hq]; rfl

private lemma pinOfPath_mem_grading (p : TauCeti.Quiver.TotalPath (P1V true)) :
    pinOfPath R p ∈ (p1PinFD R).toDGA.grading (p.2.2.addWeight (p1DiagDeg (withPin := true))) :=
  ofPath_mem_gradeBy _ p

private lemma unpin_mem_grading (p : pinPath false) :
    ofPath (k := R) (Q := P1V false)
      ⟨P1V.of false p.1.1.toFin, P1V.of false p.1.2.1.toFin,
        liftPinFreePath p.1.2.2 p.2⟩ ∈
      (p1DiagFD R).toDGA.grading (p.1.2.2.addWeight (p1DiagDeg (withPin := true))) := by
  rw [← path_weight_eq_lift p.1.2.2 p.2]
  exact ofPath_mem_gradeBy (k := R) (Q := P1V false) (p1DiagDeg (withPin := false))
    ⟨P1V.of false p.1.1.toFin, P1V.of false p.1.2.1.toFin, liftPinFreePath p.1.2.2 p.2⟩

private lemma pinOfPath_idem_mul (p : TauCeti.Quiver.TotalPath (P1V true)) :
    (p1PinFD R).idem (p.2.1.toFin : Fin (p1PinFD R).numVertices) * pinOfPath R p =
      pinOfPath R p := by
  rcases p with ⟨i, j, q⟩
  change vertexIdempotent (k := R) j * ofPath ⟨i, j, q⟩ = ofPath ⟨i, j, q⟩
  rw [vertexIdempotent_eq_ofPath, ofPath_mul_ofPath_of_comp]; simp

private lemma pinOfPath_mul_idem (p : TauCeti.Quiver.TotalPath (P1V true)) :
    pinOfPath R p * (p1PinFD R).idem (p.1.toFin : Fin (p1PinFD R).numVertices) =
      pinOfPath R p := by
  rcases p with ⟨i, j, q⟩
  change ofPath ⟨i, j, q⟩ * vertexIdempotent (k := R) i = ofPath ⟨i, j, q⟩
  rw [vertexIdempotent_eq_ofPath, ofPath_mul_ofPath_of_comp]; simp

private lemma idem_pin_mul_eq_zero (p₁ p₂ : pinPath true) :
    (p1PinFD R).idem (p₁.1.1.toFin : Fin (p1PinFD R).numVertices) *
      (p1PinFD R).idem (p₂.1.2.1.toFin : Fin (p1PinFD R).numVertices) = 0 := by
  have ⟨h1, _⟩ := pin_bounds p₁.2
  have ⟨_, h2⟩ := pin_bounds p₂.2
  have hne : (p₁.1.1.toFin : Fin (p1PinFD R).numVertices) ≠
      (p₂.1.2.1.toFin : Fin (p1PinFD R).numVertices) := by
    intro h; have := congrArg Fin.val h; omega
  rw [(p1PinFD R).idem_mul, if_neg hne]

private lemma pinPath_forget_idem (v : Fin 8) :
    (p1ForgetHom R).toAlgebraHom ((p1DiagFD R).idem (v : Fin (p1DiagFD R).numVertices)) =
      (p1PinFD R).idem (v : Fin (p1PinFD R).numVertices) :=
  p1ForgetAlgHom_vertexIdempotent R v

private lemma pinPath_idem_deg0 (v : Fin 8) :
    (p1DiagFD R).idem (v : Fin (p1DiagFD R).numVertices) ∈ (p1DiagFD R).toDGA.grading 0 :=
  (p1DiagFD R).idem_deg0 _

lemma psLiftPair_proofs (f₁ f₂ : (p1PinFD R).toDGA.Hom E)
    (hcL : ∀ (n m : ℤ) (a : (p1DiagFD R).toDGA.A) (b : (p1PinFD R).toDGA.A),
      a ∈ (p1DiagFD R).toDGA.grading n → b ∈ (p1PinFD R).toDGA.grading m →
      f₂.toAlgebraHom b * f₁.toAlgebraHom ((p1ForgetHom R).toAlgebraHom a) =
        ((n * m).negOnePow : ℤ) •
          (f₁.toAlgebraHom ((p1ForgetHom R).toAlgebraHom a) * f₂.toAlgebraHom b))
    (hcR : ∀ (n m : ℤ) (a : (p1PinFD R).toDGA.A) (b : (p1DiagFD R).toDGA.A),
      a ∈ (p1PinFD R).toDGA.grading n → b ∈ (p1DiagFD R).toDGA.grading m →
      f₂.toAlgebraHom ((p1ForgetHom R).toAlgebraHom b) * f₁.toAlgebraHom a =
        ((n * m).negOnePow : ℤ) •
          (f₁.toAlgebraHom a * f₂.toAlgebraHom ((p1ForgetHom R).toAlgebraHom b))) :
    let fn : PSAlg R → E.A := fun x ↦
      psMul12 f₁ f₂ (x.d0.1 + x.j1.1 + x.j2.1 + x.u12.1) + psMul21 f₁ f₂ x.u21.1
    fn 1 = 1 ∧ (∀ x y, fn (x * y) = fn x * fn y) ∧ fn 0 = 0 ∧
      (∀ x y, fn (x + y) = fn x + fn y) ∧ (∀ r, fn (algebraMap R _ r) = algebraMap R _ r) ∧
      (∀ n x, x ∈ (puncturedSquareFD R).toDGA.grading n → fn x ∈ E.grading n) ∧
      (∀ x, fn ((puncturedSquareFD R).toDGA.d x) = E.d (fn x)) := by
  let m12 := psMul12 f₁ f₂
  let m21 := psMul21 f₁ f₂
  let w : TauCeti.Quiver.TotalPath (P1V true) → ℤ :=
    fun p ↦ p.2.2.addWeight (p1DiagDeg (withPin := true))
  have hm12_eq_m21 : ∀ {a b : Bool}, ¬ (a = true ∧ b = true) →
      ∀ {z : (p1AA R).A}, z ∈ aaSub R a b → m12 z = m21 z := by
    intro a b hab z hz
    refine aaSub_ind (P := fun z ↦ m12 z = m21 z) hz ?_ ?_ ?_ fun p q ↦ ?_
    · simp [m12, m21]
    · intro x y hx hy; simp only [map_add, hx, hy]
    · intro r x hx; simp only [map_smul, hx]
    change psMul12 f₁ f₂ (aaPathBasis R (p.1, q.1)) = psMul21 f₁ f₂ (aaPathBasis R (p.1, q.1))
    rw [aaPathBasis_apply]
    change psMul12 f₁ f₂ (aaOf R (pinOfPath R p.1 ⊗ₜ[R] pinOfPath R q.1)) =
      psMul21 f₁ f₂ (aaOf R (pinOfPath R p.1 ⊗ₜ[R] pinOfPath R q.1))
    rw [psMul12_tmul,
      psMul21_tmul_homog f₁ f₂ (pinOfPath_mem_grading p.1) (pinOfPath_mem_grading q.1)]
    cases a
    · have hp := p1ForgetAlgHom_liftPinFreePath R p.1.2.2 p.2
      change (p1ForgetHom R).toAlgebraHom _ = pinOfPath R p.1 at hp
      rw [← hp, hcL (w p.1) (w q.1) _ _ (unpin_mem_grading p) (pinOfPath_mem_grading q.1),
        smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
      have hev : Even (w p.1 * w q.1 + w p.1 * w q.1) := ⟨w p.1 * w q.1, rfl⟩
      rw [Int.negOnePow_even _ hev, Units.val_one, one_zsmul]
    · cases b
      · have hq := p1ForgetAlgHom_liftPinFreePath R q.1.2.2 q.2
        change (p1ForgetHom R).toAlgebraHom _ = pinOfPath R q.1 at hq
        rw [← hq, hcR (w p.1) (w q.1) _ _ (pinOfPath_mem_grading p.1) (unpin_mem_grading q),
          smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
        have hev : Even (w p.1 * w q.1 + w p.1 * w q.1) := ⟨w p.1 * w q.1, rfl⟩
        rw [Int.negOnePow_even _ hev, Units.val_one, one_zsmul]
      · exact (hab ⟨rfl, rfl⟩).elim
  have hm12_mul : ∀ {a₁ b₁ a₂ b₂ : Bool}, (b₁ = false ∨ a₂ = false) →
      ∀ {x y : (p1AA R).A}, x ∈ aaSub R a₁ b₁ → y ∈ aaSub R a₂ b₂ →
      m12 (x * y) = m12 x * m12 y := by
    intro a₁ b₁ a₂ b₂ hba x y hx hy
    refine aaSub_ind (P := fun x ↦ m12 (x * y) = m12 x * m12 y) hx ?_ ?_ ?_ fun p₁ q₁ ↦ ?_
    · simp [m12]
    · intro u v hu hv; simp only [add_mul, map_add, hu, hv]
    · intro r u hu; simp only [smul_mul_assoc, map_smul, hu]
    refine aaSub_ind (P := fun y ↦ m12 (aaPathBasis R (p₁.1, q₁.1) * y) =
      m12 (aaPathBasis R (p₁.1, q₁.1)) * m12 y) hy ?_ ?_ ?_ fun p₂ q₂ ↦ ?_
    · simp [m12]
    · intro u v hu hv; simp only [mul_add, map_add, hu, hv]
    · intro r u hu; simp only [mul_smul_comm, map_smul, hu]
    change psMul12 f₁ f₂ (aaPathBasis R (p₁.1, q₁.1) * aaPathBasis R (p₂.1, q₂.1)) =
      psMul12 f₁ f₂ (aaPathBasis R (p₁.1, q₁.1)) * psMul12 f₁ f₂ (aaPathBasis R (p₂.1, q₂.1))
    rw [aaPathBasis_apply, aaPathBasis_apply]
    have htm : aaOf R (pinOfPath R p₁.1 ⊗ₜ[R] pinOfPath R q₁.1) *
        aaOf R (pinOfPath R p₂.1 ⊗ₜ[R] pinOfPath R q₂.1) =
        ((w q₁.1 * w p₂.1).negOnePow : ℤ) •
          aaOf R ((pinOfPath R p₁.1 * pinOfPath R p₂.1) ⊗ₜ[R]
            (pinOfPath R q₁.1 * pinOfPath R q₂.1)) := by
      exact GradedTensorProduct.tmul_coe_mul_coe_tmul (p1PinFD R).toDGA.grading
        (p1PinFD R).toDGA.grading (pinOfPath R p₁.1)
        ⟨pinOfPath R q₁.1, pinOfPath_mem_grading q₁.1⟩
        ⟨pinOfPath R p₂.1, pinOfPath_mem_grading p₂.1⟩ (pinOfPath R q₂.1)
    change psMul12 f₁ f₂ (aaOf R (pinOfPath R p₁.1 ⊗ₜ[R] pinOfPath R q₁.1) *
          aaOf R (pinOfPath R p₂.1 ⊗ₜ[R] pinOfPath R q₂.1)) =
      psMul12 f₁ f₂ (aaOf R (pinOfPath R p₁.1 ⊗ₜ[R] pinOfPath R q₁.1)) *
        psMul12 f₁ f₂ (aaOf R (pinOfPath R p₂.1 ⊗ₜ[R] pinOfPath R q₂.1))
    rw [htm, map_zsmul, psMul12_tmul, psMul12_tmul, psMul12_tmul, map_mul, map_mul]
    have hcomm : f₂.toAlgebraHom (pinOfPath R q₁.1) * f₁.toAlgebraHom (pinOfPath R p₂.1) =
        ((w p₂.1 * w q₁.1).negOnePow : ℤ) •
          (f₁.toAlgebraHom (pinOfPath R p₂.1) * f₂.toAlgebraHom (pinOfPath R q₁.1)) := by
      rcases hba with rfl | rfl
      · have hq := p1ForgetAlgHom_liftPinFreePath R q₁.1.2.2 q₁.2
        change (p1ForgetHom R).toAlgebraHom _ = pinOfPath R q₁.1 at hq
        rw [← hq]; exact hcR _ _ _ _ (pinOfPath_mem_grading p₂.1) (unpin_mem_grading q₁)
      · have hp := p1ForgetAlgHom_liftPinFreePath R p₂.1.2.2 p₂.2
        change (p1ForgetHom R).toAlgebraHom _ = pinOfPath R p₂.1 at hp
        rw [← hp]; exact hcL _ _ _ _ (unpin_mem_grading p₂) (pinOfPath_mem_grading q₁.1)
    conv_rhs =>
      rw [mul_assoc (f₁.toAlgebraHom (pinOfPath R p₁.1)),
        ← mul_assoc (f₂.toAlgebraHom (pinOfPath R q₁.1)) (f₁.toAlgebraHom (pinOfPath R p₂.1)),
        hcomm, mul_comm (w p₂.1) (w q₁.1),
        smul_mul_assoc, mul_smul_comm]
    simp only [mul_assoc]
  have hm21_mul : ∀ {a₁ b₁ a₂ b₂ : Bool}, (a₁ = false ∨ b₂ = false) →
      ∀ {x y : (p1AA R).A}, x ∈ aaSub R a₁ b₁ → y ∈ aaSub R a₂ b₂ →
      m21 (x * y) = m21 x * m21 y := by
    intro a₁ b₁ a₂ b₂ hab x y hx hy
    refine aaSub_ind (P := fun x ↦ m21 (x * y) = m21 x * m21 y) hx ?_ ?_ ?_ fun p₁ q₁ ↦ ?_
    · simp [m21]
    · intro u v hu hv; simp only [add_mul, map_add, hu, hv]
    · intro r u hu; simp only [smul_mul_assoc, map_smul, hu]
    refine aaSub_ind (P := fun y ↦ m21 (aaPathBasis R (p₁.1, q₁.1) * y) =
      m21 (aaPathBasis R (p₁.1, q₁.1)) * m21 y) hy ?_ ?_ ?_ fun p₂ q₂ ↦ ?_
    · simp [m21]
    · intro u v hu hv; simp only [mul_add, map_add, hu, hv]
    · intro r u hu; simp only [mul_smul_comm, map_smul, hu]
    change psMul21 f₁ f₂ (aaPathBasis R (p₁.1, q₁.1) * aaPathBasis R (p₂.1, q₂.1)) =
      psMul21 f₁ f₂ (aaPathBasis R (p₁.1, q₁.1)) * psMul21 f₁ f₂ (aaPathBasis R (p₂.1, q₂.1))
    rw [aaPathBasis_apply, aaPathBasis_apply]
    have htm : aaOf R (pinOfPath R p₁.1 ⊗ₜ[R] pinOfPath R q₁.1) *
        aaOf R (pinOfPath R p₂.1 ⊗ₜ[R] pinOfPath R q₂.1) =
        ((w q₁.1 * w p₂.1).negOnePow : ℤ) •
          aaOf R ((pinOfPath R p₁.1 * pinOfPath R p₂.1) ⊗ₜ[R]
            (pinOfPath R q₁.1 * pinOfPath R q₂.1)) := by
      exact GradedTensorProduct.tmul_coe_mul_coe_tmul (p1PinFD R).toDGA.grading
        (p1PinFD R).toDGA.grading (pinOfPath R p₁.1)
        ⟨pinOfPath R q₁.1, pinOfPath_mem_grading q₁.1⟩
        ⟨pinOfPath R p₂.1, pinOfPath_mem_grading p₂.1⟩ (pinOfPath R q₂.1)
    change psMul21 f₁ f₂ (aaOf R (pinOfPath R p₁.1 ⊗ₜ[R] pinOfPath R q₁.1) *
          aaOf R (pinOfPath R p₂.1 ⊗ₜ[R] pinOfPath R q₂.1)) =
      psMul21 f₁ f₂ (aaOf R (pinOfPath R p₁.1 ⊗ₜ[R] pinOfPath R q₁.1)) *
        psMul21 f₁ f₂ (aaOf R (pinOfPath R p₂.1 ⊗ₜ[R] pinOfPath R q₂.1))
    rw [htm, map_zsmul,
      psMul21_tmul_homog f₁ f₂
        (SetLike.mul_mem_graded (pinOfPath_mem_grading p₁.1) (pinOfPath_mem_grading p₂.1))
        (SetLike.mul_mem_graded (pinOfPath_mem_grading q₁.1) (pinOfPath_mem_grading q₂.1)),
      psMul21_tmul_homog f₁ f₂ (pinOfPath_mem_grading p₁.1) (pinOfPath_mem_grading q₁.1),
      psMul21_tmul_homog f₁ f₂ (pinOfPath_mem_grading p₂.1) (pinOfPath_mem_grading q₂.1),
      map_mul, map_mul]
    have hcomm : f₂.toAlgebraHom (pinOfPath R q₂.1) * f₁.toAlgebraHom (pinOfPath R p₁.1) =
        ((w p₁.1 * w q₂.1).negOnePow : ℤ) •
          (f₁.toAlgebraHom (pinOfPath R p₁.1) * f₂.toAlgebraHom (pinOfPath R q₂.1)) := by
      rcases hab with rfl | rfl
      · have hp := p1ForgetAlgHom_liftPinFreePath R p₁.1.2.2 p₁.2
        change (p1ForgetHom R).toAlgebraHom _ = pinOfPath R p₁.1 at hp
        rw [← hp]; exact hcL _ _ _ _ (unpin_mem_grading p₁) (pinOfPath_mem_grading q₂.1)
      · have hq := p1ForgetAlgHom_liftPinFreePath R q₂.1.2.2 q₂.2
        change (p1ForgetHom R).toAlgebraHom _ = pinOfPath R q₂.1 at hq
        rw [← hq]; exact hcR _ _ _ _ (pinOfPath_mem_grading p₁.1) (unpin_mem_grading q₂)
    have hcomm' : f₁.toAlgebraHom (pinOfPath R p₁.1) * f₂.toAlgebraHom (pinOfPath R q₂.1) =
        ((w p₁.1 * w q₂.1).negOnePow : ℤ) •
          (f₂.toAlgebraHom (pinOfPath R q₂.1) * f₁.toAlgebraHom (pinOfPath R p₁.1)) := by
      rw [hcomm, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
      have hev : Even (w p₁.1 * w q₂.1 + w p₁.1 * w q₂.1) := ⟨w p₁.1 * w q₂.1, rfl⟩
      rw [Int.negOnePow_even _ hev, Units.val_one, one_zsmul]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    conv_rhs =>
      rw [mul_assoc (f₂.toAlgebraHom (pinOfPath R q₁.1)),
        ← mul_assoc (f₁.toAlgebraHom (pinOfPath R p₁.1)) (f₂.toAlgebraHom (pinOfPath R q₂.1)),
        hcomm', smul_mul_assoc, mul_smul_comm, smul_smul]
    simp only [mul_assoc]
    congr 1
    simp only [← Units.val_mul, ← Int.negOnePow_add, add_assoc]
    congr 1
    have hneg_even : ∀ (x y : ℤ), Even (x - y) → x.negOnePow = y.negOnePow := by
      rintro x y ⟨k, hk⟩
      rw [show x = y + (k + k) by omega, Int.negOnePow_add, Int.negOnePow_even _ ⟨k, rfl⟩, mul_one]
    exact hneg_even _ _ ⟨w q₁.1 * w p₂.1, by dsimp only [w]; ring⟩
  have h12_12_zero : ∀ {a₁ b₁ a₂ b₂ : Bool}, (a₁ = true ∧ a₂ = true) ∨ (b₁ = true ∧ b₂ = true) →
      ∀ {x y : (p1AA R).A}, x ∈ aaSub R a₁ b₁ → y ∈ aaSub R a₂ b₂ →
      m12 x * m12 y = 0 := by
    intro a₁ b₁ a₂ b₂ h x y hx hy
    refine aaSub_ind (P := fun x ↦ m12 x * m12 y = 0) hx ?_ ?_ ?_ fun p₁ q₁ ↦ ?_
    · simp [m12]
    · intro u v hu hv; simp only [map_add, add_mul, hu, hv, add_zero]
    · intro r u hu; simp only [map_smul, smul_mul_assoc, hu, smul_zero]
    refine aaSub_ind (P := fun y ↦ m12 (aaPathBasis R (p₁.1, q₁.1)) * m12 y = 0) hy ?_ ?_ ?_ fun p₂ q₂ ↦ ?_
    · simp [m12]
    · intro u v hu hv; simp only [map_add, mul_add, hu, hv, add_zero]
    · intro r u hu; simp only [map_smul, mul_smul_comm, hu, smul_zero]
    change psMul12 f₁ f₂ (aaPathBasis R (p₁.1, q₁.1)) *
      psMul12 f₁ f₂ (aaPathBasis R (p₂.1, q₂.1)) = 0
    rw [aaPathBasis_apply, aaPathBasis_apply]
    change psMul12 f₁ f₂ (aaOf R _) * psMul12 f₁ f₂ (aaOf R _) = 0
    rw [psMul12_tmul, psMul12_tmul]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · conv_lhs => rw [← pinOfPath_mul_idem p₁.1, ← pinOfPath_idem_mul p₂.1]
      simp only [map_mul, mul_assoc]
      have hc := hcL 0 (w q₁.1) _ (pinOfPath R q₁.1) (pinPath_idem_deg0 p₁.1.1.toFin)
        (pinOfPath_mem_grading q₁.1)
      rw [pinPath_forget_idem, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at hc
      rw [← mul_assoc (f₁.toAlgebraHom ((p1PinFD R).idem _)) (f₂.toAlgebraHom _), ← hc,
        mul_assoc (f₂.toAlgebraHom _), ← mul_assoc (f₁.toAlgebraHom ((p1PinFD R).idem _)),
        ← map_mul, idem_pin_mul_eq_zero p₁ p₂, map_zero, zero_mul, mul_zero, mul_zero]
    · conv_lhs => rw [← pinOfPath_mul_idem q₁.1, ← pinOfPath_idem_mul q₂.1]
      simp only [map_mul, mul_assoc]
      have hc := hcR (w p₂.1) 0 (pinOfPath R p₂.1) _ (pinOfPath_mem_grading p₂.1)
        (pinPath_idem_deg0 q₁.1.1.toFin)
      rw [pinPath_forget_idem, mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at hc
      rw [← mul_assoc (f₂.toAlgebraHom ((p1PinFD R).idem _)) (f₁.toAlgebraHom _), hc,
        mul_assoc (f₁.toAlgebraHom _), ← mul_assoc (f₂.toAlgebraHom ((p1PinFD R).idem _)),
        ← map_mul, idem_pin_mul_eq_zero q₁ q₂, map_zero, zero_mul, mul_zero, mul_zero, mul_zero]
  have h12_21_zero : ∀ {a₁ b₁ a₂ b₂ : Bool}, (a₁ = true ∧ a₂ = true) ∨ (b₁ = true ∧ b₂ = true) →
      ∀ {x y : (p1AA R).A}, x ∈ aaSub R a₁ b₁ → y ∈ aaSub R a₂ b₂ →
      m12 x * m21 y = 0 := by
    intro a₁ b₁ a₂ b₂ h x y hx hy
    refine aaSub_ind (P := fun x ↦ m12 x * m21 y = 0) hx ?_ ?_ ?_ fun p₁ q₁ ↦ ?_
    · simp [m12]
    · intro u v hu hv; simp only [map_add, add_mul, hu, hv, add_zero]
    · intro r u hu; simp only [map_smul, smul_mul_assoc, hu, smul_zero]
    refine aaSub_ind (P := fun y ↦ m12 (aaPathBasis R (p₁.1, q₁.1)) * m21 y = 0) hy ?_ ?_ ?_ fun p₂ q₂ ↦ ?_
    · simp [m21]
    · intro u v hu hv; simp only [map_add, mul_add, hu, hv, add_zero]
    · intro r u hu; simp only [map_smul, mul_smul_comm, hu, smul_zero]
    change psMul12 f₁ f₂ (aaPathBasis R (p₁.1, q₁.1)) *
      psMul21 f₁ f₂ (aaPathBasis R (p₂.1, q₂.1)) = 0
    rw [aaPathBasis_apply, aaPathBasis_apply]
    change psMul12 f₁ f₂ (aaOf R _) * psMul21 f₁ f₂ (aaOf R _) = 0
    rw [psMul12_tmul,
      psMul21_tmul_homog f₁ f₂ (pinOfPath_mem_grading p₂.1) (pinOfPath_mem_grading q₂.1),
      mul_smul_comm]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · conv_lhs => rw [← pinOfPath_mul_idem p₁.1, ← pinOfPath_idem_mul p₂.1]
      simp only [map_mul, mul_assoc]
      have hq := hcL 0 (w q₁.1) _ (pinOfPath R q₁.1) (pinPath_idem_deg0 p₁.1.1.toFin)
        (pinOfPath_mem_grading q₁.1)
      have hq2 := hcL 0 (w q₂.1) _ (pinOfPath R q₂.1) (pinPath_idem_deg0 p₁.1.1.toFin)
        (pinOfPath_mem_grading q₂.1)
      rw [pinPath_forget_idem, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at hq hq2
      rw [← mul_assoc (f₁.toAlgebraHom ((p1PinFD R).idem _)) (f₂.toAlgebraHom (pinOfPath R q₁.1)),
        ← hq, mul_assoc (f₂.toAlgebraHom (pinOfPath R q₁.1)),
        ← mul_assoc (f₁.toAlgebraHom ((p1PinFD R).idem _)) (f₂.toAlgebraHom (pinOfPath R q₂.1)),
        ← hq2, mul_assoc (f₂.toAlgebraHom (pinOfPath R q₂.1)),
        ← mul_assoc (f₁.toAlgebraHom ((p1PinFD R).idem _)), ← map_mul,
        idem_pin_mul_eq_zero p₁ p₂, map_zero, zero_mul, mul_zero, mul_zero, mul_zero, smul_zero]
    · rw [mul_assoc, ← mul_assoc (f₂.toAlgebraHom (pinOfPath R q₁.1)), ← map_mul,
        ← pinOfPath_mul_idem q₁.1, ← pinOfPath_idem_mul q₂.1, mul_assoc,
        ← mul_assoc ((p1PinFD R).idem _), idem_pin_mul_eq_zero q₁ q₂,
        zero_mul, mul_zero, map_zero, zero_mul, mul_zero, smul_zero]
  have h21_12_zero : ∀ {a₁ b₁ a₂ b₂ : Bool}, (a₁ = true ∧ a₂ = true) ∨ (b₁ = true ∧ b₂ = true) →
      ∀ {x y : (p1AA R).A}, x ∈ aaSub R a₁ b₁ → y ∈ aaSub R a₂ b₂ →
      m21 x * m12 y = 0 := by
    intro a₁ b₁ a₂ b₂ h x y hx hy
    refine aaSub_ind (P := fun x ↦ m21 x * m12 y = 0) hx ?_ ?_ ?_ fun p₁ q₁ ↦ ?_
    · simp [m21]
    · intro u v hu hv; simp only [map_add, add_mul, hu, hv, add_zero]
    · intro r u hu; simp only [map_smul, smul_mul_assoc, hu, smul_zero]
    refine aaSub_ind (P := fun y ↦ m21 (aaPathBasis R (p₁.1, q₁.1)) * m12 y = 0) hy ?_ ?_ ?_ fun p₂ q₂ ↦ ?_
    · simp [m12]
    · intro u v hu hv; simp only [map_add, mul_add, hu, hv, add_zero]
    · intro r u hu; simp only [map_smul, mul_smul_comm, hu, smul_zero]
    change psMul21 f₁ f₂ (aaPathBasis R (p₁.1, q₁.1)) *
      psMul12 f₁ f₂ (aaPathBasis R (p₂.1, q₂.1)) = 0
    rw [aaPathBasis_apply, aaPathBasis_apply]
    change psMul21 f₁ f₂ (aaOf R _) * psMul12 f₁ f₂ (aaOf R _) = 0
    rw [psMul12_tmul,
      psMul21_tmul_homog f₁ f₂ (pinOfPath_mem_grading p₁.1) (pinOfPath_mem_grading q₁.1),
      smul_mul_assoc]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [mul_assoc, ← mul_assoc (f₁.toAlgebraHom (pinOfPath R p₁.1)), ← map_mul,
        ← pinOfPath_mul_idem p₁.1, ← pinOfPath_idem_mul p₂.1, mul_assoc,
        ← mul_assoc ((p1PinFD R).idem _), idem_pin_mul_eq_zero p₁ p₂,
        zero_mul, mul_zero, map_zero, zero_mul, mul_zero, smul_zero]
    · conv_lhs => rw [← pinOfPath_mul_idem q₁.1, ← pinOfPath_idem_mul q₂.1]
      simp only [map_mul, mul_assoc]
      have hp1 := hcR (w p₁.1) 0 (pinOfPath R p₁.1) _ (pinOfPath_mem_grading p₁.1)
        (pinPath_idem_deg0 q₁.1.1.toFin)
      have hp2 := hcR (w p₂.1) 0 (pinOfPath R p₂.1) _ (pinOfPath_mem_grading p₂.1)
        (pinPath_idem_deg0 q₁.1.1.toFin)
      rw [pinPath_forget_idem, mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at hp1 hp2
      rw [← mul_assoc (f₂.toAlgebraHom ((p1PinFD R).idem _)) (f₁.toAlgebraHom (pinOfPath R p₁.1)),
        hp1, mul_assoc (f₁.toAlgebraHom (pinOfPath R p₁.1)),
        ← mul_assoc (f₂.toAlgebraHom ((p1PinFD R).idem _)) (f₁.toAlgebraHom (pinOfPath R p₂.1)),
        hp2, mul_assoc (f₁.toAlgebraHom (pinOfPath R p₂.1)),
        ← mul_assoc (f₂.toAlgebraHom ((p1PinFD R).idem _)), ← map_mul,
        idem_pin_mul_eq_zero q₁ q₂, map_zero, zero_mul, mul_zero, mul_zero, mul_zero, smul_zero]
  have h21_21_zero : ∀ {a₁ b₁ a₂ b₂ : Bool}, (a₁ = true ∧ a₂ = true) ∨ (b₁ = true ∧ b₂ = true) →
      ∀ {x y : (p1AA R).A}, x ∈ aaSub R a₁ b₁ → y ∈ aaSub R a₂ b₂ →
      m21 x * m21 y = 0 := by
    intro a₁ b₁ a₂ b₂ h x y hx hy
    refine aaSub_ind (P := fun x ↦ m21 x * m21 y = 0) hx ?_ ?_ ?_ fun p₁ q₁ ↦ ?_
    · simp [m21]
    · intro u v hu hv; simp only [map_add, add_mul, hu, hv, add_zero]
    · intro r u hu; simp only [map_smul, smul_mul_assoc, hu, smul_zero]
    refine aaSub_ind (P := fun y ↦ m21 (aaPathBasis R (p₁.1, q₁.1)) * m21 y = 0) hy ?_ ?_ ?_ fun p₂ q₂ ↦ ?_
    · simp [m21]
    · intro u v hu hv; simp only [map_add, mul_add, hu, hv, add_zero]
    · intro r u hu; simp only [map_smul, mul_smul_comm, hu, smul_zero]
    change psMul21 f₁ f₂ (aaPathBasis R (p₁.1, q₁.1)) *
      psMul21 f₁ f₂ (aaPathBasis R (p₂.1, q₂.1)) = 0
    rw [aaPathBasis_apply, aaPathBasis_apply]
    change psMul21 f₁ f₂ (aaOf R _) * psMul21 f₁ f₂ (aaOf R _) = 0
    rw [psMul21_tmul_homog f₁ f₂ (pinOfPath_mem_grading p₁.1) (pinOfPath_mem_grading q₁.1),
      psMul21_tmul_homog f₁ f₂ (pinOfPath_mem_grading p₂.1) (pinOfPath_mem_grading q₂.1),
      smul_mul_assoc, mul_smul_comm]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · conv_lhs => rw [← pinOfPath_mul_idem p₁.1, ← pinOfPath_idem_mul p₂.1]
      simp only [map_mul, mul_assoc]
      have hq := hcL 0 (w q₂.1) _ (pinOfPath R q₂.1) (pinPath_idem_deg0 p₁.1.1.toFin)
        (pinOfPath_mem_grading q₂.1)
      rw [pinPath_forget_idem, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at hq
      rw [← mul_assoc (f₁.toAlgebraHom ((p1PinFD R).idem _)) (f₂.toAlgebraHom (pinOfPath R q₂.1)),
        ← hq, mul_assoc (f₂.toAlgebraHom (pinOfPath R q₂.1)),
        ← mul_assoc (f₁.toAlgebraHom ((p1PinFD R).idem _)), ← map_mul,
        idem_pin_mul_eq_zero p₁ p₂, map_zero]
      simp only [zero_mul, mul_zero, smul_zero]
    · conv_lhs => rw [← pinOfPath_mul_idem q₁.1, ← pinOfPath_idem_mul q₂.1]
      simp only [map_mul, mul_assoc]
      have hp := hcR (w p₁.1) 0 (pinOfPath R p₁.1) _ (pinOfPath_mem_grading p₁.1)
        (pinPath_idem_deg0 q₁.1.1.toFin)
      rw [pinPath_forget_idem, mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at hp
      rw [← mul_assoc (f₂.toAlgebraHom ((p1PinFD R).idem _)) (f₁.toAlgebraHom (pinOfPath R p₁.1)),
        hp, mul_assoc (f₁.toAlgebraHom (pinOfPath R p₁.1)),
        ← mul_assoc (f₂.toAlgebraHom ((p1PinFD R).idem _)), ← map_mul,
        idem_pin_mul_eq_zero q₁ q₂, map_zero]
      simp only [zero_mul, mul_zero, smul_zero]
  have hd_tmul : ∀ p q : TauCeti.Quiver.TotalPath (P1V true),
      (p1AA R).d (aaOf R (pinOfPath R p ⊗ₜ[R] pinOfPath R q)) =
        aaOf R ((p1PinFD R).toDGA.d (pinOfPath R p) ⊗ₜ[R] pinOfPath R q) +
          ((w p).negOnePow : ℤ) •
            aaOf R (pinOfPath R p ⊗ₜ[R] (p1PinFD R).toDGA.d (pinOfPath R q)) := fun p q ↦ by
    have hd := DifferentialGradedAlgebra.tensorProductDifferential_tmul_aux
      (p1PinFD R).toDGA (p1PinFD R).toDGA (w p)
      ⟨pinOfPath R p, pinOfPath_mem_grading p⟩ (pinOfPath R q)
    exact hd
  have hm12_d : ∀ z : (p1AA R).A, m12 ((p1AA R).d z) = E.d (m12 z) := by
    intro z
    refine aa_ind (P := fun z ↦ m12 ((p1AA R).d z) = E.d (m12 z)) z ?_ ?_ ?_ fun p q ↦ ?_
    · simp [m12]
    · intro u v hu hv; simp only [map_add, hu, hv]
    · intro r u hu; simp only [map_smul, hu]
    change psMul12 f₁ f₂ ((p1AA R).d (aaPathBasis R (p, q))) =
      E.d (psMul12 f₁ f₂ (aaPathBasis R (p, q)))
    rw [aaPathBasis_apply]
    change psMul12 f₁ f₂ ((p1AA R).d (aaOf R _)) = E.d (psMul12 f₁ f₂ (aaOf R _))
    rw [hd_tmul, map_add, map_zsmul, psMul12_tmul, psMul12_tmul, psMul12_tmul,
      f₁.map_d, f₂.map_d,
      E.leibniz (w p) (w q) _ _ (f₁.map_grading _ _ (pinOfPath_mem_grading p))
        (f₂.map_grading _ _ (pinOfPath_mem_grading q))]
  have hm21_d : ∀ z : (p1AA R).A, m21 ((p1AA R).d z) = E.d (m21 z) := by
    intro z
    refine aa_ind (P := fun z ↦ m21 ((p1AA R).d z) = E.d (m21 z)) z ?_ ?_ ?_ fun p q ↦ ?_
    · simp [m21]
    · intro u v hu hv; simp only [map_add, hu, hv]
    · intro r u hu; simp only [map_smul, hu]
    change psMul21 f₁ f₂ ((p1AA R).d (aaPathBasis R (p, q))) =
      E.d (psMul21 f₁ f₂ (aaPathBasis R (p, q)))
    rw [aaPathBasis_apply]
    change psMul21 f₁ f₂ ((p1AA R).d (aaOf R _)) = E.d (psMul21 f₁ f₂ (aaOf R _))
    rw [hd_tmul, map_add, map_zsmul,
      psMul21_tmul_homog f₁ f₂ ((p1PinFD R).toDGA.d_mem (w p) _ (pinOfPath_mem_grading p))
        (pinOfPath_mem_grading q),
      psMul21_tmul_homog f₁ f₂ (pinOfPath_mem_grading p)
        ((p1PinFD R).toDGA.d_mem (w q) _ (pinOfPath_mem_grading q)),
      psMul21_tmul_homog f₁ f₂ (pinOfPath_mem_grading p) (pinOfPath_mem_grading q),
      f₁.map_d, f₂.map_d, map_zsmul,
      E.leibniz (w q) (w p) _ _ (f₂.map_grading _ _ (pinOfPath_mem_grading q))
        (f₁.map_grading _ _ (pinOfPath_mem_grading p)),
      smul_add, smul_smul, smul_smul]
    rw [add_comm]
    congr 1
    · congr 1
      change ((w p).negOnePow : ℤ) * ((w p * (w q + 1)).negOnePow : ℤ) =
        ((w p * w q).negOnePow : ℤ)
      rw [← Units.val_mul, ← Int.negOnePow_add,
        show w p + w p * (w q + 1) = w p * w q + 2 * w p by ring,
        Int.negOnePow_add, Int.negOnePow_even _ (even_two_mul _), mul_one]
    · congr 1
      change (((w p + 1) * w q).negOnePow : ℤ) =
        ((w p * w q).negOnePow : ℤ) * ((w q).negOnePow : ℤ)
      rw [← Units.val_mul, ← Int.negOnePow_add, show w p * w q + w q = (w p + 1) * w q by ring]
  have hm_gr : ∀ (g : (p1AA R).A →ₗ[R] E.A),
      (∀ p q, g (aaPathBasis R (p, q)) ∈ E.grading (w p + w q)) →
      ∀ (n : ℤ) (z : (p1AA R).A), z ∈ (p1AA R).grading n → g z ∈ E.grading n := by
    intro g hg n z hz
    have hcoeff : z = ∑ pq ∈ ((aaPathBasis R).repr z).support,
        (aaPathBasis R).repr z pq • aaPathBasis R pq := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
        ((aaPathBasis R).linearCombination_repr z).symm
    rw [hcoeff, map_sum]
    refine Submodule.sum_mem _ fun pq hpq ↦ ?_
    rw [map_smul, ← basis_mem_grading_deg (p1AA R) (aaPathBasis R) (fun r ↦ w r.1 + w r.2)
      (fun r ↦ aaPathBasis_mem_grading R r.1 r.2) hz (Finsupp.mem_support_iff.mp hpq)]
    exact Submodule.smul_mem _ _ (hg pq.1 pq.2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change m12 (1 + 0 + 0 + 0) + m21 0 = 1
    rw [add_zero, add_zero, add_zero, map_zero, add_zero]
    have h1 : (1 : (p1AA R).A) = aaOf R ((1 : _) ⊗ₜ[R] (1 : _)) := rfl
    change psMul12 f₁ f₂ 1 = 1
    rw [h1, psMul12_tmul, map_one, map_one, mul_one]
  · intro x y
    change m12 ((x.d0.1 * y.d0.1) + (x.d0.1 * y.j1.1 + x.j1.1 * y.d0.1) +
        (x.d0.1 * y.j2.1 + x.j2.1 * y.d0.1) +
        (x.d0.1 * y.u12.1 + x.u12.1 * y.d0.1 + x.j1.1 * y.j2.1)) +
      m21 (x.d0.1 * y.u21.1 + x.u21.1 * y.d0.1 + x.j2.1 * y.j1.1) =
      (m12 (x.d0.1 + x.j1.1 + x.j2.1 + x.u12.1) + m21 x.u21.1) *
      (m12 (y.d0.1 + y.j1.1 + y.j2.1 + y.u12.1) + m21 y.u21.1)
    simp only [map_add]
    rw [hm12_mul (Or.inl rfl) x.d0.2 y.d0.2,
      hm12_mul (Or.inl rfl) x.d0.2 y.j1.2,
      hm12_mul (Or.inl rfl) x.j1.2 y.d0.2,
      hm12_mul (Or.inl rfl) x.d0.2 y.j2.2,
      hm12_mul (Or.inr rfl) x.j2.2 y.d0.2,
      hm12_mul (Or.inl rfl) x.d0.2 y.u12.2,
      hm12_mul (Or.inr rfl) x.u12.2 y.d0.2,
      hm12_mul (Or.inl rfl) x.j1.2 y.j2.2,
      hm21_mul (Or.inl rfl) x.d0.2 y.u21.2,
      hm21_mul (Or.inr rfl) x.u21.2 y.d0.2,
      hm21_mul (Or.inl rfl) x.j2.2 y.j1.2,
      ← hm12_eq_m21 (by decide) x.d0.2,
      ← hm12_eq_m21 (by decide) y.d0.2,
      ← hm12_eq_m21 (by decide) x.j2.2,
      ← hm12_eq_m21 (by decide) y.j1.2]
    simp only [add_mul, mul_add]
    rw [h12_12_zero (Or.inl ⟨rfl, rfl⟩) x.j1.2 y.j1.2,
      h12_12_zero (Or.inl ⟨rfl, rfl⟩) x.j1.2 y.u12.2,
      h12_21_zero (Or.inl ⟨rfl, rfl⟩) x.j1.2 y.u21.2,
      h12_12_zero (Or.inr ⟨rfl, rfl⟩) x.j2.2 y.j2.2,
      h12_12_zero (Or.inr ⟨rfl, rfl⟩) x.j2.2 y.u12.2,
      h12_21_zero (Or.inr ⟨rfl, rfl⟩) x.j2.2 y.u21.2,
      h12_12_zero (Or.inl ⟨rfl, rfl⟩) x.u12.2 y.j1.2,
      h12_12_zero (Or.inr ⟨rfl, rfl⟩) x.u12.2 y.j2.2,
      h12_12_zero (Or.inl ⟨rfl, rfl⟩) x.u12.2 y.u12.2,
      h12_21_zero (Or.inl ⟨rfl, rfl⟩) x.u12.2 y.u21.2,
      h21_12_zero (Or.inl ⟨rfl, rfl⟩) x.u21.2 y.j1.2,
      h21_12_zero (Or.inr ⟨rfl, rfl⟩) x.u21.2 y.j2.2,
      h21_12_zero (Or.inl ⟨rfl, rfl⟩) x.u21.2 y.u12.2,
      h21_21_zero (Or.inl ⟨rfl, rfl⟩) x.u21.2 y.u21.2]
    abel
  · change m12 (0 + 0 + 0 + 0) + m21 0 = 0
    simp [map_zero]
  · intro x y
    change m12 ((x.d0.1 + y.d0.1) + (x.j1.1 + y.j1.1) + (x.j2.1 + y.j2.1) +
        (x.u12.1 + y.u12.1)) + m21 (x.u21.1 + y.u21.1) = _
    simp only [map_add]; abel
  · intro r
    change m12 (r • (1 : (p1AA R).A) + 0 + 0 + 0) + m21 0 = algebraMap R E.A r
    simp only [add_zero, map_zero, map_smul, Algebra.algebraMap_eq_smul_one]
    congr 1
    have h1 : (1 : (p1AA R).A) = aaOf R ((1 : _) ⊗ₜ[R] (1 : _)) := rfl
    change psMul12 f₁ f₂ 1 = 1
    rw [h1, psMul12_tmul, map_one, map_one, mul_one]
  · intro n x hx
    exact add_mem
      (hm_gr m12 (fun p q ↦ by
        change psMul12 f₁ f₂ (aaPathBasis R (p, q)) ∈ _
        rw [aaPathBasis_apply]
        change psMul12 f₁ f₂ (aaOf R _) ∈ _
        rw [psMul12_tmul]
        exact SetLike.mul_mem_graded (f₁.map_grading _ _ (pinOfPath_mem_grading p))
          (f₂.map_grading _ _ (pinOfPath_mem_grading q)))
        n _ (add_mem (add_mem (add_mem hx.1 hx.2.1) hx.2.2.1) hx.2.2.2.1))
      (hm_gr m21 (fun p q ↦ by
        change psMul21 f₁ f₂ (aaPathBasis R (p, q)) ∈ E.grading (w p + w q)
        rw [aaPathBasis_apply]
        change psMul21 f₁ f₂ (aaOf R _) ∈ E.grading (w p + w q)
        have hmem : psMul21 f₁ f₂ (aaOf R (pinOfPath R p ⊗ₜ[R] pinOfPath R q)) ∈
            E.grading (w q + w p) := by
          rw [psMul21_tmul_homog f₁ f₂ (pinOfPath_mem_grading p) (pinOfPath_mem_grading q)]
          exact zsmul_mem (SetLike.mul_mem_graded
            (f₂.map_grading _ _ (pinOfPath_mem_grading q))
            (f₁.map_grading _ _ (pinOfPath_mem_grading p))) _
        rwa [add_comm])
        n _ hx.2.2.2.2)
  · intro x
    let d := (p1AA R).d
    change m12 (aaProj R false false (d x.d0.1 + d x.j1.1 + d x.j2.1) +
        aaProj R true false (d x.j1.1 + d x.u12.1 + d x.u21.1) +
        aaProj R false true (d x.j2.1 + d x.u12.1 + d x.u21.1) +
        aaProj R true true (d x.u12.1)) +
      m21 (aaProj R true true (d x.u21.1)) =
      E.d (m12 (x.d0.1 + x.j1.1 + x.j2.1 + x.u12.1) + m21 x.u21.1)
    simp only [map_add, ← hm12_d, ← hm21_d]
    have hdd0 : aaProj R false false (d x.d0.1) = d x.d0.1 := by
      have h := aaProj_sum R (d x.d0.1)
      rw [aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.d0.2,
        aaProj_d_eq_zero R (Or.inr (Or.inl ⟨rfl, rfl⟩)) x.d0.2,
        aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.d0.2] at h
      simpa using h
    have hdj1 : aaProj R false false (d x.j1.1) + aaProj R true false (d x.j1.1) = d x.j1.1 := by
      have h := aaProj_sum R (d x.j1.1)
      rw [aaProj_d_eq_zero R (Or.inr (Or.inl ⟨rfl, rfl⟩)) x.j1.2,
        aaProj_d_eq_zero R (Or.inr (Or.inl ⟨rfl, rfl⟩)) x.j1.2] at h
      simpa using h
    have hdj2 : aaProj R false false (d x.j2.1) + aaProj R false true (d x.j2.1) = d x.j2.1 := by
      have h := aaProj_sum R (d x.j2.1)
      rw [aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.j2.2,
        aaProj_d_eq_zero R (Or.inl ⟨rfl, rfl⟩) x.j2.2] at h
      simpa using h
    have hdu12 : aaProj R true false (d x.u12.1) + aaProj R false true (d x.u12.1) +
        aaProj R true true (d x.u12.1) = d x.u12.1 := by
      have h := aaProj_sum R (d x.u12.1)
      rw [aaProj_d_eq_zero R (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) x.u12.2] at h
      simpa [add_assoc] using h
    have hdu21 : aaProj R true false (d x.u21.1) + aaProj R false true (d x.u21.1) +
        aaProj R true true (d x.u21.1) = d x.u21.1 := by
      have h := aaProj_sum R (d x.u21.1)
      rw [aaProj_d_eq_zero R (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) x.u21.2] at h
      simpa [add_assoc] using h
    rw [hm12_eq_m21 (by decide) (⟨_, rfl⟩ : aaProj R true false (d x.u21.1) ∈ aaSub R true false),
      hm12_eq_m21 (by decide) (⟨_, rfl⟩ : aaProj R false true (d x.u21.1) ∈ aaSub R false true)]
    conv_rhs => rw [← hdu21, ← hdu12, ← hdj2, ← hdj1, ← hdd0]
    simp only [map_add]
    abel

/-- Construct a strict DG algebra homomorphism `C = puncturedSquareFD R → E` from two maps
`f₁ f₂ : (p1PinFD R).toDGA.Hom E` whose pin-free parts graded-commute with the other factor. -/
def psLiftPair (f₁ f₂ : (p1PinFD R).toDGA.Hom E)
    (hcL : ∀ (n m : ℤ) (a : (p1DiagFD R).toDGA.A) (b : (p1PinFD R).toDGA.A),
      a ∈ (p1DiagFD R).toDGA.grading n → b ∈ (p1PinFD R).toDGA.grading m →
      f₂.toAlgebraHom b * f₁.toAlgebraHom ((p1ForgetHom R).toAlgebraHom a) =
        ((n * m).negOnePow : ℤ) •
          (f₁.toAlgebraHom ((p1ForgetHom R).toAlgebraHom a) * f₂.toAlgebraHom b))
    (hcR : ∀ (n m : ℤ) (a : (p1PinFD R).toDGA.A) (b : (p1DiagFD R).toDGA.A),
      a ∈ (p1PinFD R).toDGA.grading n → b ∈ (p1DiagFD R).toDGA.grading m →
      f₂.toAlgebraHom ((p1ForgetHom R).toAlgebraHom b) * f₁.toAlgebraHom a =
        ((n * m).negOnePow : ℤ) •
          (f₁.toAlgebraHom a * f₂.toAlgebraHom ((p1ForgetHom R).toAlgebraHom b))) :
    (puncturedSquareFD R).toDGA.Hom E :=
  { toAlgebraHom :=
      { toFun := fun (x : PSAlg R) ↦
          psMul12 f₁ f₂ (x.d0.1 + x.j1.1 + x.j2.1 + x.u12.1) + psMul21 f₁ f₂ x.u21.1
        map_one' := (psLiftPair_proofs f₁ f₂ hcL hcR).1
        map_mul' := (psLiftPair_proofs f₁ f₂ hcL hcR).2.1
        map_zero' := (psLiftPair_proofs f₁ f₂ hcL hcR).2.2.1
        map_add' := (psLiftPair_proofs f₁ f₂ hcL hcR).2.2.2.1
        commutes' := (psLiftPair_proofs f₁ f₂ hcL hcR).2.2.2.2.1 }
    map_grading := (psLiftPair_proofs f₁ f₂ hcL hcR).2.2.2.2.2.1
    map_d := (psLiftPair_proofs f₁ f₂ hcL hcR).2.2.2.2.2.2 }

@[simp] lemma psLiftPair_apply (f₁ f₂ : (p1PinFD R).toDGA.Hom E) (hcL hcR) (x : PSAlg R) :
    (psLiftPair f₁ f₂ hcL hcR).toAlgebraHom x =
      psMul12 f₁ f₂ (x.d0.1 + x.j1.1 + x.j2.1 + x.u12.1) + psMul21 f₁ f₂ x.u21.1 := rfl

lemma psLiftPair_incl1_tmul (f₁ f₂ : (p1PinFD R).toDGA.Hom E) (hcL hcR)
    (a : (p1PinFD R).toDGA.A) (b : (p1DiagFD R).toDGA.A) :
    (psLiftPair f₁ f₂ hcL hcR).toAlgebraHom
        ((psIncl1 R).toAlgebraHom
          (a ᵍ⊗ₜ[R] b : (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) =
      f₁.toAlgebraHom a * f₂.toAlgebraHom ((p1ForgetHom R).toAlgebraHom b) := by
  set z : (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading := a ᵍ⊗ₜ[R] b
  change psMul12 f₁ f₂ (aaProj R false false _ + aaProj R true false _ + 0 + 0) +
    psMul21 f₁ f₂ 0 = _
  rw [add_zero, add_zero, map_zero, add_zero]
  have hsum : aaProj R false false
        ((tensorHomPair (p1PinFD R).toDGA.idHom (p1ForgetHom R)).toAlgebraHom z) +
      aaProj R true false
        ((tensorHomPair (p1PinFD R).toDGA.idHom (p1ForgetHom R)).toAlgebraHom z) =
      (tensorHomPair (p1PinFD R).toDGA.idHom (p1ForgetHom R)).toAlgebraHom z := by
    have h := aaProj_sum R
      ((tensorHomPair (p1PinFD R).toDGA.idHom (p1ForgetHom R)).toAlgebraHom z)
    rw [map1_zero_right R z false, map1_zero_right R z true] at h
    simpa using h
  rw [hsum, show z = a ᵍ⊗ₜ[R] b from rfl, DifferentialGradedAlgebra.tensorHomPair_tmul]
  exact psMul12_tmul f₁ f₂ a ((p1ForgetHom R).toAlgebraHom b)

lemma psLiftPair_incl2_tmul (f₁ f₂ : (p1PinFD R).toDGA.Hom E) (hcL hcR)
    (a : (p1DiagFD R).toDGA.A) (b : (p1PinFD R).toDGA.A) :
    (psLiftPair f₁ f₂ hcL hcR).toAlgebraHom
        ((psIncl2 R).toAlgebraHom
          (a ᵍ⊗ₜ[R] b : (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading)) =
      f₁.toAlgebraHom ((p1ForgetHom R).toAlgebraHom a) * f₂.toAlgebraHom b := by
  set z : (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading := a ᵍ⊗ₜ[R] b
  change psMul12 f₁ f₂ (aaProj R false false _ + 0 + aaProj R false true _ + 0) +
    psMul21 f₁ f₂ 0 = _
  rw [add_zero, add_zero, map_zero, add_zero]
  have hsum : aaProj R false false
        ((tensorHomPair (p1ForgetHom R) (p1PinFD R).toDGA.idHom).toAlgebraHom z) +
      aaProj R false true
        ((tensorHomPair (p1ForgetHom R) (p1PinFD R).toDGA.idHom).toAlgebraHom z) =
      (tensorHomPair (p1ForgetHom R) (p1PinFD R).toDGA.idHom).toAlgebraHom z := by
    have h := aaProj_sum R
      ((tensorHomPair (p1ForgetHom R) (p1PinFD R).toDGA.idHom).toAlgebraHom z)
    rw [map2_zero_left R z false, map2_zero_left R z true] at h
    simpa using h
  rw [hsum, show z = a ᵍ⊗ₜ[R] b from rfl, DifferentialGradedAlgebra.tensorHomPair_tmul]
  exact psMul12_tmul f₁ f₂ ((p1ForgetHom R).toAlgebraHom a) b

private lemma gtp_comm_one (A B : DifferentialGradedAlgebra.{0, 0} R) {n m : ℤ}
    {a : A.A} {b : B.A} (ha : a ∈ A.grading n) (hb : b ∈ B.grading m) :
    ((GradedTensorProduct.of R A.grading B.grading ((1 : A.A) ⊗ₜ[R] b)) : (tensorProduct A B).A) *
      (GradedTensorProduct.of R A.grading B.grading (a ⊗ₜ[R] (1 : B.A))) =
    ((n * m).negOnePow : ℤ) •
      ((GradedTensorProduct.of R A.grading B.grading (a ⊗ₜ[R] (1 : B.A)) : (tensorProduct A B).A) *
        GradedTensorProduct.of R A.grading B.grading ((1 : A.A) ⊗ₜ[R] b)) := by
  have h1 := GradedTensorProduct.tmul_coe_mul_coe_tmul A.grading B.grading 1 ⟨b, hb⟩ ⟨a, ha⟩ 1
  have h2 := GradedTensorProduct.tmul_coe_mul_coe_tmul A.grading B.grading a
    ⟨1, SetLike.one_mem_graded B.grading⟩ ⟨1, SetLike.one_mem_graded A.grading⟩ b
  change (1 ᵍ⊗ₜ[R] b : A.grading ᵍ⊗[R] B.grading) * (a ᵍ⊗ₜ[R] 1) =
    ((n * m).negOnePow : ℤ) • ((a ᵍ⊗ₜ[R] 1 : A.grading ᵍ⊗[R] B.grading) * (1 ᵍ⊗ₜ[R] b))
  have h1' : (1 ᵍ⊗ₜ[R] b : A.grading ᵍ⊗[R] B.grading) * (a ᵍ⊗ₜ[R] 1) =
      ((m * n).negOnePow : ℤ) • (a ᵍ⊗ₜ[R] b : A.grading ᵍ⊗[R] B.grading) := by
    rw [one_mul, mul_one] at h1; exact h1
  have h2' : (a ᵍ⊗ₜ[R] 1 : A.grading ᵍ⊗[R] B.grading) * (1 ᵍ⊗ₜ[R] b) =
      (a ᵍ⊗ₜ[R] b) := by
    simpa [one_mul, mul_one, zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] using h2
  rw [h1', h2', mul_comm m n]

/-- Pushout universal property of `C = puncturedSquareFD R`: any pair of DG algebra maps
out of `A ⊗ A₀` and `A₀ ⊗ A` agreeing on `A₀ ⊗ A₀` glues to a DG algebra map `C → E`. -/
def psLift (g₁ : ((p1PinFD R).tensorFD (p1DiagFD R)).toDGA.Hom E)
    (g₂ : ((p1DiagFD R).tensorFD (p1PinFD R)).toDGA.Hom E)
    (hg : g₁.comp (tensorHomPair (p1ForgetHom R) (p1DiagFD R).toDGA.idHom) =
      g₂.comp (tensorHomPair (p1DiagFD R).toDGA.idHom (p1ForgetHom R))) :
    (puncturedSquareFD R).toDGA.Hom E :=
  let iL : (p1PinFD R).toDGA.Hom ((p1PinFD R).tensorFD (p1DiagFD R)).toDGA :=
    IntegralARC.Kernel.inclLeftDGA (p1PinFD R).toDGA (p1DiagFD R).toDGA
  let iR : (p1PinFD R).toDGA.Hom ((p1DiagFD R).tensorFD (p1PinFD R)).toDGA :=
    { toAlgebraHom := GradedTensorProduct.includeRight
        (p1DiagFD R).toDGA.grading (p1PinFD R).toDGA.grading
      map_grading := fun n b hb ↦ by
        change GradedTensorProduct.of R (p1DiagFD R).toDGA.grading (p1PinFD R).toDGA.grading
          ((1 : (p1DiagFD R).toDGA.A) ⊗ₜ[R] b) ∈
          (tensorProduct (p1DiagFD R).toDGA (p1PinFD R).toDGA).grading n
        simpa [zero_add] using tmul_mem_grading (p1DiagFD R).toDGA (p1PinFD R).toDGA 0 n 1 b
          SetLike.GradedOne.one_mem hb
      map_d := fun b ↦ by
        change GradedTensorProduct.of R (p1DiagFD R).toDGA.grading (p1PinFD R).toDGA.grading
          ((1 : (p1DiagFD R).toDGA.A) ⊗ₜ[R] (p1PinFD R).toDGA.d b) =
          (tensorProduct (p1DiagFD R).toDGA (p1PinFD R).toDGA).d
            (GradedTensorProduct.of R (p1DiagFD R).toDGA.grading (p1PinFD R).toDGA.grading
              ((1 : (p1DiagFD R).toDGA.A) ⊗ₜ[R] b))
        have hd1 : (p1DiagFD R).toDGA.d 1 = 0 := by
          have := (p1DiagFD R).toDGA.leibniz 0 0 1 1 SetLike.GradedOne.one_mem SetLike.GradedOne.one_mem
          simp only [mul_one, one_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at this
          have := congrArg (· - (p1DiagFD R).toDGA.d 1) this
          simpa [sub_self] using this.symm
        have h := DifferentialGradedAlgebra.tensorProductDifferential_tmul_aux
          (p1DiagFD R).toDGA (p1PinFD R).toDGA 0 ⟨1, SetLike.GradedOne.one_mem⟩ b
        rw [show (tensorProduct (p1DiagFD R).toDGA (p1PinFD R).toDGA).d
            (GradedTensorProduct.of R (p1DiagFD R).toDGA.grading (p1PinFD R).toDGA.grading
              ((1 : (p1DiagFD R).toDGA.A) ⊗ₜ[R] b)) = _ from h, hd1]
        simp [GradedTensorProduct.tmul] }
  psLiftPair (g₁.comp iL) (g₂.comp iR)
    (fun n m a b ha hb ↦ by
      have hagree : g₁.toAlgebraHom (iL.toAlgebraHom ((p1ForgetHom R).toAlgebraHom a)) =
          g₂.toAlgebraHom (a ᵍ⊗ₜ[R] (1 : (p1PinFD R).toDGA.A) :
            (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) := by
        have h := congrArg (fun f ↦ f.toAlgebraHom (a ᵍ⊗ₜ[R] (1 : (p1DiagFD R).toDGA.A) :
          (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) hg
        change g₁.toAlgebraHom
            ((tensorHomPair (p1ForgetHom R) (p1DiagFD R).toDGA.idHom).toAlgebraHom (a ᵍ⊗ₜ[R] 1)) =
          g₂.toAlgebraHom
            ((tensorHomPair (p1DiagFD R).toDGA.idHom (p1ForgetHom R)).toAlgebraHom (a ᵍ⊗ₜ[R] 1)) at h
        rw [DifferentialGradedAlgebra.tensorHomPair_tmul,
          DifferentialGradedAlgebra.tensorHomPair_tmul, map_one, map_one] at h
        exact h
      change g₂.toAlgebraHom (iR.toAlgebraHom b) *
          g₁.toAlgebraHom (iL.toAlgebraHom ((p1ForgetHom R).toAlgebraHom a)) =
        ((n * m).negOnePow : ℤ) •
          (g₁.toAlgebraHom (iL.toAlgebraHom ((p1ForgetHom R).toAlgebraHom a)) *
            g₂.toAlgebraHom (iR.toAlgebraHom b))
      rw [hagree, ← map_mul, ← map_mul, ← map_zsmul]
      congr 1
      exact gtp_comm_one (p1DiagFD R).toDGA (p1PinFD R).toDGA ha hb)
    (fun n m a b ha hb ↦ by
      have hagree : g₂.toAlgebraHom (iR.toAlgebraHom ((p1ForgetHom R).toAlgebraHom b)) =
          g₁.toAlgebraHom ((1 : (p1PinFD R).toDGA.A) ᵍ⊗ₜ[R] b :
            (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading) := by
        have h := congrArg (fun f ↦ f.toAlgebraHom ((1 : (p1DiagFD R).toDGA.A) ᵍ⊗ₜ[R] b :
          (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) hg
        change g₁.toAlgebraHom
            ((tensorHomPair (p1ForgetHom R) (p1DiagFD R).toDGA.idHom).toAlgebraHom (1 ᵍ⊗ₜ[R] b)) =
          g₂.toAlgebraHom
            ((tensorHomPair (p1DiagFD R).toDGA.idHom (p1ForgetHom R)).toAlgebraHom (1 ᵍ⊗ₜ[R] b)) at h
        rw [DifferentialGradedAlgebra.tensorHomPair_tmul,
          DifferentialGradedAlgebra.tensorHomPair_tmul, map_one, map_one] at h
        exact h.symm
      change g₂.toAlgebraHom (iR.toAlgebraHom ((p1ForgetHom R).toAlgebraHom b)) *
          g₁.toAlgebraHom (iL.toAlgebraHom a) =
        ((n * m).negOnePow : ℤ) •
          (g₁.toAlgebraHom (iL.toAlgebraHom a) *
            g₂.toAlgebraHom (iR.toAlgebraHom ((p1ForgetHom R).toAlgebraHom b)))
      rw [hagree, ← map_mul, ← map_mul, ← map_zsmul]
      congr 1
      exact gtp_comm_one (p1PinFD R).toDGA (p1DiagFD R).toDGA ha hb)

private lemma psDgaHomExt {A B : DifferentialGradedAlgebra.{0, 0} R} {f g : A.Hom B}
    (h : ∀ x, f.toAlgebraHom x = g.toAlgebraHom x) : f = g := by
  cases f; cases g; congr; exact AlgHom.ext h

lemma psLift_comp_incl1 (g₁ : ((p1PinFD R).tensorFD (p1DiagFD R)).toDGA.Hom E)
    (g₂ : ((p1DiagFD R).tensorFD (p1PinFD R)).toDGA.Hom E)
    (hg : g₁.comp (tensorHomPair (p1ForgetHom R) (p1DiagFD R).toDGA.idHom) =
      g₂.comp (tensorHomPair (p1DiagFD R).toDGA.idHom (p1ForgetHom R))) :
    (psLift g₁ g₂ hg).comp (psIncl1 R) = g₁ := by
  apply psDgaHomExt; intro z
  let eOf := GradedTensorProduct.of R (p1PinFD R).toDGA.grading (p1DiagFD R).toDGA.grading
  obtain ⟨t, rfl⟩ := eOf.surjective z
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    change (psLift g₁ g₂ hg).toAlgebraHom ((psIncl1 R).toAlgebraHom (a ᵍ⊗ₜ[R] b)) =
      g₁.toAlgebraHom (a ᵍ⊗ₜ[R] b)
    dsimp only [psLift]
    rw [psLiftPair_incl1_tmul]
    change g₁.toAlgebraHom ((a ᵍ⊗ₜ[R] (1 : (p1DiagFD R).toDGA.A)) :
          (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading) *
        g₂.toAlgebraHom (((1 : (p1DiagFD R).toDGA.A) ᵍ⊗ₜ[R] (p1ForgetHom R).toAlgebraHom b) :
          (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) =
      g₁.toAlgebraHom ((a ᵍ⊗ₜ[R] b) :
        (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)
    have hagree := congrArg (fun f ↦ f.toAlgebraHom ((1 : (p1DiagFD R).toDGA.A) ᵍ⊗ₜ[R] b :
      (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) hg
    have hagree' : g₂.toAlgebraHom (((1 : (p1DiagFD R).toDGA.A) ᵍ⊗ₜ[R]
          (p1ForgetHom R).toAlgebraHom b) :
          (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) =
        g₁.toAlgebraHom (((1 : (p1PinFD R).toDGA.A) ᵍ⊗ₜ[R] b) :
          (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading) := by
      change g₁.toAlgebraHom ((tensorHomPair (p1ForgetHom R) (p1DiagFD R).toDGA.idHom).toAlgebraHom
          (1 ᵍ⊗ₜ[R] b)) =
        g₂.toAlgebraHom ((tensorHomPair (p1DiagFD R).toDGA.idHom (p1ForgetHom R)).toAlgebraHom
          (1 ᵍ⊗ₜ[R] b)) at hagree
      rw [DifferentialGradedAlgebra.tensorHomPair_tmul,
        DifferentialGradedAlgebra.tensorHomPair_tmul, map_one] at hagree
      exact hagree.symm
    rw [hagree', ← map_mul]
    congr 1
    simpa [GradedTensorProduct.tmul] using
      GradedTensorProduct.tmul_coe_mul_coe_tmul (p1PinFD R).toDGA.grading
        (p1DiagFD R).toDGA.grading a ⟨1, SetLike.one_mem_graded _⟩
        ⟨1, SetLike.one_mem_graded _⟩ b

lemma psLift_comp_incl2 (g₁ : ((p1PinFD R).tensorFD (p1DiagFD R)).toDGA.Hom E)
    (g₂ : ((p1DiagFD R).tensorFD (p1PinFD R)).toDGA.Hom E)
    (hg : g₁.comp (tensorHomPair (p1ForgetHom R) (p1DiagFD R).toDGA.idHom) =
      g₂.comp (tensorHomPair (p1DiagFD R).toDGA.idHom (p1ForgetHom R))) :
    (psLift g₁ g₂ hg).comp (psIncl2 R) = g₂ := by
  apply psDgaHomExt; intro z
  let eOf := GradedTensorProduct.of R (p1DiagFD R).toDGA.grading (p1PinFD R).toDGA.grading
  obtain ⟨t, rfl⟩ := eOf.surjective z
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    change (psLift g₁ g₂ hg).toAlgebraHom ((psIncl2 R).toAlgebraHom (a ᵍ⊗ₜ[R] b)) =
      g₂.toAlgebraHom (a ᵍ⊗ₜ[R] b)
    dsimp only [psLift]
    rw [psLiftPair_incl2_tmul]
    change g₁.toAlgebraHom (((p1ForgetHom R).toAlgebraHom a ᵍ⊗ₜ[R] (1 : (p1DiagFD R).toDGA.A)) :
          (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading) *
        g₂.toAlgebraHom (((1 : (p1DiagFD R).toDGA.A) ᵍ⊗ₜ[R] b) :
          (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) =
      g₂.toAlgebraHom ((a ᵍ⊗ₜ[R] b) :
        (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading)
    have hagree := congrArg (fun f ↦ f.toAlgebraHom (a ᵍ⊗ₜ[R] (1 : (p1DiagFD R).toDGA.A) :
      (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading)) hg
    have hagree' : g₁.toAlgebraHom (((p1ForgetHom R).toAlgebraHom a ᵍ⊗ₜ[R]
          (1 : (p1DiagFD R).toDGA.A)) :
          (p1PinFD R).toDGA.grading ᵍ⊗[R] (p1DiagFD R).toDGA.grading) =
        g₂.toAlgebraHom ((a ᵍ⊗ₜ[R] (1 : (p1PinFD R).toDGA.A)) :
          (p1DiagFD R).toDGA.grading ᵍ⊗[R] (p1PinFD R).toDGA.grading) := by
      change g₁.toAlgebraHom ((tensorHomPair (p1ForgetHom R) (p1DiagFD R).toDGA.idHom).toAlgebraHom
          (a ᵍ⊗ₜ[R] 1)) =
        g₂.toAlgebraHom ((tensorHomPair (p1DiagFD R).toDGA.idHom (p1ForgetHom R)).toAlgebraHom
          (a ᵍ⊗ₜ[R] 1)) at hagree
      rw [DifferentialGradedAlgebra.tensorHomPair_tmul,
        DifferentialGradedAlgebra.tensorHomPair_tmul, map_one, map_one] at hagree
      exact hagree
    rw [hagree', ← map_mul]
    congr 1
    simpa [GradedTensorProduct.tmul] using
      GradedTensorProduct.tmul_coe_mul_coe_tmul (p1DiagFD R).toDGA.grading
        (p1PinFD R).toDGA.grading a ⟨1, SetLike.one_mem_graded _⟩
        ⟨1, SetLike.one_mem_graded _⟩ b

end Universal

end IntegralARC.PuncturedSquare
