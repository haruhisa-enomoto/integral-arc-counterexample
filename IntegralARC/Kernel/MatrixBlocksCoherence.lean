module

public import IntegralARC.Kernel.MatrixBlocksExtend
public import IntegralARC.Kernel.MapBoundary

/-! # Block actions from a homotopy inverse

Let the matrices `σₖ` act on a DG module `Y` with a homotopy inverse `y′` and homotopies `h, κ`:

    ∂y′ = 0,     ∂h = σ y′ − 1,     ∂κ = y′ σ − 1

(in the order of right actions). Put `ω = h σ − σ κ`, a map of degree `−1` with `∂ω = 0`. Then
`h′ = h − ω y′` and `t = −ω κ` satisfy all the conditions of matrix block actions
(`isMatAction_ofHomotopy`), so `Y` is the restriction of a module over the algebra with the matrix
inverse blocks.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift DifferentialGradedModule MulOpposite

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)]

local notation "P" => pathAlgebra R (Fin n)
local notation "e" => vertexIdempotent R

attribute [local instance] dgModuleP dgTowerP

variable {ι : Type} {A B : ι → Type}
  [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  (xs : ∀ k, A k → Fin n) (ys : ∀ k, B k → Fin n)
  {D : QuiverDGData R (n := n)} (σ : ∀ k, B k → A k → pathAlgebra R (Fin n))
  (Y : DifferentialGradedModule.{0, 0, 0} D.algebra)


/-- The action of an entry of `σ`. -/
abbrev sAct (k : ι) (b : B k) (a : A k) : (Y.M →ₗ[R] Y.M) := actL Y (σ k b a)

/-- The action of a vertex. -/
abbrev eAct (v : Fin n) : (Y.M →ₗ[R] Y.M) := actL Y (e v)

/-- A homotopy inverse of the action of each matrix `σₖ`, with the two homotopies. -/
structure IsMatHomotopy (yp : ∀ k, A k → B k → (Y.M →ₗ[R] Y.M)) (h : ∀ k, A k → A k → (Y.M →ₗ[R] Y.M))
    (κ : ∀ k, B k → B k → (Y.M →ₗ[R] Y.M)) : Prop where
  yp_bd : ∀ k a b, HasBd (yp k a b) 0 0
  h_bd : ∀ k a a', HasBd (h k a a')
    ((∑ b, sAct σ Y k b a' ∘ₗ yp k a b) - if a = a' then eAct Y (xs k a) else 0) (-1)
  κ_bd : ∀ k b b', HasBd (κ k b b')
    ((∑ a, yp k a b' ∘ₗ sAct σ Y k b a) - if b = b' then eAct Y (ys k b) else 0) (-1)
  yp_tgt : ∀ k a b, yp k a b ∘ₗ eAct Y (xs k a) = yp k a b
  yp_src : ∀ k a b, eAct Y (ys k b) ∘ₗ yp k a b = yp k a b
  h_tgt : ∀ k a a', h k a a' ∘ₗ eAct Y (xs k a) = h k a a'
  h_src : ∀ k a a', eAct Y (xs k a') ∘ₗ h k a a' = h k a a'
  κ_tgt : ∀ k b b', κ k b b' ∘ₗ eAct Y (ys k b) = κ k b b'
  κ_src : ∀ k b b', eAct Y (ys k b') ∘ₗ κ k b b' = κ k b b'

variable {xs ys σ Y}

variable (σ) in
/-- `ω = h σ − σ κ`. -/
def omegaMap (h : ∀ k, A k → A k → (Y.M →ₗ[R] Y.M))
    (κ : ∀ k, B k → B k → (Y.M →ₗ[R] Y.M)) (k : ι) (b : B k) (a : A k) : (Y.M →ₗ[R] Y.M) :=
  (∑ a', h k a' a ∘ₗ sAct σ Y k b a') - ∑ b', sAct σ Y k b' a ∘ₗ κ k b b'

variable (σ) in
/-- The block actions: `y′`, the corrected `h′ = h − ω y′`, `κ` and `t = −ω κ`. -/
def homotopyAct (yp : ∀ k, A k → B k → (Y.M →ₗ[R] Y.M)) (h : ∀ k, A k → A k → (Y.M →ₗ[R] Y.M))
    (κ : ∀ k, B k → B k → (Y.M →ₗ[R] Y.M)) (k : ι) : MatLetter (A k) (B k) → (Y.M →ₗ[R] Y.M)
  | .inv a b => yp k a b
  | .left a a' => h k a a' - ∑ b, omegaMap σ h κ k b a' ∘ₗ yp k a b
  | .right b b' => κ k b b'
  | .top b a => -∑ b', omegaMap σ h κ k b' a ∘ₗ κ k b b'

variable {yp : ∀ k, A k → B k → (Y.M →ₗ[R] Y.M)} {h : ∀ k, A k → A k → (Y.M →ₗ[R] Y.M)} {κ : ∀ k, B k → B k → (Y.M →ₗ[R] Y.M)}

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem hasBd_sAct (hdeg : ∀ k b a, σ k b a ∈ gradeBy R D.degree 0)
    (hclosed : ∀ k b a, liftDerivation R D.degree D.boundary (σ k b a) = 0) (k : ι) (b : B k) (a : A k) : HasBd (sAct σ Y k b a) 0 0 :=
  (hasBd_actL (hdeg k b a)).congr (by
    ext y
    rw [actL_apply, hclosed, op_zero, zero_smul, LinearMap.zero_apply])

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem actL_comp_actL (a c : P) : actL Y c ∘ₗ actL Y a = actL Y (a * c) := by
  ext y
  simp only [LinearMap.comp_apply, actL_apply, op_mul, mul_smul]

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem eAct_comp_sAct (hr : ∀ k b a, σ k b a * vertexIdempotent R (xs k a) = σ k b a) (k : ι) (b : B k) (a : A k) :
    eAct Y (xs k a) ∘ₗ sAct σ Y k b a = sAct σ Y k b a := by
  rw [actL_comp_actL, hr]

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem sAct_comp_eAct (hl : ∀ k b a, vertexIdempotent R (ys k b) * σ k b a = σ k b a) (k : ι) (b : B k) (a : A k) :
    sAct σ Y k b a ∘ₗ eAct Y (ys k b) = sAct σ Y k b a := by
  rw [actL_comp_actL, hl]

theorem comp_ite_eq {X : (Y.M →ₗ[R] Y.M)} {p : Prop} [Decidable p] (v : (Y.M →ₗ[R] Y.M)) :
    X ∘ₗ (if p then v else 0) = if p then X ∘ₗ v else 0 := by
  split_ifs <;> simp

theorem ite_comp_eq {X : (Y.M →ₗ[R] Y.M)} {p : Prop} [Decidable p] (v : (Y.M →ₗ[R] Y.M)) :
    (if p then v else 0) ∘ₗ X = if p then v ∘ₗ X else 0 := by
  split_ifs <;> simp

/-- **`ω` is a cycle.** -/
theorem hasBd_omegaMap (hl : ∀ k b a, vertexIdempotent R (ys k b) * σ k b a = σ k b a)
    (hr : ∀ k b a, σ k b a * vertexIdempotent R (xs k a) = σ k b a)
    (hdeg : ∀ k b a, σ k b a ∈ gradeBy R D.degree 0)
    (hclosed : ∀ k b a, liftDerivation R D.degree D.boundary (σ k b a) = 0)
    (hH : IsMatHomotopy xs ys σ Y yp h κ) (k : ι) (b : B k) (a : A k) :
    HasBd (omegaMap σ h κ k b a) 0 (-1) := by
  have hS := hasBd_sAct (Y := Y) hdeg hclosed
  have h1 : ∀ a', HasBd (h k a' a ∘ₗ sAct σ Y k b a')
      (((∑ b'', sAct σ Y k b'' a ∘ₗ yp k a' b'') - if a' = a then eAct Y (xs k a') else 0) ∘ₗ
        sAct σ Y k b a') (-1) := fun a' ↦
    (((hS k b a').comp (hH.h_bd k a' a)).deg (by norm_num)).congr (by simp)
  have h2 : ∀ b', HasBd (sAct σ Y k b' a ∘ₗ κ k b b')
      (sAct σ Y k b' a ∘ₗ
        ((∑ a'', yp k a'' b' ∘ₗ sAct σ Y k b a'') - if b = b' then eAct Y (ys k b) else 0)) (-1) :=
    fun b' ↦ (((hH.κ_bd k b b').comp (hS k b' a)).deg (by norm_num)).congr (by simp)
  refine ((HasBd.sum _ fun a' _ ↦ h1 a').sub (HasBd.sum _ fun b' _ ↦ h2 b')).congr ?_
  have e1 := eAct_comp_sAct (Y := Y) hr k b a
  have e2 := sAct_comp_eAct (Y := Y) hl k b a
  simp only [← Module.End.mul_eq_comp] at e1 e2 ⊢
  simp only [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul,
    mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, e1, e2, mul_assoc]
  rw [Finset.sum_comm]
  abel

theorem omegaMap_comp_eAct (hl : ∀ k b a, vertexIdempotent R (ys k b) * σ k b a = σ k b a)
    (hH : IsMatHomotopy xs ys σ Y yp h κ) (k : ι) (b : B k) (a : A k) :
    omegaMap σ h κ k b a ∘ₗ eAct Y (ys k b) = omegaMap σ h κ k b a := by
  have e2 := fun a' ↦ sAct_comp_eAct (Y := Y) hl k b a'
  have e3 := fun b' ↦ hH.κ_tgt k b b'
  simp only [omegaMap, ← Module.End.mul_eq_comp] at e2 e3 ⊢
  simp only [sub_mul, Finset.sum_mul, mul_assoc, e2, e3]

theorem eAct_comp_omegaMap (hr : ∀ k b a, σ k b a * vertexIdempotent R (xs k a) = σ k b a)
    (hH : IsMatHomotopy xs ys σ Y yp h κ) (k : ι) (b : B k) (a : A k) :
    eAct Y (xs k a) ∘ₗ omegaMap σ h κ k b a = omegaMap σ h κ k b a := by
  have e1 := fun b' ↦ eAct_comp_sAct (Y := Y) hr k b' a
  have e3 := fun a' ↦ hH.h_src k a' a
  simp only [omegaMap, ← Module.End.mul_eq_comp] at e1 e3 ⊢
  simp only [mul_sub, Finset.mul_sum, ← mul_assoc, e1, e3]

/-- **The corrected `h′` has the boundary of `h`.** -/
theorem hasBd_left (hl : ∀ k b a, vertexIdempotent R (ys k b) * σ k b a = σ k b a)
    (hr : ∀ k b a, σ k b a * vertexIdempotent R (xs k a) = σ k b a)
    (hdeg : ∀ k b a, σ k b a ∈ gradeBy R D.degree 0)
    (hclosed : ∀ k b a, liftDerivation R D.degree D.boundary (σ k b a) = 0)
    (hH : IsMatHomotopy xs ys σ Y yp h κ) (k : ι) (a a' : A k) :
    HasBd (homotopyAct σ yp h κ k (.left a a'))
      ((∑ b, sAct σ Y k b a' ∘ₗ yp k a b) - if a = a' then eAct Y (xs k a) else 0) (-1) := by
  have hc : ∀ b, HasBd (omegaMap σ h κ k b a' ∘ₗ yp k a b) 0 (-1) := fun b ↦
    (((hH.yp_bd k a b).comp (hasBd_omegaMap hl hr hdeg hclosed hH k b a')).deg
      (by norm_num)).congr (by simp)
  exact ((hH.h_bd k a a').sub (HasBd.sum _ fun b _ ↦ hc b)).congr (by simp)

/-- **The top entry `t = −ω κ` has boundary `h′ σ − σ κ`.** -/
theorem hasBd_top (hl : ∀ k b a, vertexIdempotent R (ys k b) * σ k b a = σ k b a)
    (hr : ∀ k b a, σ k b a * vertexIdempotent R (xs k a) = σ k b a)
    (hdeg : ∀ k b a, σ k b a ∈ gradeBy R D.degree 0)
    (hclosed : ∀ k b a, liftDerivation R D.degree D.boundary (σ k b a) = 0)
    (hH : IsMatHomotopy xs ys σ Y yp h κ) (k : ι) (b : B k) (a : A k) :
    HasBd (homotopyAct σ yp h κ k (.top b a))
      ((∑ a', homotopyAct σ yp h κ k (.left a' a) ∘ₗ sAct σ Y k b a') -
        ∑ b', sAct σ Y k b' a ∘ₗ κ k b b') (-2) := by
  have hc : ∀ b', HasBd (omegaMap σ h κ k b' a ∘ₗ κ k b b')
      (omegaMap σ h κ k b' a ∘ₗ
        ((∑ a'', yp k a'' b' ∘ₗ sAct σ Y k b a'') - if b = b' then eAct Y (ys k b) else 0))
      (-2) := fun b' ↦
    (((hH.κ_bd k b b').comp (hasBd_omegaMap hl hr hdeg hclosed hH k b' a)).deg
      (by norm_num)).congr (by simp)
  refine (HasBd.sum _ fun b' _ ↦ hc b').neg.congr ?_
  have hΩ := omegaMap_comp_eAct hl hH k b a
  have hdef : omegaMap σ h κ k b a =
      (∑ a', h k a' a ∘ₗ sAct σ Y k b a') - ∑ b', sAct σ Y k b' a ∘ₗ κ k b b' := rfl
  simp only [homotopyAct, ← Module.End.mul_eq_comp] at hΩ hdef ⊢
  simp only [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, mul_ite, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hΩ, mul_assoc,
    neg_sub]
  rw [hdef, Finset.sum_comm]
  abel

/-- **A homotopy inverse with its two homotopies gives matrix block actions.** -/
theorem isMatAction_ofHomotopy (hl : ∀ k b a, vertexIdempotent R (ys k b) * σ k b a = σ k b a)
    (hr : ∀ k b a, σ k b a * vertexIdempotent R (xs k a) = σ k b a)
    (hdeg : ∀ k b a, σ k b a ∈ gradeBy R D.degree 0)
    (hclosed : ∀ k b a, liftDerivation R D.degree D.boundary (σ k b a) = 0)
    (hH : IsMatHomotopy xs ys σ Y yp h κ) :
    IsMatAction xs ys D σ (homotopyAct σ yp h κ) := by
  have hL := hasBd_left hl hr hdeg hclosed hH
  have hT := hasBd_top hl hr hdeg hclosed hH
  refine ⟨fun k l y ↦ ?_, fun k l y ↦ ?_, fun k l m y hy ↦ ?_, fun k a b y ↦ ?_,
    fun k a a' m y hy ↦ ?_, fun k b b' m y hy ↦ ?_, fun k b a m y hy ↦ ?_⟩
  · change (homotopyAct σ yp h κ k l ∘ₗ eAct Y (matTgt xs ys k l)) y = _
    congr 1
    cases l with
    | inv a b => exact hH.yp_tgt k a b
    | left a a' =>
      have e1 := hH.h_tgt k a a'
      have e2 := fun b ↦ hH.yp_tgt k a b
      simp only [homotopyAct, matTgt, ← Module.End.mul_eq_comp] at e1 e2 ⊢
      simp only [sub_mul, Finset.sum_mul, mul_assoc, e1, e2]
    | right b b' => exact hH.κ_tgt k b b'
    | top b a =>
      have e2 := fun b' ↦ hH.κ_tgt k b b'
      simp only [homotopyAct, matTgt, ← Module.End.mul_eq_comp] at e2 ⊢
      simp only [neg_mul, Finset.sum_mul, mul_assoc, e2]
  · change (eAct Y (matSrc xs ys k l) ∘ₗ homotopyAct σ yp h κ k l) y = _
    congr 1
    cases l with
    | inv a b => exact hH.yp_src k a b
    | left a a' =>
      have e1 := hH.h_src k a a'
      have e2 := fun b ↦ eAct_comp_omegaMap hr hH k b a'
      simp only [homotopyAct, matSrc, ← Module.End.mul_eq_comp] at e1 e2 ⊢
      simp only [mul_sub, Finset.mul_sum, ← mul_assoc, e1, e2]
    | right b b' => exact hH.κ_src k b b'
    | top b a =>
      have e2 := fun b' ↦ eAct_comp_omegaMap hr hH k b' a
      simp only [homotopyAct, matSrc, ← Module.End.mul_eq_comp] at e2 ⊢
      simp only [mul_neg, Finset.mul_sum, ← mul_assoc, e2]
  · cases l with
    | inv a b => simpa [matDegree, homotopyAct] using (hH.yp_bd k a b).mem m y hy
    | left a a' => exact (hL k a a').mem m y hy
    | right b b' => exact (hH.κ_bd k b b').mem m y hy
    | top b a => exact (hT k b a).mem m y hy
  · exact (hH.yp_bd k a b).d_comm y
  · rw [(hL k a a').d m y hy]
    congr 2
    simp only [homotopyAct, LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.comp_apply, actL_apply]
    split_ifs <;> rfl
  · change Y.d (κ k b b' y) = κ k b b' (Y.d y) + _
    rw [(hH.κ_bd k b b').d m y hy]
    congr 2
    simp only [homotopyAct, LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.comp_apply, actL_apply]
    split_ifs <;> rfl
  · rw [(hT k b a).d m y hy]
    congr 2
    simp only [LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.comp_apply, actL_apply]
    rfl

/-- **A module on which the matrices `σₖ` act invertibly up to homotopy is the restriction of a
module over the algebra with the matrix inverse blocks.** -/
theorem exists_restrict_iso_of_homotopy (hl : ∀ k b a, vertexIdempotent R (ys k b) * σ k b a = σ k b a)
    (hr : ∀ k b a, σ k b a * vertexIdempotent R (xs k a) = σ k b a)
    (hdeg : ∀ k b a, σ k b a ∈ gradeBy R D.degree 0)
    (hclosed : ∀ k b a, liftDerivation R D.degree D.boundary (σ k b a) = 0)
    (hH : IsMatHomotopy xs ys σ Y yp h κ) :
    ∃ Z : DifferentialGradedModule.{0, 0, 0} (matAlgebra xs ys D σ hl hr hdeg hclosed),
      Nonempty (restrictScalars (matHom xs ys D σ hl hr hdeg hclosed) Z ≅ Y) :=
  ⟨_, ⟨matExtendIso D σ hl hr hdeg hclosed (isMatAction_ofHomotopy hl hr hdeg hclosed hH)⟩⟩

end IntegralARC.Kernel
