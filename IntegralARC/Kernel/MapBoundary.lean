module

public import IntegralARC.Kernel.BlockHomotopy

/-! # Linear maps on a DG module with a boundary

For a DG module `Y` and `R`-linear maps `X, ∂X` on it, `HasBd X ∂X p` says that `X` has degree
`p`, `∂X` has degree `p + 1` and `d (X y) = X (d y) + (-1)^m ∂X y` for `y` of degree `m`. These
are the conditions on the right action of an element of degree `p` with boundary acting as `∂X`.
They are stable under sums and under composition, with the signed product rule.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift DifferentialGradedModule MulOpposite

variable {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
  {Y : DifferentialGradedModule.{0, 0, 0} A}

/-- `X` has degree `p` and boundary `Xb`, in the sign convention of right actions. -/
structure HasBd (X Xb : Y.M →ₗ[R] Y.M) (p : ℤ) : Prop where
  mem : ∀ (m : ℤ) (y : Y.M), y ∈ Y.grading m → X y ∈ Y.grading (m + p)
  bmem : ∀ (m : ℤ) (y : Y.M), y ∈ Y.grading m → Xb y ∈ Y.grading (m + p + 1)
  d : ∀ (m : ℤ) (y : Y.M), y ∈ Y.grading m →
    Y.d (X y) = X (Y.d y) + (m.negOnePow : ℤ) • Xb y

namespace HasBd

variable {X Xb Z Zb : Y.M →ₗ[R] Y.M} {p q : ℤ}

theorem congr (h : HasBd X Xb p) {Xb' : Y.M →ₗ[R] Y.M} (e : Xb = Xb') : HasBd X Xb' p :=
  e ▸ h

theorem deg (h : HasBd X Xb p) (e : p = q) : HasBd X Xb q :=
  e ▸ h

theorem zero : HasBd (0 : Y.M →ₗ[R] Y.M) 0 p :=
  ⟨fun _ _ _ ↦ Submodule.zero_mem _, fun _ _ _ ↦ Submodule.zero_mem _,
    fun _ _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, smul_zero, add_zero]⟩

theorem add (hX : HasBd X Xb p) (hZ : HasBd Z Zb p) : HasBd (X + Z) (Xb + Zb) p :=
  ⟨fun m y hy ↦ Submodule.add_mem _ (hX.mem m y hy) (hZ.mem m y hy),
    fun m y hy ↦ Submodule.add_mem _ (hX.bmem m y hy) (hZ.bmem m y hy),
    fun m y hy ↦ by
      simp only [LinearMap.add_apply, map_add, hX.d m y hy, hZ.d m y hy, smul_add]
      abel⟩

theorem neg (hX : HasBd X Xb p) : HasBd (-X) (-Xb) p :=
  ⟨fun m y hy ↦ Submodule.neg_mem _ (hX.mem m y hy),
    fun m y hy ↦ Submodule.neg_mem _ (hX.bmem m y hy),
    fun m y hy ↦ by
      simp only [LinearMap.neg_apply, map_neg, hX.d m y hy, smul_neg, neg_add]⟩

theorem sub (hX : HasBd X Xb p) (hZ : HasBd Z Zb p) : HasBd (X - Z) (Xb - Zb) p := by
  simpa only [sub_eq_add_neg] using hX.add hZ.neg

theorem sum {κ : Type} (s : Finset κ) {f fb : κ → Y.M →ₗ[R] Y.M}
    (h : ∀ i ∈ s, HasBd (f i) (fb i) p) : HasBd (∑ i ∈ s, f i) (∑ i ∈ s, fb i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero : HasBd (0 : Y.M →ₗ[R] Y.M) 0 p)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **The signed product rule.** -/
theorem comp (hX : HasBd X Xb p) (hZ : HasBd Z Zb q) :
    HasBd (Z ∘ₗ X) (Z ∘ₗ Xb + (p.negOnePow : ℤ) • (Zb ∘ₗ X)) (p + q) :=
  ⟨fun m y hy ↦ Y.mem_grading_congr (by ring) (hZ.mem _ _ (hX.mem m y hy)),
    fun m y hy ↦ by
      rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply]
      exact Submodule.add_mem _
        (Y.mem_grading_congr (show m + p + 1 + q = m + (p + q) + 1 by ring)
          (hZ.mem _ _ (hX.bmem m y hy)))
        (Submodule.smul_of_tower_mem _ _ (Y.mem_grading_congr
          (show m + p + q + 1 = m + (p + q) + 1 by ring) (hZ.bmem _ _ (hX.mem m y hy)))),
    fun m y hy ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        hZ.d _ _ (hX.mem m y hy), hX.d m y hy, map_add, map_zsmul, smul_add, smul_smul,
        Int.negOnePow_add, Units.val_mul]
      abel⟩

/-- A map with zero boundary commutes with the differential. -/
theorem d_comm (h : HasBd X 0 p) (y : Y.M) : Y.d (X y) = X (Y.d y) := by
  induction y using DirectSum.Decomposition.inductionOn Y.grading with
  | zero => simp only [map_zero]
  | homogeneous z =>
    rw [h.d _ z.1 z.2, LinearMap.zero_apply, smul_zero, add_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

end HasBd

attribute [local instance] dgModuleP dgTowerP

variable {n : ℕ} [Quiver.{0} (Fin n)] {D : QuiverDGData R (n := n)}
  {Y' : DifferentialGradedModule.{0, 0, 0} D.algebra}

/-- The right action of a homogeneous element has its boundary as boundary. -/
theorem hasBd_actL {w : ℤ} {a : pathAlgebra R (Fin n)} (ha : a ∈ gradeBy R D.degree w) :
    HasBd (actL Y' a) (actL Y' (liftDerivation R D.degree D.boundary a)) w :=
  ⟨fun m y hy ↦ Y'.smul_mem m w y a hy ha,
    fun m y hy ↦ Y'.smul_mem m (w + 1) y _ hy
      (isDGAlgebra_liftDerivation R D.degree D.boundary D.boundary_left D.boundary_right
        D.boundary_degree D.boundary_closed |>.map_mem ha) |> Y'.mem_grading_congr (by ring),
    fun m y hy ↦ Y'.leibniz m w y a hy ha⟩

end IntegralARC.Kernel
