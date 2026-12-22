module

public import IntegralARC.Kernel.NilpotentContraction

/-! # Contracting finite semifree modules from a reduced contraction

Let `A` be a nonpositive DG algebra and `T` a right DG `A`-module that is graded-free on finitely
many generators `x` at idempotents `f_x` (`Semifree.Basis`). Let `h` be a right `A`-linear map of
degree `-1` such that the error `E = 1 - d h - h d` has, on each generator, coordinates at the
generators of the same degree that are boundaries of degree `-1` elements. This is a contraction
of the reduction of `T` to `H⁰A`, lifted to `T`. Then `T` is acyclic (`acyclic_of_reduced`).

Correct `h` by primitives of these coordinates. The new error raises the generator degree, so it
is nilpotent, and `acyclic_of_nilpotent_contrError` applies.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.Semifree

open MulOpposite

variable {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}

/-- `A` vanishes in positive degrees. -/
def Nonpos (A : DifferentialGradedAlgebra.{0, 0} R) : Prop := ∀ n : ℤ, 0 < n → A.grading n = ⊥

theorem Nonpos.eq_zero (hA : Nonpos A) {a : A.A} {i : ℤ} (ha : a ∈ A.grading i) (hi : 0 < i) :
    a = 0 := by
  rw [hA i hi] at ha; exact (Submodule.mem_bot R).mp ha

theorem Nonpos.d_eq_zero (hA : Nonpos A) {a : A.A} (ha : a ∈ A.grading 0) : A.d a = 0 :=
  hA.eq_zero (A.d_mem 0 a ha) (by norm_num)

/-- A finite basis of a right DG module, graded-free on generators `gen i` of degree `deg i` at
degree-zero idempotents `f i`, with coordinates `coord i : T → f i A`. -/
structure Basis (T : DifferentialGradedModule.{0, 0, 0} A) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  deg : ι → ℤ
  f : ι → A.A
  f_mem : ∀ i, f i ∈ A.grading 0
  gen : ι → T.M
  gen_mem : ∀ i, gen i ∈ T.grading (deg i)
  gen_f : ∀ i, op (f i) • gen i = gen i
  coord : ι → T.M →ₗ[R] A.A
  coord_smul : ∀ i x a, coord i (op a • x) = coord i x * a
  coord_gen : ∀ i j, coord i (gen j) = if i = j then f i else 0
  f_coord : ∀ i x, f i * coord i x = coord i x
  expand : ∀ x, ∑ i, op (coord i x) • gen i = x
  coord_mem : ∀ i n x, x ∈ T.grading n → coord i x ∈ A.grading (n - deg i)

attribute [instance] Basis.fin Basis.dec

variable {T : DifferentialGradedModule.{0, 0, 0} A}

namespace Basis

variable (bT : Basis T)

theorem coord_smul_gen (i j : bT.ι) (c : A.A) :
    bT.coord i (op c • bT.gen j) = if i = j then bT.f i * c else 0 := by
  rw [bT.coord_smul, bT.coord_gen]; split_ifs <;> simp

theorem coord_eq_zero (hA : Nonpos A) {i : bT.ι} {n : ℤ} {x : T.M} (hx : x ∈ T.grading n)
    (hi : bT.deg i < n) : bT.coord i x = 0 :=
  hA.eq_zero (bT.coord_mem i n x hx) (by omega)

theorem eq_zero_of_coord {x : T.M} (hx : ∀ i, bT.coord i x = 0) : x = 0 := by
  rw [← bT.expand x]; simp [hx]

end Basis

/-! ### Right-linear maps and the error -/

/-- `x ↦ op c • g` as an `R`-linear map in `c`. -/
def actOn (g : T.M) : A.A →ₗ[R] T.M where
  toFun c := op c • g
  map_add' a b := by rw [op_add, add_smul]
  map_smul' r a := by rw [op_smul, smul_assoc, RingHom.id_apply]

@[simp] theorem actOn_apply (g : T.M) (c : A.A) : actOn g c = op c • g := rfl

/-- `h` is right `A`-linear. -/
def RLin (h : T.M →ₗ[R] T.M) : Prop := ∀ (x : T.M) (a : A.A), h (op a • x) = op a • h x

/-- `h` has degree `-1`. -/
def Deg1 (h : T.M →ₗ[R] T.M) : Prop :=
  ∀ (m : ℤ) (x : T.M), x ∈ T.grading (m + 1) → h x ∈ T.grading m

theorem contrError_apply (h : T.M →ₗ[R] T.M) (x : T.M) :
    contrError T.d h x = x - (T.d (h x) + h (T.d x)) := rfl

theorem contrError_mem {h : T.M →ₗ[R] T.M} (hh : Deg1 h) {n : ℤ} {x : T.M}
    (hx : x ∈ T.grading n) : contrError T.d h x ∈ T.grading n := by
  rw [contrError_apply]
  refine Submodule.sub_mem _ hx (Submodule.add_mem _ ?_ ?_)
  · have := T.d_mem (n - 1) _ (hh (n - 1) x (by rwa [sub_add_cancel]))
    rwa [sub_add_cancel] at this
  · exact hh n _ (T.d_mem n x hx)

/-- The error of a right-linear degree `-1` map is right-linear on homogeneous elements. -/
theorem contrError_smul {h : T.M →ₗ[R] T.M} (hl : RLin h) (hh : Deg1 h) {n : ℤ} {g : T.M}
    (hg : g ∈ T.grading n) (a : A.A) :
    contrError T.d h (op a • g) = op a • contrError T.d h g := by
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a b ha hb => rw [op_add, add_smul, map_add, ha, hb, add_smul]
  | @homogeneous k a =>
    have hhg : h g ∈ T.grading (n - 1) := hh (n - 1) g (by rwa [sub_add_cancel])
    rw [contrError_apply, contrError_apply, hl, T.leibniz _ _ _ _ hhg a.2,
      T.leibniz _ _ _ _ hg a.2, map_add, hl, map_zsmul, hl]
    have hs : ((n - 1).negOnePow : ℤ) = -(n.negOnePow : ℤ) := by
      rw [Int.negOnePow_sub, Int.negOnePow_one]; simp
    rw [hs, neg_smul, smul_sub, smul_add]
    abel

/-! ### Nilpotent errors -/

section Nilpotent

variable (bT : Basis T)

/-- All coordinates below `k` vanish. -/
def Above (k : ℤ) (x : T.M) : Prop := ∀ z, bT.deg z < k → bT.coord z x = 0

theorem above_step (E : Module.End R T.M)
    (hEs : ∀ i (a : A.A), E (op a • bT.gen i) = op a • E (bT.gen i))
    (hEg : ∀ w z, bT.deg z ≤ bT.deg w → bT.coord z (E (bT.gen w)) = 0) {k : ℤ} {x : T.M}
    (hx : Above bT k x) : Above bT (k + 1) (E x) := by
  intro z hz
  rw [← bT.expand x, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [hEs, bT.coord_smul]
  by_cases hi : bT.deg i < k
  · rw [hx i hi, mul_zero]
  · rw [hEg i z (by omega), zero_mul]

/-- An error raising the generator degree is nilpotent. -/
theorem exists_pow_eq_zero (E : Module.End R T.M)
    (hEs : ∀ i (a : A.A), E (op a • bT.gen i) = op a • E (bT.gen i))
    (hEg : ∀ w z, bT.deg z ≤ bT.deg w → bT.coord z (E (bT.gen w)) = 0) :
    ∃ K : ℕ, E ^ K = 0 := by
  set L : ℤ := ∑ i, |bT.deg i|
  have hL : ∀ i, |bT.deg i| ≤ L := fun i ↦
    Finset.single_le_sum (f := fun i ↦ |bT.deg i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hit : ∀ (n : ℕ) (x : T.M), Above bT (-L + n) ((E ^ n) x) := by
    intro n
    induction n with
    | zero =>
      intro x z hz
      have := hL z; rw [abs_le] at this; push_cast at hz; omega
    | succ n ih =>
      intro x
      rw [pow_succ', mul_apply_eq_comp]
      have := above_step bT E hEs hEg (ih x)
      push_cast; rwa [← add_assoc]
  refine ⟨(2 * L + 1).toNat, ?_⟩
  ext x
  rw [LinearMap.zero_apply]
  apply bT.eq_zero_of_coord
  intro z
  apply hit _ x z
  have := hL z; rw [abs_le] at this
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (hL z)
  rw [Int.toNat_of_nonneg (by omega)]; omega

end Nilpotent

/-! ### Correcting by primitives -/

section Correct

variable (bT : Basis T)

/-- The correction `gen y ↦ Σ_z (-1)^{|y|} gen z · β z y`. -/
def corr (β : bT.ι → bT.ι → A.A) : T.M →ₗ[R] T.M :=
  ∑ y, ∑ z, ((bT.deg y).negOnePow : ℤ) • (actOn (bT.gen z) ∘ₗ LinearMap.mulLeft R (β z y) ∘ₗ
    bT.coord y)

theorem corr_apply (β : bT.ι → bT.ι → A.A) (x : T.M) :
    corr bT β x = ∑ y, ∑ z, ((bT.deg y).negOnePow : ℤ) • (op (β z y * bT.coord y x) • bT.gen z) := by
  simp only [corr, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, actOn_apply, LinearMap.mulLeft_apply]

theorem corr_rlin (β : bT.ι → bT.ι → A.A) : RLin (corr bT β) := by
  intro x a
  simp only [corr_apply, bT.coord_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← mul_assoc, op_mul, mul_smul, smul_comm]

theorem corr_deg1 (β : bT.ι → bT.ι → A.A) (hβ : ∀ z y, β z y ∈ A.grading (-1))
    (hβ0 : ∀ z y, bT.deg z ≠ bT.deg y → β z y = 0) : Deg1 (corr bT β) := by
  intro m x hx
  rw [corr_apply]
  refine Submodule.sum_mem _ fun y _ ↦ Submodule.sum_mem _ fun z _ ↦ ?_
  by_cases hzy : bT.deg z = bT.deg y
  · refine Submodule.smul_of_tower_mem _ _ ?_
    have := T.smul_mem _ _ _ _ (bT.gen_mem z)
      (SetLike.mul_mem_graded (hβ z y) (bT.coord_mem y _ x hx))
    convert this using 2; omega
  · rw [hβ0 z y hzy, zero_mul, op_zero, zero_smul, smul_zero]; exact Submodule.zero_mem _

theorem coord_corr (β : bT.ι → bT.ι → A.A) (i : bT.ι) (x : T.M) :
    bT.coord i (corr bT β x) = ∑ y, ((bT.deg y).negOnePow : ℤ) • (bT.f i * (β i y * bT.coord y x)) := by
  rw [corr_apply, map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [map_sum, map_zsmul, bT.coord_smul_gen, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem corr_gen (β : bT.ι → bT.ι → A.A) (w : bT.ι) :
    corr bT β (bT.gen w) = ∑ z, ((bT.deg w).negOnePow : ℤ) • (op (β z w * bT.f w) • bT.gen z) := by
  rw [corr_apply]
  simp only [bT.coord_gen, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [apply_ite (fun c : A.A ↦ op c • bT.gen z), op_zero, zero_smul, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Correct

/-- **Lifting a reduced contraction.** If the same-degree coordinates of the error of `h` on the
generators are boundaries of degree `-1` elements, then `T` is acyclic. -/
theorem acyclic_of_reduced (hA : Nonpos A) (bT : Basis T) (h : T.M →ₗ[R] T.M) (hl : RLin h)
    (hh : Deg1 h)
    (hred : ∀ w z, bT.deg z = bT.deg w →
      ∃ b ∈ A.grading (-1), A.d b = bT.coord z (contrError T.d h (bT.gen w))) :
    T.toCochainComplex.Acyclic := by
  classical
  set E := contrError T.d h
  let β : bT.ι → bT.ι → A.A := fun z w ↦
    if hzw : bT.deg z = bT.deg w then Classical.choose (hred w z hzw) else 0
  have hβ : ∀ z w, β z w ∈ A.grading (-1) := by
    intro z w; simp only [β]; split_ifs with hzw
    · exact (Classical.choose_spec (hred w z hzw)).1
    · exact Submodule.zero_mem _
  have hβ0 : ∀ z w, bT.deg z ≠ bT.deg w → β z w = 0 := by
    intro z w hzw; simp [β, hzw]
  have hβd : ∀ z w, bT.deg z = bT.deg w → A.d (β z w) = bT.coord z (E (bT.gen w)) := by
    intro z w hzw; simp only [β, hzw, dite_true]; exact (Classical.choose_spec (hred w z hzw)).2
  set u := corr bT β
  have hul : RLin u := corr_rlin bT β
  have huh : Deg1 u := corr_deg1 bT β hβ hβ0
  have hl' : RLin (h + u) := fun x a ↦ by simp [hl x a, hul x a]
  have hh' : Deg1 (h + u) := fun m x hx ↦ Submodule.add_mem _ (hh m x hx) (huh m x hx)
  set E' := contrError T.d (h + u)
  have hE' : ∀ x, E' x = E x - (T.d (u x) + u (T.d x)) := by
    intro x; simp only [E', E, contrError_apply, LinearMap.add_apply, map_add]; abel
  have hEs : ∀ i (a : A.A), E' (op a • bT.gen i) = op a • E' (bT.gen i) :=
    fun i a ↦ contrError_smul hl' hh' (bT.gen_mem i) a
  -- the error of `h` on a generator is fixed by its idempotent
  have hEf : ∀ z w, bT.coord z (E (bT.gen w)) * bT.f w = bT.coord z (E (bT.gen w)) := by
    intro z w
    rw [← bT.coord_smul, ← contrError_smul hl hh (bT.gen_mem w), bT.gen_f]
  have hsq : ∀ n : ℤ, ((n.negOnePow : ℤ) * (n.negOnePow : ℤ)) = 1 := by
    intro n; rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hEg : ∀ w z, bT.deg z ≤ bT.deg w → bT.coord z (E' (bT.gen w)) = 0 := by
    intro w z hzw
    rcases lt_or_eq_of_le hzw with hlt | heq
    · exact bT.coord_eq_zero hA (contrError_mem hh' (bT.gen_mem w)) hlt
    -- the correction on `d gen w` has no coordinate at `z`
    have h1 : bT.coord z (u (T.d (bT.gen w))) = 0 := by
      rw [coord_corr]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hzy : bT.deg z = bT.deg y
      · rw [bT.coord_eq_zero hA (T.d_mem _ _ (bT.gen_mem w)) (by omega)]; simp
      · rw [hβ0 z y hzy]; simp
    -- the differential of the correction on `gen w` has coordinate the error
    have h2 : bT.coord z (T.d (u (bT.gen w))) = bT.coord z (E (bT.gen w)) := by
      have hterm : ∀ y, bT.coord z (T.d (op (β y w * bT.f w) • bT.gen y)) =
          if z = y then ((bT.deg y).negOnePow : ℤ) • bT.coord y (E (bT.gen w)) else 0 := by
        intro y
        by_cases hyw : bT.deg y = bT.deg w
        · have ha : β y w * bT.f w ∈ A.grading (-1) := by
            simpa using SetLike.mul_mem_graded (hβ y w) (bT.f_mem w)
          have hda : A.d (β y w * bT.f w) = bT.coord y (E (bT.gen w)) := by
            rw [A.leibniz _ _ _ _ (hβ y w) (bT.f_mem w), hA.d_eq_zero (bT.f_mem w), mul_zero,
              smul_zero, add_zero, hβd y w hyw, hEf]
          rw [T.leibniz _ _ _ _ (bT.gen_mem y) ha, map_add, map_zsmul, bT.coord_smul,
            bT.coord_eq_zero hA (T.d_mem _ _ (bT.gen_mem y)) (by omega), zero_mul, zero_add, hda,
            bT.coord_smul_gen]
          split_ifs with hzy
          · subst hzy; rw [bT.f_coord]
          · simp
        · have hzy : z ≠ y := fun h ↦ hyw (h ▸ heq)
          rw [hβ0 y w hyw, zero_mul, op_zero, zero_smul, map_zero, map_zero]; simp [hzy]
      rw [corr_gen, map_sum, map_sum]
      simp only [map_zsmul, hterm, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
      rw [smul_smul, heq, hsq, one_smul]
    rw [hE', map_sub, map_add, h1, h2, add_zero, sub_self]
  obtain ⟨K, hK⟩ := exists_pow_eq_zero bT E' hEs hEg
  exact acyclic_of_nilpotent_contrError T (h + u) hh' hK

end IntegralARC.Kernel.Semifree
