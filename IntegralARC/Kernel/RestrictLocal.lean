module

public import IntegralARC.Kernel.LocalRestrict

/-! # Restrictions from the matrix inverse blocks are local

Let `X` be a module over the algebra with the matrix inverse blocks. The letters `inv`, `left`,
`right` and `top` give explicit primitives for the generator values of every closed map from a
test cone to a shift of `X` (`exists_block_primitives`), so its restriction has no maps from the
test cones up to homotopy (`restrict_testCone_null`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule MulOpposite TauCeti TauCeti.PathAlgebra
  IntegralARC.Lift

section Core

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)] {ι : Type} {A B : ι → Type}
  [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  (xs : ∀ k, A k → Fin n) (ys : ∀ k, B k → Fin n)
  (D : QuiverDGData R (n := n)) (σ : ∀ k, B k → A k → pathAlgebra R (Fin n))
  (hl : ∀ k b a, vertexIdempotent R (ys k b) * σ k b a = σ k b a)
  (hr : ∀ k b a, σ k b a * vertexIdempotent R (xs k a) = σ k b a)
  (hdeg : ∀ k b a, σ k b a ∈ gradeBy R D.degree 0)
  (hclosed : ∀ k b a, liftDerivation R D.degree D.boundary (σ k b a) = 0)
  (X : DifferentialGradedModule.{0, 0, 0} (matAlgebra xs ys D σ hl hr hdeg hclosed))

/-- The right action of the algebra with the matrix inverse blocks, for instance search. -/
@[reducible] def matRModule :
    Module (MulOpposite (matAlgebra xs ys D σ hl hr hdeg hclosed).A) X.M := X.rmodule

attribute [local instance] matRModule

/-- A block entry, in the algebra with the matrix inverse blocks. -/
abbrev sGen (k : ι) (l : MatLetter (A k) (B k)) : (matAlgebra xs ys D σ hl hr hdeg hclosed).A :=
  matGen (R := R) xs ys k l

/-- An entry of the inverted matrix, in the algebra with the matrix inverse blocks. -/
abbrev sEnt (k : ι) (b : B k) (a : A k) : (matAlgebra xs ys D σ hl hr hdeg hclosed).A :=
  matEntry xs ys σ k b a

/-- The boundary of a block entry, in the algebra with the matrix inverse blocks. -/
abbrev sBd (k : ι) (l : MatLetter (A k) (B k)) : (matAlgebra xs ys D σ hl hr hdeg hclosed).A :=
  matBoundary xs ys σ k l

/-- A vertex idempotent, in the algebra with the matrix inverse blocks. -/
abbrev sE (v : Fin n) : (matAlgebra xs ys D σ hl hr hdeg hclosed).A :=
  @vertexIdempotent R (Fin n) _ (matQuiver xs ys) v

theorem d_gen_smul (k : ι) (l : MatLetter (A k) (B k)) {j : ℤ} {x : X.M}
    (hx : x ∈ X.grading j) :
    X.d (op (sGen xs ys D σ hl hr hdeg hclosed k l) • x) =
      op (sGen xs ys D σ hl hr hdeg hclosed k l) • X.d x +
        (j.negOnePow : ℤ) • (op (sBd xs ys D σ hl hr hdeg hclosed k l) • x) := by
  rw [X.leibniz j (matDegree l) x _ hx (matGen_mem xs ys D k l)]
  rw [show (matAlgebra xs ys D σ hl hr hdeg hclosed).d (sGen xs ys D σ hl hr hdeg hclosed k l) =
    sBd xs ys D σ hl hr hdeg hclosed k l from matD_gen xs ys D σ hr k l]

theorem d_ent_smul (k : ι) (b : B k) (a : A k) {j : ℤ} {x : X.M} (hx : x ∈ X.grading j) :
    X.d (op (sEnt xs ys D σ hl hr hdeg hclosed k b a) • x) =
      op (sEnt xs ys D σ hl hr hdeg hclosed k b a) • X.d x := by
  rw [X.leibniz j 0 x _ hx (matEntry_mem xs ys D σ hdeg k b a)]
  change _ + _ • (op (matD xs ys D σ (matEntry xs ys σ k b a)) • x) = _
  rw [matD_entry xs ys D σ hl hr hclosed, op_zero, zero_smul, smul_zero, add_zero]

theorem ite_e_smul {v : Fin n} {p : Prop} [Decidable p] {x : X.M}
    (hx : op (sE xs ys D σ hl hr hdeg hclosed v) • x = x) :
    op (if p then sE xs ys D σ hl hr hdeg hclosed v else 0) • x = if p then x else 0 := by
  split_ifs
  · exact hx
  · rw [op_zero, zero_smul]

theorem right_bd_smul (k : ι) (b b' : B k) (x : X.M) :
    op (sBd xs ys D σ hl hr hdeg hclosed k (.right b b')) • x =
      (∑ a, op (sGen xs ys D σ hl hr hdeg hclosed k (.inv a b')) •
        op (sEnt xs ys D σ hl hr hdeg hclosed k b a) • x) -
        op (if b = b' then sE xs ys D σ hl hr hdeg hclosed (ys k b) else 0) • x := by
  change op ((∑ a, sEnt xs ys D σ hl hr hdeg hclosed k b a *
    sGen xs ys D σ hl hr hdeg hclosed k (.inv a b')) -
    if b = b' then sE xs ys D σ hl hr hdeg hclosed (ys k b) else 0) • x = _
  rw [MulOpposite.op_sub, sub_smul, Finset.op_sum, Finset.sum_smul]
  simp only [op_mul, mul_smul]

theorem left_bd_smul (k : ι) (a a' : A k) (x : X.M) :
    op (sBd xs ys D σ hl hr hdeg hclosed k (.left a a')) • x =
      (∑ b, op (sEnt xs ys D σ hl hr hdeg hclosed k b a') •
        op (sGen xs ys D σ hl hr hdeg hclosed k (.inv a b)) • x) -
        op (if a = a' then sE xs ys D σ hl hr hdeg hclosed (xs k a) else 0) • x := by
  change op ((∑ b, sGen xs ys D σ hl hr hdeg hclosed k (.inv a b) *
    sEnt xs ys D σ hl hr hdeg hclosed k b a') -
    if a = a' then sE xs ys D σ hl hr hdeg hclosed (xs k a) else 0) • x = _
  rw [MulOpposite.op_sub, sub_smul, Finset.op_sum, Finset.sum_smul]
  simp only [op_mul, mul_smul]

theorem top_bd_smul (k : ι) (b : B k) (a : A k) (x : X.M) :
    op (sBd xs ys D σ hl hr hdeg hclosed k (.top b a)) • x =
      (∑ a', op (sGen xs ys D σ hl hr hdeg hclosed k (.left a' a)) •
        op (sEnt xs ys D σ hl hr hdeg hclosed k b a') • x) -
        ∑ b', op (sEnt xs ys D σ hl hr hdeg hclosed k b' a) •
          op (sGen xs ys D σ hl hr hdeg hclosed k (.right b b')) • x := by
  change op ((∑ a', sEnt xs ys D σ hl hr hdeg hclosed k b a' *
    sGen xs ys D σ hl hr hdeg hclosed k (.left a' a)) -
    ∑ b', sGen xs ys D σ hl hr hdeg hclosed k (.right b b') *
      sEnt xs ys D σ hl hr hdeg hclosed k b' a) • x = _
  rw [MulOpposite.op_sub, sub_smul, Finset.op_sum, Finset.sum_smul, Finset.op_sum, Finset.sum_smul]
  simp only [op_mul, mul_smul]

theorem sBd_inv (k : ι) (a : A k) (b : B k) :
    sBd xs ys D σ hl hr hdeg hclosed k (.inv a b) = 0 := rfl

theorem gen_e_smul (k : ι) (l : MatLetter (A k) (B k)) (x : X.M) :
    op (sE xs ys D σ hl hr hdeg hclosed (matSrc xs ys k l)) •
      op (sGen xs ys D σ hl hr hdeg hclosed k l) • x =
      op (sGen xs ys D σ hl hr hdeg hclosed k l) • x := by
  rw [← mul_smul, ← MulOpposite.op_mul]
  exact congrArg (fun y ↦ op y • x) (matGen_r xs ys k l)

theorem gen_smul_mem (k : ι) (l : MatLetter (A k) (B k)) {i j : ℤ} {x : X.M}
    (hx : x ∈ X.grading i) (h : i + matDegree l = j) :
    op (sGen xs ys D σ hl hr hdeg hclosed k l) • x ∈ X.grading j :=
  h ▸ X.smul_mem i _ x _ hx (matGen_mem xs ys D k l)

/-- **The block primitives.** For a module over the algebra with the matrix inverse blocks, the
generator values `c`, `w` of a closed map from a test cone have primitives `u`, `t`. -/
theorem exists_block_primitives (k : ι) (m : ℤ) (c : B k → X.M) (w : A k → X.M)
    (hc : ∀ b, c b ∈ X.grading m)
    (hce : ∀ b, op (sE xs ys D σ hl hr hdeg hclosed (ys k b)) • c b = c b)
    (hdc : ∀ b, X.d (c b) = 0) (hw : ∀ a, w a ∈ X.grading (m - 1))
    (hwe : ∀ a, op (sE xs ys D σ hl hr hdeg hclosed (xs k a)) • w a = w a)
    (hdw : ∀ a, X.d (w a) =
      (m.negOnePow : ℤ) • ∑ b, op (sEnt xs ys D σ hl hr hdeg hclosed k b a) • c b) :
    ∃ u : B k → X.M, (∀ b, u b ∈ X.grading (m - 1)) ∧
      (∀ b, op (sE xs ys D σ hl hr hdeg hclosed (ys k b)) • u b = u b) ∧
      (∀ b, X.d (u b) = c b) ∧
      ∃ t : A k → X.M, (∀ a, t a ∈ X.grading (m - 1 - 1)) ∧
        (∀ a, op (sE xs ys D σ hl hr hdeg hclosed (xs k a)) • t a = t a) ∧
        ∀ a, w a = X.d (t a) +
          (m.negOnePow : ℤ) • ∑ b, op (sEnt xs ys D σ hl hr hdeg hclosed k b a) • u b := by
  set s : ℤ := (m.negOnePow : ℤ) with hs
  have hss : s * s = 1 := by rw [hs, ← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hs1 : ((m - 1).negOnePow : ℤ) = -s := by
    rw [hs, Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one, Units.val_neg]
  set g := sGen xs ys D σ hl hr hdeg hclosed k
  set E := sEnt xs ys D σ hl hr hdeg hclosed k
  let u : B k → X.M := fun b' ↦
    s • ((∑ a, op (g (.inv a b')) • w a) - ∑ b, op (g (.right b b')) • c b)
  let t : A k → X.M := fun a ↦
    s • ((∑ a', op (g (.left a' a)) • w a') - ∑ b, op (g (.top b a)) • c b)
  -- the boundary identities
  have key1 : ∀ b', ∑ b, op (sBd xs ys D σ hl hr hdeg hclosed k (.right b b')) • c b =
      (∑ a, op (g (.inv a b')) • ∑ b, op (E b a) • c b) - c b' := fun b' ↦ by
    rw [Finset.sum_congr rfl fun b _ ↦ right_bd_smul xs ys D σ hl hr hdeg hclosed X k b b' (c b)]
    simp only [ite_e_smul xs ys D σ hl hr hdeg hclosed X (hce _),
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.smul_sum]
    rw [Finset.sum_comm]
  have key2 : ∀ a, ∑ a', op (sBd xs ys D σ hl hr hdeg hclosed k (.left a' a)) • w a' =
      (∑ a', ∑ b, op (E b a) • op (g (.inv a' b)) • w a') - w a := fun a ↦ by
    rw [Finset.sum_congr rfl fun a' _ ↦ left_bd_smul xs ys D σ hl hr hdeg hclosed X k a' a (w a')]
    simp only [ite_e_smul xs ys D σ hl hr hdeg hclosed X (hwe _),
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  have key3 : ∀ a, ∑ b, op (sBd xs ys D σ hl hr hdeg hclosed k (.top b a)) • c b =
      (∑ b, ∑ a', op (g (.left a' a)) • op (E b a') • c b) -
        ∑ b, ∑ b', op (E b' a) • op (g (.right b b')) • c b := fun a ↦ by
    rw [Finset.sum_congr rfl fun b _ ↦ top_bd_smul xs ys D σ hl hr hdeg hclosed X k b a (c b),
      Finset.sum_sub_distrib]
  have hdu : ∀ b', X.d (u b') = c b' := fun b' ↦ by
    have e1 : ∀ a, X.d (op (g (.inv a b')) • w a) = op (g (.inv a b')) • X.d (w a) := fun a ↦ by
      rw [d_gen_smul xs ys D σ hl hr hdeg hclosed X k _ (hw a), sBd_inv, MulOpposite.op_zero,
        zero_smul, smul_zero, add_zero]
    have e2 : ∀ b, X.d (op (g (.right b b')) • c b) =
        s • op (sBd xs ys D σ hl hr hdeg hclosed k (.right b b')) • c b := fun b ↦ by
      rw [d_gen_smul xs ys D σ hl hr hdeg hclosed X k _ (hc b), hdc, smul_zero, zero_add]
    calc X.d (u b') = s • ((∑ a, op (g (.inv a b')) • X.d (w a)) -
          s • ∑ b, op (sBd xs ys D σ hl hr hdeg hclosed k (.right b b')) • c b) := by
          simp only [u, map_zsmul, map_sub, map_sum, e1, e2, Finset.smul_sum]
      _ = s • ((∑ a, op (g (.inv a b')) • (s • ∑ b, op (E b a) • c b)) -
          s • ((∑ a, op (g (.inv a b')) • ∑ b, op (E b a) • c b) - c b')) := by
          rw [key1]; simp only [hdw]
      _ = c b' := by
          simp only [smul_comm _ s, ← Finset.smul_sum]
          rw [← smul_sub, sub_sub_cancel, smul_smul, hss, one_smul]
  refine ⟨u, fun b' ↦ ?_, fun b' ↦ ?_, hdu, t, fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · refine Submodule.smul_of_tower_mem _ _ (Submodule.sub_mem _
      (Submodule.sum_mem _ fun a _ ↦ gen_smul_mem xs ys D σ hl hr hdeg hclosed X k _ (hw a) ?_)
      (Submodule.sum_mem _ fun b _ ↦ gen_smul_mem xs ys D σ hl hr hdeg hclosed X k _ (hc b) ?_))
    · change m - 1 + 0 = m - 1; ring
    · change m + -1 = m - 1; ring
  · simp only [u, smul_comm _ s, smul_sub, Finset.smul_sum]
    exact congrArg₂ (· - ·)
      (Finset.sum_congr rfl fun a _ ↦ congrArg (s • ·)
        (gen_e_smul xs ys D σ hl hr hdeg hclosed X k (.inv a b') (w a)))
      (Finset.sum_congr rfl fun b _ ↦ congrArg (s • ·)
        (gen_e_smul xs ys D σ hl hr hdeg hclosed X k (.right b b') (c b)))
  · refine Submodule.smul_of_tower_mem _ _ (Submodule.sub_mem _
      (Submodule.sum_mem _ fun a _ ↦ gen_smul_mem xs ys D σ hl hr hdeg hclosed X k _ (hw a) ?_)
      (Submodule.sum_mem _ fun b _ ↦ gen_smul_mem xs ys D σ hl hr hdeg hclosed X k _ (hc b) ?_))
    · change m - 1 + -1 = m - 1 - 1; ring
    · change m + -2 = m - 1 - 1; ring
  · simp only [t, smul_comm _ s, smul_sub, Finset.smul_sum]
    exact congrArg₂ (· - ·)
      (Finset.sum_congr rfl fun a' _ ↦ congrArg (s • ·)
        (gen_e_smul xs ys D σ hl hr hdeg hclosed X k (.left a' a) (w a')))
      (Finset.sum_congr rfl fun b _ ↦ congrArg (s • ·)
        (gen_e_smul xs ys D σ hl hr hdeg hclosed X k (.top b a) (c b)))
  · have e1 : ∀ a', X.d (op (g (.left a' a)) • w a') =
        op (g (.left a' a)) • (s • ∑ b, op (E b a') • c b) -
          s • op (sBd xs ys D σ hl hr hdeg hclosed k (.left a' a)) • w a' := fun a' ↦ by
      rw [d_gen_smul xs ys D σ hl hr hdeg hclosed X k _ (hw a'), hdw, hs1, neg_smul,
        sub_eq_add_neg]
    have e2 : ∀ b, X.d (op (g (.top b a)) • c b) =
        s • op (sBd xs ys D σ hl hr hdeg hclosed k (.top b a)) • c b := fun b ↦ by
      rw [d_gen_smul xs ys D σ hl hr hdeg hclosed X k _ (hc b), hdc, smul_zero, zero_add]
    have hcomm : ∀ (x : (matAlgebra xs ys D σ hl hr hdeg hclosed).Aᵐᵒᵖ) (y : X.M),
        x • (s • y) = s • (x • y) := fun x y ↦ smul_comm x s y
    have ht : X.d (t a) = s • s • (((∑ a', op (g (.left a' a)) • ∑ b, op (E b a') • c b) -
        ∑ a', op (sBd xs ys D σ hl hr hdeg hclosed k (.left a' a)) • w a') -
        ∑ b, op (sBd xs ys D σ hl hr hdeg hclosed k (.top b a)) • c b) := by
      simp only [t, map_zsmul, map_sub, map_sum, e1, e2, Finset.sum_sub_distrib, hcomm,
        ← Finset.smul_sum, smul_sub]
    have hu' : s • ∑ b, op (E b a) • u b =
        (∑ b, ∑ a', op (E b a) • op (g (.inv a' b)) • w a') -
          ∑ b, ∑ b'', op (E b a) • op (g (.right b'' b)) • c b'' := by
      simp only [u, hcomm, smul_sub, Finset.smul_sum, smul_smul, hss, one_smul,
        Finset.sum_sub_distrib]
    rw [ht, key2, key3, hu', smul_smul, hss, one_smul]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm (f := fun a' b ↦ op (g (.left a' a)) • op (E b a') • c b),
      Finset.sum_comm (f := fun a' b ↦ op (E b a) • op (g (.inv a' b)) • w a'),
      Finset.sum_comm (f := fun b b' ↦ op (E b' a) • op (g (.right b b')) • c b)]
    abel

end Core

/-- **Homotopy vanishing gives derived locality.** If every closed map from a homotopically
projective `T` to a shift of `Y` is null-homotopic, then `Y` has no derived maps from the shifts
of `T`. -/
theorem local_of_toHomotopyCategory_map_eq_zero {R : Type} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} {T Y : DifferentialGradedModule.{0, 0, 0} A}
    (hT : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj T))
    (hnull : ∀ (m : ℤ) (F : T ⟶ Y.shift m), (toHomotopyCategory A).map F = 0)
    (n : ℤ) (f : ((toDerivedCategory' A).obj T)⟦n⟧ ⟶ (toDerivedCategory' A).obj Y) : f = 0 := by
  let Q := (quasiIsomorphisms' A).Q
  let K := toHomotopyCategory A
  let m := -n
  let eShift : (Q.obj (K.obj Y))⟦m⟧ ≅ Q.obj (K.obj (Y.shift m)) :=
    ((Q.commShiftIso m).symm.app (K.obj Y)) ≪≫
      Q.mapIso (eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A) ℤ Y m))
  let φ : Q.obj (K.obj T) ⟶ (Q.obj (K.obj Y))⟦m⟧ :=
    (shiftFunctorCompIsoId (derivedCategory' A) n (-n) (add_neg_cancel n)).inv.app _ ≫
      (CategoryTheory.shiftFunctor (derivedCategory' A) (-n)).map f
  obtain ⟨h, hh⟩ := (bijective_q_map_of_leftOrthogonal hT (K.obj (Y.shift m))).2 (φ ≫ eShift.hom)
  obtain ⟨F, rfl⟩ := K.map_surjective h
  have hφ : φ = 0 := by
    have : φ ≫ eShift.hom = 0 := by
      rw [← hh]
      change Q.map (K.map F) = 0
      rw [hnull m F, Functor.map_zero]
    exact (cancel_mono eShift.hom).mp (by rw [this, Limits.zero_comp])
  have hf : (CategoryTheory.shiftFunctor (derivedCategory' A) (-n)).map f = 0 :=
    (cancel_epi ((shiftFunctorCompIsoId (derivedCategory' A) n (-n)
      (add_neg_cancel n)).inv.app _)).mp (by rw [Limits.comp_zero]; exact hφ)
  exact (CategoryTheory.shiftFunctor (derivedCategory' A) (-n)).map_injective
    (by rw [hf, Functor.map_zero])

attribute [local instance] matRModule

variable {R : Type} [CommRing R] {n : ℕ} [Quiver.{0} (Fin n)] [∀ i j : Fin n, Finite (i ⟶ j)]

/-- **Restrictions are local**: every closed map from a test cone to a shift of the restriction
of a module over the algebra with the matrix inverse blocks is null-homotopic. -/
theorem restrict_testCone_null (D : OrderedQuiverDGData R (n := n)) {ι : Type} {p q : ι → ℕ}
    (xs : ∀ k, Fin (p k) → Fin n) (ys : ∀ k, Fin (q k) → Fin n)
    (σ : ∀ k, Fin (q k) → Fin (p k) → pathAlgebra R (Fin n))
    (hl : ∀ k b a, vertexIdempotent R (ys k b) * σ k b a = σ k b a)
    (hr : ∀ k b a, σ k b a * vertexIdempotent R (xs k a) = σ k b a)
    (hdeg : ∀ k b a, σ k b a ∈ gradeBy R D.degree 0)
    (hclosed : ∀ k b a, liftDerivation R D.degree D.boundary (σ k b a) = 0)
    (X : DifferentialGradedModule.{0, 0, 0}
      (matAlgebra xs ys D.toQuiverDGData σ hl hr hdeg hclosed))
    (k : ι) (m : ℤ)
    (F : testCone (A := D.finiteDirectedDGA) (xs k) (ys k) (σ k) (hl k) (hdeg k) (hclosed k) ⟶
      (restrictScalars (matHom xs ys D.toQuiverDGData σ hl hr hdeg hclosed) X).shift m) :
    (toHomotopyCategory D.finiteDirectedDGA.toDGA).map F = 0 := by
  have he : ∀ (v : Fin n) (x : X.M),
      op (sE xs ys D.toQuiverDGData σ hl hr hdeg hclosed v) • x =
        op (matInclAlg R xs ys (vertexIdempotent R v)) • x := fun v x ↦ by
    rw [matInclAlg_vertexIdempotent]
  refine testCone_null (A := D.finiteDirectedDGA) (xs k) (ys k) (σ k) (hl k) (hdeg k)
    (hclosed k) _ (hr k) m ?_ F
  intro c w hc hce hdc hw hwe hdw
  obtain ⟨u, hu, hue, hdu, t, ht, hte, hwt⟩ := exists_block_primitives xs ys D.toQuiverDGData σ
    hl hr hdeg hclosed X k m c w hc (fun b ↦ (he _ _).trans (hce b)) hdc hw
    (fun a ↦ (he _ _).trans (hwe a)) hdw
  exact ⟨u, hu, fun b ↦ (he _ _).symm.trans (hue b), hdu, t, ht,
    fun a ↦ (he _ _).symm.trans (hte a), hwt⟩

/-- **Restrictions are derived local**: the restriction of a module over the algebra with the
matrix inverse blocks has no derived maps from the shifts of the matrix test cones. -/
theorem restrict_local (D : OrderedQuiverDGData R (n := n)) {ι : Type} {p q : ι → ℕ}
    (xs : ∀ k, Fin (p k) → Fin n) (ys : ∀ k, Fin (q k) → Fin n)
    (σ : ∀ k, Fin (q k) → Fin (p k) → pathAlgebra R (Fin n))
    (hl : ∀ k b a, vertexIdempotent R (ys k b) * σ k b a = σ k b a)
    (hr : ∀ k b a, σ k b a * vertexIdempotent R (xs k a) = σ k b a)
    (hdeg : ∀ k b a, σ k b a ∈ gradeBy R D.degree 0)
    (hclosed : ∀ k b a, liftDerivation R D.degree D.boundary (σ k b a) = 0)
    (X : DifferentialGradedModule.{0, 0, 0}
      (matAlgebra xs ys D.toQuiverDGData σ hl hr hdeg hclosed))
    (k : ι) (m : ℤ) (f : ((toDerivedCategory' D.finiteDirectedDGA.toDGA).obj
        (testCone (A := D.finiteDirectedDGA) (xs k) (ys k) (σ k) (hl k) (hdeg k) (hclosed k)))⟦m⟧ ⟶
      (toDerivedCategory' D.finiteDirectedDGA.toDGA).obj
        (restrictScalars (matHom xs ys D.toQuiverDGData σ hl hr hdeg hclosed) X)) : f = 0 :=
  local_of_toHomotopyCategory_map_eq_zero
    (FiniteDirectedDGA.HasFiniteVertexCell.leftOrthogonal_acyclic _
      (FiniteDirectedDGA.HasFiniteVertexCell.cone _
        (FiniteDirectedDGA.HasFiniteVertexCell.directSumFin fun _ ↦
          FiniteDirectedDGA.HasFiniteVertexCell.vertexProj _)
        (FiniteDirectedDGA.HasFiniteVertexCell.directSumFin fun _ ↦
          FiniteDirectedDGA.HasFiniteVertexCell.vertexProj _)))
    (restrict_testCone_null D xs ys σ hl hr hdeg hclosed X k) m f

end IntegralARC.Kernel
