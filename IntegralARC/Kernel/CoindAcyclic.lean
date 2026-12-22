module

public import IntegralARC.Kernel.Coinduced
public import IntegralARC.Kernel.MatrixBlocks

/-! # Acyclic coinduced modules over path algebras

For a free DG path algebra and a vertex `v` such that the paths starting at `v` have bounded
degrees, the coinduced module of an acyclic graded complex at the vertex idempotent of `v` is
acyclic (`coind_acyclic`). The primitive is built path by path, from the top degree down. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule MulOpposite TauCeti TauCeti.PathAlgebra
  IntegralARC.Lift

variable {R : Type} [CommRing R] {n : ℕ} [Quiver.{0} (Fin n)] (D : QuiverDGData R (n := n))
  (Z : GradedComplex R)

local notation "P" => pathAlgebra R (Fin n)

/-- The weight of a path. -/
abbrev pathWt (x : Quiver.TotalPath (Fin n)) : ℤ := x.2.2.addWeight D.degree

/-- Linear maps agreeing on the paths of weight `q` agree on the degree-`q` piece. -/
theorem liftLinear_eq_of_wt {g g' : Quiver.TotalPath (Fin n) → Z.M} {q : ℤ}
    (h : ∀ x, pathWt D x = q → g x = g' x) {f : P} (hf : f ∈ gradeBy R D.degree q) :
    liftLinear R g f = liftLinear R g' f := by
  rw [gradeBy_eq_span_range] at hf
  induction hf using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨x, hx⟩, rfl⟩ := hw
    simp only [liftLinear_ofPath]
    exact h x hx
  | zero => simp only [map_zero]
  | add u w _ _ hu hw => rw [map_add, map_add, hu, hw]
  | smul r u _ hu => rw [map_smul, map_smul, hu]

/-- Linear maps on the path algebra agreeing on the paths of weight `q` agree on the degree-`q`
piece. -/
theorem linearMap_eq_of_wt {g g' : P →ₗ[R] Z.M} {q : ℤ}
    (h : ∀ x, pathWt D x = q → g (ofPath x) = g' (ofPath x)) {f : P}
    (hf : f ∈ gradeBy R D.degree q) : g f = g' f := by
  rw [gradeBy_eq_span_range] at hf
  induction hf using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨x, hx⟩, rfl⟩ := hw
    exact h x hx
  | zero => simp only [map_zero]
  | add u w _ _ hu hw => rw [map_add, map_add, hu, hw]
  | smul r u _ hu => rw [map_smul, map_smul, hu]

/-- A chosen primitive in degree `q`, zero when there is none. -/
def pick (q : ℤ) (z : Z.M) : Z.M :=
  open Classical in if h : ∃ w ∈ Z.grading q, Z.d w = z then h.choose else 0

theorem grading_congr {q q' : ℤ} (h : q = q') {z : Z.M} (hz : z ∈ Z.grading q) :
    z ∈ Z.grading q' := h ▸ hz

theorem pick_mem (q : ℤ) (z : Z.M) : pick Z q z ∈ Z.grading q := by
  unfold pick
  split_ifs with h
  · exact h.choose_spec.1
  · exact Submodule.zero_mem _

theorem d_pick (hZ : Z.Acyclic) {q : ℤ} {z : Z.M} (hz : z ∈ Z.grading (q + 1))
    (hdz : Z.d z = 0) : Z.d (pick Z q z) = z := by
  unfold pick
  have h : ∃ w ∈ Z.grading q, Z.d w = z := hZ q z hz hdz
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec.2

section Primitive

/-- The primitive on the paths of weight at least `top - k + 1`. -/
def stage (v : Fin n) (top m : ℤ) (u : pathAlgebra R (Fin n) →ₗ[R] Z.M) :
    ℕ → Quiver.TotalPath (Fin n) → Z.M
  | 0 => fun _ ↦ 0
  | k + 1 => fun x ↦ open Classical in
      if x.1 = v ∧ pathWt D x = top - k then
        pick Z (top - k + m) (u (ofPath x) + (m.negOnePow : ℤ) •
          liftLinear R (stage v top m u k) (liftDerivation R D.degree D.boundary (ofPath x)))
      else stage v top m u k x

/-- The primitive. -/
def wfin (v : Fin n) (top m : ℤ) (u : pathAlgebra R (Fin n) →ₗ[R] Z.M)
    (x : Quiver.TotalPath (Fin n)) : Z.M :=
  stage D Z v top m u ((top - pathWt D x).toNat + 1) x

/-- The primitive as a linear map. -/
def wMap (v : Fin n) (top m : ℤ) (u : pathAlgebra R (Fin n) →ₗ[R] Z.M) :
    pathAlgebra R (Fin n) →ₗ[R] Z.M :=
  liftLinear R (wfin D Z v top m u)

variable {D Z} {v : Fin n} {top m : ℤ} {u : pathAlgebra R (Fin n) →ₗ[R] Z.M}

theorem stage_succ (k : ℕ) (x : Quiver.TotalPath (Fin n)) :
    stage D Z v top m u (k + 1) x = open Classical in
      if x.1 = v ∧ pathWt D x = top - k then
        pick Z (top - k + m) (u (ofPath x) + (m.negOnePow : ℤ) •
          liftLinear R (stage D Z v top m u k) (liftDerivation R D.degree D.boundary (ofPath x)))
      else stage D Z v top m u k x := rfl

theorem stage_of_ne {x : Quiver.TotalPath (Fin n)} (hx : x.1 ≠ v) (k : ℕ) :
    stage D Z v top m u k x = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stage_succ]
    rw [ih]
    simp only [hx, false_and, ↓reduceIte]

theorem stage_of_le {x : Quiver.TotalPath (Fin n)} {j : ℕ} (hj : pathWt D x = top - j) :
    ∀ k ≤ j, stage D Z v top m u k x = 0 := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stage_succ]
    have hc : ¬(x.1 = v ∧ pathWt D x = top - k) := fun h ↦ by omega
    simp only [hc, ↓reduceIte]
    exact ih (by omega)

theorem stage_of_ge {x : Quiver.TotalPath (Fin n)} {j : ℕ} (hj : pathWt D x = top - j) :
    ∀ k, j + 1 ≤ k → stage D Z v top m u k x = stage D Z v top m u (j + 1) x := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk with h | h
    · rw [h]
    · rw [stage_succ]
      have hc : ¬(x.1 = v ∧ pathWt D x = top - k) := fun h ↦ by omega
      simp only [hc, ↓reduceIte]
      exact ih (by omega)

variable (hbound : ∀ x : Quiver.TotalPath (Fin n), x.1 = v → pathWt D x ≤ top)

include hbound in
theorem stage_eq_wfin {x : Quiver.TotalPath (Fin n)} {k : ℕ} (hk : top - k < pathWt D x) :
    stage D Z v top m u k x = wfin D Z v top m u x := by
  by_cases hx : x.1 = v
  · have hle := hbound x hx
    unfold wfin
    exact stage_of_ge (j := (top - pathWt D x).toNat) (by omega) k (by omega)
  · unfold wfin
    rw [stage_of_ne hx, stage_of_ne hx]

theorem wfin_of_ne {x : Quiver.TotalPath (Fin n)} (hx : x.1 ≠ v) :
    wfin D Z v top m u x = 0 :=
  stage_of_ne hx _

theorem wMap_mul_e (f : P) : wMap D Z v top m u (f * vertexIdempotent R v) =
    wMap D Z v top m u f := by
  have : wMap D Z v top m u ∘ₗ LinearMap.mulRight R (vertexIdempotent R v) =
      wMap D Z v top m u := by
    refine (pathAlgebraBasis R (Fin n)).ext fun x ↦ ?_
    obtain ⟨a, b, p⟩ := x
    simp only [coe_pathAlgebraBasis, LinearMap.comp_apply, LinearMap.mulRight_apply]
    by_cases ha : a = v
    · subst ha
      rw [ofPath_mul_vertexIdempotent]
    · rw [ofPath_mul_vertexIdempotent_of_ne _ (Ne.symm ha), map_zero, wMap, liftLinear_ofPath,
        wfin_of_ne ha]
  exact LinearMap.congr_fun this f

include hbound in
theorem wfin_mem (x : Quiver.TotalPath (Fin n)) :
    wfin D Z v top m u x ∈ Z.grading (pathWt D x + m) := by
  by_cases hx : x.1 = v
  · have hle := hbound x hx
    unfold wfin
    set j := (top - pathWt D x).toNat with hj
    have hw : pathWt D x = top - j := by omega
    rw [stage_succ]
    simp only [hx, true_and, hw, ↓reduceIte]
    exact pick_mem Z _ _
  · rw [wfin_of_ne hx]
    exact Submodule.zero_mem _

include hbound in
theorem wMap_mem_coindHom :
    wMap D Z v top m u ∈ coindHom D.algebra (vertexIdempotent R v) Z m := by
  refine ⟨wMap_mul_e, fun q x hx ↦ ?_⟩
  change x ∈ gradeBy R D.degree q at hx
  rw [gradeBy_eq_span_range] at hx
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨y, hy⟩, rfl⟩ := hw
    rw [wMap, liftLinear_ofPath]
    exact grading_congr Z (by rw [← hy]) (wfin_mem hbound y)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

theorem he_mem (v : Fin n) : vertexIdempotent R v ∈ D.algebra.grading 0 :=
  vertexIdempotent_mem_gradeBy_zero _ v

theorem d_e (v : Fin n) : D.algebra.d (vertexIdempotent R v) = 0 :=
  liftDerivation_vertexIdempotent _ _ _ v

/-- The primitive equation, trivially, at paths not starting at `v`. -/
theorem wMap_eq_of_ne (hu : u ∈ coindHom D.algebra (vertexIdempotent R v) Z (m + 1))
    {y : Quiver.TotalPath (Fin n)} (hy : y.1 ≠ v) :
    Z.d (wMap D Z v top m u (ofPath y)) =
      u (ofPath y) + (m.negOnePow : ℤ) • wMap D Z v top m u (D.algebra.d (ofPath y)) := by
  have h0 : (ofPath y : P) * vertexIdempotent R v = 0 :=
    ofPath_mul_vertexIdempotent_of_ne _ (Ne.symm hy)
  have h1 : u (ofPath y) = 0 := by rw [← hu.1, h0, map_zero]
  have h2 : wMap D Z v top m u (D.algebra.d (ofPath y)) = 0 := by
    rw [← wMap_mul_e, ← d_mul_idem (he_mem (D := D) v) (d_e (D := D) v), h0, map_zero, map_zero]
  rw [h1, h2, wMap, liftLinear_ofPath, wfin_of_ne hy, map_zero, smul_zero, add_zero]

include hbound in
/-- **The primitive equation** on every path. -/
theorem wMap_eq (hZ : Z.Acyclic) (hu : u ∈ coindHom D.algebra (vertexIdempotent R v) Z (m + 1))
    (hcl : dMap D.algebra Z (m + 1) u = 0) :
    ∀ (j : ℕ) (x : Quiver.TotalPath (Fin n)), x.1 = v → pathWt D x = top - j →
      Z.d (wMap D Z v top m u (ofPath x)) =
        u (ofPath x) + (m.negOnePow : ℤ) • wMap D Z v top m u (D.algebra.d (ofPath x)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro x hx hw
  have hdx : D.algebra.d (ofPath x) ∈ gradeBy R D.degree (top - j + 1) := by
    have := D.algebra.d_mem _ _ (ofPath_mem_gradeBy (k := R) D.degree x)
    rwa [show x.2.2.addWeight D.degree = top - j from hw] at this
  -- the cycle to be hit
  set z := u (ofPath x) + (m.negOnePow : ℤ) • wMap D Z v top m u (D.algebra.d (ofPath x))
    with hz_def
  have hstage : liftLinear R (stage D Z v top m u j) (D.algebra.d (ofPath x)) =
      wMap D Z v top m u (D.algebra.d (ofPath x)) :=
    liftLinear_eq_of_wt D Z (fun y hy ↦ stage_eq_wfin hbound (by omega)) hdx
  have hwx : wMap D Z v top m u (ofPath x) = pick Z (top - j + m) z := by
    have hj : (top - pathWt D x).toNat = j := by omega
    rw [wMap, liftLinear_ofPath, wfin, hj, stage_succ]
    simp only [hx, true_and, hw, ↓reduceIte]
    rw [hstage]
  -- the primitive equation one degree up
  have hup : ∀ y : Quiver.TotalPath (Fin n), pathWt D y = top - j + 1 →
      Z.d (wMap D Z v top m u (ofPath y)) =
        u (ofPath y) + (m.negOnePow : ℤ) • wMap D Z v top m u (D.algebra.d (ofPath y)) := by
    intro y hy
    by_cases hyv : y.1 = v
    · have hle := hbound y hyv
      exact ih (j - 1) (by omega) y hyv (by omega)
    · exact wMap_eq_of_ne hu hyv
  have hdw : Z.d (wMap D Z v top m u (D.algebra.d (ofPath x))) = u (D.algebra.d (ofPath x)) := by
    have := linearMap_eq_of_wt D Z (g := Z.d ∘ₗ wMap D Z v top m u)
      (g' := u + (m.negOnePow : ℤ) • (wMap D Z v top m u ∘ₗ D.algebra.d)) hup hdx
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply] at this
    rw [this, show D.algebra.d (D.algebra.d (ofPath x)) = 0 from
      LinearMap.congr_fun D.algebra.d_comp_d _, map_zero, smul_zero, add_zero]
  have hdu : Z.d (u (ofPath x)) = ((m + 1).negOnePow : ℤ) • u (D.algebra.d (ofPath x)) := by
    have := LinearMap.congr_fun hcl (ofPath x)
    rw [dMap_apply, LinearMap.zero_apply, sub_eq_zero] at this
    exact this
  have hzmem : z ∈ Z.grading (top - j + m + 1) := by
    refine Submodule.add_mem _ ?_ (Submodule.smul_of_tower_mem _ _ ?_)
    · have := hu.2 _ _ (ofPath_mem_gradeBy (k := R) D.degree x)
      rwa [show x.2.2.addWeight D.degree = top - j from hw,
        show top - j + (m + 1) = top - j + m + 1 by ring] at this
    · have := (wMap_mem_coindHom (Z := Z) (m := m) (u := u) hbound).2 _ _ hdx
      rwa [show top - j + 1 + m = top - j + m + 1 by ring] at this
  have hzd : Z.d z = 0 := by
    rw [hz_def, map_add, map_zsmul, hdw, hdu, Int.negOnePow_succ, Units.val_neg, neg_smul,
      neg_add_cancel]
  rw [hwx, d_pick Z hZ hzmem hzd]

end Primitive

/-- **Coinduced modules over path algebras are acyclic** when the paths starting at the vertex
have bounded degrees and the complex is acyclic. -/
theorem coind_acyclic (v : Fin n) (top : ℤ)
    (hbound : ∀ x : Quiver.TotalPath (Fin n), x.1 = v → pathWt D x ≤ top) (hZ : Z.Acyclic) :
    (coind D.algebra (vertexIdempotent R v) Z (he_mem v) (d_e v)).toCochainComplex.Acyclic := by
  rw [Lift.FiniteDirectedDGA.acyclic_iff_exists_d_eq]
  intro m x hx hdx
  have hu : (x : Coind D.algebra (vertexIdempotent R v) Z).1 ∈
      coindHom D.algebra (vertexIdempotent R v) Z (m + 1) := hx
  have hcl : dMap D.algebra Z (m + 1) (x : Coind D.algebra (vertexIdempotent R v) Z).1 = 0 := by
    have := congrArg Subtype.val (show coindD D.algebra (vertexIdempotent R v) Z (he_mem v)
      (d_e v) x = 0 from hdx)
    rwa [coindD_of_mem D.algebra (vertexIdempotent R v) Z (he_mem v) (d_e v) hx] at this
  have hw := wMap_mem_coindHom (Z := Z) (m := m)
    (u := (x : Coind D.algebra (vertexIdempotent R v) Z).1) hbound
  let w : Coind D.algebra (vertexIdempotent R v) Z := ⟨_, Submodule.mem_iSup_of_mem m hw⟩
  have hwg : w ∈ coindGrading D.algebra (vertexIdempotent R v) Z m := hw
  refine ⟨w, hwg, ?_⟩
  apply Subtype.ext
  change ((coindD D.algebra (vertexIdempotent R v) Z (he_mem v) (d_e v) w :
    Coind D.algebra (vertexIdempotent R v) Z) : P →ₗ[R] Z.M) = _
  rw [coindD_of_mem D.algebra (vertexIdempotent R v) Z (he_mem v) (d_e v) hwg]
  refine (pathAlgebraBasis R (Fin n)).ext fun y ↦ ?_
  rw [coe_pathAlgebraBasis, dMap_apply]
  have key : Z.d (wMap D Z v top m (x : Coind D.algebra (vertexIdempotent R v) Z).1 (ofPath y)) =
      (x : Coind D.algebra (vertexIdempotent R v) Z).1 (ofPath y) + (m.negOnePow : ℤ) •
        wMap D Z v top m (x : Coind D.algebra (vertexIdempotent R v) Z).1
          (D.algebra.d (ofPath y)) := by
    by_cases hy : y.1 = v
    · have hle := hbound y hy
      exact wMap_eq hbound hZ hu hcl (top - pathWt D y).toNat y hy (by omega)
    · exact wMap_eq_of_ne hu hy
  rw [key, add_sub_cancel_right]

end IntegralARC.Kernel
