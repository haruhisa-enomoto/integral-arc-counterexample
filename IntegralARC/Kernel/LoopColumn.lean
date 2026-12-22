module

public import IntegralARC.Kernel.LoopTests
public import IntegralARC.Kernel.ColumnRestrict
public import IntegralARC.Kernel.ListModelInv

/-! # Extending a list column across inverse loops -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.LoopTests

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift

variable {k : Type} [CommRing k] {n : ℕ} [Q : Quiver.{0} (Fin n)]
  {ι : Type} {D : QuiverDGData k (n := n)} (t : LoopTests D ι)

section Range

variable {S : Type} [Ring S] [Algebra k S] (E : QuiverEvaluation k n S)

/-- No new values occur in the extended action. -/
theorem rho_range (a : t.alg.A) : ∃ b : D.algebra.A, t.rho E a = E.algHom b := by
  have hp {i j : Fin n} (p : @Quiver.Path (Fin n) t.quiv i j) :
      ∃ b, t.rho E (@ofPath k (Fin n) _ t.quiv ⟨i, j, p⟩) = E.algHom b := by
    induction p with
    | nil =>
      refine ⟨vertexIdempotent k i, ?_⟩
      rw [E.algHom_idem]
      exact @QuiverEvaluation.algHom_ofPath k _ n t.quiv _ _ _ (t.ev E) ⟨_, _, @Quiver.Path.nil (Fin n) t.quiv _⟩
    | cons p a ih =>
      obtain ⟨b, hb⟩ := ih
      rw [← @ofArrow_mul_ofPath k (Fin n) _ t.quiv, map_mul, hb]
      suffices ∃ c, t.rho E (@ofArrow k (Fin n) _ t.quiv _ _ a) = E.algHom c by
        obtain ⟨c, hc⟩ := this
        exact ⟨c * b, by rw [map_mul, hc]⟩
      rcases a with e | ⟨i, l, rfl, rfl⟩
      · exact ⟨ofArrow e, (@QuiverEvaluation.algHom_arrow k _ n t.quiv _ _ _ (t.ev E)
          _ _ (.inl e)).trans (E.algHom_arrow e).symm⟩
      · change ∃ c, t.rho E (t.gen i l) = E.algHom c
        rw [rho_gen]
        cases l
        · exact ⟨vertexIdempotent k (t.v i), (E.algHom_idem _).symm⟩
        all_goals exact ⟨0, (map_zero E.algHom).symm⟩
  change @pathAlgebra k (Fin n) _ t.quiv at a
  induction a using @PathAlgebra.induction_linear k (Fin n) _ t.quiv with
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | add a b ha hb =>
    obtain ⟨a', ea⟩ := ha
    obtain ⟨b', eb⟩ := hb
    exact ⟨a'+b', by rw [map_add, map_add, ea, eb]⟩
  | single p c =>
    obtain ⟨x, hx⟩ := hp p.2.2
    exact ⟨c • x, by rw [@single_eq_smul_ofPath k (Fin n) _ t.quiv, map_smul, map_smul, hx]⟩

theorem rho_cut {c : S} (h : ∀ a, c * E.algHom a * c = E.algHom a * c) (a : t.alg.A) :
    c * t.rho E a * c = t.rho E a * c := by
  obtain ⟨b, e⟩ := t.rho_range E a
  rw [e, h]

theorem rho_cut' {c : S} (h : ∀ a, c * E.algHom a * c = c * E.algHom a) (a : t.alg.A) :
    c * t.rho E a * c = c * t.rho E a := by
  obtain ⟨b, e⟩ := t.rho_range E a
  rw [e, h]

end Range

variable {R : DifferentialGradedAlgebra.{0,0} k} {P : Type} [Fintype P] [DecidableEq P]
  {ε : P → R.A} (E : QuiverEvaluation k n (Matrix P P R.A))
  (hcut : ∀ a, Matrix.diagonal ε * E.algHom a * Matrix.diagonal ε = E.algHom a * Matrix.diagonal ε)
  (hcut' : ∀ a, Matrix.diagonal ε * E.algHom a * Matrix.diagonal ε = Matrix.diagonal ε * E.algHom a)
  (hgr : ∀ m a, a ∈ D.algebra.grading m → E.algHom a ∈ mxGr R m)
  (hd : CutD R (ε := ε) (B := D.algebra) E.algHom)
  (ht : ∀ i, E.algHom (t.x i) = E.idem (t.v i))

include hgr

theorem ev_idem_gr (i : Fin n) : E.idem i ∈ mxGr R 0 := by
  rw [← E.algHom_idem]
  exact hgr 0 _ (vertexIdempotent_mem_gradeBy_zero D.degree i)

theorem ev_arrow_gr {i j : Fin n} (a : @Quiver.Hom (Fin n) t.quiv i j) :
    @QuiverEvaluation.arrow k _ n t.quiv _ _ _ (t.ev E) _ _ a ∈ mxGr R
      (@QuiverDGData.degree k _ n t.quiv t.plus _ _ a) := by
  rcases a with a | ⟨i, l, rfl, rfl⟩
  · change E.arrow a ∈ mxGr R (D.degree a)
    rw [← E.algHom_arrow]
    exact hgr _ _ (ofArrow_mem_gradeBy D.degree a)
  · cases l
    · exact ev_idem_gr E hgr _
    all_goals exact Submodule.zero_mem _

theorem rho_gr (m : ℤ) (a : t.alg.A) (ha : a ∈ t.alg.grading m) : t.rho E a ∈ mxGr R m :=
  @QuiverEvaluation.algHom_mem_mxGr k _ R P _ _ n t.quiv (t.ev E) t.plus
    (ev_idem_gr E hgr) (fun a ↦ t.ev_arrow_gr E hgr a) m a ha

omit hgr in
include hd in
theorem ev_idem_d (i : Fin n) :
    Matrix.diagonal ε * mxD R (E.idem i) * Matrix.diagonal ε = 0 := by
  rw [← E.algHom_idem, ← hd]
  change _ * E.algHom (liftDerivation k D.degree D.boundary (vertexIdempotent k i)) * _ = _
  rw [liftDerivation_vertexIdempotent, map_zero, mul_zero, zero_mul]

include hd ht hcut hcut' in
theorem rho_d : CutD R (ε := ε) (B := t.alg) (t.rho E) := by
  refine @QuiverEvaluation.mxD_algHom_cut k _ R P _ _ n t.quiv (t.ev E) t.plus
    (Matrix.diagonal ε) (fun x ↦ (t.rho_cut' E hcut' x).symm) (fun x ↦ (t.rho_cut E hcut x).symm)
    (ev_idem_d E hd) (fun a ↦ t.ev_arrow_gr E hgr a) ?_
  rintro i j (a | ⟨i, l, rfl, rfl⟩)
  · change _ * mxD R (E.arrow a) * _ = _ * t.rho E (t.incl.toAlgebraHom (D.boundary a)) * _
    rw [t.rho_incl, ← E.algHom_arrow, ← hd]
    change _ * E.algHom (liftDerivation k D.degree D.boundary (ofArrow a)) * _ = _
    rw [liftDerivation_ofArrow k D.degree D.boundary D.boundary_right]
  · change _ * mxD R (t.extra E i l) * _ =
      _ * t.rho E (matBoundary t.vs t.vs t.coeff i l) * _
    rw [t.rho_bd E ht, mul_zero, zero_mul]
    cases l
    · exact ev_idem_d E hd _
    all_goals simp [extra]

end IntegralARC.Kernel.LoopTests
