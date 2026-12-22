module

public import IntegralARC.Line.LineTrunc
public import IntegralARC.Lift.OrdinaryDerivedHom

/-! # The top cohomology of a bounded-above module

Over a nonpositive DG algebra, a module `Z` with no cohomology above degree `0` and nonzero
cohomology in degree `0` has a nonzero map in the derived category to a module supported in
degree `0`: the roof `Z ← τ_{≤0} Z → H⁰(Z)`. Hence a bounded-above module with no nonzero maps to
any shift of a degree-zero module is acyclic (`exactAtDeg_of_hom_eq_zero`). This is the
truncation step of the unit argument.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule IntegralARC.Line

universe u

variable {R : Type u} [CommRing R] {T : DifferentialGradedAlgebra.{u, u} R}

theorem strictlyNonpositive_of (hT : IsNonpositiveDGA T) : StrictlyNonpositive T :=
  fun n hn b hb ↦ by
    rw [hT n hn] at hb
    exact (Submodule.mem_bot R).mp hb

section Top

variable (hT : IsNonpositiveDGA T) (Z : DifferentialGradedModule.{u, u, u} T)

/-- The cycles of degree `0` and everything below. -/
abbrev topSub : DifferentialGradedModule.{u, u, u} T :=
  (UpperTruncation.sub Z 0 (strictlyNonpositive_of hT)).obj

theorem topSub_pos {n : ℤ} (hn : 0 < n) : (topSub hT Z).grading n = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hx' : x.1 ∈ UpperTruncation.piece Z 0 n :=
    (UpperTruncation.homogeneous_mem Z 0 (n := n) (x := x.1) hx).mp x.2
  exact (Submodule.mem_bot R).mpr (Subtype.ext (hx'.2.1 hn))

/-- The degree-zero cohomology of `Z` as a module supported in degree `0`. -/
abbrev topCoh : DifferentialGradedModule.{u, u, u} T := truncGeZero hT (topSub hT Z)

theorem topCoh_ne {n : ℤ} (hn : n ≠ 0) : (topCoh hT Z).grading n = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨x, hx, rfl⟩
  refine (Submodule.mem_bot R).mpr ?_
  change Submodule.Quotient.mk x = 0
  rcases lt_or_gt_of_ne hn with h | h
  · refine (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_iSup_of_mem n ?_)
    unfold truncLeZeroGrading
    simp only [h, ↓reduceIte]
    exact hx
  · have : x = 0 := by
      have h0 := topSub_pos hT Z h
      rw [h0] at hx
      exact (Submodule.mem_bot R).mp hx
    rw [this]
    rfl

include hT in
/-- **A nonzero map to the top cohomology.** -/
theorem exists_hom_ne_zero_top (hpos : ∀ n : ℤ, 0 < n → ExactAtDeg Z n)
    (h0 : ¬ ExactAtDeg Z 0) :
    ∃ H : DifferentialGradedModule.{u, u, u} T, (∀ n : ℤ, n ≠ 0 → H.grading n = ⊥) ∧
      ∃ f : (toDerivedCategory' T).obj Z ⟶ (toDerivedCategory' T).obj H, f ≠ 0 := by
  let hA := strictlyNonpositive_of hT
  let S := UpperTruncation.sub Z 0 hA
  have : Z.toCochainComplex.IsLE 0 := (CochainComplex.isLE_iff _ 0).mpr fun i hi ↦
    (exactAtDeg_iff_exactAt Z i).mp (hpos i hi)
  have hq := UpperTruncation.incl_quasiIso 0 hA Z inferInstance
  have : IsIso ((toDerivedCategory' T).map S.ι) :=
    Localization.inverts (quasiIsomorphisms' T).Q (quasiIsomorphisms' T) _
      ((quasiIsomorphisms_map_iff' T S.ι).mpr hq)
  refine ⟨topCoh hT Z, fun n hn ↦ topCoh_ne hT Z hn,
    inv ((toDerivedCategory' T).map S.ι) ≫ (toDerivedCategory' T).map (truncProj hT (topSub hT Z)),
    fun hf ↦ h0 ?_⟩
  have hQ : (toDerivedCategory' T).map (truncProj hT (topSub hT Z)) =
      (toDerivedCategory' T).map 0 := by
    rw [Functor.map_zero, ← IsIso.hom_inv_id_assoc ((toDerivedCategory' T).map S.ι)
      ((toDerivedCategory' T).map (truncProj hT (topSub hT Z))), hf, Limits.comp_zero]
  have hp := (toDerivedCategory'_map_bijective_of_degreeZero hT (topSub hT Z) (topCoh hT Z)
    (fun n hn ↦ topSub_pos hT Z hn) (fun n hn ↦ topCoh_ne hT Z hn)).1 hQ
  intro z hz hdz
  have hzS : z ∈ S.carrier :=
    UpperTruncation.into_total Z 0 (n := 0) ⟨hz, fun h ↦ absurd h (lt_irrefl 0), fun _ ↦ hdz⟩
  let u : (topSub hT Z).M := ⟨z, hzS⟩
  have hu0 : (truncProj hT (topSub hT Z)).toFun u = 0 := by rw [hp]; rfl
  have hmem : u ∈ truncLeZeroSubR hT (topSub hT Z) := (Submodule.Quotient.mk_eq_zero _).mp hu0
  have hc := (mem_truncLeZeroSubR_iff hT (topSub hT Z) u).mp hmem 0
  have hug : u ∈ (topSub hT Z).grading 0 := hz
  rw [DirectSum.decompose_of_mem_same _ hug] at hc
  unfold truncLeZeroGrading at hc
  simp only [lt_irrefl, ↓reduceIte] at hc
  obtain ⟨w, hw, hdw⟩ := hc
  exact ⟨w.1, hw, congrArg Subtype.val hdw⟩

end Top

theorem exactAtDeg_shift_iff (Z : DifferentialGradedModule.{u, u, u} T) (k n : ℤ) :
    ExactAtDeg (Z.shift k) n ↔ ExactAtDeg Z (n + k) := by
  have hdd (x : Z.M) : (Z.shift k).d x = k.negOnePow • Z.d x := rfl
  constructor
  · intro h x hx hdx
    have hx' : x ∈ (Z.shift k).grading n := hx
    obtain ⟨y, hy, hdy⟩ := h x hx' (by rw [hdd, hdx, smul_zero])
    refine ⟨k.negOnePow • y, ?_, ?_⟩
    · have : y ∈ Z.grading (n - 1 + k) := hy
      rw [show n + k - 1 = n - 1 + k by ring]
      exact Submodule.smul_of_tower_mem _ _ this
    · rw [Units.smul_def, map_zsmul, ← Units.smul_def, ← hdd, hdy]
  · intro h x hx hdx
    have hx' : x ∈ Z.grading (n + k) := hx
    have hdx' : Z.d x = 0 := by
      have : k.negOnePow • Z.d x = 0 := by rw [← hdd]; exact hdx
      exact (smul_eq_zero_iff_eq _).mp this
    obtain ⟨y, hy, hdy⟩ := h x hx' hdx'
    refine ⟨k.negOnePow • y, ?_, ?_⟩
    · change k.negOnePow • y ∈ Z.grading (n - 1 + k)
      rw [show n - 1 + k = n + k - 1 by ring]
      exact Submodule.smul_of_tower_mem _ _ hy
    · rw [hdd, Units.smul_def (k.negOnePow) y, map_zsmul, ← Units.smul_def, hdy, smul_smul, Int.units_mul_self, one_smul]

/-- **A bounded-above module with no nonzero maps to shifts of degree-zero modules is
acyclic.** -/
theorem exactAtDeg_of_hom_eq_zero (hT : IsNonpositiveDGA T) (Z : DifferentialGradedModule.{u, u, u} T)
    (a : ℤ) (hbd : ∀ n : ℤ, a < n → ExactAtDeg Z n)
    (hZ : ∀ H : DifferentialGradedModule.{u, u, u} T, (∀ n : ℤ, n ≠ 0 → H.grading n = ⊥) →
      ∀ (m : ℤ) (f : (toDerivedCategory' T).obj Z ⟶ ((toDerivedCategory' T).obj H)⟦m⟧), f = 0)
    (n : ℤ) : ExactAtDeg Z n := by
  by_contra hn
  obtain ⟨t, ht, htmax⟩ : ∃ t : ℤ, ¬ ExactAtDeg Z t ∧ ∀ s, ¬ ExactAtDeg Z s → s ≤ t := by
    obtain ⟨t, ht, hmax⟩ := Int.exists_greatest_of_bdd (P := fun s ↦ ¬ ExactAtDeg Z s)
      ⟨a, fun s hs ↦ by
        by_contra h
        exact hs (hbd s (lt_of_not_ge h))⟩ ⟨n, hn⟩
    exact ⟨t, ht, hmax⟩
  obtain ⟨H, hH, g, hg⟩ := exists_hom_ne_zero_top hT (Z.shift t)
    (fun s hs ↦ (exactAtDeg_shift_iff Z t s).mpr (by
      by_contra h
      have := htmax _ h
      omega))
    (fun h ↦ ht (by simpa using (exactAtDeg_shift_iff Z t 0).mp h))
  let e : (toDerivedCategory' T).obj (Z.shift t) ≅ ((toDerivedCategory' T).obj Z)⟦t⟧ :=
    ((toDerivedCategory' T).commShiftIso t).app Z
  let f : (toDerivedCategory' T).obj Z ⟶ ((toDerivedCategory' T).obj H)⟦-t⟧ :=
    (shiftFunctorCompIsoId _ t (-t) (add_neg_cancel t)).inv.app _ ≫
      (CategoryTheory.shiftFunctor _ (-t)).map (e.inv ≫ g)
  apply hg
  have hf : f = 0 := hZ H hH (-t) f
  have h1 : (CategoryTheory.shiftFunctor _ (-t)).map (e.inv ≫ g) = 0 := by
    rw [← cancel_epi ((shiftFunctorCompIsoId _ t (-t) (add_neg_cancel t)).inv.app _),
      Limits.comp_zero]
    exact hf
  have h2 : e.inv ≫ g = 0 :=
    (CategoryTheory.shiftFunctor _ (-t)).map_injective (by rw [h1, Functor.map_zero])
  rw [← cancel_epi e.inv, h2, Limits.comp_zero]

end IntegralARC.Kernel
