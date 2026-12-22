module

public import IntegralARC.Lift.RegradeDerived
public import IntegralARC.Lift.FiniteDirectedResolution
public import IntegralARC.Lift.BimoduleTwoSidedLift
public import IntegralARC.Line.LineAlgDef

/-! # Even regrading keeps finite vertex cells

The regrading of the vertex projective `e_i A` is the vertex projective of the regraded algebra,
shifted by `-2 s i`. Regrading commutes with finite direct sums and cones, so it keeps finite
vertex cells.
-/

@[expose] public noncomputable section

namespace IntegralARC.Lift.FiniteDirectedDGA

open CategoryTheory DifferentialGradedModule
open scoped DirectSum

variable {R : Type 0} [CommRing R] (A : FiniteDirectedDGA R) (s : Fin A.numVertices → ℤ)

section VertexProj

/-- An element of `e_i A` of regraded degree `m` has its `e_j` piece in degree
`m - 2 s j + 2 s i`. -/
theorem mul_idem_mem_of_regrade {i j : Fin A.numVertices} {m : ℤ} {x : A.toDGA.A}
    (hi : A.idem i * x = x) (hx : x ∈ A.regradeEvenGrading s m) :
    x * A.idem j ∈ A.toDGA.grading (m - 2 * s j + 2 * s i) := by
  have hxj : x * A.idem j ∈ A.regradeEvenGrading s m := by
    have := SetLike.mul_mem_graded (A := (A.regradeEven s).toDGA.grading) hx
      ((A.regradeEven s).idem_deg0 j)
    rw [add_zero] at this
    exact this
  rw [A.mem_grading_iff_basis]
  intro α hα
  have hst := A.basisSrc_tgt_of_idem_mul_idem (i := i) (j := j)
    (by rw [← mul_assoc, hi, mul_assoc, A.idem_self]) hα
  have hdeg := (A.mem_regradeEvenGrading_iff s m _).mp hxj α hα
  simp only [shiftedBasisDeg, hst.1, hst.2] at hdeg
  omega

/-- The identity of `e_i A`, from the shifted regraded vertex projective. -/
def vertexProjRegradeFun (i : Fin A.numVertices) :
    (shift ((A.regradeEven s).vertexProj i) (-(2 * s i))).M →ₗ[R]
      (A.regradeEvenMod s (A.vertexProj i)).M where
  toFun x := ⟨(x : (A.regradeEven s).vertexProjSubmodule i).1,
    (x : (A.regradeEven s).vertexProjSubmodule i).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem vertexProjRegradeFun_bijective (i : Fin A.numVertices) :
    Function.Bijective (A.vertexProjRegradeFun s i) :=
  ⟨fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h),
    fun y ↦ ⟨(⟨(y : A.vertexProjSubmodule i).1, (y : A.vertexProjSubmodule i).2⟩ :
      (A.regradeEven s).vertexProjSubmodule i), rfl⟩⟩

/-- **The regraded vertex projective is a shifted vertex projective.** -/
def vertexProjRegradeIso (i : Fin A.numVertices) :
    shift ((A.regradeEven s).vertexProj i) (-(2 * s i)) ≅ A.regradeEvenMod s (A.vertexProj i) :=
  dgModIsoOfBijective
    { toFun := A.vertexProjRegradeFun s i
      map_smul := fun _ _ ↦ rfl
      map_grading := fun n x hx j ↦ by
        let x0 : A.toDGA.A := (x : (A.regradeEven s).vertexProjSubmodule i).1
        have h := A.mul_idem_mem_of_regrade s (i := i) (j := j) (x := x0)
          (x : (A.regradeEven s).vertexProjSubmodule i).2 hx
        change x0 * A.idem j ∈ A.toDGA.grading (n - 2 * s j)
        convert h using 2
        ring
      map_d := by
        apply LinearMap.ext
        intro x
        have hev : (-(2 * s i)).negOnePow = 1 :=
          Int.negOnePow_even _ ⟨-(s i), by ring⟩
        apply Subtype.ext
        change ((-(2 * s i)).negOnePow • ((A.regradeEven s).vertexProj i).d x).1 = _
        rw [hev, one_smul]
        rfl }
    (A.vertexProjRegradeFun_bijective s i)

end VertexProj

section ConeSum

variable {A s}

/-- **Regrading commutes with cones.** -/
def regradeConeIso {K L : DifferentialGradedModule.{0, 0, 0} A.toDGA} (f : K ⟶ L) :
    A.regradeEvenMod s (coneModule f) ≅ coneModule ((A.regradeEvenFunctor s).map f) :=
  dgModIsoOfBijective
    { toFun := LinearMap.id
      map_smul := fun _ _ ↦ rfl
      map_grading := fun n x hx ↦ by
        refine ⟨fun j ↦ (hx j).1, fun j ↦ ?_⟩
        have h := (hx j).2
        change MulOpposite.op (A.idem j) • x.2 ∈ K.grading (n + 1 - 2 * s j)
        rw [show n + 1 - 2 * s j = n - 2 * s j + 1 by ring]
        exact h
      map_d := rfl }
    Function.bijective_id

/-- **Regrading commutes with finite direct sums.** -/
def regradeDirectSumIso {m : ℕ} (F : Fin m → DifferentialGradedModule.{0, 0, 0} A.toDGA) :
    A.regradeEvenMod s (directSumObj F) ≅ directSumObj (fun k ↦ A.regradeEvenMod s (F k)) :=
  dgModIsoOfBijective
    { toFun := LinearMap.id
      map_smul := fun _ _ ↦ rfl
      map_grading := fun n x hx k j ↦ by
        let x0 : ⨁ k, (F k).M := x
        have h := hx j k
        change MulOpposite.op (A.idem j) • x0 k ∈ (F k).grading (n - 2 * s j)
        change (MulOpposite.op (A.idem j) • x0) k ∈ (F k).grading (n - 2 * s j) at h
        rwa [DirectSum.smul_apply] at h
      map_d := rfl }
    Function.bijective_id

end ConeSum

/-- **Even regrading keeps finite vertex cells.** -/
theorem HasFiniteVertexCell.regrade {K : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (hK : A.HasFiniteVertexCell K) : (A.regradeEven s).HasFiniteVertexCell (A.regradeEvenMod s K) := by
  induction hK with
  | of_subsingleton h => exact .of_subsingleton h
  | vertexProj i =>
    exact .iso (A.vertexProjRegradeIso s i)
      (HasFiniteVertexCell.shift (HasFiniteVertexCell.vertexProj (A := A.regradeEven s) i) _)
  | shift _ n ih => exact .iso (regradeShiftIso (A := A) (s := s) _ n).symm (.shift ih n)
  | directSumFin _ ih => exact .iso (regradeDirectSumIso _).symm (.directSumFin ih)
  | cone f _ _ ihK ihL => exact .iso (regradeConeIso f).symm (.cone _ ihK ihL)
  | iso e _ ih => exact .iso ((A.regradeEvenFunctor s).mapIso e) ih

/-- The nonpositive regrading is supported in finitely many degrees. -/
theorem exists_isSupportedIn_nonposRegrade [Nontrivial R] :
    ∃ d : ℕ, IntegralARC.Line.IsSupportedIn A.nonposRegrade.toDGA d := by
  refine ⟨(Finset.univ.sup fun α : Fin A.dim ↦ (A.shiftedBasisDeg A.nonposShift α).natAbs),
    ⟨fun n hn ↦ ?_⟩⟩
  rcases hn with hn | hn
  · rw [Submodule.eq_bot_iff]
    intro a ha
    let a0 : A.toDGA.A := a
    have ha0 : a0 ∈ A.regradeEvenGrading A.nonposShift n := ha
    change a0 = 0
    apply A.basis.repr.injective
    ext α
    rw [map_zero, Finsupp.zero_apply]
    by_contra hne
    have hdeg := (A.mem_regradeEvenGrading_iff A.nonposShift n a0).mp ha0 α hne
    have hle : (A.shiftedBasisDeg A.nonposShift α).natAbs ≤
        Finset.univ.sup fun α : Fin A.dim ↦ (A.shiftedBasisDeg A.nonposShift α).natAbs :=
      Finset.le_sup (f := fun α : Fin A.dim ↦ (A.shiftedBasisDeg A.nonposShift α).natAbs)
        (Finset.mem_univ α)
    rw [hdeg] at hle
    omega
  · exact A.nonposRegrade_grading_eq_bot n hn

end IntegralARC.Lift.FiniteDirectedDGA
